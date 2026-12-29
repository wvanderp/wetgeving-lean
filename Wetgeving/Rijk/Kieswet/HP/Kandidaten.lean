import Wetgeving.Rijk.Kieswet.HP.Zetelverdeling

/-!
# Kieswet, hoofdstuk P § 3: de toewijzing van de zetels aan de kandidaten (art. P 15–P 19a)

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

Een `Groep` is een lijstengroep met haar lijsten per kieskring; een lijst buiten een groep is een groep van
één lijst. Personen hebben een nummer. De stappen:

1. art. P 15: wie de voorkeurdrempel haalt, is gekozen in volgorde van stemmen;
2. art. P 16: op welke lijst van de groep zo iemand zijn zetel krijgt;
3. art. P 17 en P 18: de andere zetels in de volgorde van de lijst, zonder dubbele keuzes.

Overleden kandidaten blijven buiten beschouwing (art. P 19a).

**Interpretatiekeuze bij art. P 16 lid 2.** Is er op geen lijst van de kandidaat een zetel vrij, dan
vervalt "de zetel die (…) het laatst was toegewezen aan een van de lijsten van de groep". Hier is dat de
laatste restzetel op een lijst die nog een vrije zetel heeft. Zijn er geen zulke restzetels, dan zegt de
wet niet welke zetel vervalt; de uitkomst is dan `none`.
-/

namespace Wetgeving.Kieswet

/-- Een kandidaat op een lijst, met de stemmen die op die lijst op hem zijn uitgebracht. -/
structure Kandidaat where
  persoon : Nat
  stemmen : Nat
  deriving DecidableEq, Repr

/-- Een kandidatenlijst in een lijstengroep; de volgorde is die van de lijst (art. H 6 lid 1). -/
structure Kieslijst where
  /-- Het nummer van de kieskring; bij gelijkluidende lijsten het laagste. -/
  kieskring : Nat
  kandidaten : List Kandidaat
  deriving DecidableEq, Repr

def Kieslijst.stemcijfer (l : Kieslijst) : Nat := (l.kandidaten.map (·.stemmen)).sum

/-- De stemmen op persoon `p` op deze lijst. -/
def Kieslijst.stemmenOp (l : Kieslijst) (p : Nat) : Nat :=
  ((l.kandidaten.filter (·.persoon == p)).map (·.stemmen)).sum

def Kieslijst.bevat (l : Kieslijst) (p : Nat) : Bool := l.kandidaten.any (·.persoon == p)

/-- Art. P 19a: overleden kandidaten blijven buiten beschouwing. -/
@[artikel "P 19a"]
def art_P19a_zonder (overleden : Nat → Bool) (l : Kieslijst) : Kieslijst :=
  { l with kandidaten := l.kandidaten.filter (fun k => !overleden k.persoon) }

/-- Wie is overleden, staat niet meer op de lijst die telt, en kan dus niet worden gekozen; de anderen blijven staan. -/
theorem art_P19a_overledeneWeg (o : Nat → Bool) (l : Kieslijst) (p : Nat) :
    (art_P19a_zonder o l).bevat p = (l.bevat p && !o p) := by
  unfold art_P19a_zonder Kieslijst.bevat
  induction l.kandidaten with
  | nil => rfl
  | cons k r ih =>
    simp only [List.filter_cons, List.any_cons]
    by_cases hp : k.persoon = p
    · subst hp
      cases ho : o k.persoon <;> simp_all
    · have hb : (k.persoon == p) = false := by simp [hp]
      simp only [List.any_filter] at ih
      cases ho : o k.persoon <;> simp [ih, hb]

abbrev Groep := List Kieslijst

/-- De stemmen op `p` op de gezamenlijke lijsten waarop hij voorkomt. -/
def Groep.stemmenOp (g : Groep) (p : Nat) : Nat := (g.map (·.stemmenOp p)).sum

/-- Alle personen van de groep, elk één keer. -/
def Groep.personen (g : Groep) : List Nat :=
  (g.flatMap fun l => l.kandidaten.map (·.persoon)).foldl (fun r p => if r.contains p then r else r ++ [p]) []

/-! ## Art. P 15: de voorkeurdrempel -/

/-- Een voorkeurdrempel: een deel van de kiesdeler, en of precies dat deel genoeg is. -/
structure Voorkeurdrempel where
  teller : Nat
  noemer : Nat
  /-- "groter dan of gelijk aan" (alleen art. U 15 lid 1). -/
  gelijkIsGenoeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. P 15, U 15 lid 1, Y 23a en Ya 29a: de drempel per orgaan.
* de helft van de kiesdeler in een raad (of eilandsraad, art. Ya 13) met minder dan negentien zetels;
* de helft bij een kiescollege in Caribisch Nederland (art. Ya 29a);
* 10% bij het Europees Parlement (art. Y 23a);
* de hele kiesdeler bij de Eerste Kamer, waar gelijk ook genoeg is (art. U 15 lid 1);
* in alle andere gevallen 25%. -/
@[artikel "P 15", artikel "U 15" 1, artikel "Y 23a", artikel "Ya 29a"]
def art_P15_drempel (orgaan : Vertegenwoordiging) (n : Nat) : Voorkeurdrempel :=
  match orgaan with
  | .gemeenteraad | .eilandsraad => if n < 19 then ⟨1, 2, false⟩ else ⟨1, 4, false⟩
  | .kiescollegeCaribisch => ⟨1, 2, false⟩
  | .europeesParlement => ⟨1, 10, false⟩
  | .eersteKamer => ⟨1, 1, true⟩
  | _ => ⟨1, 4, false⟩

/-- Halen `s` stemmen de drempel, bij `V` stemmen en `n` zetels? -/
@[artikel "P 15" 1]
def Voorkeurdrempel.gehaald (d : Voorkeurdrempel) (V n s : Nat) : Bool :=
  if d.gelijkIsGenoeg then haaltDeel d.teller d.noemer V n s else bovenDeel d.teller d.noemer V n s

/-- Voeg in, met de meeste stemmen vooraan; bij gelijke stemmen gaat het laagste lotnummer voor. -/
def voegIn (stemmen lot : Nat → Nat) (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q :: r =>
    if stemmen q < stemmen p || (stemmen q == stemmen p && decide (lot p < lot q)) then p :: q :: r
    else q :: voegIn stemmen lot p r

/-- Personen op aflopend aantal stemmen. -/
def opStemmen (stemmen lot : Nat → Nat) (l : List Nat) : List Nat := l.foldr (voegIn stemmen lot) []

/-- Wie de drempel haalt, op volgorde van stemmen. -/
def bovenDrempel (d : Voorkeurdrempel) (V n : Nat) (g : Groep) (lot : Nat → Nat := id) : List Nat :=
  opStemmen g.stemmenOp lot (g.personen.filter fun p => d.gehaald V n (g.stemmenOp p))

/-- Art. P 15 lid 1: gekozen op voorkeurstemmen, voor zover de groep genoeg zetels heeft. -/
@[artikel "P 15" 1]
def art_P15_gekozen (d : Voorkeurdrempel) (V n groepszetels : Nat) (g : Groep) (lot : Nat → Nat := id) :
    List Nat :=
  (bovenDrempel d V n g lot).take groepszetels

/-! ## Art. P 16–P 18: op welke lijst -/

/-- De stand: zetels per lijst van de groep, en wie op welke lijst gekozen is, in volgorde. -/
structure Toewijzing where
  zetels : List Nat
  gekozen : List (Nat × Nat) := []
  deriving DecidableEq, Repr

def Toewijzing.vrij (t : Toewijzing) (i : Nat) : Bool :=
  decide ((t.gekozen.filter (·.2 == i)).length < t.zetels.getD i 0)

def Toewijzing.isGekozen (t : Toewijzing) (p : Nat) : Bool := t.gekozen.any (·.1 == p)

/-- Art. P 16 lid 1 en P 18 lid 1: van de lijsten `is` die met de meeste stemmen op `p`; bij gelijk aantal
die voor de kieskring met het laagste nummer. -/
@[artikel "P 16" 1, artikel "P 18" 1]
def besteLijst (g : Groep) (p : Nat) (is : List Nat) : Option Nat :=
  let l := fun i => g.getD i ⟨0, []⟩
  beste (fun i j => decide ((l j).stemmenOp p < (l i).stemmenOp p) ||
    ((l i).stemmenOp p == (l j).stemmenOp p && decide ((l i).kieskring < (l j).kieskring))) is

/-- De lijsten van de groep waarop `p` staat. -/
def Groep.lijstenVan (g : Groep) (p : Nat) : List Nat :=
  (List.range g.length).filter fun i => (g.getD i ⟨0, []⟩).bevat p

/-- Art. P 16: geef voorkeurkandidaat `p` een zetel. `laatst` noemt de lijsten die een restzetel kregen,
de laatste vooraan. -/
@[artikel "P 16"]
def art_P16_plaats (g : Groep) (laatst : List Nat) (t : Toewijzing) (p : Nat) : Option Toewijzing :=
  let is := g.lijstenVan p
  match besteLijst g p (is.filter t.vrij) with
  | some i => some { t with gekozen := t.gekozen ++ [(p, i)] }
  | none => do
    let i ← besteLijst g p is
    let j ← laatst.find? t.vrij
    return { zetels := plusEen (minEen t.zetels j) i, gekozen := t.gekozen ++ [(p, i)] }

/-- Art. P 17 en P 18 lid 2: de kandidaten die op lijst `i` aan de beurt zijn: de nog niet gekozen
kandidaten in de volgorde van de lijst, zoveel als er zetels vrij zijn. -/
@[artikel "P 17", artikel "P 18" 2]
def art_P17_aanDeBeurt (g : Groep) (t : Toewijzing) (i : Nat) : List Nat :=
  let open_ := t.zetels.getD i 0 - (t.gekozen.filter (·.2 == i)).length
  (((g.getD i ⟨0, []⟩).kandidaten.map (·.persoon)).filter (!t.isGekozen ·)).take open_

/-- Art. P 18 lid 1 en 2: één ronde. Wie op meer lijsten aan de beurt is, krijgt zijn beste lijst. -/
@[artikel "P 18"]
def art_P18_ronde (g : Groep) (t : Toewijzing) : Toewijzing :=
  let beurten := (List.range g.length).map fun i => (i, art_P17_aanDeBeurt g t i)
  let nieuw := beurten.flatMap fun (i, ps) => ps.filterMap fun p =>
    let is := (beurten.filter (·.2.contains p)).map (·.1)
    if besteLijst g p is == some i then some (p, i) else none
  { t with gekozen := t.gekozen ++ nieuw }

/-- Art. P 18 lid 3: herhaal tot alle zetels zijn toegewezen. Elke ronde wijst minstens één zetel toe
zolang dat kan, dus evenveel rondes als zetels volstaan. -/
@[artikel "P 18" 3]
def art_P18_herhaal (g : Groep) : Nat → Toewijzing → Toewijzing
  | 0, t => t
  | k + 1, t =>
    let u := art_P18_ronde g t
    if u.gekozen.length == t.gekozen.length then t else art_P18_herhaal g k u

/-- Art. P 12–P 18 samen: wie van de groep op welke lijst gekozen is, als (persoon, lijst). Eerst de
gekozenen op voorkeurstemmen, dan de anderen. -/
@[artikel "P 12", artikel "P 15", artikel "P 16", artikel "P 17", artikel "P 18"]
def gekozenen (d : Voorkeurdrempel) (V n groepszetels : Nat) (g : Groep) (lotLijst lotPersoon : Nat → Nat := id) :
    Option Toewijzing := do
  let o := art_P12_opgave groepszetels (g.map fun l => ⟨l.stemcijfer, l.kandidaten.length⟩) lotLijst
  let s := o.zonderP9
  let t ← (art_P15_gekozen d V n groepszetels g lotPersoon).foldlM
    (art_P16_plaats g (s.opGemiddelde ++ s.opOverschot)) { zetels := s.zetels }
  return art_P18_herhaal g groepszetels t

/-! ## Art. P 19: de rangschikking -/

/-- Art. P 19 lid 1–3: de volgorde op een lijst: eerst de gekozenen op voorkeurstemmen, dan wie de drempel
haalde maar geen zetel kreeg, dan de anderen in de volgorde van de lijst. Voor de Eerste Kamer geldt
lid 2 niet (art. U 15 lid 2: "eerste, derde en vierde lid"). -/
@[artikel "P 19", artikel "U 15" 2]
def art_P19_rangschikking (orgaan : Vertegenwoordiging) (V n groepszetels : Nat) (g : Groep) (l : Kieslijst)
    (lot : Nat → Nat := id) : List Nat :=
  let d := art_P15_drempel orgaan n
  let eerst := (art_P15_gekozen d V n groepszetels g lot).filter l.bevat
  let lijst := l.kandidaten.map (·.persoon)
  let tweede := if orgaan == .eersteKamer then []
    else opStemmen g.stemmenOp (fun p => lijst.idxOf p)
      (lijst.filter fun p => d.gehaald V n (g.stemmenOp p) && !eerst.contains p)
  eerst ++ tweede ++ lijst.filter fun p => !eerst.contains p && !tweede.contains p

/-- Art. P 19 lid 5 en U 15 lid 2: wanneer de rangschikking achterwege blijft. Bij minder dan negentien
zetels rangschikt het bureau altijd, want art. W 4 kan een zetel aan een andere lijst geven.

Bij de kiescolleges kan dat niet (art. Xa 4a en Ya 29c). Daar rangschikt het bureau alleen lijsten waarop iemand is gekozen: in Caribisch
Nederland altijd (art. Ya 29b), bij niet-ingezetenen als er minder dan dertien zetels zijn (art. Pa 25a). Sinds 12 februari 2025. -/
@[artikel "P 19" 5, artikel "U 15" 2, artikel "Pa 25a", artikel "Ya 29b"]
def art_P19_lid5_nodig (orgaan : Vertegenwoordiging) (n : Nat) (gekozenOpLijst groepHeeftZetel : Bool) : Bool :=
  if orgaan == .kiescollegeCaribisch || (orgaan == .kiescollegeNietIngezetenen && decide (n < 13)) then gekozenOpLijst
  else (orgaan != .eersteKamer && decide (n < 19)) || gekozenOpLijst || groepHeeftZetel

/-- Een lijst waarop iemand is gekozen, wordt altijd gerangschikt: van die lijst komt de opvolger. -/
theorem art_P19_lid5_metZetel (orgaan : Vertegenwoordiging) (n : Nat) (g : Bool) : art_P19_lid5_nodig orgaan n true g = true := by
  unfold art_P19_lid5_nodig; split <;> simp

/-! ## Eigenschappen -/

/-- Op voorkeurstemmen worden nooit meer kandidaten gekozen dan de groep zetels heeft. -/
theorem art_P15_nietMeerDanZetels (d : Voorkeurdrempel) (V n z : Nat) (g : Groep) (lot : Nat → Nat) :
    (art_P15_gekozen d V n z g lot).length ≤ z := by
  simp [art_P15_gekozen, List.length_take]; omega

/-- Precies de drempel is niet genoeg, behalve bij de Eerste Kamer: 25 stemmen bij kiesdeler 100. -/
theorem art_P15_grens :
    (art_P15_drempel .tweedeKamer 150).gehaald 15000 150 25 = false ∧
    (art_P15_drempel .tweedeKamer 150).gehaald 15000 150 26 = true ∧
    (art_P15_drempel .eersteKamer 75).gehaald 7500 75 100 = true := by decide

/-- Wie de drempel van een grotere raad niet haalt, haalt die van een kleine raad ook niet. -/
theorem art_P15_lid2_strenger (V n s : Nat)
    (h : bovenDeel 1 2 V n s = true) : bovenDeel 1 4 V n s = true := by
  simp only [bovenDeel, decide_eq_true_eq] at h ⊢; omega

-- De Tweede Kamer van 2023: 17.388 stemmen waren nodig voor een voorkeurzetel.
example : (art_P15_drempel .tweedeKamer 150).gehaald 10432726 150 17387 = false ∧
    (art_P15_drempel .tweedeKamer 150).gehaald 10432726 150 17388 = true := by decide

/-- Een lijst in een gemeente: nummer 4 haalt de drempel en gaat voor nummer 2. -/
def voorbeeldlijst : Kieslijst := ⟨1, [⟨1, 300⟩, ⟨2, 20⟩, ⟨3, 10⟩, ⟨4, 70⟩]⟩

-- Kiesdeler 100, drie zetels, drempel 50 in een kleine raad.
example : (gekozenen (art_P15_drempel .gemeenteraad 9) 900 9 3 [voorbeeldlijst]).map (·.gekozen.map (·.1)) =
    some [1, 4, 2] ∧
    art_P19_rangschikking .gemeenteraad 900 9 3 [voorbeeldlijst] voorbeeldlijst = [1, 4, 2, 3] := by decide

/-- Twee lijsten van één groep met dezelfde lijsttrekker (persoon 1). -/
def voorbeeldgroep : Groep := [⟨3, [⟨1, 500⟩, ⟨2, 10⟩]⟩, ⟨7, [⟨1, 400⟩, ⟨5, 20⟩, ⟨6, 5⟩]⟩]

-- Drie zetels: de lijsttrekker telt op de lijst met zijn meeste stemmen; de andere zetels volgen de lijst.
example : (gekozenen (art_P15_drempel .tweedeKamer 150) 45000 150 3 voorbeeldgroep).map (·.gekozen) =
    some [(1, 0), (2, 0), (5, 1)] := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Hoeveel voorkeurstemmen zijn genoeg?** Bij een kiesdeler van honderd: in een raad van negentien of meer zesentwintig, in een kleinere raad en een kiescollege in Caribisch Nederland
eenenvijftig, voor het Europees Parlement elf, en in de Eerste Kamer honderd. Eén stem minder is telkens te weinig. -/
theorem art_P15_genoeg : [(Vertegenwoordiging.gemeenteraad, 19, 26), (.gemeenteraad, 18, 51), (.eilandsraad, 9, 51), (.kiescollegeCaribisch, 9, 51), (.europeesParlement, 31, 11),
      (.eersteKamer, 75, 100), (.provincialeStaten, 39, 26), (.tweedeKamer, 150, 26)].all (fun (o, n, s) =>
    (art_P15_drempel o n).gehaald (100 * n) n s && !(art_P15_drempel o n).gehaald (100 * n) n (s - 1)) = true := by decide

/-- Een kandidaat op twee lijsten telt waar hij de meeste stemmen kreeg, en bij gelijke aantallen in de kieskring met het laagste nummer. -/
theorem besteLijst_gelijk : besteLijst [⟨7, [⟨1, 50⟩]⟩, ⟨3, [⟨1, 50⟩]⟩] 1 [0, 1] = some 1 ∧ besteLijst [⟨7, [⟨1, 51⟩]⟩, ⟨3, [⟨1, 50⟩]⟩] 1 [0, 1] = some 0 ∧
    besteLijst [⟨3, [⟨1, 50⟩]⟩, ⟨7, [⟨1, 50⟩]⟩] 1 [0, 1] = some 0 := by decide

/-- **Eenenvijftig stemmen verdringen de nummer twee.** Bij een kiesdeler van honderd en een drempel van de helft krijgt nummer 4 met eenenvijftig stemmen de tweede zetel. Met vijftig haalt zij het niet,
en gaat de zetel naar nummer 2 van de lijst, die er twintig had. -/
theorem gekozenen_voorkeurVerdringt : let uitkomst := fun s => (gekozenen (art_P15_drempel .gemeenteraad 9) 900 9 2 [⟨1, [⟨1, 300⟩, ⟨2, 20⟩, ⟨3, 10⟩, ⟨4, s⟩]⟩]).map (·.gekozen.map (·.1))
    uitkomst 51 = some [1, 4] ∧ uitkomst 50 = some [1, 2] := by decide

/-- Lijsten zonder zetel worden in een kleine raad toch gerangschikt, in een grote raad en in de Eerste Kamer niet, tenzij de groep een zetel heeft. -/
theorem art_P19_lid5_zonderZetel (g : Bool) : art_P19_lid5_nodig .gemeenteraad 18 false false = true ∧ art_P19_lid5_nodig .gemeenteraad 19 false g = g ∧
    art_P19_lid5_nodig .eersteKamer 18 false g = g ∧ art_P19_lid5_nodig .kiescollegeCaribisch 9 false g = false := by cases g <;> decide

end Wetgeving.Kieswet
