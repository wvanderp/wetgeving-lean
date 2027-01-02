import Basis.Kalender
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.Toepassingsbereik

/-!
# Wet Nationale ombudsman, art. 2–6 en 8: het ambt van Nationale ombudsman

Bron: BWBR0003372, toestand 2022-07-01. Art. 7 is vervallen.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

open Gemeentewet (Ontslagregel)

/-! ## Benoeming (art. 2) -/

/-- De aanbeveling voor een nieuwe ombudsman (art. 2 lid 2). -/
@[artikel "2" 2]
structure Aanbeveling where
  vicepresidentRaadVanState : Bool
  presidentHogeRaad : Bool
  presidentAlgemeneRekenkamer : Bool
  /-- De aanbevolen personen, als nummers. -/
  namen : List Nat
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: opgemaakt door alle drie, met "de namen van ten minste drie personen". -/
@[artikel "2" 2]
def Aanbeveling.inOrde (a : Aanbeveling) : Bool :=
  a.vicepresidentRaadVanState && a.presidentHogeRaad && a.presidentAlgemeneRekenkamer && decide (3 ≤ a.namen.eraseDups.length)

/-- Art. 2 lid 2 en 4: is de benoeming geldig? De Kamer slaat "zodanig acht op een aanbeveling als zij zal dienstig oordelen"; wie zij benoemt, telt dus niet mee. Bij een herbenoeming kan
zij de aanbeveling overslaan. -/
@[artikel "2" 2, artikel "2" 4]
def benoemingGeldig (door : Grondwet.Beslisser) (_persoon : Nat) (aanbeveling : Option Aanbeveling) (herbenoeming aanbevelingOvergeslagen : Bool) : Bool :=
  door == .tweedeKamer && (aanbeveling.any (·.inOrde) || (herbenoeming && aanbevelingOvergeslagen))

/-- **De Tweede Kamer mag iemand benoemen die niet op de lijst staat.** Zonder lijst kan alleen de zittende ombudsman opnieuw worden benoemd. -/
theorem benoeming_nietGebonden (p q : Nat) (a : Option Aanbeveling) (h o : Bool) :
    benoemingGeldig .tweedeKamer p a h o = benoemingGeldig .tweedeKamer q a h o ∧ benoemingGeldig .tweedeKamer p none h o = (h && o) := by
  constructor
  · rfl
  · simp [benoemingGeldig]

/-- Drie namen is het minimum, en drie keer dezelfde naam is er één. Ontbreekt een van de drie opstellers, dan is er geen aanbeveling. -/
theorem aanbeveling_eisen : Aanbeveling.inOrde ⟨true, true, true, [1, 2, 3]⟩ = true ∧ Aanbeveling.inOrde ⟨true, true, true, [1, 2]⟩ = false ∧
    Aanbeveling.inOrde ⟨true, true, true, [1, 1, 1]⟩ = false ∧ (∀ l, Aanbeveling.inOrde ⟨false, true, true, l⟩ = false) ∧ (∀ l, Aanbeveling.inOrde ⟨true, false, true, l⟩ = false) ∧
      ∀ l, Aanbeveling.inOrde ⟨true, true, false, l⟩ = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> intro l <;> simp [Aanbeveling.inOrde]

/-- Art. 2 lid 3: de duur van een benoeming, in jaren. -/
@[artikel "2" 3]
def benoemingsduur : Nat := 6

/-- Art. 3 lid 1: het ontslag wegens leeftijd gaat in op de eerste dag van de maand na die waarin de ombudsman zeventig wordt. -/
@[artikel "3" 1]
def leeftijdsontslag (geboren : Datum) : Datum :=
  let z := geboren.plusJaren 70
  if z.maand = 12 then ⟨z.jaar + 1, 1, 1⟩ else ⟨z.jaar, z.maand + 1, 1⟩

/-- Art. 2 lid 3 en 3 lid 1: de eerste dag waarop een ombudsman die op dag `benoemd` begon geen ombudsman meer is: na zes jaar, of eerder door de leeftijd. -/
@[artikel "2" 3, artikel "3" 1]
def eindeAmbt (geboren benoemd : Datum) : Datum :=
  let t := benoemd.plusJaren benoemingsduur
  if (leeftijdsontslag geboren).nr < t.nr then leeftijdsontslag geboren else t

/-- **Wie op zijn vijfenzestigste begint, kan de zes jaar niet volmaken; wie jonger dan vierenzestig is, wel.** Geboren op 10 maart 1961: tot 1 april 2031, ook al loopt de benoeming tot 2032. -/
theorem eindeAmbt_leeftijd : eindeAmbt ⟨1961, 3, 10⟩ ⟨2026, 7, 1⟩ = ⟨2031, 4, 1⟩ ∧ eindeAmbt ⟨1962, 8, 1⟩ ⟨2026, 7, 1⟩ = ⟨2032, 7, 1⟩ ∧ leeftijdsontslag ⟨1960, 12, 31⟩ = ⟨2031, 1, 1⟩ := by
  decide +kernel

/-- Niemand blijft langer dan zijn termijn of zijn leeftijd toelaat. -/
theorem eindeAmbt_hoogstens (g b : Datum) : (eindeAmbt g b).nr ≤ (b.plusJaren 6).nr ∧ (eindeAmbt g b).nr ≤ (leeftijdsontslag g).nr := by
  unfold eindeAmbt benoemingsduur
  dsimp only
  split
  · next h => exact ⟨Nat.le_of_lt h, Nat.le_refl _⟩
  · next h => exact ⟨Nat.le_refl _, Nat.not_lt.mp h⟩

/-! ## Nevenfuncties (art. 5) -/

/-- Wat iemand naast het ambt doet of wil gaan doen (art. 5 lid 1). -/
@[artikel "5" 1]
inductive Betrekking where
  /-- a: lid van een publiekrechtelijk college dat bij verkiezingen wordt gekozen, zoals een Kamer of een gemeenteraad. -/
  | gekozenLid
  /-- b: een openbare betrekking, met of zonder vaste beloning of toelage. -/
  | openbareBetrekking (vasteBeloning : Bool)
  /-- c: lid van een vast college van advies en bijstand aan de regering. -/
  | vastAdviescollege
  /-- d -/
  | advocaat | notaris
  | andere
  deriving DecidableEq, Repr

/-- Art. 5 lid 1: onder welke letter de betrekking verboden is. -/
@[artikel "5" 1]
def Betrekking.onderdeel : Betrekking → Option Char
  | .gekozenLid => some 'a'
  | .openbareBetrekking true => some 'b'
  | .vastAdviescollege => some 'c'
  | .advocaat | .notaris => some 'd'
  | .openbareBetrekking false | .andere => none

/-- Art. 5 lid 1–3: mag de ombudsman dit erbij doen? `ongewenst`: met het oog op een goede vervulling van het ambt, de onpartijdigheid, de onafhankelijkheid of het vertrouwen daarin (oordeel).
Wat mag, moet openbaar zijn. -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3]
def Betrekking.toegestaan (b : Betrekking) (ongewenst openbaarGemaakt : Bool) : Bool := b.onderdeel.isNone && !ongewenst && openbaarGemaakt

/-- **Onbetaald overheidswerk mag naast het ambt, betaald niet.** En geen enkele nevenfunctie mag geheim blijven. -/
theorem nevenfunctie_grenzen (b : Betrekking) (o : Bool) : (Betrekking.openbareBetrekking false).toegestaan false true = true ∧
    (Betrekking.openbareBetrekking true).toegestaan false true = false ∧ b.toegestaan o false = false ∧ b.toegestaan true o = false ∧
      (b.toegestaan false true = true ↔ b = .openbareBetrekking false ∨ b = .andere) := by
  rcases b with _ | (_ | _) | _ | _ | _ | _ <;> cases o <;> decide

/-! ## Ontslag (art. 3) -/

/-- De gronden waarop de Tweede Kamer ontslaat (art. 3). -/
@[artikel "3" 1, artikel "3" 2]
inductive Ontslaggrond where
  /-- Lid 1. -/
  | leeftijd
  /-- a -/
  | eigenVerzoek
  /-- b: blijvend ongeschikt door ziekten of gebreken. -/
  | blijvendOngeschikt
  /-- c: aanvaarding van een betrekking die "bij deze wet" onverenigbaar is verklaard. -/
  | aanvaarding (b : Betrekking)
  /-- d -/
  | verliesNederlanderschap
  /-- e: onherroepelijk veroordeeld wegens misdrijf, of een maatregel met vrijheidsbeneming. -/
  | misdrijf
  /-- f: onherroepelijk onder curatele, failliet, in de schuldsanering, surseance of gijzeling wegens schulden. -/
  | insolventie
  /-- g: ernstig nadeel voor het in hem te stellen vertrouwen, naar het oordeel van de Kamer. -/
  | vertrouwenGeschaad
  deriving DecidableEq, Repr

/-- Art. 3: gaat deze grond op? Alleen een betrekking van art. 5 lid 1 is "onverenigbaar verklaard"; een ongewenste betrekking van lid 2 niet. -/
@[artikel "3" 1, artikel "3" 2]
def Ontslaggrond.gaatOp : Ontslaggrond → Bool
  | .aanvaarding b => b.onderdeel.isSome
  | _ => true

/-- Art. 3: "De Tweede Kamer ontslaat": gaat een grond op, dan moet zij, en alleen zij. -/
@[artikel "3" 1, artikel "3" 2]
def moetOntslaan (door : Grondwet.Beslisser) (gronden : List Ontslaggrond) : Bool := door == .tweedeKamer && gronden.any (·.gaatOp)

/-- **Een ongewenste bijbaan kost de ombudsman niet vanzelf zijn ambt**, een baan als advocaat wel. Bij de ongewenste bijbaan moet de Kamer vinden dat hij het vertrouwen ernstig schaadt. -/
theorem ontslag_bijbaan : moetOntslaan .tweedeKamer [.aanvaarding .andere] = false ∧ moetOntslaan .tweedeKamer [.aanvaarding .advocaat] = true ∧
    Betrekking.andere.toegestaan true true = false ∧ moetOntslaan .tweedeKamer [.aanvaarding .andere, .vertrouwenGeschaad] = true := by decide

/-- Zonder grond geen ontslag, en de regering kan het nooit. -/
theorem ontslag_alleenKamer (l : List Ontslaggrond) : moetOntslaan .regering l = false ∧ moetOntslaan .tweedeKamer [] = false :=
  ⟨by simp [moetOntslaan], rfl⟩

/-! ## Non-activiteit (art. 4) -/

/-- De gronden voor non-activiteit (art. 4 lid 1 en 2). Uitspraken zijn hier nog niet onherroepelijk. -/
@[artikel "4" 1, artikel "4" 2]
inductive Nonactiviteitsgrond where
  /-- Lid 1 onder a. -/
  | voorlopigeHechtenis
  /-- Lid 1 onder b. -/
  | misdrijf
  /-- Lid 1 onder c. -/
  | insolventie
  /-- Lid 2: vervolging wegens een misdrijf. -/
  | vervolging
  /-- Lid 2: een ander ernstig vermoeden van feiten die op deze grond tot ontslag kunnen leiden. -/
  | ernstigVermoeden (van : Ontslaggrond)
  deriving DecidableEq, Repr

/-- Art. 4 lid 1 en 2: moet of kan de Kamer de ombudsman op non-activiteit stellen? Een vermoeden van blijvende ongeschiktheid door ziekte telt niet. -/
@[artikel "4" 1, artikel "4" 2]
def Nonactiviteitsgrond.regel : Nonactiviteitsgrond → Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie => .moet
  | .vervolging => .kan
  | .ernstigVermoeden g => if g = .blijvendOngeschikt || !g.gaatOp then .geenReden else .kan

/-- **Een zieke ombudsman wordt niet op non-activiteit gesteld.** Wie in voorarrest zit wel, altijd; wie alleen wordt vervolgd, als de Kamer dat wil. -/
theorem nonactief_nietBijZiekte : (Nonactiviteitsgrond.ernstigVermoeden .blijvendOngeschikt).regel = .geenReden ∧ Nonactiviteitsgrond.voorlopigeHechtenis.regel = .moet ∧
    Nonactiviteitsgrond.misdrijf.regel = .moet ∧ Nonactiviteitsgrond.insolventie.regel = .moet ∧ Nonactiviteitsgrond.vervolging.regel = .kan ∧
      (Nonactiviteitsgrond.ernstigVermoeden .vertrouwenGeschaad).regel = .kan := by decide

/-- Een non-activiteit (art. 4 lid 3 en 4). -/
@[artikel "4" 3, artikel "4" 4]
structure Nonactiviteit where
  grond : Nonactiviteitsgrond
  begin_ : Dag
  /-- De dag waarop de grond verviel. -/
  grondVervallen : Option Dag := none
  /-- Verlengingen in maanden; alleen bij lid 2. -/
  verlengingen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 4 lid 3 en 4: duurt de non-activiteit op deze dag nog? Bij lid 1 zolang de grond bestaat. Bij lid 2 drie maanden, telkens met hoogstens drie maanden te verlengen; een langere verlenging
telt voor drie. -/
@[artikel "4" 3, artikel "4" 4]
def Nonactiviteit.geldt (n : Nonactiviteit) (dag : Dag) : Bool :=
  decide (n.begin_ ≤ dag) && n.grondVervallen.all (fun d => decide (dag < d)) && match n.grond.regel with
    | .moet => true
    | .kan => decide (dag < Kalender.maandenLater n.begin_ (3 + (n.verlengingen.map (min 3)).sum))
    | .geenReden => false

/-- **Elke drie maanden moet de Kamer opnieuw beslissen.** Vervolgd vanaf 15 januari 2027: zonder verlenging is de ombudsman op 15 april terug. Een verlenging met een jaar helpt tot 15 juli.
Voorarrest kent zo'n grens niet. -/
theorem nonactiviteit_drieMaanden : let n : Nonactiviteit := { grond := .vervolging, begin_ := Datum.nr ⟨2027, 1, 15⟩ }
    n.geldt (Datum.nr ⟨2027, 4, 14⟩) = true ∧ n.geldt (Datum.nr ⟨2027, 4, 15⟩) = false ∧ { n with verlengingen := [12] }.geldt (Datum.nr ⟨2027, 7, 14⟩) = true ∧
      { n with verlengingen := [12] }.geldt (Datum.nr ⟨2027, 7, 15⟩) = false ∧ { n with grond := .voorlopigeHechtenis }.geldt (Datum.nr ⟨2028, 1, 15⟩) = true := by decide +kernel

/-- Is de grond weg, dan is ook de non-activiteit voorbij, wat de Kamer ook had bepaald. -/
theorem nonactiviteit_grondWeg (n : Nonactiviteit) (d dag : Dag) (h : n.grondVervallen = some d) (hd : d ≤ dag) : n.geldt dag = false := by
  have : ¬ dag < d := Nat.not_lt.mpr hd
  simp [Nonactiviteit.geldt, h, this]

/-- Art. 4 lid 5: wat de ombudsman tijdens de non-activiteit ontvangt. `deel`: het bedrag dat de Kamer aanwijst; `none`: zij bepaalt niets en het salaris loopt door. -/
@[artikel "4" 5]
def salarisTijdens (salaris : Nat) (deel : Option Nat) : Nat := match deel with
  | none => salaris
  | some d => min d salaris

/-- Art. 4 lid 6: wat de Kamer daarna alsnog kan uitbetalen: hoogstens wat niet is genoten, en niets als de non-activiteit door ontslag eindigde. -/
@[artikel "4" 6]
def nabetaling (salaris : Nat) (deel : Option Nat) (geeindigdDoorOntslag : Bool) (toegekend : Nat) : Nat :=
  if geeindigdDoorOntslag then 0 else min toegekend (salaris - salarisTijdens salaris deel)

/-- **Wie wordt vrijgesproken, kan alles terugkrijgen maar nooit meer dan zijn salaris; wie wordt ontslagen, is het ingehouden deel kwijt.** -/
theorem salaris_nooitMeer (s t : Nat) (d : Option Nat) (o : Bool) : salarisTijdens s d + nabetaling s d o t ≤ s ∧ nabetaling s d true t = 0 ∧
    salarisTijdens s d + nabetaling s d false s = s ∧ salarisTijdens s none = s := by
  have h : salarisTijdens s d ≤ s := by cases d <;> simp [salarisTijdens]; omega
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold nabetaling; split <;> omega
  · simp only [nabetaling]; simp; omega

/-! ## Pensioen en eed (art. 6 en 8) -/

/-- Art. 6 met art. 10 lid 6: met wie de ombudsman voor pensioen en uitkering wordt gelijkgesteld. Voor een vervanger of waarnemer geldt dat niet. -/
@[artikel "6", artikel "10" 6]
def pensioenAls (waarnemer : Bool) : Option Grondwet.Betrekking := if waarnemer then none else some .lidTweedeKamer

vereist AlgemenePensioenEnUitkeringswetPolitiekeAmbtsdragers voor pensioenAls omdat "art. 6: die wet geldt overeenkomstig, als voor een lid van de Tweede Kamer"

/-- **De ombudsman heeft het pensioen van een Kamerlid, terwijl hij het juist niet mag zijn** (art. 5 lid 1 onder a, en art. 57 Grondwet). -/
theorem pensioen_alsKamerlid (k : Grondwet.Kamer) : pensioenAls false = some .lidTweedeKamer ∧ pensioenAls true = none ∧
    Betrekking.gekozenLid.toegestaan false true = false ∧ Grondwet.art57_onverenigbaar k .nationaleOmbudsman = true := by cases k <;> decide

/-- De eed van art. 8. -/
@[artikel "8"]
structure Eed where
  /-- a: de eed, of de verklaring en belofte, dat hij niets gaf, beloofde of aannam. -/
  zuivering : Bool
  /-- b: trouw aan de Grondwet. -/
  trouwAanGrondwet : Bool
  /-- "in de handen van de Voorzitter der Tweede Kamer" -/
  bijVoorzitterTweedeKamer : Bool
  afgelegd : Dag
  deriving DecidableEq, Repr

/-- Art. 8: de eed gaat vooraf aan de aanvaarding. Als beide op dezelfde dag
vallen, geeft het laatste argument aan of de eed die dag eerst kwam. -/
@[artikel "8"]
def Eed.magAanvaarden (e : Eed) (op : Dag) (eedEerstOpDezelfdeDag : Bool := true) : Bool :=
  e.zuivering && e.trouwAanGrondwet && e.bijVoorzitterTweedeKamer &&
    (decide (e.afgelegd < op) || (decide (e.afgelegd = op) && eedEerstOpDezelfdeDag))

/-- Elk onderdeel van de eed telt, en later zweren herstelt het begin niet. -/
theorem eed_elkeEis (a op : Dag) (z t v : Bool) :
    (Eed.mk z t v a).magAanvaarden op = true ↔ z = true ∧ t = true ∧ v = true ∧ a ≤ op := by
  have h : (a < op ∨ a = op) ↔ a ≤ op := by
    constructor
    · rintro (h | rfl)
      · exact Nat.le_of_lt h
      · exact Nat.le_refl _
    · exact Nat.lt_or_eq_of_le
  simp [Eed.magAanvaarden, and_assoc, h]

/-- Wie 's ochtends het ambt aanvaardt en 's middags de eed aflegt, is te laat. -/
theorem eed_dezelfdeDag (d : Dag) : let e := Eed.mk true true true d
    e.magAanvaarden d false = false ∧ e.magAanvaarden d true = true := by
  simp [Eed.magAanvaarden]

end Wetgeving.WetNationaleOmbudsman
