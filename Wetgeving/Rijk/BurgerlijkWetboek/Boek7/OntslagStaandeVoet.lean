import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DringendeReden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.EindeDoorOverlijden

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: opzeggen in de proeftijd en op staande voet (art. 7:676, 7:677 lid 2 tot en met 7, 7:678 lid 3, 7:679 lid 3 en 7:680a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer er een dringende reden is, staat in `DringendeReden.lean`. Hier staat wat daarna moet worden betaald. Een `Staandevoetzaak` bouwt voort op `Opzeghandeling` van art. 7:672: daardoor is te bewijzen dat voor één opzegging nooit twee vergoedingen gelden. Bedragen zijn in delen van een cent
(`loonnoemer`), het maandloon in centen. Is niet bekend wanneer een contract zou zijn geëindigd, dan is ook het bedrag onbekend (`none`), en niet nul. Art. 7:680 is vervallen.

**Lezingen.**
1. *In de proeftijd (7:676 lid 1).* De overeenkomst eindigt op de dag van de opzegging zelf. Ook voor de eerste werkdag kan worden opgezegd, want de proeftijd is dan "niet verstreken"; zie lezing 9 van `Ontslaggronden.lean`.
2. *De reden van opzegging (7:676 lid 2).* De plicht geldt alleen bij een opzegging in de proeftijd, want daarover gaat het artikel. Andere lezing: bij elke opzegging door de werkgever.
3. *Regelmatige opzegging (7:677 lid 3 onder a).* Gerekend wordt met de termijn van de partij die opzegt. Ontslaat de werkgever na vijftien jaar, dan betaalt de werknemer dus loon over de langere termijn van de werkgever. Andere lezing: de termijn van de partij die de reden gaf.
4. *Matigen van de vergoeding van lid 2 (lid 5 onder a).* "de opzegtermijn, bedoeld in artikel 672" is de termijn van de wet, zonder wat partijen zelf afspraken; anders viel er nooit iets te matigen. De dag waartegen moet worden opgezegd, blijft wel tellen. Andere lezing: ook afgesproken termijnen horen bij art. 7:672.
   Bij onderdeel b van lid 3 noemt de wet geen grens: de rechter kan tot nul matigen.
5. *Drie maanden loon als grens (lid 4).* De rechter kan verlagen, niet verhogen. Was het resterende loon al minder dan drie maanden, dan blijft het dat bedrag en kan hij niets matigen. Andere lezing: dan kan hij ook onder drie maanden gaan, of de vergoeding is altijd minstens drie maanden. Zo leest `Opzegtermijnen.lean` ook art. 7:672 lid 12.
6. *In strijd met lid 1 (lid 4).* Elke opzegging van een contract dat niet tussentijds kan worden opgezegd, tegen een dag voor het einde, zonder terechte dringende reden en buiten de proeftijd. Mag de opzegger na de dood van de werkgever opzeggen volgens art. 7:675, dan kan het contract wel tussentijds worden opgezegd: lid 4 geldt dan niet, en bij een te korte termijn geldt art. 7:672 lid 11.
   Staat een opzegverbod de erfgenamen in de weg, dan mochten zij niet opzeggen en geldt lid 4 wel. Art. 7:684 staat in `OntslagVernietiging.lean`. Andere wetten, zoals art. 40 van de Faillissementswet, staan hier niet in.
7. *Vernietigen of vergoeding (lid 4, laatste zin).* Wordt de opzegging vernietigd, dan loopt de overeenkomst door en is er geen vergoeding. De zin noemt alleen de werknemer; de werkgever kan de opzegging van de werknemer niet laten vernietigen.
8. *Een hoger bedrag (lid 5 onder b en lid 6).* De wet noemt geen hoogste bedrag.
9. *De opzegtermijn bij een looneis (7:680a).* Die van de werkgever "ingevolge artikel 672", dus met afspraken en met de aftrek van lid 6, in maandlonen en zonder de dagen tot het einde van de maand. Het is de duur van de termijn, niet de tijd tot de dag waartegen had moeten worden opgezegd.
10. *Minder geëist dan de grens (7:680a).* Dan blijft het bij wat is geëist.

**Invoer.** Of opzet of schuld er was, wat de rechter billijk vindt, en of toewijzing onaanvaardbare gevolgen heeft. De laatste dag van de proeftijd: art. 7:652 staat nog niet in Lean, en een proeftijd die daarmee in strijd is, is nietig en telt niet. De regeling van lid 6 is niet gezocht.
Of een opzegging vernietigbaar is, zegt art. 7:681, dat nog niet in Lean staat.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Opzeggen in de proeftijd (art. 7:676) -/

/-- Art. 7:676 lid 1: de laatste dag van de overeenkomst als op dag `g.op` wordt opgezegd. Zolang een bedongen proeftijd niet is verstreken, kan "ieder der partijen" dat "met onmiddellijke ingang"; daarna geldt art. 7:672. `proeftijdTot`: de laatste dag van een geldige proeftijd. -/
@[artikel "7:676" 1]
def Opzegtermijngeval.eindeMetProeftijd (g : Opzegtermijngeval) (proeftijdTot : Option Dag) : Option Dag := if tijdensProeftijd proeftijdTot g.op then some g.op else g.regelmatigEinde

/-- Art. 7:676 lid 2: kwam de werkgever zijn plicht na? `verzocht`: de werknemer vroeg om de reden. `opgave`: gaf de werkgever haar, en was dat schriftelijk? -/
@[artikel "7:676" 2]
def art7_676_lid2_nagekomen (g : Opzegtermijngeval) (proeftijdTot : Option Dag) (verzocht : Bool) (opgave : Option Bool) : Bool :=
  !(g.door == .werkgever && tijdensProeftijd proeftijdTot g.op && verzocht) || opgave == some true

/-- **Tot en met de laatste dag van de proeftijd kan ieder per direct weg**, en een vergoeding wegens te vroeg opzeggen is er niet. Een dag later geldt de gewone opzegtermijn. Voor art. 7:677 lid 4 zie `art7_676_lid1_tijdelijk`. -/
theorem art7_676_lid1 (g : Opzegtermijngeval) (laatste : Dag) : (g.op ≤ laatste → g.eindeMetProeftijd (some laatste) = some g.op ∧ ({ geval := g, tegen := g.op, proeftijdTot := some laatste } : Opzeghandeling).teVroegVoor = none) ∧
    (laatste < g.op → g.eindeMetProeftijd (some laatste) = g.regelmatigEinde) ∧ g.eindeMetProeftijd none = g.regelmatigEinde := by
  refine ⟨fun h => ?_, fun h => ?_, by simp [Opzegtermijngeval.eindeMetProeftijd, tijdensProeftijd]⟩
  · simp [Opzegtermijngeval.eindeMetProeftijd, tijdensProeftijd, h, Opzeghandeling.teVroegVoor, Opzeghandeling.zonderTermijn]
  · simp [Opzegtermijngeval.eindeMetProeftijd, tijdensProeftijd, Nat.not_le.2 h]

/-- **Vraagt een werknemer waarom hij in zijn proeftijd weg moet, dan moet het antwoord op papier.** Vraagt hij niets, of zegt hij zelf op, dan hoeft er niets. -/
theorem art7_676_lid2 : let g (p : Arbeidspartij) := voorbeeldOpzegging p ⟨2026, 1, 1⟩ ⟨2026, 1, 15⟩; let n (p : Arbeidspartij) := art7_676_lid2_nagekomen (g p) (some (Datum.nr ⟨2026, 1, 31⟩))
    n .werkgever true (some true) = true ∧ n .werkgever true (some false) = false ∧ n .werkgever true none = false ∧ n .werkgever false none = true ∧ n .werknemer true none = true ∧ art7_676_lid2_nagekomen (g .werkgever) none true none = true := by decide +kernel

/-! ## Wie betaalt (art. 7:677 lid 2 en 4) -/

/-- De andere partij. -/
@[artikel "7:677" 2, artikel "7:677" 4]
def Arbeidspartij.wederpartij : Arbeidspartij → Arbeidspartij
  | .werkgever => .werknemer
  | .werknemer => .werkgever

/-- Een opzegging na de dood van de werkgever (art. 7:675). -/
@[artikel "7:675"]
structure Sterfopzegging where
  overlijden : Werkgeversoverlijden
  door : Sterfopzegger
  /-- De omstandigheden voor art. 7:670a. De dag, de dringende reden en de proeftijd komen uit de opzegging zelf. -/
  geval : Opzeggeval
  feiten : Opzegfeiten := {}
  deriving DecidableEq, Repr

/-- Een opzegging, met wat art. 7:677 over de vergoeding wil weten. -/
@[artikel "7:677" 2, artikel "7:677" 3, artikel "7:677" 4, artikel "7:677" 5, artikel "7:677" 6]
structure Staandevoetzaak where
  /-- De opzegging; `tegen` is de laatste dag van de overeenkomst. -/
  handeling : Opzeghandeling
  /-- Lid 2: de wederpartij van de opzegger gaf de dringende reden "door opzet of schuld" (oordeel). -/
  opzetOfSchuld : Bool := false
  /-- De geschatte laatste dag van een contract dat niet op een kalenderdatum eindigt. -/
  geschatEinde : Option Dag := none
  /-- Het loon per maand, per vorm, in centen. -/
  loon : List (Loonvorm × Nat) := []
  /-- Lid 6: of de regeling van dat lid de functie aanwijst, met haar aanwijzing volgens art. 7:668a lid 8. -/
  functie : Option (Bool × Ketenuitsluitingsgrond) := none
  /-- De werkgever is overleden en er wordt opgezegd volgens art. 7:675. -/
  naDood : Option Sterfopzegging := none
  deriving DecidableEq, Repr

/-- Art. 7:675: mocht de opzegger na de dood van de werkgever opzeggen "als ware zij aangegaan voor onbepaalde tijd"? -/
@[artikel "7:675", artikel "7:677" 4]
def Staandevoetzaak.volgens675 (z : Staandevoetzaak) : Bool := z.naDood.any fun s => s.door.alsPartij == z.handeling.geval.door &&
  (s.overlijden.eindeNaOpzegging s.door z.handeling.geval { s.geval with staandeVoet := z.handeling.staandeVoet, proeftijdTot := z.handeling.proeftijdTot } s.feiten).isSome

/-- De opzegging met het contract zoals het voor haar geldt: volgens art. 7:675 kan het tussentijds worden opgezegd. -/
@[artikel "7:675", artikel "7:677" 3, artikel "7:677" 4]
def Staandevoetzaak.geldendeHandeling (z : Staandevoetzaak) : Opzeghandeling := { z.handeling with geval := if z.volgens675 then z.handeling.geval.alsOnbepaald else z.handeling.geval }

/-- De overeenkomst zoals zij op de dag van de opzegging geldt. -/
@[artikel "7:677" 3, artikel "7:668a" 1]
def Staandevoetzaak.dienst (z : Staandevoetzaak) : Arbeidscontract := (z.geldendeHandeling.geval.duur.geval z.geldendeHandeling.geval.op).dienst

/-- Art. 7:677 lid 2: is er een vergoeding verschuldigd door de partij die de dringende reden gaf? De ander moet van zijn bevoegdheid "gebruik hebben gemaakt", dus terecht onverwijld hebben opgezegd. -/
@[artikel "7:677" 2]
def Staandevoetzaak.doorSchuld (z : Staandevoetzaak) : Bool := z.handeling.staandeVoet.any (·.terecht) && z.opzetOfSchuld

/-- Art. 7:677 lid 4: is "een arbeidsovereenkomst voor bepaalde tijd die niet tussentijds kan worden opgezegd, in strijd met lid 1" opgezegd? -/
@[artikel "7:677" 4]
def Staandevoetzaak.inStrijd (z : Staandevoetzaak) : Bool := !z.geldendeHandeling.zonderTermijn && !z.dienst.opzegbaarTegen z.handeling.tegen

/-- Art. 7:677 lid 2 en 4: wie aan de ander een vergoeding verschuldigd is. -/
@[artikel "7:677" 2, artikel "7:677" 4]
def Staandevoetzaak.betaler (z : Staandevoetzaak) : Option Arbeidspartij :=
  if z.doorSchuld then some z.handeling.geval.door.wederpartij else if z.inStrijd then some z.handeling.geval.door else none

/-- **Voor één opzegging geldt hoogstens één vergoeding**: die van art. 7:672 lid 11, die van art. 7:677 lid 2 of die van lid 4. Een terechte opzegging op staande voet kost de opzegger niets. -/
theorem art7_677_hoogstensEen (z : Staandevoetzaak) : (z.doorSchuld = true → z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none) ∧ (z.inStrijd = true → z.doorSchuld = false ∧ z.geldendeHandeling.teVroegVoor = none) ∧
    (z.handeling.staandeVoet.any (·.terecht) = true → z.betaler ≠ some z.handeling.geval.door) := by
  have s (h : z.handeling.staandeVoet.any (·.terecht) = true) : z.geldendeHandeling.zonderTermijn = true := by
    have t : z.geldendeHandeling.staandeVoet = z.handeling.staandeVoet := rfl
    rw [Opzeghandeling.zonderTermijn, t, h, Bool.true_or]
  have w (p : Arbeidspartij) : p.wederpartij ≠ p := by cases p <;> decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [Staandevoetzaak.doorSchuld, Bool.and_eq_true] at h
    simp [Staandevoetzaak.inStrijd, Opzeghandeling.teVroegVoor, s h.1]
  · simp only [Staandevoetzaak.inStrijd, Staandevoetzaak.dienst, Bool.and_eq_true, Bool.not_eq_true'] at h
    have t : z.geldendeHandeling.tegen = z.handeling.tegen := rfl
    refine ⟨?_, by simp [Opzeghandeling.teVroegVoor, t, h.2]⟩
    cases k : z.handeling.staandeVoet.any (·.terecht)
    · simp [Staandevoetzaak.doorSchuld, k]
    · simp [s k] at h
  · simp only [Staandevoetzaak.betaler, Staandevoetzaak.inStrijd, s h, Bool.not_true, Bool.false_and]
    split <;> simp [w]

/-- **Opzeggen in de proeftijd kost niets, ook niet bij een contract dat niet tussentijds kan worden opgezegd.** Lid 4 van art. 7:677 geldt dan niet. Een dag na de proeftijd wel, als er geen dringende reden is. -/
theorem art7_676_lid1_tijdelijk (z : Staandevoetzaak) (h : tijdensProeftijd z.handeling.proeftijdTot z.handeling.geval.op = true) : z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none ∧
    (let op := Datum.nr ⟨2026, 1, 15⟩; let k (laatste : Dag) : Staandevoetzaak := { handeling := { geval := { op := op, door := .werkgever, duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) } } } }, tegen := op, proeftijdTot := some laatste } }
      (k op).inStrijd = false ∧ (k (op - 1)).inStrijd = true) := by
  have o : z.geldendeHandeling.geval.op = z.handeling.geval.op := by
    simp only [Staandevoetzaak.geldendeHandeling, Opzegtermijngeval.alsOnbepaald]; split <;> (try split) <;> rfl
  have t : z.geldendeHandeling.zonderTermijn = true := by
    have p : z.geldendeHandeling.proeftijdTot = z.handeling.proeftijdTot := rfl
    rw [Opzeghandeling.zonderTermijn, o, p, h, Bool.or_true]
  exact ⟨by simp [Staandevoetzaak.inStrijd, t], by simp [Opzeghandeling.teVroegVoor, t], by decide +kernel⟩

/-! ## Hoeveel (art. 7:677 lid 3 tot en met 6) -/

/-- De dag waarop een contract voor bepaalde tijd "van rechtswege zou zijn geëindigd". -/
@[artikel "7:677" 3, artikel "7:677" 4]
def Staandevoetzaak.contracteinde (z : Staandevoetzaak) : Option Dag := if z.dienst.bepaaldeTijd then z.dienst.duur.laatste.or z.geschatEinde else none

/-- "het in geld vastgestelde loon" van de dag na het einde tot en met dag `tot`. Is die dag onbekend, dan is het bedrag dat ook. -/
@[artikel "7:677" 3, artikel "7:677" 4, artikel "7:677" 5]
def Staandevoetzaak.loonTot (z : Staandevoetzaak) (tot : Option Dag) : Option Nat := tot.map (geldloonOver (inGeldVastgesteld z.loon) (z.handeling.tegen + 1))

/-- Art. 7:677 lid 3: de vergoeding van lid 2, voor de rechter haar bijstelt. Onderdeel a: tot de dag van "regelmatige opzegging". Onderdeel b: tot het einde van het contract; `none`: dat is niet bekend. -/
@[artikel "7:677" 3]
def Staandevoetzaak.volgensLid3 (z : Staandevoetzaak) : Option Nat := z.loonTot (if z.dienst.tussentijdsOpzegbaar then z.geldendeHandeling.geval.regelmatigEinde else z.contracteinde)

/-- Art. 7:677 lid 5 onder a: de grens bij matigen: het loon tot de dag die volgt uit "de opzegtermijn, bedoeld in artikel 672". Alleen voor de vergoeding van lid 3 onder a. -/
@[artikel "7:677" 5]
def Staandevoetzaak.bodemLid5 (z : Staandevoetzaak) : Option Nat := if z.dienst.tussentijdsOpzegbaar then z.loonTot (Opzegtermijngeval.regelmatigEinde { z.geldendeHandeling.geval with afspraken := {} }) else some 0

/-- Een vergoeding nadat de rechter haar heeft bijgesteld. `billijk`: wat hem met het oog op de omstandigheden billijk voorkomt; `none`: hij laat haar staan. `hoger`: de wet laat ook een hoger bedrag toe. -/
@[artikel "7:677" 4, artikel "7:677" 5, artikel "7:677" 6]
def naBijstelling (vergoeding bodem : Nat) (hoger : Bool) : Option Nat → Nat
  | none => vergoeding
  | some b => if vergoeding < b && hoger then b else gematigdTot vergoeding bodem b

/-- **Art. 7:677 lid 2, 3 en 5**: wat de partij die de reden gaf, moet betalen. Hoger kan alleen "indien de opzegging geschiedt door de werknemer". `none`: het bedrag is onbekend. -/
@[artikel "7:677" 2, artikel "7:677" 3, artikel "7:677" 5]
def Staandevoetzaak.vergoedingLid2 (z : Staandevoetzaak) (billijk : Option Nat) : Option Nat :=
  if z.doorSchuld then z.volgensLid3.bind fun v => z.bodemLid5.map fun b => naBijstelling v b (z.handeling.geval.door == .werknemer) billijk else some 0

/-- Art. 7:677 lid 4, laatste zin: kan de werknemer de kantonrechter verzoeken "de opzegging te vernietigen"? -/
@[artikel "7:677" 4]
def Staandevoetzaak.vernietigbaar (z : Staandevoetzaak) : Bool := z.inStrijd && z.handeling.geval.door == .werkgever

/-- **Art. 7:677 lid 4 en 6**: wat de partij die in strijd met lid 1 opzegt, moet betalen. De grens bij matigen is het loon voor drie maanden. Hoger kan alleen "ten laste van de werknemer" met een aangewezen functie. `vernietigd`: de rechter vernietigde de opzegging op verzoek van de werknemer. `none`: het bedrag is onbekend. -/
@[artikel "7:677" 4, artikel "7:677" 6]
def Staandevoetzaak.vergoedingLid4 (z : Staandevoetzaak) (billijk : Option Nat) (vernietigd : Bool := false) : Option Nat :=
  if z.inStrijd && !(vernietigd && z.vernietigbaar) then
    (z.loonTot z.contracteinde).map fun v => naBijstelling v (3 * (inGeldVastgesteld z.loon * loonnoemer)) (z.handeling.geval.door == .werknemer && z.functie.any fun (a, k) => hogereVergoedingMogelijk a k) billijk
  else some 0

/-- Opzegging per direct op 15 januari 2026 door `door`, bij een maandloon van € 3.100 en een auto van de zaak. `reden`: of er een terechte dringende reden is, die de ander door zijn schuld gaf. -/
def voorbeeldStaandeVoet (door : Arbeidspartij) (dienst : Arbeidscontract) (reden : Bool) : Staandevoetzaak :=
  { handeling := { geval := { op := Datum.nr ⟨2026, 1, 15⟩, door := door, duur := { einde := { dienst := dienst } } }, tegen := Datum.nr ⟨2026, 1, 15⟩, staandeVoet := some ⟨reden, true, true⟩ }, opzetOfSchuld := true, loon := [(.geld, 310000), (.ander, 50000)] }

/-- Een contract van 1 juli 2025 tot en met dag `laatste`; `t`: wie tussentijds kan opzeggen. -/
def voorbeeldTijdcontract (laatste : Datum) (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet laatste.nr, tussentijds := t }

/-- **Wie door zijn schuld op staande voet wordt ontslagen, betaalt het loon tot de dag waarop hij gewoon ontslagen had kunnen zijn.** Na tien jaar dienst is dat 30 april: € 10.900. Zegt de werknemer op door schuld van de werkgever, dan is het tot en met 28 februari. Zonder schuld is er niets. Deugt de reden niet, dan is de ander niets verschuldigd, maar betaalt de werkgever zelf omdat hij te vroeg opzegde (art. 7:672 lid 11). -/
theorem art7_677_lid2_lid3a : let vast : Arbeidscontract := { ingang := Datum.nr ⟨2016, 1, 1⟩ }; let z (p : Arbeidspartij) := voorbeeldStaandeVoet p vast true
    (z .werkgever).vergoedingLid2 none = some (1090000 * loonnoemer) ∧ (z .werkgever).betaler = some .werknemer ∧ (z .werknemer).vergoedingLid2 none = some (470000 * loonnoemer) ∧ (z .werknemer).betaler = some .werkgever ∧
    { z .werkgever with opzetOfSchuld := false }.vergoedingLid2 none = some 0 ∧ { z .werkgever with opzetOfSchuld := false }.betaler = none ∧ (voorbeeldStaandeVoet .werkgever vast false).vergoedingLid2 none = some 0 ∧
    (voorbeeldStaandeVoet .werkgever vast false).handeling.vergoeding 310000 = 1090000 * loonnoemer ∧ (z .werkgever).handeling.vergoeding 310000 = 0 := by decide +kernel

/-- **Bij een contract dat niet tussentijds kan worden opgezegd, telt het loon tot het einde van het contract.** Kunnen beide partijen wel tussentijds opzeggen, dan telt alleen de opzegtermijn, maar nooit langer dan het contract. Bij een project telt de geschatte dag; zonder schatting is het bedrag onbekend. -/
theorem art7_677_lid3b : let beide : List Arbeidspartij := [.werkgever, .werknemer]; let v (d : Arbeidscontract) := (voorbeeldStaandeVoet .werkgever d true).volgensLid3; let dec : Datum := ⟨2026, 12, 31⟩
    v (voorbeeldTijdcontract dec []) = some (3570000 * loonnoemer) ∧ v (voorbeeldTijdcontract dec [.werkgever]) = some (3570000 * loonnoemer) ∧ v (voorbeeldTijdcontract dec beide) = some (470000 * loonnoemer) ∧ v (voorbeeldTijdcontract ⟨2026, 1, 31⟩ beide) = some (160000 * loonnoemer) ∧
    (let project := voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } true; project.volgensLid3 = none ∧ { project with geschatEinde := some (Datum.nr ⟨2026, 3, 31⟩) }.volgensLid3 = some (780000 * loonnoemer)) := by decide +kernel

/-- **De rechter kan een afgesproken lange opzegtermijn terugbrengen tot die van de wet.** Spraken partijen voor de werkgever twaalf maanden af, dan is de vergoeding € 38.800 en de ondergrens bij tien jaar dienst € 10.900. Bij een contract dat niet tussentijds kan worden opgezegd, kan hij tot nul gaan. -/
theorem art7_677_lid5a : let lang (z : Staandevoetzaak) := { z with handeling := { z.handeling with geval := { z.handeling.geval with afspraken := { werkgever := some { maanden := 12 } } } } }; let z := lang (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2016, 1, 1⟩ } true)
    z.vergoedingLid2 none = some (3880000 * loonnoemer) ∧ z.vergoedingLid2 (some 0) = some (1090000 * loonnoemer) ∧ z.vergoedingLid2 (some (2000000 * loonnoemer)) = some (2000000 * loonnoemer) ∧ z.vergoedingLid2 (some (9000000 * loonnoemer)) = some (3880000 * loonnoemer) ∧
    (voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) true).vergoedingLid2 (some 0) = some 0 := by decide +kernel

/-- Kan een contract tussentijds worden opgezegd, dan is de dag van regelmatige opzegging altijd bekend. -/
theorem Opzegtermijngeval.regelmatigEinde_bekend (g : Opzegtermijngeval) (h : (g.duur.geval g.op).dienst.tussentijdsOpzegbaar = true) : g.regelmatigEinde.isSome = true := by
  have o (d : Dag) : (g.duur.geval g.op).dienst.opzegbaarTegen d = true := by
    rw [Arbeidscontract.opzegbaarTegen, ← Arbeidscontract.tussentijdsOpzegbaar, h, Bool.true_or]
  simp only [Opzegtermijngeval.regelmatigEinde, Opzegtermijngeval.regelmatigEindeNa, o, ite_true, Option.isSome_some]

/-- De grens van lid 5 onder a is altijd bekend, ook als het bedrag van lid 3 dat niet is. -/
theorem Staandevoetzaak.bodemLid5_bekend (z : Staandevoetzaak) : z.bodemLid5.isSome = true := by
  unfold Staandevoetzaak.bodemLid5
  split
  · rename_i h
    rw [Staandevoetzaak.loonTot, Option.isSome_map]
    exact Opzegtermijngeval.regelmatigEinde_bekend { z.geldendeHandeling.geval with afspraken := {} } h
  · rfl

/-- **Alleen de werkgever kan meer moeten betalen dan het loon over de termijn**: zegt de werknemer op door schuld van de werkgever, dan kan de rechter verhogen. Andersom kan hij alleen verlagen. -/
theorem art7_677_lid5b (z : Staandevoetzaak) (v b : Nat) (h : z.doorSchuld = true) (hv : z.volgensLid3 = some v) (k : v < b) :
    (z.handeling.geval.door = .werknemer → z.vergoedingLid2 (some b) = some b) ∧ (z.handeling.geval.door = .werkgever → z.vergoedingLid2 (some b) = some v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 z.bodemLid5_bekend
  refine ⟨fun d => by simp [Staandevoetzaak.vergoedingLid2, naBijstelling, h, d, hv, hn, k], fun d => ?_⟩
  have e : (Arbeidspartij.werkgever == .werknemer) = false := rfl
  simp only [Staandevoetzaak.vergoedingLid2, naBijstelling, h, d, e, hv, hn, Option.bind_some, Option.map_some, Bool.and_false, ite_true, gematigdTot]
  exact congrArg some (Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt k) (Nat.le_max_right ..)))

/-- **Loopt een contract tot het einde van een project en weet niemand wanneer dat is, dan is de vergoeding onbekend, en niet nul.** Dat geldt voor lid 2 en voor lid 4. Met een schatting is er wel een bedrag. -/
theorem art7_677_onbekendEinde (billijk : Option Nat) : let z (reden : Bool) := voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } reden; let s (z : Staandevoetzaak) := { z with geschatEinde := some (Datum.nr ⟨2026, 3, 31⟩) }
    (z true).vergoedingLid2 billijk = none ∧ (z false).vergoedingLid4 billijk = none ∧ (z false).betaler = some .werkgever ∧ (s (z true)).vergoedingLid2 none = some (780000 * loonnoemer) ∧ (s (z false)).vergoedingLid4 none = some (780000 * loonnoemer) := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have a : (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } true).volgensLid3 = none := by decide +kernel
    have d : (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } true).doorSchuld = true := by decide +kernel
    simp only [Staandevoetzaak.vergoedingLid2, a, d, ite_true, Option.bind_none]
  · have a : (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } false).contracteinde = none := by decide +kernel
    have d : (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } false).inStrijd = true := by decide +kernel
    simp only [Staandevoetzaak.vergoedingLid4, a, d, Staandevoetzaak.loonTot, Bool.false_and, Bool.not_false, Bool.and_self, ite_true, Option.map_none]

/-- **Wie een vast jaarcontract zonder goede reden afbreekt, betaalt het loon tot het einde, en de rechter kan dat verlagen tot drie maanden.** Dat geldt voor beide partijen. Was er minder dan drie maanden te gaan, dan blijft het bij het resterende loon.
Loopt het contract af, kan het tussentijds worden opgezegd, of is er een goede reden, dan geldt lid 4 niet. -/
theorem art7_677_lid4 (p : Arbeidspartij) : let z (d : Arbeidscontract) := voorbeeldStaandeVoet p d false; let jaar := z (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []); let kort := z (voorbeeldTijdcontract ⟨2026, 2, 28⟩ [])
    jaar.betaler = some p ∧ jaar.vergoedingLid4 none = some (3570000 * loonnoemer) ∧ jaar.vergoedingLid4 (some 0) = some (930000 * loonnoemer) ∧ jaar.vergoedingLid4 (some (1000000 * loonnoemer)) = some (1000000 * loonnoemer) ∧ jaar.vergoedingLid4 (some (9000000 * loonnoemer)) = some (3570000 * loonnoemer) ∧
    kort.vergoedingLid4 none = some (470000 * loonnoemer) ∧ kort.vergoedingLid4 (some 0) = some (470000 * loonnoemer) ∧ (z (voorbeeldTijdcontract ⟨2026, 1, 15⟩ [])).inStrijd = false ∧ (z (voorbeeldTijdcontract ⟨2026, 1, 16⟩ [])).inStrijd = true ∧
    (z (voorbeeldTijdcontract ⟨2026, 12, 31⟩ [.werkgever, .werknemer])).vergoedingLid4 none = some 0 ∧ (voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) true).vergoedingLid4 none = some 0 ∧
    { jaar with handeling := { jaar.handeling with proeftijdTot := some (Datum.nr ⟨2026, 1, 15⟩) } }.vergoedingLid4 none = some 0 := by cases p <;> decide +kernel

/-- **De werknemer kan in plaats van geld zijn baan terugvragen, de werkgever niet.** Vernietigt de rechter het ontslag, dan is er geen vergoeding. -/
theorem art7_677_lid4_vernietigen (z : Staandevoetzaak) (b : Option Nat) : (z.vernietigbaar = true → z.vergoedingLid4 b true = some 0) ∧ (z.handeling.geval.door = .werknemer → z.vernietigbaar = false ∧ z.vergoedingLid4 b true = z.vergoedingLid4 b) ∧
    (voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false).vernietigbaar = true := by
  refine ⟨fun h => by simp [Staandevoetzaak.vergoedingLid4, h], fun d => ?_, by decide +kernel⟩
  have e : z.vernietigbaar = false := by rw [Staandevoetzaak.vernietigbaar, d]; exact Bool.and_false _
  simp [Staandevoetzaak.vergoedingLid4, e]

/-- **Een profvoetballer die zijn contract breekt, kan meer moeten betalen dan zijn loon**, als de Minister zijn functie in beide regelingen aanwees. Een club die hem ten onrechte ontslaat, betaalt nooit meer dan het resterende loon. -/
theorem art7_677_lid6 (k : Ketenuitsluitingsgrond) (h : k.doorMinister = true) : let z (p : Arbeidspartij) (f : Option (Bool × Ketenuitsluitingsgrond)) := { voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false with functie := f }.vergoedingLid4 (some (9000000 * loonnoemer))
    z .werknemer (some (true, k)) = some (9000000 * loonnoemer) ∧ z .werknemer (some (false, k)) = some (3570000 * loonnoemer) ∧ z .werknemer none = some (3570000 * loonnoemer) ∧ z .werkgever (some (true, k)) = some (3570000 * loonnoemer) ∧ z .werknemer (some (true, .educatie true [])) = some (3570000 * loonnoemer) := by
  have m (a : Bool) : hogereVergoedingMogelijk a k = a := by simp [hogereVergoedingMogelijk, h]
  have v (z : Staandevoetzaak) (a : Bool) (i : z.inStrijd = true) (b : Option Nat) : { z with functie := some (a, k) }.vergoedingLid4 b =
      (z.loonTot z.contracteinde).map fun v => naBijstelling v (3 * (inGeldVastgesteld z.loon * loonnoemer)) (z.handeling.geval.door == .werknemer && a) b := by
    have j : { z with functie := some (a, k) }.inStrijd = true := i
    simp only [Staandevoetzaak.vergoedingLid4, j, Option.any_some, m, Bool.false_and, Bool.not_false, Bool.and_self, ite_true]; rfl
  refine ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel⟩ <;> refine (v _ _ (by decide +kernel) _).trans ?_ <;> decide +kernel

/-- **Wie na de dood van de werkgever opzegt zoals art. 7:675 toestaat, breekt zijn tijdelijke contract niet.** Het contract loopt tot en met 31 december 2026 en de werkgever overleed op 10 januari. De werknemer die op 15 januari opzegt tegen 28 februari, betaalt niets; de erfgenamen evenmin. Gaat hij per direct weg, dan betaalt hij alleen de opzegtermijn
(art. 7:672 lid 11), en niet het loon tot het einde van het jaar. Leeft de werkgever nog, of zeggen de erfgenamen op terwijl de werknemer ziek is, dan geldt lid 4 wel. -/
theorem art7_677_lid4_en_7_675 : let o : Sterfopzegging := { overlijden := { overleden := Datum.nr ⟨2026, 1, 10⟩ }, door := .werknemer, geval := { op := Datum.nr ⟨2026, 1, 15⟩ } }; let erf := { o with door := .erfgenamen }; let feb := Datum.nr ⟨2026, 2, 28⟩
    let z (p : Arbeidspartij) (s : Option Sterfopzegging) (tegen : Dag) : Staandevoetzaak := let b := voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false; { b with handeling := { b.handeling with tegen := tegen }, naDood := s }
    let w := z .werknemer (some o) feb; let direct := z .werknemer (some o) (Datum.nr ⟨2026, 1, 15⟩)
    w.inStrijd = false ∧ w.vergoedingLid4 none = some 0 ∧ w.geldendeHandeling.vergoeding 310000 = 0 ∧ (z .werkgever (some erf) feb).vergoedingLid4 none = some 0 ∧ direct.vergoedingLid4 none = some 0 ∧ direct.geldendeHandeling.vergoeding 310000 = 470000 * loonnoemer ∧
    (z .werknemer none feb).vergoedingLid4 none = some (3100000 * loonnoemer) ∧ (z .werkgever (some { erf with feiten := { ziekte := voorbeeldZiek ⟨2026, 1, 1⟩ } }) feb).inStrijd = true ∧ (z .werknemer (some { o with overlijden := { overleden := Datum.nr ⟨2026, 1, 16⟩ } }) feb).inStrijd = true ∧
    (z .werkgever (some o) feb).inStrijd = true := by decide +kernel

/-! ## Nietige bedingen (art. 7:677 lid 7, 7:678 lid 3 en 7:679 lid 3) -/

/-- Een beding over ontslag op staande voet. -/
@[artikel "7:677" 7, artikel "7:678" 3, artikel "7:679" 3]
inductive Staandevoetbeding where
  /-- Het sluit de bevoegdheid van lid 1 van deze partij uit of beperkt haar, bijvoorbeeld tot een paar redenen. -/
  | beperktOpzeggen (van : Arbeidspartij)
  /-- Het beperkt of sluit uit dat de werknemer de rechter om vernietiging vraagt (lid 4, laatste zin). -/
  | beperktVernietigen
  /-- Het laat aan deze partij "de beslissing … over … of er een dringende reden … aanwezig is". -/
  | beslist (wie : Arbeidspartij)
  /-- Het regelt iets anders. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:677 lid 7, 7:678 lid 3 en 7:679 lid 3: hoe dwingend de wet hier is. -/
@[artikel "7:677" 7, artikel "7:678" 3, artikel "7:679" 3]
def Staandevoetbeding.dwang : Staandevoetbeding → Arbeidsdwang
  | .ander => .regelend
  | _ => .dwingend (some .nietig)

/-- **De werkgever kan zich niet zelf tot rechter over het ontslag maken, en de werknemer ook niet.** Ook afspreken dat op staande voet nooit mag worden opgezegd, is nietig, in een cao net zo goed en ook als het de werknemer goed uitkomt. -/
theorem art7_677_lid7 (b : Staandevoetbeding) (bron : Afspraakbron) (nadeel : Bool) : b.dwang.beding bron nadeel = .nietig ↔ b ≠ .ander := by cases b <;> simp [Staandevoetbeding.dwang, Arbeidsdwang.beding]

/-! ## Een looneis na een vernietigbare opzegging (art. 7:680a) -/

/-- Een vordering tot doorbetaling van loon. -/
@[artikel "7:680a"]
structure Loondoorbetalingseis where
  /-- De opzegging door de werkgever. -/
  opzegging : Opzegtermijngeval
  /-- De vordering is "gegrond … op de vernietigbaarheid van de opzegging". -/
  opVernietigbaarheid : Bool := true
  /-- Het loon per maand, per vorm, in centen. -/
  loon : List (Loonvorm × Nat) := []
  /-- Wat zonder matiging moet worden betaald, in delen van een cent. -/
  toewijsbaar : Nat
  /-- "toewijzing in de gegeven omstandigheden" zou "tot onaanvaardbare gevolgen" leiden (oordeel). -/
  onaanvaardbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:680a: "het in geld vastgestelde loon voor de duur van de opzegtermijn ingevolge artikel 672". -/
@[artikel "7:680a", artikel "7:672" 6]
def Loondoorbetalingseis.loonOpzegtermijn (e : Loondoorbetalingseis) : Nat :=
  let g := { e.opzegging with door := .werkgever }; let m := inGeldVastgesteld e.loon
  m * loonnoemer * g.afspraken.maanden g.wettelijk .werkgever - geldloonOver m (termijnNaAftrek g.op g.termijnTot g.aftrek + 1) g.termijnTot

/-- **Art. 7:680a**: wat na matiging moet worden betaald. Twee grenzen gelden samen: het loon over de opzegtermijn "noch" het loon voor drie maanden mag worden onderschreden. `billijk`: waartoe de rechter wil matigen; `none`: hij matigt niet. -/
@[artikel "7:680a"]
def Loondoorbetalingseis.teBetalen (e : Loondoorbetalingseis) (billijk : Option Nat) : Nat := match billijk with
  | some b => if e.opVernietigbaarheid && e.onaanvaardbaar then gematigdTot e.toewijsbaar (max e.loonOpzegtermijn (3 * (inGeldVastgesteld e.loon * loonnoemer))) b else e.toewijsbaar
  | none => e.toewijsbaar

/-- **Hoe lang een procedure ook duurt, drie maanden loon en het loon over de opzegtermijn houdt de werknemer altijd**, als hem zoveel toekwam. Steunt de eis niet op de vernietigbaarheid, of zijn de gevolgen niet onaanvaardbaar, dan kan de rechter op grond van dit artikel niets matigen. -/
theorem art7_680a_grenzen (e : Loondoorbetalingseis) (b : Nat) (h : 3 * (inGeldVastgesteld e.loon * loonnoemer) ≤ e.toewijsbaar) (k : e.loonOpzegtermijn ≤ e.toewijsbaar) :
    3 * (inGeldVastgesteld e.loon * loonnoemer) ≤ e.teBetalen (some b) ∧ e.loonOpzegtermijn ≤ e.teBetalen (some b) ∧ e.teBetalen (some b) ≤ e.toewijsbaar ∧
    { e with opVernietigbaarheid := false }.teBetalen (some b) = e.toewijsbaar ∧ { e with onaanvaardbaar := false }.teBetalen (some b) = e.toewijsbaar := by
  refine ⟨?_, ?_, ?_, by simp [Loondoorbetalingseis.teBetalen], by simp [Loondoorbetalingseis.teBetalen]⟩ <;> simp only [Loondoorbetalingseis.teBetalen, gematigdTot] <;> split <;> omega

/-- **Na vijftien jaar dienst is de grens vier maanden, na een paar jaar drie, en met een afgesproken termijn van zes maanden zes.** Ging er proceduretijd van de termijn af, dan daalt de grens, maar niet onder drie maanden. Was minder geëist, dan blijft het daarbij. -/
theorem art7_680a_hoogsteGrens : let e (g : Opzegtermijngeval) : Loondoorbetalingseis := { opzegging := g, loon := [(.geld, 310000)], toewijsbaar := 9000000 * loonnoemer }; let g (jaar : Nat) := voorbeeldOpzegging .werkgever ⟨jaar, 1, 1⟩ ⟨2026, 1, 15⟩
    let m (e : Loondoorbetalingseis) := e.teBetalen (some 0)
    m (e (g 2011)) = 1240000 * loonnoemer ∧ m (e (g 2024)) = 930000 * loonnoemer ∧ m (e { g 2024 with afspraken := { werkgever := some { maanden := 6 } } }) = 1860000 * loonnoemer ∧ (e (g 2011)).teBetalen (some (2000000 * loonnoemer)) = 2000000 * loonnoemer ∧ (e (g 2011)).teBetalen none = 9000000 * loonnoemer ∧
    m { e (g 2011) with toewijsbaar := 500 } = 500 ∧ (e (voorbeeldMetToestemming ⟨2026, 8, 23⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩)).loonOpzegtermijn = 1240000 * loonnoemer - 310000 * maanddelen (Datum.nr ⟨2026, 12, 24⟩) (Datum.nr ⟨2027, 1, 2⟩) ∧
    m (e (voorbeeldMetToestemming ⟨2026, 7, 10⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩)) = 930000 * loonnoemer := by decide +kernel

end Wetgeving.BurgerlijkWetboek
