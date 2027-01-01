import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidVakantieOpbouw
import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.Provinciewet.H05.Commissies
import Wetgeving.Rijk.Waterschapswet.H05.DagelijksBestuur

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 3: verlof voor politieke functies (art. 7:643)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Lezingen.**
1. *Commissies (lid 1).* "Commissies uit deze organen" zijn commissies die door het orgaan zelf zijn ingesteld; ook een lid dat niet in het orgaan zit, woont ze "als lid" bij. Andere lezing: alleen wie in het orgaan zit.
2. *Welke organen (lid 1).* Het Europees Parlement en de kiescolleges vallen naar de letter onder het lid, want alleen de Tweede Kamer is uitgezonderd. Andere lezing: zij zijn geen orgaan van een publiekrechtelijk lichaam.
3. *Afspraken (lid 2 en 4).* Wat werkgever en werknemer samen afspreken, geldt, ook als de werknemer geen verlof kon verlangen. Lid 2 laat de rechter alleen beslissen als er geen overeenstemming is. Kon hij het niet verlangen, bijvoorbeeld door lid 4 of omdat het langer is dan de vergaderingen, dan is het geen "verlof als bedoeld in artikel 643" maar gewoon onbetaald verlof, zonder opbouw van vakantie volgens art. 7:635 lid 1 onder e.
   Andere lezing: elk verlof dat zij voor een politieke functie afspreken, is verlof als bedoeld in dit artikel.

**Invoer.** Hoeveel afwezigheid van de werkgever kan worden gevergd (open norm). Welke gedeputeerden en wethouders als volledig bezoldigd gelden, staat in een maatregel van bestuur die niet in Lean staat (lid 3; een archieflijst noemt Stb. 1994, 556, de tekst is niet gevonden op 1 januari 2027).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie verlof kan vragen (art. 7:643 lid 1 en 3) -/

/-- Een politieke functie van een werknemer. -/
@[artikel "7:643" 1, artikel "7:643" 3]
inductive Politiekefunctie where
  /-- Lid van een vertegenwoordigend orgaan waarvan de Kieswet de verkiezing regelt. -/
  | lid (o : Kieswet.Vertegenwoordiging)
  /-- Lid van een commissie die door dit orgaan is ingesteld. -/
  | commissielid (uit : Kieswet.Vertegenwoordiging)
  /-- Lid van een orgaan van een waterschap. `volledig`: "als een volledige … bezoldigd"; alleen van belang voor het dagelijks bestuur en de voorzitter. -/
  | waterschap (o : Waterschapswet.Orgaan) (volledig : Bool)
  /-- `volledig`: bij maatregel van bestuur als volledig bezoldigd aangemerkt. -/
  | gedeputeerde (volledig : Bool)
  | wethouder (volledig : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:643 lid 1: valt dit orgaan eronder? De Eerste Kamer staat er met naam in, want zij wordt niet rechtstreeks gekozen; de Tweede Kamer is uitgezonderd (lezing 2). -/
@[artikel "7:643" 1]
def art7_643_orgaan : Kieswet.Vertegenwoordiging → Bool
  | .tweedeKamer => false
  | .eersteKamer | .provincialeStaten | .algemeenBestuur | .gemeenteraad | .eilandsraad | .kiescollegeNietIngezetenen | .kiescollegeCaribisch | .europeesParlement => true

/-- Art. 7:643 lid 1 en 3: geeft deze functie aanspraak op verlof? Van een waterschap telt elk lid van het algemeen bestuur, ook wie niet is gekozen. De voorzitter kan dat niet zijn (art. 47 lid 1 onder l Waterschapswet), maar is wel lid van het dagelijks bestuur: dat "bestaat uit de voorzitter en een … aantal andere leden" (art. 40 lid 1 van die wet). -/
@[artikel "7:643" 1, artikel "7:643" 3]
def Politiekefunctie.geeftVerlof : Politiekefunctie → Bool
  | .lid o | .commissielid o => art7_643_orgaan o
  | .waterschap .algemeenBestuur _ => true
  | .waterschap .dagelijksBestuur volledig | .waterschap .voorzitter volledig => !volledig
  | .gedeputeerde volledig | .wethouder volledig => !volledig

/-- Een commissie uit de gemeenteraad (art. 82 tot en met 84 Gemeentewet): alleen een commissie die de raad instelde. -/
@[artikel "7:643" 1]
def raadscommissiefunctie (c : Gemeentewet.Commissie) : Option Politiekefunctie := if c.insteller == .raad then some (.commissielid .gemeenteraad) else none

/-- Een commissie uit provinciale staten (art. 80 tot en met 82 Provinciewet). -/
@[artikel "7:643" 1]
def statencommissiefunctie (c : Provinciewet.Commissie) : Option Politiekefunctie := if c.insteller == .staten then some (.commissielid .provincialeStaten) else none

/-- **Een raadslid, een Eerste Kamerlid en een wethouder in deeltijd kunnen verlof vragen; een Tweede Kamerlid en een voltijdse wethouder niet.** Een commissie die het college of gedeputeerde staten instelden, is geen commissie uit de raad of de staten. -/
theorem art7_643_lid1_lid3 : Politiekefunctie.geeftVerlof (.lid .eersteKamer) = true ∧ Politiekefunctie.geeftVerlof (.lid .gemeenteraad) = true ∧ Politiekefunctie.geeftVerlof (.lid .provincialeStaten) = true ∧ Politiekefunctie.geeftVerlof (.lid .tweedeKamer) = false ∧ Politiekefunctie.geeftVerlof (.commissielid .tweedeKamer) = false ∧
    (raadscommissiefunctie .raadscommissie).any (·.geeftVerlof) = true ∧ (raadscommissiefunctie (.bestuurscommissie .college)).any (·.geeftVerlof) = false ∧ (statencommissiefunctie .statencommissie).any (·.geeftVerlof) = true ∧ (statencommissiefunctie (.andere .gedeputeerdeStaten)).any (·.geeftVerlof) = false ∧
    (∀ v, Politiekefunctie.geeftVerlof (.wethouder v) = !v ∧ Politiekefunctie.geeftVerlof (.gedeputeerde v) = !v ∧ Politiekefunctie.geeftVerlof (.waterschap .dagelijksBestuur v) = !v ∧ Politiekefunctie.geeftVerlof (.waterschap .algemeenBestuur v) = true) := by decide

/-- **Ook de voorzitter van een waterschap kan verlof vragen, als zijn functie niet volledig wordt bezoldigd.** Hij is lid van het dagelijks bestuur: een reglement dat precies een lid voorschrijft, is zonder andere leden al vervuld (art. 40 Waterschapswet). Voor hem geldt dus hetzelfde als voor elk ander lid. -/
theorem art7_643_lid3_voorzitter (v : Bool) : Waterschapswet.art40_aantalMag 0 (some (1, 1)) = true ∧ Politiekefunctie.geeftVerlof (.waterschap .voorzitter v) = Politiekefunctie.geeftVerlof (.waterschap .dagelijksBestuur v) ∧ Politiekefunctie.geeftVerlof (.waterschap .voorzitter v) = !v := by cases v <;> decide

/-! ## Hoeveel verlof (art. 7:643 lid 2 en 4) -/

/-- Wat de rechter vaststelde (art. 7:643 lid 2). -/
@[artikel "7:643" 2]
structure Verlofbeschikking where
  op : Dag
  /-- De "meest gerede partij" die erom vroeg: elk van beide kan dat zijn. -/
  opVerzoekVan : Arbeidspartij
  /-- Hoeveel afwezigheid "in redelijkheid van de werkgever kan worden gevergd", "gezien het belang dat de werknemer aan de … vergaderingen kan deelnemen", in minuten (open norm). -/
  teVergen : Nat
  hogerBeroepIngesteld : Bool := false
  deriving DecidableEq, Repr

/-- Verlof dat een werknemer voor een politieke functie verlangt. -/
@[artikel "7:643" 1, artikel "7:643" 2, artikel "7:643" 4]
structure Politiekverlof where
  functie : Politiekefunctie
  /-- De tijd "voor het als lid bijwonen van vergaderingen", in minuten. -/
  vergadertijd : Nat
  /-- Waarover werkgever en werknemer het eens zijn geworden. -/
  overeenstemming : Option Nat := none
  beschikking : Option Verlofbeschikking := none
  /-- Lid 4: hij hoort bij een groep waarvoor "uit hoofde van verlening van rijksvergoeding" een andere regeling is vastgesteld. -/
  rijksvergoeding : Bool := false
  /-- Lid 4: die andere regeling is "bij of krachtens de wet" vastgesteld. -/
  andereRegelingVolgensWet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:643 lid 1, 3 en 4: kan hij verlof verlangen? -/
@[artikel "7:643" 1, artikel "7:643" 3, artikel "7:643" 4]
def Politiekverlof.kanVerlangen (p : Politiekverlof) : Bool := p.functie.geeftVerlof && !(p.rijksvergoeding && p.andereRegelingVolgensWet)

/-- Art. 7:643: hoeveel verlof hij op dag `op` heeft, in minuten; `none`: het staat nog niet vast. De beschikking van de rechter is "uitvoerbaar bij voorraad": hoger beroep houdt haar niet tegen. Wat zij samen afspreken, geldt ook als de werknemer het niet kon verlangen. -/
@[artikel "7:643" 1, artikel "7:643" 2, artikel "7:643" 4]
def Politiekverlof.verlof (p : Politiekverlof) (op : Dag) : Option Nat :=
  match p.overeenstemming with
  | some n => some n
  | none => if !p.kanVerlangen then some 0 else (p.beschikking.filter fun b => decide (b.op ≤ op)).map fun b => min b.teVergen p.vergadertijd

/-- **Worden zij het niet eens, dan bepaalt de rechter de mate, en die uitspraak werkt meteen.** Ook de werkgever kan erom vragen. Zijn zij het eens, dan geldt dat, ook voor een Tweede Kamerlid, dat geen verlof kan verlangen. Lid 4 sluit alleen uit als er rijksvergoeding en een eigen wettelijke regeling is. -/
theorem art7_643_lid2_rechter (w : Arbeidspartij) (h : Bool) : let p : Politiekverlof := { functie := .lid .gemeenteraad, vergadertijd := 480 }; let r (n : Nat) := { p with beschikking := some { op := 10, opVerzoekVan := w, teVergen := n, hogerBeroepIngesteld := h } }
    p.verlof 10 = none ∧ (r 240).verlof 9 = none ∧ (r 240).verlof 10 = some 240 ∧ (r 600).verlof 10 = some 480 ∧ { r 240 with overeenstemming := some 300 }.verlof 10 = some 300 ∧ { r 240 with functie := .lid .tweedeKamer }.verlof 10 = some 0 ∧ { p with functie := .lid .tweedeKamer, overeenstemming := some 300 }.verlof 10 = some 300 ∧ { r 240 with rijksvergoeding := true, andereRegelingVolgensWet := true }.verlof 10 = some 0 ∧
    { r 240 with rijksvergoeding := true }.verlof 10 = some 240 ∧ { r 240 with andereRegelingVolgensWet := true }.verlof 10 = some 240 := by cases w <;> cases h <;> decide

/-- Een week waarin een werknemer politiek verlof "zonder behoud van loon" neemt, voor de opbouw van vakantie. Verlof buiten zijn arbeidsduur kost geen loon en telt niet. Kon hij het verlof niet volgens dit artikel verlangen, of is het meer dan hij vergadert, dan is dat afgesproken verlof gewoon onbetaald verlof (lezing 3). -/
@[artikel "7:643" 1, artikel "7:635" 1]
def Politiekverlof.opbouwweek (p : Politiekverlof) (duur : Arbeidsduur) (bovenwettelijk : Nat) (van op : Dag) : Opbouwtijdvak :=
  let deel := min 1 (((p.verlof op).getD 0 : Rat) / duur.week)
  let politiek := if p.kanVerlangen then min deel ((p.vergadertijd : Rat) / duur.week) else 0
  { van := van, totEnMet := van + 6, duur := duur, bovenwettelijk := bovenwettelijk, metLoon := 1 - deel, zonderLoon := [(.politiekVerlof, politiek), (.ander, deel - politiek)] }

/-- **Het verlof kost loon, maar geen vakantie.** Een raadslid dat een dag per week weg is, krijgt vier vijfde van zijn loon en bouwt toch over de hele week op (art. 7:635 lid 1 onder e), ook zijn extra dagen. Wie acht uur per week werkt en twaalf uur vergadert, verliest hooguit die acht uur. -/
theorem art7_643_vakantie : let p : Politiekverlof := { functie := .lid .gemeenteraad, vergadertijd := 480, overeenstemming := some 480 }; let t := p.opbouwweek (.perWeek 2400) 2400 1 1; let klein := { p with overeenstemming := some 720, vergadertijd := 720 }.opbouwweek (.perWeek 480) 480 1 1
    t.metLoon = 4 / 5 ∧ t.totEnMet = 7 ∧ ({ p with overeenstemming := none }.opbouwweek (.perWeek 2400) 2400 1 1).metLoon = 1 ∧ t.deel [] .wettelijk * t.perJaar .wettelijk = 9600 ∧ t.deel [] .bovenwettelijk * t.perJaar .bovenwettelijk = 2400 ∧ t.deel [{ zonder := [.zonderLoon] }] .bovenwettelijk = 4 / 5 ∧
    klein.metLoon = 0 ∧ klein.zonderLoon = [(.politiekVerlof, 1), (.ander, 0)] ∧ klein.deel [] .wettelijk = 1 := by decide +kernel

/-- **Krijgt een raadslid twee dagen vrij voor een dag vergaderen, dan bouwt hij over de tweede dag geen vakantie op.** Wie niet vergadert, heeft geen verlof als bedoeld in art. 7:643. -/
theorem art7_643_meerDanVergaderen : let t (vergadert : Nat) := ({ functie := .lid .gemeenteraad, vergadertijd := vergadert, overeenstemming := some 960 } : Politiekverlof).opbouwweek (.perWeek 2400) 2400 1 1
    ∀ d ∈ [Vakantiedeel.wettelijk, .bovenwettelijk], (t 480).metLoon = 3 / 5 ∧ (t 480).deel [] d = 4 / 5 ∧ (t 0).deel [] d = 3 / 5 ∧ (t 960).deel [] d = 1 := by decide +kernel

/-- **Geldt het artikel niet, dan kost een afgesproken verlof ook vakantie.** Is er een andere regeling volgens lid 4, of gaat het om een Tweede Kamerlid, dan blijft de afspraak staan, maar bouwt hij over die dag niets op. -/
theorem art7_643_lid4_geenOpbouw : let p : Politiekverlof := { functie := .lid .gemeenteraad, vergadertijd := 480, overeenstemming := some 480 }; let t (p : Politiekverlof) (d : Vakantiedeel) := ((p.opbouwweek (.perWeek 2400) 2400 1 1).metLoon, (p.opbouwweek (.perWeek 2400) 2400 1 1).deel [] d)
    let lid4 := { p with rijksvergoeding := true, andereRegelingVolgensWet := true }
    lid4.verlof 1 = some 480 ∧ (∀ d ∈ [Vakantiedeel.wettelijk, .bovenwettelijk], t p d = (4 / 5, 1) ∧ t lid4 d = (4 / 5, 4 / 5) ∧ t { p with functie := .lid .tweedeKamer } d = (4 / 5, 4 / 5) ∧ t { p with rijksvergoeding := true } d = (4 / 5, 1)) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
