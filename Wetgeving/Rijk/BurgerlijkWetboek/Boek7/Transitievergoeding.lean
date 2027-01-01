import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OvergangOnderneming

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de transitievergoeding (art. 7:673)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wat de werkgever aan het einde betaalt, in vier stappen: is er recht (`Transitiegeval.recht`, lid 1, 7 en 8), hoeveel volgens lid 2 tot en met 4 (`lid2Bedrag`), wat gaat eraf omdat eerder is betaald (`voorKosten`, lid 5), en wat gaat eraf voor kosten (`verschuldigd`, lid 6).
Bedragen in centen, als breuk (teller, noemer) zonder afronding.

**Lezingen.**
1. *Maanden en dagen (lid 2 en 4).* De duur telt in maanden vanaf de eerste dag. Van een aangebroken maand telt het deel in kalenderdagen: 10 dagen van een maand van 31 dagen is tien eenendertigste. Elke maand is een twaalfde van een jaar. Andere lezing: dagen als deel van het jaar. De nadere regels staan in een algemene maatregel van bestuur die niet in Lean staat.
2. *Samengeteld (lid 4 onder b).* De tussenpozen tellen niet mee: alleen de overeenkomsten worden samengeteld. Art. 7:668a lid 1 zegt er uitdrukkelijk bij "met inbegrip van deze tussenpozen", en dit lid niet. Overeenkomsten die op elkaar aansluiten, vormen één tijdvak, en een dag die onder twee overeenkomsten valt, telt één keer. Andere lezing: de tussenpozen tellen mee.
3. *Weinig uren (lid 4 onder a).* Per maand van het dienstverband. In de maand waarin de werknemer achttien wordt, gaat het alleen om de dagen ervoor. Andere lezing: die hele maand telt mee, of juist niet.
4. *Weinig uren aan het einde (lid 7 onder a).* Het gemiddelde over de hele overeenkomst die eindigt. Andere lezing: over de laatste maanden.
5. *Het maximum (lid 2).* Het hoogste van het vaste bedrag en twaalf maandlonen. Het geldt voor de samengetelde duur, voordat lid 5 iets aftrekt.
6. *Het bedrag wijzigen (lid 3).* Gerekend vanaf het bedrag dat in de wet staat, dus het afgeronde bedrag. Precies tussen twee duizendtallen gaat het omhoog; de wet zegt daar niets over. Een overeenkomst die op 31 december eindigt, eindigt voor de wijziging, ook als zij "niet wordt voortgezet". Andere lezing: niet voortzetten gebeurt pas op 1 januari.
7. *Eerder betaald (lid 5 onder a).* Is bij een eerder einde iets betaald, dan gaat eraf wat toen verschuldigd was: het bedrag van lid 2 na de aftrek van lid 5 van toen, maar voor de kosten van lid 6. Zo telt elk jaar één keer. Was er niets verschuldigd, dan gaat er niets af, ook niet na een vrijwillige betaling. Andere lezing: ook bij een tweede aftrek telt het hele bedrag van lid 2, en dan zou het eerste deel dubbel worden afgetrokken.
8. *De opvolgende overeenkomst (lid 1 onder a, 3°).* Met dezelfde werkgever, uiterlijk gesloten op de laatste dag. Een overeenkomst voor onbepaalde tijd kan altijd tussentijds worden opgezegd. Sluit zij direct aan, dan is er voortgezet en maakt het niet uit of zij opzegbaar is. Dit beletsel staat niet bij onder b, 3°.
9. *Wederzijds goedvinden.* Dat staat niet in lid 1 en geeft dus geen recht, ook niet als art. 7:665 het initiatief bij de werkgever legt of als de werkgever ernstig verwijtbaar handelde.
10. *Overgang van een onderneming.* Wie om een reden van art. 7:665 zelf opstapt, valt onder lid 1 onder a. Onder b blijft gelden wie echt het initiatief nam.
11. *Een andere leeftijd (lid 7 onder b).* Geldt er een andere leeftijd volgens de wet of een afspraak, dan telt die en niet de AOW-leeftijd. Op de dag waarop hij de leeftijd bereikt, heeft hij haar bereikt.
12. *Toekennen door de rechter (lid 8).* Alleen tegen onderdeel c, en nooit meer dan het bedrag van lid 2 na lid 5.
13. *De billijke vergoeding (lid 9).* Onderdeel a vraagt dat er recht is op de transitievergoeding, onderdeel b dat alleen lid 7 onder a dat recht wegneemt. Wie om een andere reden geen recht heeft, zoals de AOW-leeftijd, valt buiten dit lid. Andere lezing: dan kan de vergoeding er zonder transitievergoeding komen.
14. *Tijdens de arbeidsovereenkomst gemaakt (lid 6 onder b).* Tijdens de overeenkomst die eindigt. Andere lezing: ook tijdens de eerdere overeenkomsten die zijn samengeteld.

**Invoer.** Het loon per maand en de voorwaarden voor het aftrekken van kosten: de algemene maatregelen van bestuur van lid 2, 6 en 10 staan niet in Lean. Het maximum voor een einde voor of na 2026 (`maxima`); zonder invoer geldt het bedrag uit de tekst. Of er ernstig verwijtbaar is gehandeld en of niet toekennen onaanvaardbaar is.
Voor de rechter bij ontbinding of een vernietigbare opzegging (art. 7:671b lid 8 en 7:682 lid 7): `hoogstensHelftTransitie`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Rekenen zonder afronding -/

/-- Een bedrag in centen, of een aantal maanden, als teller en noemer. -/
abbrev Bedragbreuk := Nat × Nat

/-- Dezelfde breuk met zo klein mogelijke getallen. -/
def Bedragbreuk.vereenvoudigd (x : Bedragbreuk) : Bedragbreuk := (x.1 / x.1.gcd x.2, x.2 / x.1.gcd x.2)

def Bedragbreuk.plus (x y : Bedragbreuk) : Bedragbreuk := Bedragbreuk.vereenvoudigd (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

/-- Het verschil, en nul als er meer af gaat dan er is. -/
def Bedragbreuk.zonder (x y : Bedragbreuk) : Bedragbreuk := Bedragbreuk.vereenvoudigd (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

/-- Het laagste van twee bedragen. -/
def Bedragbreuk.laagste (x y : Bedragbreuk) : Bedragbreuk := if x.1 * y.2 ≤ y.1 * x.2 then x else y

/-- **Vereenvoudigen verandert de waarde niet.** -/
theorem Bedragbreuk.vereenvoudigd_gelijk (n d : Nat) (h : 0 < d) : (Bedragbreuk.vereenvoudigd (n, d)).1 * d = n * (Bedragbreuk.vereenvoudigd (n, d)).2 := by
  simp only [Bedragbreuk.vereenvoudigd]
  refine Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right n h) ?_
  rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left n d), Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right n d)]

/-- **Een derde en een zesde is een half**, een half min een derde een zesde, en minder dan niets bestaat niet. -/
theorem Bedragbreuk.rekenen : Bedragbreuk.plus (1, 3) (1, 6) = (1, 2) ∧ Bedragbreuk.zonder (1, 2) (1, 3) = (1, 6) ∧ Bedragbreuk.zonder (1, 3) (1, 2) = (0, 1) ∧ Bedragbreuk.laagste (1, 3) (1, 2) = (1, 3) ∧ Bedragbreuk.laagste (1, 2) (1, 3) = (1, 3) := by decide

/-! ## Het einde van een overeenkomst (art. 7:673 lid 1) -/

/-- Eén arbeidsovereenkomst en hoe zij eindigde, met wat art. 7:673 daarover wil weten. -/
@[artikel "7:673" 1, artikel "7:673" 2, artikel "7:673" 5, artikel "7:673" 7, artikel "7:673" 8, artikel "7:673" 9]
structure Transitiedeel where
  dienst : Dienstverband
  wijze : Arbeidseindewijze := .opgezegd
  /-- Door wie is opgezegd, op wiens verzoek is ontbonden, of op wiens initiatief niet is voortgezet. -/
  initiatief : Arbeidspartij := .werkgever
  /-- Art. 7:665: de overgang van de onderneming, of hij op een zeeschip werkt, en wat de overgang met de arbeidsvoorwaarden deed. -/
  overgang : Option (Bedrijfsovergang × Bool × Overgangsnadeel) := none
  /-- Lid 1 onder a, 3°: de arbeidsovereenkomst die op deze volgt, als die al is gesloten. -/
  opvolgend : Option Dienstverband := none
  /-- Lid 1 onder b en lid 9: het einde is "het gevolg van ernstig verwijtbaar handelen of nalaten van de werkgever". -/
  verwijtWerkgever : Bool := false
  /-- Lid 7 onder c: het is het gevolg van dat van de werknemer. -/
  verwijtWerknemer : Bool := false
  /-- Lid 2 en 10: "het loon per maand". -/
  maandloon : Nat
  /-- Lid 7 onder b: de dag waarop hij "een bij of krachtens wet vastgestelde of tussen partijen overeengekomen leeftijd waarop de arbeidsovereenkomst eindigt" bereikt. `none`: er geldt geen andere leeftijd dan die van de AOW. -/
  andereLeeftijd : Option Dag := none
  /-- Lid 7 onder b: zij eindigt "in verband met" het bereiken van die leeftijd. -/
  wegensLeeftijd : Bool := false
  /-- Lid 8: het niet toekennen is "naar maatstaven van redelijkheid en billijkheid onaanvaardbaar". -/
  onaanvaardbaar : Bool := false
  /-- Lid 8: wat de kantonrechter dan toekende. -/
  toegekend : Nat := 0
  /-- Lid 5 onder a: bij dit einde "is een transitievergoeding betaald". -/
  betaald : Bool := false
  /-- Lid 5 onder b: de waarde van de voorziening die bij dit einde op grond van art. 7:673b lid 1 is verstrekt. -/
  voorziening : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:665 met 7:673: van wie het initiatief uitging. -/
@[artikel "7:673" 1, artikel "7:665"]
def Transitiedeel.geldendInitiatief (d : Transitiedeel) : Arbeidspartij := match d.overgang with
  | none => d.initiatief
  | some (o, schip, n) => art7_665_initiatief o schip n { wijze := d.wijze, initiatief := d.initiatief, duur := if d.dienst.bepaaldeTijd then .bepaald else .onbepaald }

/-- Art. 7:673 lid 1 onder a en b, 3°: is zij "aansluitend voortgezet"? Dan gaat de volgende overeenkomst in op de dag na de laatste dag. -/
@[artikel "7:673" 1]
def Transitiedeel.aansluitendVoortgezet (d : Transitiedeel) : Bool := d.opvolgend.any fun o => o.werkgever == d.dienst.werkgever && d.dienst.laatsteDag.any fun e => o.ingang == e + 1

/-- Art. 7:673 lid 1 onder a, 3°: is "voor het eindigen van de arbeidsovereenkomst" een opvolgende overeenkomst aangegaan, "die tussentijds kan worden opgezegd en ingaat na een tussenpoos van ten hoogste zes maanden"? -/
@[artikel "7:673" 1]
def Transitiedeel.opvolgingGesloten (d : Transitiedeel) : Bool :=
  d.opvolgend.any fun o => d.dienst.laatsteDag.any (o.aangegaan ≤ ·) && o.tussentijdsOpzegbaar && ({} : Opvolgmaat).volgtOp d.dienst o

/-- Art. 7:673 lid 1 onder a: eindigde zij door opzegging of op verzoek van de werkgever, of zette hij haar niet voort? -/
@[artikel "7:673" 1]
def Transitiedeel.onderA (d : Transitiedeel) : Bool := d.geldendInitiatief == .werkgever && match d.wijze with
  | .opgezegd | .ontbonden => true
  | .nietVoortgezet => !d.aansluitendVoortgezet && !d.opvolgingGesloten
  | .wederzijdsGoedvinden => false

/-- Art. 7:673 lid 1 onder b: nam de werknemer het initiatief "als gevolg van ernstig verwijtbaar handelen of nalaten van de werkgever"? -/
@[artikel "7:673" 1]
def Transitiedeel.onderB (d : Transitiedeel) : Bool := d.verwijtWerkgever && d.initiatief == .werknemer && match d.wijze with
  | .opgezegd | .ontbonden => true
  | .nietVoortgezet => !d.aansluitendVoortgezet
  | .wederzijdsGoedvinden => false

/-- Art. 7:673 lid 1: is dit een einde dat recht geeft op een transitievergoeding? Lid 7 maakt daar uitzonderingen op. -/
@[artikel "7:673" 1]
def Transitiedeel.lid1 (d : Transitiedeel) : Bool := d.dienst.laatsteDag.isSome && (d.onderA || d.onderB)

/-- Een vast contract van 1 juli 2016 tot en met 30 juni 2026 met een maandloon van € 3.600. Elke maand dienst geeft € 100. -/
def voorbeeldTransitiedeel : Transitiedeel := { dienst := { ingang := Datum.nr ⟨2016, 7, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 6, 30⟩) }, maandloon := 360000 }

/-- Een jaarcontract tot en met 30 juni 2026 dat niet is voortgezet. -/
def voorbeeldJaarNietVoortgezet : Transitiedeel := { dienst := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩) }, wijze := .nietVoortgezet, maandloon := 360000 }

/-- **Wie wordt ontslagen, krijgt een vergoeding; wie zelf vertrekt alleen als de werkgever zich ernstig misdroeg.** Dat is hetzelfde bij opzeggen, ontbinden en niet voortzetten. Zolang de overeenkomst loopt, is er niets. -/
theorem art7_673_lid1_wie (w : Arbeidseindewijze) (h : w ≠ .wederzijdsGoedvinden) (b : Bool) : let d := { voorbeeldJaarNietVoortgezet with wijze := w, verwijtWerkgever := b }
    d.lid1 = true ∧ { d with initiatief := .werknemer }.lid1 = b ∧ { d with dienst := { ingang := 1 } }.lid1 = false := by
  cases w <;> cases b <;> first | exact absurd rfl h | decide +kernel

/-- **Gaan partijen samen uit elkaar, dan is er geen wettelijke vergoeding**, wat er verder ook is gebeurd. Daarom moet de werknemer er zelf over onderhandelen. -/
theorem art7_673_lid1_goedvinden (d : Transitiedeel) (h : d.wijze = .wederzijdsGoedvinden) : d.lid1 = false := by
  simp [Transitiedeel.lid1, Transitiedeel.onderA, Transitiedeel.onderB, h]

/-- **Met een nieuw contract op zak, ten hoogste zes maanden later, is er geen vergoeding**, als dat contract tussentijds kan worden opgezegd. Kan dat niet, begint het een dag te laat, is het pas na het einde gesloten of is het van een andere werkgever, dan is er wel een vergoeding. -/
theorem art7_673_lid1_a_opvolgend : let eind := Datum.nr ⟨2026, 6, 30⟩; let met (o : Dienstverband) := { voorbeeldJaarNietVoortgezet with opvolgend := some o }.lid1
    let o : Dienstverband := { ingang := Datum.nr ⟨2027, 1, 1⟩, aangegaan := eind, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩), tussentijds := [.werkgever, .werknemer] }
    met o = false ∧ met { o with ingang := Datum.nr ⟨2027, 1, 2⟩ } = true ∧ met { o with aangegaan := eind + 1 } = true ∧ met { o with tussentijds := [] } = true ∧ met { o with tussentijds := [.werkgever] } = true ∧ met { o with werkgever := 1 } = true ∧
    met { o with duur := .onbepaald, tussentijds := [] } = false ∧ met { o with ingang := eind + 1, tussentijds := [] } = false ∧ met { o with ingang := eind + 1, aangegaan := eind + 1, tussentijds := [], werkgever := 1 } = true := by decide +kernel

/-- **Bij een werknemer die weggaat om wat de werkgever deed, maakt een nieuw contract voor later niet uit.** Alleen wie direct doorwerkt, krijgt niets. -/
theorem art7_673_lid1_b_opvolgend : let eind := Datum.nr ⟨2026, 6, 30⟩; let d (i : Dag) := { voorbeeldJaarNietVoortgezet with initiatief := .werknemer, verwijtWerkgever := true, opvolgend := some { ingang := i, aangegaan := eind } }
    (d (eind + 31)).lid1 = true ∧ (d (eind + 31)).onderA = false ∧ { d (eind + 31) with initiatief := .werkgever }.lid1 = false ∧ (d (eind + 1)).lid1 = false := by decide +kernel

/-- **Wie opstapt omdat de nieuwe eigenaar de voorwaarden flink verslechtert, krijgt de vergoeding ook** (art. 7:665). Spreekt hij het einde samen met de werkgever af, dan niet. Op een overgang uit een faillissement is art. 7:665 niet van toepassing. -/
theorem art7_673_lid1_en_7_665 : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 3, 1⟩ }; let d (o : Bedrijfsovergang) (w : Arbeidseindewijze) (n : Overgangsnadeel) := { voorbeeldTransitiedeel with wijze := w, initiatief := .werknemer, overgang := some (o, false, n) }.lid1
    d o .opgezegd {} = true ∧ d o .ontbonden {} = true ∧ d o .wederzijdsGoedvinden {} = false ∧ d o .opgezegd { omDieReden := false } = false ∧ d { o with insolventie := .faillissement (Datum.nr ⟨2026, 2, 1⟩) true } .opgezegd {} = false ∧
    { voorbeeldJaarNietVoortgezet with initiatief := .werknemer, overgang := some (o, false, {}) }.lid1 = true ∧ { voorbeeldTransitiedeel with wijze := .nietVoortgezet, initiatief := .werknemer, overgang := some (o, false, {}) }.lid1 = false := by decide +kernel

/-! ## De werknemer en zijn overeenkomsten -/

/-- Het bedrag van art. 7:673 lid 2, derde zin, en de dag vanaf wanneer het geldt. -/
@[artikel "7:673" 2, artikel "7:673" 3]
def transitiemaximumInTekst : Dag × Nat := (Datum.nr ⟨2026, 1, 1⟩, 10200000)

/-- Kosten die de werkgever op de transitievergoeding in mindering wil brengen (art. 7:673 lid 6). -/
@[artikel "7:673" 6]
inductive Transitiekostensoort where
  /-- a: `wegensEinde`: "van maatregelen in verband met het eindigen of niet voortzetten"; `tegenWerkloosheid`: gericht op het voorkomen of bekorten van werkloosheid. -/
  | maatregel (wegensEinde tegenWerkloosheid : Bool)
  /-- b: voor "de bredere inzetbaarheid van de werknemer", gemaakt op dag `op`. -/
  | inzetbaarheid (op : Dag)
  | ander
  deriving DecidableEq, Repr

@[artikel "7:673" 6]
structure Transitiekosten where
  soort : Transitiekostensoort
  bedrag : Nat
  /-- Is voldaan aan de voorwaarden "bij of krachtens algemene maatregel van bestuur"? -/
  volgensVoorwaarden : Bool := true
  deriving DecidableEq, Repr

/-- Een werknemer aan het einde van een arbeidsovereenkomst, met alles wat eraan voorafging. -/
@[artikel "7:673" 1, artikel "7:673" 2, artikel "7:673" 4, artikel "7:673" 5, artikel "7:673" 6, artikel "7:673" 7]
structure Transitiegeval where
  laatste : Transitiedeel
  /-- De eerdere arbeidsovereenkomsten, op volgorde van ingang. -/
  eerdere : List Transitiedeel := []
  geboren : Datum
  /-- De dag waarop hij de AOW-leeftijd bereikt; `none`: voorlopig niet. -/
  aow : Option Dag := none
  /-- De arbeid die hij onder deze overeenkomsten verrichtte. Alleen de dagen voor zijn achttiende verjaardag doen ertoe. -/
  beurten : List Arbeidsbeurt := []
  /-- Lid 4 onder b, tweede zin: werkgevers die "redelijkerwijze geacht moeten worden elkaars opvolger te zijn". -/
  opvolgers : List (Nat × Nat) := []
  /-- Lid 3: de maximumbedragen met hun ingangsdatum, op volgorde. -/
  maxima : List (Dag × Nat) := [transitiemaximumInTekst]
  kosten : List Transitiekosten := []
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Transitiegeval omdat "art. 7:673 lid 7 onder b: de pensioengerechtigde leeftijd"

/-- Een volwassen werknemer bij wie alleen dit contract telt. -/
def voorbeeldTransitie (d : Transitiedeel) : Transitiegeval := { laatste := d, geboren := ⟨1980, 5, 1⟩ }

/-! ## De duur (art. 7:673 lid 4) -/

/-- Voeg tijdvakken die aansluiten of overlappen samen. Zij staan op volgorde van de eerste dag. -/
@[artikel "7:673" 4]
def aaneengeslotenTijdvakken (l : List (Dag × Dag)) : List (Dag × Dag) := (l.foldl (fun (rij : List (Dag × Dag)) (a, b) => match rij with
  | (c, d) :: rest => if a ≤ d + 1 then (c, max d b) :: rest else (a, b) :: rij
  | [] => [(a, b)]) []).reverse

/-- De gemiddelde omvang van de arbeid van dag `van` tot en met dag `tot`. -/
@[artikel "7:673" 4, artikel "7:673" 7]
def Transitiegeval.omvang (g : Transitiegeval) (van tot : Dag) : Gewerkteomvang := { minuten := minutenArbeid g.beurten van (tot + 1), dagen := tot + 1 - van }

/-- De eerste en de laatste dag van maand `k`, geteld vanaf nul, van een tijdvak dat op dag `van` begint. -/
@[artikel "7:673" 4]
def dienstmaand (van : Dag) (k : Nat) : Dag × Dag := (maandenVanaf van k + 1, maandenVanaf van (k + 1))

/-- Art. 7:673 lid 4 onder a: hoeveel dagen van deze maand tellen mee, als het tijdvak tot en met dag `tot` duurt? Was de omvang voor zijn achttiende "ten hoogste twaalf uur per week", dan vallen die dagen weg. -/
@[artikel "7:673" 4]
def Transitiegeval.teltInMaand (g : Transitiegeval) (maand : Dag × Dag) (tot : Dag) : Nat :=
  let laatste := min maand.2 tot
  let jong := min (laatste + 1) (dagAchttien g.geboren)
  laatste + 1 - if maand.1 < jong && (g.omvang maand.1 (jong - 1)).hoogstensTwaalfUur then jong else maand.1

/-- Hoeveel maanden een tijdvak telt: hele maanden, en van een aangebroken maand het deel in dagen. -/
@[artikel "7:673" 2, artikel "7:673" 4]
def Transitiegeval.maandenIn (g : Transitiegeval) (tijdvak : Dag × Dag) : Bedragbreuk :=
  (((List.range ((tijdvak.2 + 1 - tijdvak.1) / 28 + 1)).map (dienstmaand tijdvak.1)).filter (·.1 ≤ tijdvak.2)).foldl
    (fun som m => som.plus (g.teltInMaand m tijdvak.2, m.2 + 1 - m.1)) (0, 1)

/-- Art. 7:673 lid 4: de duur in maanden van een reeks overeenkomsten samen. -/
@[artikel "7:673" 4]
def Transitiegeval.duurVan (g : Transitiegeval) (reeks : List Dienstverband) : Bedragbreuk :=
  ((aaneengeslotenTijdvakken (reeks.filterMap fun d => d.laatsteDag.map (d.ingang, ·))).map g.maandenIn).foldl Bedragbreuk.plus (0, 1)

/-! ## Het bedrag (art. 7:673 lid 2 en 3) -/

/-- Art. 7:673 lid 2 en 3: het vaste maximum voor een overeenkomst die op dag `einde` eindigt of niet wordt voortgezet. -/
@[artikel "7:673" 2, artikel "7:673" 3]
def transitiemaximumOp (maxima : List (Dag × Nat)) (einde : Dag) : Nat := ((maxima.filter (·.1 ≤ einde)).getLast?.getD transitiemaximumInTekst).2

/-- Art. 7:673 lid 3: het nieuwe bedrag per 1 januari. `index`: de geraamde contractlonen in tienduizendsten van die van het jaar ervoor. Afgerond "op het naaste veelvoud van € 1.000". -/
@[artikel "7:673" 3]
def gewijzigdTransitiemaximum (bedrag index : Nat) : Nat := (2 * bedrag * index + 1000000000) / 2000000000 * 100000

/-- Art. 7:673 lid 2: een derde maandloon per jaar, dus een zesendertigste per maand, met ten hoogste het vaste bedrag of het loon over twaalf maanden "indien dat loon hoger is". -/
@[artikel "7:673" 2]
def transitiebedrag (maandloon : Nat) (maanden : Bedragbreuk) (maximum : Nat) : Bedragbreuk :=
  Bedragbreuk.laagste (Bedragbreuk.vereenvoudigd (maandloon * maanden.1, 36 * maanden.2)) (max maximum (12 * maandloon), 1)

/-! ## Wanneer niets verschuldigd is (art. 7:673 lid 7 en 8) -/

/-- Art. 7:673 lid 7 onder a: eindigde zij voor de dag waarop hij achttien werd, met gemiddeld ten hoogste twaalf uur per week? -/
@[artikel "7:673" 7]
def Transitiegeval.lid7a (g : Transitiegeval) (d : Transitiedeel) : Bool := d.dienst.laatsteDag.any fun e => decide (e < dagAchttien g.geboren) && (g.omvang d.dienst.ingang e).hoogstensTwaalfUur

/-- Art. 7:673 lid 7 onder b: eindigde zij "in verband met of na het bereiken van" de leeftijd? -/
@[artikel "7:673" 7]
def Transitiegeval.lid7b (g : Transitiegeval) (d : Transitiedeel) : Bool := d.wegensLeeftijd || (d.andereLeeftijd <|> g.aow).any fun l => d.dienst.laatsteDag.any (l ≤ ·)

/-- Art. 7:673 lid 1, 7 en 8: heeft de werknemer bij dit einde recht op een transitievergoeding? Ging het om zijn eigen ernstig verwijtbaar gedrag, dan alleen als de rechter iets toekent. -/
@[artikel "7:673" 1, artikel "7:673" 7, artikel "7:673" 8]
def Transitiegeval.rechtBij (g : Transitiegeval) (d : Transitiedeel) : Bool :=
  d.lid1 && !g.lid7a d && !g.lid7b d && (!d.verwijtWerknemer || (d.onaanvaardbaar && decide (0 < d.toegekend)))

/-! ## Wat eerder is betaald (art. 7:673 lid 4 en 5) -/

/-- Een einde met wat toen verschuldigd was, voor aftrek van kosten. -/
abbrev Transitiepost := Transitiedeel × Bedragbreuk

/-- Art. 7:673 lid 4 onder b: de posten die elkaar met tussenpozen van ten hoogste zes maanden opvolgden en met `d` eindigen, `d` zelf ook. -/
@[artikel "7:673" 4]
def Transitiegeval.reeks (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : List Transitiepost :=
  ({ opvolgers := g.opvolgers } : Opvolgmaat).reeks (·.1.dienst) eerder (d, (0, 1))

/-- Art. 7:673 lid 5: wat wegens dit eerdere einde in mindering komt. a: is er betaald, dan wat toen verschuldigd was; b: de waarde van de voorziening. -/
@[artikel "7:673" 5]
def Transitiepost.inMindering (p : Transitiepost) : Bedragbreuk := Bedragbreuk.plus (if p.1.betaald then p.2 else (0, 1)) (p.1.voorziening.getD 0, 1)

/-- Art. 7:673 lid 2 tot en met 4: het bedrag bij dit einde over alle samengetelde overeenkomsten, met het maximum van toen. -/
@[artikel "7:673" 2, artikel "7:673" 3, artikel "7:673" 4]
def Transitiegeval.lid2Bij (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : Bedragbreuk :=
  transitiebedrag d.maandloon (g.duurVan ((g.reeks eerder d).map (·.1.dienst))) (transitiemaximumOp g.maxima (d.dienst.laatsteDag.getD 0))

/-- Art. 7:673 lid 1 tot en met 5, 7 en 8: wat bij dit einde verschuldigd is, voor aftrek van kosten. -/
@[artikel "7:673" 1, artikel "7:673" 5, artikel "7:673" 7, artikel "7:673" 8]
def Transitiegeval.bijEinde (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : Bedragbreuk :=
  if g.rechtBij d then
    let rest := (g.lid2Bij eerder d).zonder (((g.reeks eerder d).dropLast.map (·.inMindering)).foldl Bedragbreuk.plus (0, 1))
    if d.verwijtWerknemer then Bedragbreuk.laagste (d.toegekend, 1) rest else rest
  else (0, 1)

/-- Wat bij elk eerder einde verschuldigd was. De invoer en de uitkomst beginnen bij het laatste. -/
@[artikel "7:673" 5]
def Transitiegeval.verleden (g : Transitiegeval) : List Transitiedeel → List Transitiepost
  | [] => []
  | d :: eerder => let v := g.verleden eerder; (d, g.bijEinde v.reverse d) :: v

/-- De eerdere einden, op volgorde van ingang, met wat toen verschuldigd was. -/
@[artikel "7:673" 5]
def Transitiegeval.posten (g : Transitiegeval) : List Transitiepost := (g.verleden g.eerdere.reverse).reverse

/-! ## De uitkomst -/

/-- Art. 7:673 lid 1, 7 en 8: heeft de werknemer recht op een transitievergoeding? -/
@[artikel "7:673" 1, artikel "7:673" 7, artikel "7:673" 8]
def Transitiegeval.recht (g : Transitiegeval) : Bool := g.rechtBij g.laatste

/-- Art. 7:673 lid 4: de samengetelde duur in maanden. -/
@[artikel "7:673" 4]
def Transitiegeval.duur (g : Transitiegeval) : Bedragbreuk := g.duurVan ((g.reeks g.posten g.laatste).map (·.1.dienst))

/-- "de transitievergoeding, bedoeld in artikel 673, lid 2": het bedrag van lid 2 tot en met 4, zonder aftrek. Art. 7:671b lid 8 en 7:682 lid 7 rekenen hiermee. -/
@[artikel "7:673" 2, artikel "7:671b" 8, artikel "7:682" 7]
def Transitiegeval.lid2Bedrag (g : Transitiegeval) : Bedragbreuk := g.lid2Bij g.posten g.laatste

/-- Wat verschuldigd is voor aftrek van de kosten van lid 6. -/
@[artikel "7:673" 1, artikel "7:673" 5, artikel "7:673e" 2]
def Transitiegeval.voorKosten (g : Transitiegeval) : Bedragbreuk := g.bijEinde g.posten g.laatste

/-- Art. 7:673 lid 6: mogen deze kosten in mindering worden gebracht? -/
@[artikel "7:673" 6]
def Transitiegeval.kostenTellen (g : Transitiegeval) (k : Transitiekosten) : Bool := k.volgensVoorwaarden && match k.soort with
  | .maatregel wegensEinde tegenWerkloosheid => wegensEinde && tegenWerkloosheid
  | .inzetbaarheid op => g.laatste.dienst.loopt op
  | .ander => false

/-- Art. 7:673 lid 6: het bedrag aan kosten dat in mindering mag worden gebracht. -/
@[artikel "7:673" 6, artikel "7:673e" 2]
def Transitiegeval.aftrekbareKosten (g : Transitiegeval) : Nat := ((g.kosten.filter g.kostenTellen).map (·.bedrag)).sum

/-- **Art. 7:673**: de transitievergoeding die de werkgever aan het einde verschuldigd is. -/
@[artikel "7:673" 1, artikel "7:673" 6]
def Transitiegeval.verschuldigd (g : Transitiegeval) : Bedragbreuk := g.voorKosten.zonder (g.aftrekbareKosten, 1)

/-! ## Stellingen over de hoogte -/

/-- **Een derde maandloon voor elk jaar**, en voor een deel van een jaar het evenredige deel: bij € 3.600 per maand is dat € 100 per maand dienst. Tien jaar geeft € 12.000, één dag drie euro en een derde in een maand van dertig dagen, en een half jaar en tien dagen van een maand van eenendertig dagen tien eenendertigste meer dan € 600. -/
theorem art7_673_lid2_duur : let v (tot : Datum) := (voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some tot.nr } })
    (voorbeeldTransitie voorbeeldTransitiedeel).duur = (120, 1) ∧ (voorbeeldTransitie voorbeeldTransitiedeel).verschuldigd = (1200000, 1) ∧ (v ⟨2026, 12, 31⟩).verschuldigd = (120000, 1) ∧ (v ⟨2026, 1, 1⟩).verschuldigd = (10000, 31) ∧
    (v ⟨2026, 6, 30⟩).verschuldigd = (60000, 1) ∧ (v ⟨2026, 7, 10⟩).duur = (6 * 31 + 10, 31) ∧ (v ⟨2026, 7, 10⟩).verschuldigd = (60000 * 31 + 100000, 31) := by decide +kernel

/-- **Voor elke duur is het een derde van het loon maal het aantal jaren**, zolang het maximum niet is bereikt: driemaal de vergoeding is het loon maal de jaren. -/
theorem art7_673_lid2_jaren (loon jaren maximum : Nat) (h : loon * jaren ≤ 3 * maximum) : let b := transitiebedrag loon (12 * jaren, 1) maximum
    3 * b.1 = loon * jaren * b.2 := by
  have v := Bedragbreuk.vereenvoudigd_gelijk (loon * (12 * jaren)) 36 (by decide)
  have e : loon * (12 * jaren) = 12 * (loon * jaren) := Nat.mul_left_comm ..
  simp only [transitiebedrag, Bedragbreuk.laagste, Nat.mul_one]
  generalize Bedragbreuk.vereenvoudigd (loon * (12 * jaren), 36) = x at v ⊢
  have hk : 3 * x.1 = loon * jaren * x.2 := by
    rw [e, Nat.mul_assoc] at v
    omega
  have hm : loon * jaren * x.2 ≤ 3 * max maximum (12 * loon) * x.2 := Nat.mul_le_mul_right _ (by omega)
  have ha : 3 * max maximum (12 * loon) * x.2 = 3 * (max maximum (12 * loon) * x.2) := Nat.mul_assoc ..
  have hx : x.1 ≤ max maximum (12 * loon) * x.2 := by omega
  rw [ite_eq_left hx]
  exact hk

/-- **Nooit meer dan € 102.000, behalve voor wie in een jaar meer verdient.** Bij € 8.500 per maand is het jaarloon precies dat bedrag; een cent per maand meer, en het jaarloon is de grens. -/
theorem art7_673_lid2_maximum : let b (loon jaren : Nat) := transitiebedrag loon (12 * jaren, 1) (transitiemaximumOp [transitiemaximumInTekst] (Datum.nr ⟨2026, 6, 30⟩))
    b 800000 38 = (30400000, 3) ∧ b 800000 39 = (10200000, 1) ∧ b 850000 40 = (10200000, 1) ∧ b 850001 40 = (10200012, 1) ∧ b 2000000 40 = (24000000, 1) ∧ b 2000000 35 = (70000000, 3) := by decide +kernel

/-- **Elk jaar op 1 januari stijgt het maximum mee met de lonen, in stappen van € 1.000.** Bij 3,9% komt € 102.000 op € 105.978 en dus € 106.000; bij 3,4% op € 105.468 en dus € 105.000. Precies halverwege gaat het omhoog. Wie op 31 december eindigt, krijgt nog het oude maximum. De bedragen voor 2025 en 2027 zijn verzonnen. -/
theorem art7_673_lid3 : gewijzigdTransitiemaximum 10200000 10390 = 10600000 ∧ gewijzigdTransitiemaximum 10200000 10340 = 10500000 ∧ gewijzigdTransitiemaximum 10000000 10050 = 10100000 ∧ gewijzigdTransitiemaximum 10000000 10049 = 10000000 ∧ gewijzigdTransitiemaximum 10200000 10000 = 10200000 ∧
    (let m := [transitiemaximumInTekst, (Datum.nr ⟨2027, 1, 1⟩, 10600000)]; transitiemaximumOp m (Datum.nr ⟨2026, 12, 31⟩) = 10200000 ∧ transitiemaximumOp m (Datum.nr ⟨2027, 1, 1⟩) = 10600000 ∧ transitiemaximumOp [] (Datum.nr ⟨2026, 1, 1⟩) = 10200000) ∧
    (let m := [(Datum.nr ⟨2025, 1, 1⟩, 5000000), transitiemaximumInTekst]; transitiemaximumOp m (Datum.nr ⟨2025, 12, 31⟩) = 5000000 ∧ transitiemaximumOp m (Datum.nr ⟨2026, 1, 1⟩) = 10200000) ∧
    (let g (tot : Datum) := { voorbeeldTransitie { voorbeeldTransitiedeel with maandloon := 840000, dienst := { ingang := Datum.nr ⟨1986, 1, 1⟩, andersGeeindigd := some tot.nr } } with geboren := ⟨1960, 5, 1⟩, maxima := [transitiemaximumInTekst, (Datum.nr ⟨2027, 1, 1⟩, 10600000)] };
      (g ⟨2026, 12, 31⟩).verschuldigd = (10200000, 1) ∧ (g ⟨2027, 1, 1⟩).verschuldigd = (10600000, 1)) := by decide +kernel

/-! ## Stellingen over de duur -/

/-- Twee halfjaarcontracten: van 1 januari tot en met 30 juni 2025, en het tweede van `ingang` tot en met `tot` bij werkgever `w`. -/
def voorbeeldTweeTransities (ingang tot : Datum) (w : Nat) (opvolgers : List (Nat × Nat)) : Transitiegeval :=
  { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := ingang.nr, duur := .totEnMet tot.nr, werkgever := w }, wijze := .nietVoortgezet } with
    eerdere := [{ voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 6, 30⟩) }, wijze := .nietVoortgezet }], opvolgers := opvolgers }

/-- **Eerdere contracten tellen mee als er hoogstens zes maanden tussen zaten, maar de maanden ertussen zelf niet.** Een dag langer, en alleen het laatste contract telt. Een andere werkgever telt mee als hij de opvolger is. -/
theorem art7_673_lid4_b : let d (i t : Datum) (w : Nat) (o : List (Nat × Nat)) := (voorbeeldTweeTransities i t w o).duur
    d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 0 [] = (12, 1) ∧ d ⟨2026, 1, 2⟩ ⟨2026, 7, 1⟩ 0 [] = (6, 1) ∧ d ⟨2025, 7, 1⟩ ⟨2025, 12, 31⟩ 0 [] = (12, 1) ∧
    d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 1 [] = (6, 1) ∧ d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 1 [(0, 1)] = (12, 1) := by decide +kernel

/-- **Aansluitende en overlappende tijdvakken worden één tijdvak, met een dag ertussen niet.** Zo telt geen dag dubbel en valt geen maand in stukken. -/
theorem aaneengeslotenTijdvakken_grenzen : aaneengeslotenTijdvakken [(1, 10), (11, 20)] = [(1, 20)] ∧ aaneengeslotenTijdvakken [(1, 10), (12, 20)] = [(1, 10), (12, 20)] ∧ aaneengeslotenTijdvakken [(1, 10), (5, 8), (10, 12)] = [(1, 12)] ∧
    aaneengeslotenTijdvakken [(1, 10), (20, 30), (31, 40)] = [(1, 10), (20, 40)] ∧ aaneengeslotenTijdvakken [] = [] := by decide

/-- Een scholier, geboren op 16 maart 2008, die van 1 januari tot en met `tot` 2026 werkt en tot aan zijn achttiende verjaardag elke dag `minuten` minuten maakt. -/
def voorbeeldScholier (tot : Datum) (minuten : Nat) : Transitiegeval :=
  { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some tot.nr } } with
    geboren := ⟨2008, 3, 16⟩, beurten := (List.range 74).map fun n => { op := Datum.nr ⟨2026, 1, 1⟩ + n, minuten := minuten } }

/-- **De maanden met een klein bijbaantje voor de achttiende verjaardag tellen niet mee.** Wie op 16 maart achttien wordt, begint op die dag met tellen: van maart nog 16 van de 31 dagen. Werkte hij gemiddeld meer dan twaalf uur per week, dan tellen alle maanden. Per maand wordt apart gekeken. -/
theorem art7_673_lid4_a : let d (g : Transitiegeval) := g.duur
    d (voorbeeldScholier ⟨2026, 6, 30⟩ 90) = (3 * 31 + 16, 31) ∧ d (voorbeeldScholier ⟨2026, 6, 30⟩ 240) = (6, 1) ∧ d { voorbeeldScholier ⟨2026, 6, 30⟩ 90 with geboren := ⟨2007, 12, 31⟩ } = (6, 1) ∧
    d { voorbeeldScholier ⟨2026, 6, 30⟩ 90 with beurten := (List.range 31).map fun n => { op := Datum.nr ⟨2026, 1, 1⟩ + n, minuten := 120 } } = (4 * 31 + 16, 31) := by decide +kernel

/-- **Of een maand weinig uren telt, hangt alleen af van de dagen van die maand voor zijn verjaardag.** Werk op de laatste dag ervoor telt mee, werk op de dag na de maand niet. -/
theorem Transitiegeval.teltInMaand_grenzen : let g (op : Datum) := { voorbeeldScholier ⟨2026, 6, 30⟩ 0 with beurten := [{ op := op.nr, minuten := 3000 }] }; let telt (g : Transitiegeval) (m : Nat) := g.teltInMaand (dienstmaand (Datum.nr ⟨2026, 1, 1⟩) m) (Datum.nr ⟨2026, 6, 30⟩)
    telt (g ⟨2026, 3, 15⟩) 2 = 31 ∧ telt (g ⟨2026, 3, 16⟩) 2 = 16 ∧ telt (g ⟨2026, 3, 1⟩) 2 = 31 ∧ telt (g ⟨2026, 3, 1⟩) 1 = 0 ∧ telt (g ⟨2026, 2, 28⟩) 1 = 28 ∧ telt (g ⟨2026, 1, 31⟩) 1 = 0 ∧ telt (g ⟨2026, 1, 1⟩) 3 = 30 := by decide +kernel

/-! ## Stellingen over eerder betalen en kosten (art. 7:673 lid 5 en 6) -/

/-- Drie jaarcontracten die op elkaar aansluiten, het laatste tot en met 31 januari 2026. `een` en `twee` zeggen wat er bij het eerste en het tweede einde gebeurde. -/
def voorbeeldDrieTransities (een twee : Transitiedeel → Transitiedeel) : Transitiegeval :=
  let jaar (j : Nat) : Transitiedeel := { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨j, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨j + 1, 1, 31⟩) }, wijze := .nietVoortgezet }
  { voorbeeldTransitie (jaar 2025) with eerdere := [een (jaar 2023), twee (jaar 2024)] }

/-- **Wat eerder is betaald, gaat eraf, maar geen jaar telt dubbel.** Drie jaren geven € 3.600. Is na elk contract betaald, dan blijft het laatste jaar over, en ook als alleen na het tweede over beide jaren is betaald. Wat verschuldigd was, telt: steeg het loon intussen, dan gaat het oude bedrag eraf, en na een eigen vertrek gaat er niets af. -/
theorem art7_673_lid5_a : let b (d : Transitiedeel) := { d with betaald := true }; let v (g : Transitiegeval) := g.verschuldigd; let g := voorbeeldDrieTransities
    v (g id id) = (360000, 1) ∧ v (g b b) = (120000, 1) ∧ v (g id b) = (120000, 1) ∧ v (g b id) = (240000, 1) ∧ (g b b).lid2Bedrag = (360000, 1) ∧ (g b b).posten.map (·.2) = [(120000, 1), (120000, 1)] ∧
    v { g b b with laatste := { (g b b).laatste with maandloon := 720000 } } = (480000, 1) ∧ v (g id fun d => { b d with initiatief := .werknemer }) = (360000, 1) := by decide +kernel

/-- **Kreeg de werknemer eerder een voorziening uit de cao in plaats van de vergoeding, dan gaat de waarde daarvan eraf**, en is die hoger, dan blijft er niets over. Een einde dat te lang geleden is, telt niet mee en geeft ook geen aftrek. -/
theorem art7_673_lid5_b : let w (n : Nat) (d : Transitiedeel) := { d with voorziening := some n }; let g := voorbeeldDrieTransities
    (g (w 50000) id).verschuldigd = (310000, 1) ∧ (g (w 50000) (w 20000)).verschuldigd = (290000, 1) ∧ (g id (w 400000)).verschuldigd = (0, 1) ∧
    (g (fun d => { w 50000 d with dienst := { ingang := Datum.nr ⟨2022, 8, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 7, 31⟩) } }) id).verschuldigd = (310000, 1) ∧
    (g (fun d => { w 50000 d with dienst := { ingang := Datum.nr ⟨2022, 8, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 7, 30⟩) } }) id).verschuldigd = (240000, 1) := by decide +kernel

/-- **Outplacement en een brede opleiding mogen eraf, als aan de voorwaarden is voldaan.** Maatregelen die niets met het einde of met werkloosheid te maken hebben niet, en kosten van voor of na de overeenkomst ook niet. Zijn de kosten hoger dan de vergoeding, dan blijft er niets over. -/
theorem art7_673_lid6 : let v (k : List Transitiekosten) := { voorbeeldTransitie voorbeeldTransitiedeel with kosten := k }.verschuldigd; let m (e w : Bool) : Transitiekosten := { soort := .maatregel e w, bedrag := 200000 }
    let i (op : Datum) : Transitiekosten := { soort := .inzetbaarheid op.nr, bedrag := 300000 }
    v [m true true] = (1000000, 1) ∧ v [m false true] = (1200000, 1) ∧ v [m true false] = (1200000, 1) ∧ v [m true true, i ⟨2020, 1, 1⟩] = (700000, 1) ∧ v [i ⟨2016, 6, 30⟩] = (1200000, 1) ∧ v [i ⟨2016, 7, 1⟩] = (900000, 1) ∧
    v [i ⟨2026, 6, 30⟩] = (900000, 1) ∧ v [i ⟨2026, 7, 1⟩] = (1200000, 1) ∧ v [{ m true true with volgensVoorwaarden := false }] = (1200000, 1) ∧ v [{ m true true with soort := .ander }] = (1200000, 1) ∧
    v [{ m true true with bedrag := 1300000 }] = (0, 1) := by decide +kernel

/-! ## Stellingen over de uitzonderingen (art. 7:673 lid 7 tot en met 9) -/

/-- **Een bijbaantje dat eindigt voor de achttiende verjaardag, geeft geen vergoeding.** Eindigt het op de verjaardag zelf, of werkte hij gemiddeld meer dan twaalf uur, dan wel. -/
theorem art7_673_lid7_a : let r (tot : Datum) (m : Nat) := (voorbeeldScholier tot m).verschuldigd
    r ⟨2026, 3, 15⟩ 90 = (0, 1) ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 90).recht = false ∧ r ⟨2026, 3, 16⟩ 90 = (10000, 31) ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 240).recht = true ∧ r ⟨2026, 2, 28⟩ 240 = (20000, 1) ∧
    (voorbeeldScholier ⟨2026, 3, 15⟩ 102).recht = false ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 103).recht = true := by decide +kernel

/-- **Met pensioen gaan geeft geen vergoeding.** Dat geldt vanaf de dag waarop de leeftijd is bereikt, en ook ervoor als dat de reden van het einde is. Is een andere leeftijd afgesproken, dan telt die, ook als de AOW-leeftijd al eerder kwam. -/
theorem art7_673_lid7_b : let eind := Datum.nr ⟨2026, 6, 30⟩; let r (aow ander : Option Dag) (w : Bool) := { voorbeeldTransitie { voorbeeldTransitiedeel with andereLeeftijd := ander, wegensLeeftijd := w } with aow := aow }.recht
    r (some eind) none false = false ∧ r (some (eind + 1)) none false = true ∧ r (some (eind + 1)) none true = false ∧ r (some (eind + 1)) (some eind) false = false ∧ r (some eind) (some (eind + 1)) false = true ∧ r none none false = true := by decide +kernel

/-- **Wie door eigen ernstig wangedrag wordt ontslagen, krijgt niets, tenzij de rechter dat onaanvaardbaar vindt.** Dan kan hij alles of een deel toekennen, maar niet meer dan de gewone vergoeding. Tegen de leeftijdsgrens of bij een bijbaantje helpt dat niet. -/
theorem art7_673_lid7_c_lid8 : let d (o : Bool) (n : Nat) := { voorbeeldTransitiedeel with verwijtWerknemer := true, onaanvaardbaar := o, toegekend := n }; let v (d : Transitiedeel) := (voorbeeldTransitie d).verschuldigd
    v (d false 0) = (0, 1) ∧ v (d false 500000) = (0, 1) ∧ v (d true 500000) = (500000, 1) ∧ v (d true 1200000) = (1200000, 1) ∧ v (d true 1200001) = (1200000, 1) ∧ (voorbeeldTransitie (d true 0)).recht = false ∧ v (d true 1) = (1, 1) ∧
    v { d true 500000 with wegensLeeftijd := true } = (0, 1) ∧ (let s := voorbeeldScholier ⟨2026, 3, 15⟩ 90; { s with laatste := { s.laatste with verwijtWerknemer := true, onaanvaardbaar := true, toegekend := 1000 } }.verschuldigd = (0, 1)) := by decide +kernel

/-- Wat art. 7:673 lid 9 de kantonrechter toestaat. -/
@[artikel "7:673" 9]
inductive Nietvoortzettingsvergoeding where
  /-- a: een billijke vergoeding "naast de transitievergoeding". -/
  | naast
  /-- b: een billijke vergoeding, hoewel lid 7 onder a het recht op een transitievergoeding wegneemt. -/
  | alleen
  deriving DecidableEq, Repr

/-- Art. 7:673 lid 9: kan de kantonrechter een billijke vergoeding toekennen, omdat de overeenkomst "na een einde van rechtswege" door ernstig verwijtbaar handelen van de werkgever niet is voortgezet? -/
@[artikel "7:673" 9]
def Transitiegeval.lid9 (g : Transitiegeval) : Option Nietvoortzettingsvergoeding :=
  if g.laatste.wijze == .nietVoortgezet && g.laatste.verwijtWerkgever then
    if g.recht then some .naast else if g.laatste.lid1 && g.lid7a g.laatste then some .alleen else none
  else none

/-- **Wordt een contract niet verlengd omdat de werkgever zich ernstig misdroeg, zoals bij een zwangerschap, dan kan er een billijke vergoeding bij.** Een jonge scholier kan die ook krijgen, al heeft hij geen recht op de transitievergoeding. Bij opzegging geldt dit lid niet, en zonder ernstig verwijt ook niet. -/
theorem art7_673_lid9 : let d := { voorbeeldJaarNietVoortgezet with verwijtWerkgever := true }; let s (m : Nat) := let s := voorbeeldScholier ⟨2026, 3, 15⟩ m; { s with laatste := { s.laatste with wijze := .nietVoortgezet, verwijtWerkgever := true } }
    (voorbeeldTransitie d).lid9 = some .naast ∧ (voorbeeldTransitie { d with initiatief := .werknemer }).lid9 = some .naast ∧ (voorbeeldTransitie { d with verwijtWerkgever := false }).lid9 = none ∧ (voorbeeldTransitie { d with wijze := .opgezegd }).lid9 = none ∧
    (s 90).lid9 = some .alleen ∧ (s 240).lid9 = some .naast ∧ (voorbeeldTransitie { d with wegensLeeftijd := true }).lid9 = none ∧
    { s 90 with laatste := { (s 90).laatste with opvolgend := some { ingang := Datum.nr ⟨2026, 3, 16⟩ } } }.lid9 = none := by decide +kernel

/-- **Zonder recht geen bedrag**, hoe lang het dienstverband ook duurde en welke kosten er ook waren. -/
theorem art7_673_zonderRecht (g : Transitiegeval) (h : g.recht = false) : g.voorKosten = (0, 1) ∧ g.verschuldigd.1 = 0 := by
  have e : g.voorKosten = (0, 1) := by
    have h' : g.rechtBij g.laatste = false := h
    simp [Transitiegeval.voorKosten, Transitiegeval.bijEinde, h']
  refine ⟨e, ?_⟩
  simp [Transitiegeval.verschuldigd, e, Bedragbreuk.zonder, Bedragbreuk.vereenvoudigd]

/-! ## De helft voor de rechter (art. 7:671b lid 8 en 7:682 lid 7) -/

/-- "ten hoogste de helft van de transitievergoeding, bedoeld in artikel 673, lid 2". Dat is het bedrag van lid 2, dus zonder de aftrek van lid 5 en 6. -/
@[artikel "7:671b" 8, artikel "7:682" 7, artikel "7:673" 2]
def Transitiegeval.hoogstensHelftTransitie (g : Transitiegeval) (bedrag : Nat) : Bool := decide (2 * bedrag * g.lid2Bedrag.2 ≤ g.lid2Bedrag.1)

/-- **Een combinatie van halve gronden kost de werkgever tot de helft extra, en die helft volgt uit art. 7:673.** Art. 7:671b lid 8 rekent in hele centen; daarvoor mag de transitievergoeding naar beneden worden afgerond, zonder dat de grens verschuift. -/
theorem art7_671b_lid8_en_7_673 (g : Transitiegeval) (b : Nat) (hn : 0 < g.lid2Bedrag.2) : art7_671b_lid8_mogelijk .i (g.lid2Bedrag.1 / g.lid2Bedrag.2) b = g.hoogstensHelftTransitie b := by
  have h : 2 * b ≤ g.lid2Bedrag.1 / g.lid2Bedrag.2 ↔ 2 * b * g.lid2Bedrag.2 ≤ g.lid2Bedrag.1 := Nat.le_div_iff_mul_le hn
  by_cases hb : b = 0
  · simp [art7_671b_lid8_mogelijk, Transitiegeval.hoogstensHelftTransitie, hb]
  · simp [art7_671b_lid8_mogelijk, Transitiegeval.hoogstensHelftTransitie, hb, h]

/-- **Bij € 12.000 is de helft € 6.000, ook als er al € 5.000 aan kosten af mag.** -/
theorem hoogstensHelftTransitie_grens : let g := { voorbeeldTransitie voorbeeldTransitiedeel with kosten := [{ soort := .maatregel true true, bedrag := 500000 }] }
    g.hoogstensHelftTransitie 600000 = true ∧ g.hoogstensHelftTransitie 600001 = false ∧ g.verschuldigd = (700000, 1) := by decide +kernel

/-! ## Nadere regels (art. 7:673 lid 2, 3, 6 en 10) -/

/-- Wat art. 7:673 aan een ander laat om te regelen. -/
@[artikel "7:673" 2, artikel "7:673" 3, artikel "7:673" 6, artikel "7:673" 10]
inductive Transitieregel where
  /-- Lid 2, tweede zin: de berekeningswijze. -/
  | berekening
  /-- Lid 3: het maximum per 1 januari. -/
  | maximum
  /-- Lid 6: de voorwaarden voor het aftrekken van kosten. -/
  | kosten
  /-- Lid 10: wat voor lid 2 onder loon wordt verstaan. -/
  | loonbegrip
  deriving DecidableEq, Repr

/-- Art. 7:673 lid 2, 3, 6 en 10: moet het worden geregeld ("wordt"), of kan het? Zonder de regels van lid 6 kan niets in mindering worden gebracht. -/
@[artikel "7:673" 2, artikel "7:673" 3, artikel "7:673" 6, artikel "7:673" 10]
def Transitieregel.verplicht : Transitieregel → Bool
  | .maximum | .loonbegrip => true
  | .berekening | .kosten => false

/-- Art. 7:673 lid 2, 3, 6 en 10: mag een minister dit regelen? Het maximum wijzigt hij zelf; het loon en de kosten "bij of krachtens" een algemene maatregel van bestuur; de berekeningswijze alleen in de maatregel zelf. -/
@[artikel "7:673" 2, artikel "7:673" 3, artikel "7:673" 6, artikel "7:673" 10]
def Transitieregel.magMinister : Transitieregel → Bool
  | .berekening => false
  | .maximum | .kosten | .loonbegrip => true

/-- **Het maximum en het loonbegrip moeten er komen; hoe de vergoeding precies wordt berekend, mag de regering regelen, maar een minister niet.** -/
theorem Transitieregel.wie (r : Transitieregel) : (r.verplicht = true ↔ r = .maximum ∨ r = .loonbegrip) ∧ (r.magMinister = false ↔ r = .berekening) := by cases r <;> decide

end Wetgeving.BurgerlijkWetboek
