import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OvergangOnderneming

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de transitievergoeding (art. 7:673)

Bron: BWBR0005290, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0005290/2027-01-01>

Wat de werkgever aan het einde betaalt, in vier stappen: is er recht (`Transitiegeval.recht`, lid 1, 7 en 8), hoeveel volgens lid 2 tot en met 4 (`lid2Bedrag`), wat gaat eraf omdat eerder is betaald (`voorKosten`, lid 5), en wat gaat eraf voor kosten (`verschuldigd`, lid 6).
Bedragen in centen, als breuk (teller, noemer) zonder afronding. `none`: het bedrag is niet te zeggen, omdat het maximum van dat jaar niet is ingevoerd en wel uitmaakt.

**Lezingen.**
1. *Maanden en dagen (lid 2 en 4).* De duur telt in maanden vanaf de eerste dag. Van een aangebroken maand telt het deel in kalenderdagen: 10 dagen van een maand van 31 dagen is tien eenendertigste. Elke maand is een twaalfde van een jaar. Andere lezing: dagen als deel van het jaar. De nadere regels staan in een algemene maatregel van bestuur die niet in Lean staat.
2. *Samengeteld (lid 4 onder b).* De tussenpozen tellen niet mee: alleen de overeenkomsten worden samengeteld. Art. 7:668a lid 1 zegt er uitdrukkelijk bij "met inbegrip van deze tussenpozen", en dit lid niet. Overeenkomsten die op elkaar aansluiten, vormen één tijdvak. Ging de latere al in terwijl de eerdere nog liep, dan tellen beide mee en een dag die onder allebei valt één keer: anders zou wie een dag te vroeg begint, al zijn jaren verliezen. Voor de ketenregeling telt zo'n eerdere overeenkomst niet als opgevolgd (`OntslagBegrippen.lean`). Andere lezing: de tussenpozen tellen mee, of een overlappende overeenkomst telt niet mee.
3. *Weinig uren (lid 4 onder a).* Per maand van het dienstverband. In de maand waarin de werknemer achttien wordt, gaat het alleen om de dagen ervoor. Andere lezing: die hele maand telt mee, of juist niet.
4. *Weinig uren aan het einde (lid 7 onder a).* Het gemiddelde over de hele overeenkomst die eindigt. Andere lezing: over de laatste maanden.
5. *Het maximum (lid 2).* Het hoogste van het vaste bedrag en twaalf maandlonen. Het geldt voor de samengetelde duur, voordat lid 5 iets aftrekt.
6. *Het bedrag wijzigen (lid 3).* Gerekend vanaf het bedrag dat in de wet staat, dus het afgeronde bedrag. Precies tussen twee duizendtallen gaat het omhoog; de wet zegt daar niets over. Een overeenkomst die op 31 december eindigt, eindigt voor de wijziging, ook als zij "niet wordt voortgezet". Andere lezing: niet voortzetten gebeurt pas op 1 januari. Omdat het bedrag "telkens met ingang van 1 januari" wijzigt, hoort elk bedrag bij één kalenderjaar. Dat van een ander jaar dan 2026 is invoer; zolang het ontbreekt en het ertoe doet, is de uitkomst `none`.
7. *Eerder betaald (lid 5 onder a).* Is bij een eerder einde iets betaald, dan gaat eraf wat toen verschuldigd was: het bedrag van lid 2 na de aftrek van lid 5 van toen, maar voor de kosten van lid 6. Zo telt elk jaar één keer. Was er niets verschuldigd, dan gaat er niets af, ook niet na een vrijwillige betaling. Dat is zo als het eerdere contract aansluitend werd voortgezet, en als een cao de vergoeding verving: dan gaat alleen de waarde van de voorziening eraf (onder b). Andere lezing: ook bij een tweede aftrek telt het hele bedrag van lid 2, en dan zou het eerste deel dubbel worden afgetrokken.
8. *De opvolgende overeenkomst (lid 1 onder a, 3°).* Met dezelfde werkgever, uiterlijk gesloten op de laatste dag. Een overeenkomst voor onbepaalde tijd kan altijd tussentijds worden opgezegd. Sluit zij direct aan, of ging zij al eerder in en loopt zij door, dan is er voortgezet en maakt het niet uit of zij opzegbaar is. Bij een eerder einde telt ook de overeenkomst die daarna in `eerdere` of `laatste` staat. Dit beletsel staat niet bij onder b, 3°.
9. *Wederzijds goedvinden.* Dat staat niet in lid 1 en geeft dus geen recht, ook niet als art. 7:665 het initiatief bij de werkgever legt of als de werkgever ernstig verwijtbaar handelde.
10. *Overgang van een onderneming.* Wie om een reden van art. 7:665 zelf opstapt, valt onder lid 1 onder a. Onder b blijft gelden wie echt het initiatief nam.
11. *Een andere leeftijd (lid 7 onder b).* Geldt er een andere leeftijd volgens de wet of een afspraak, dan telt die en niet de AOW-leeftijd. Op de dag waarop hij de leeftijd bereikt, heeft hij haar bereikt.
12. *Toekennen door de rechter (lid 8).* Alleen tegen onderdeel c, en nooit meer dan het bedrag van lid 2 na lid 5.
13. *De billijke vergoeding (lid 9).* Onderdeel a vraagt dat er recht is op de transitievergoeding, onderdeel b dat alleen lid 7 onder a dat recht wegneemt. Wie om een andere reden geen recht heeft, zoals de AOW-leeftijd, valt buiten dit lid. Hetzelfde geldt voor wie behalve onderdeel a ook onderdeel b of c tegen zich heeft. Andere lezing: dan kan de vergoeding er zonder transitievergoeding komen.
14. *Tijdens de arbeidsovereenkomst gemaakt (lid 6 onder b).* Tijdens de overeenkomst die eindigt. Andere lezing: ook tijdens de eerdere overeenkomsten die zijn samengeteld.
15. *Einde van rechtswege (lid 1 onder a en b, 3°, en lid 9).* De afgesproken tijd van een overeenkomst voor bepaalde tijd is verstreken en er was geen opzegging nodig (art. 7:667, `Eindegeval.vanRechtswege`). Een overeenkomst voor onbepaalde tijd die door een beding eindigt, valt hier niet onder. Andere lezing: wel, want ook dat is een einde van rechtswege.
16. *De helft (7:671b lid 8 en 7:682 lid 7).* De helft van het bedrag van lid 2, zonder de aftrek van lid 5 en 6, en ook als er volgens lid 7 geen recht is, zoals na de AOW-leeftijd: die artikelen noemen alleen lid 2. Andere lezing: zonder recht op de transitievergoeding is ook de helft nul. Ontbreekt het maximum en doet het ertoe, dan is het bedrag van lid 2 toch minstens twaalf maandlonen, en de helft dus minstens zes.
17. *Proeftijd.* Zegt de werkgever op in de proeftijd, dan is de vergoeding gewoon verschuldigd: lid 1 noemt elke opzegging door de werkgever, en lid 7 maakt geen uitzondering.
18. *Stilzwijgend voortgezet (art. 7:668 lid 4 en 5).* De voortzetting is dezelfde overeenkomst, zoals in lezing 14 van `EindeVanRechtswege.lean`. De duur, de arbeidsomvang van lid 7 onder a en de tijd van lid 6 onder b tellen dus vanaf de eerste dag van de overeenkomst die partijen sloten (`Transitiedeel.geheel`). Staat die ook bij de eerdere overeenkomsten, dan telt zij één keer. Of zij een eerder contract opvolgde, hangt af van wat partijen toen sloten (`Transitiedeel.zoalsGesloten`): dat zij later tussentijds opzegbaar of vast werd, telt daarvoor niet. Andere lezing: de voortzetting is een nieuwe overeenkomst, die met de vorige wordt samengeteld.

**Invoer.** Het loon per maand en de voorwaarden voor het aftrekken van kosten: de algemene maatregelen van bestuur van lid 2, 6 en 10 staan niet in Lean. Het maximum voor een ander jaar dan 2026 (`maxima`). Of er ernstig verwijtbaar is gehandeld en of niet toekennen onaanvaardbaar is.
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

/-- De som; onbekend zodra een van de bedragen onbekend is. -/
def Bedragbreuk.som (l : List (Option Bedragbreuk)) : Option Bedragbreuk := l.foldl (fun s x => s.bind fun a => x.map fun b => Bedragbreuk.plus a b) (some (0, 1))

/-- **Vereenvoudigen verandert de waarde niet.** -/
theorem Bedragbreuk.vereenvoudigd_gelijk (n d : Nat) (h : 0 < d) : (Bedragbreuk.vereenvoudigd (n, d)).1 * d = n * (Bedragbreuk.vereenvoudigd (n, d)).2 := by
  simp only [Bedragbreuk.vereenvoudigd]
  refine Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right n h) ?_
  rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left n d), Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right n d)]

/-- **Een derde en een zesde is een half**, een half min een derde een zesde, en minder dan niets bestaat niet. -/
theorem Bedragbreuk.rekenen : Bedragbreuk.plus (1, 3) (1, 6) = (1, 2) ∧ Bedragbreuk.zonder (1, 2) (1, 3) = (1, 6) ∧ Bedragbreuk.zonder (1, 3) (1, 2) = (0, 1) ∧ Bedragbreuk.laagste (1, 3) (1, 2) = (1, 3) ∧ Bedragbreuk.laagste (1, 2) (1, 3) = (1, 3) ∧
    Bedragbreuk.som [some (1, 3), some (1, 6)] = some (1, 2) ∧ Bedragbreuk.som [some (1, 3), none] = none ∧ Bedragbreuk.som [] = some (0, 1) := by decide

/-! ## Het einde van een overeenkomst (art. 7:673 lid 1) -/

/-- Eén arbeidsovereenkomst en hoe zij eindigde, met wat art. 7:673 daarover wil weten. -/
@[artikel "7:673" 1, artikel "7:673" 2, artikel "7:673" 5, artikel "7:673" 7, artikel "7:673" 8, artikel "7:673" 9]
structure Transitiedeel where
  dienst : Arbeidscontract
  wijze : Arbeidseindewijze := .opgezegd
  /-- Door wie is opgezegd, op wiens verzoek is ontbonden, of op wiens initiatief niet is voortgezet. -/
  initiatief : Arbeidspartij := .werkgever
  /-- Art. 7:665: de overgang van de onderneming, of hij op een zeeschip werkt, en wat de overgang met de arbeidsvoorwaarden deed. -/
  overgang : Option (Bedrijfsovergang × Bool × Overgangsnadeel) := none
  /-- Lid 1 onder a, 3°: de arbeidsovereenkomst die op deze volgt, als die al is gesloten. -/
  opvolgend : Option Arbeidscontract := none
  /-- Lid 1 en 9, "einde van rechtswege": of volgens art. 7:667 lid 2 opzegging nodig was. -/
  vereiste : Opzegvereiste := {}
  /-- En art. 7:667 lid 4: eerdere overeenkomsten voor onbepaalde tijd, en hoe zij eindigden. -/
  naVast : List (Arbeidscontract × OnbepaaldEinde) := []
  /-- En is `dienst` een voortzetting volgens art. 7:668 lid 4 of 5: de overeenkomst die partijen eerst sloten. -/
  oorsprong : Option Arbeidscontract := none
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

/-- De hele overeenkomst: na een voortzetting volgens art. 7:668 lid 4 of 5 loopt zij vanaf de eerste dag van de overeenkomst die partijen sloten (lezing 18). -/
@[artikel "7:673" 4, artikel "7:673" 6, artikel "7:668" 4]
def Transitiedeel.geheel (d : Transitiedeel) : Arbeidscontract := { d.dienst with ingang := d.oorsprong.elim d.dienst.ingang fun o => min o.ingang d.dienst.ingang }

/-- De overeenkomst zoals partijen haar sloten: met de duur en de opzegbaarheid van toen, maar met de laatste dag waarop zij na elke voortzetting echt eindigde (lezing 18). Is dat einde nog niet bekend, dan blijft het onbekend: de afgesproken dag van toen is al voorbij. -/
@[artikel "7:673" 1, artikel "7:668" 4]
def Transitiedeel.zoalsGesloten (d : Transitiedeel) : Arbeidscontract := match d.oorsprong with
  | none => d.dienst
  | some o => match d.dienst.laatsteDag with
    | some e => { o with andersGeeindigd := some e }
    | none => { o with duur := if o.bepaaldeTijd then .nietKalender false none else .onbepaald, andersGeeindigd := none }

/-- Zijn dit twee delen van dezelfde overeenkomst? Dan hebben zij dezelfde oorsprong, of is het ene zelf de oorsprong van het andere. Die is te herkennen aan de werkgever, de eerste en de laatste dag. -/
@[artikel "7:673" 1, artikel "7:668" 4]
def Transitiedeel.zelfdeOvereenkomst (d e : Transitiedeel) : Bool :=
  let a := d.oorsprong.getD d.dienst; let b := e.oorsprong.getD e.dienst
  a.ingang == b.ingang && a.laatsteDag == b.laatsteDag && a.werkgever == b.werkgever

/-- Art. 7:665 met 7:673: van wie het initiatief uitging. -/
@[artikel "7:673" 1, artikel "7:665"]
def Transitiedeel.geldendInitiatief (d : Transitiedeel) : Arbeidspartij := match d.overgang with
  | none => d.initiatief
  | some (o, schip, n) => art7_665_initiatief o schip n { wijze := d.wijze, initiatief := d.initiatief, duur := if d.dienst.bepaaldeTijd then .bepaald else .onbepaald }

/-- Art. 7:673 lid 1 onder a en b, 3°: is zij "na een einde van rechtswege" niet doorgegaan? De afgesproken tijd is dan verstreken en opzegging was niet nodig (art. 7:667). `andere`: alle overeenkomsten van de werknemer. -/
@[artikel "7:673" 1, artikel "7:673" 9, artikel "7:667" 1]
def Transitiedeel.vanRechtswege (d : Transitiedeel) (andere : List Arbeidscontract) (opvolgers : List (Nat × Nat)) : Bool :=
  (Eindegeval.vanRechtswege { dienst := d.dienst, vereiste := d.vereiste, eerder := d.naVast, andere := andere, opvolgers := opvolgers, oorsprong := d.oorsprong }).isSome

/-- Art. 7:673 lid 1 onder a en b, 3°: is zij "aansluitend voortgezet"? Dan gaat een latere overeenkomst met dezelfde werkgever in op de dag na de laatste dag of eerder, en loopt zij door na die dag. -/
@[artikel "7:673" 1]
def Transitiedeel.aansluitendVoortgezet (d : Transitiedeel) (andere : List Arbeidscontract) : Bool :=
  (d.opvolgend.toList ++ andere).any fun o => o.werkgever == d.dienst.werkgever && decide (d.geheel.ingang < o.ingang) && d.dienst.laatsteDag.any fun e => decide (o.ingang ≤ e + 1) && o.laatsteDag.all (e < ·)

/-- Art. 7:673 lid 1 onder a, 3°: is "voor het eindigen van de arbeidsovereenkomst" een opvolgende overeenkomst aangegaan, "die tussentijds kan worden opgezegd en ingaat na een tussenpoos van ten hoogste zes maanden"? -/
@[artikel "7:673" 1]
def Transitiedeel.opvolgingGesloten (d : Transitiedeel) (andere : List Arbeidscontract) : Bool :=
  (d.opvolgend.toList ++ andere).any fun o => d.dienst.laatsteDag.any (o.aangegaan ≤ ·) && o.tussentijdsOpzegbaar && ({} : Opvolgmaat).volgtOp d.dienst o

/-- Art. 7:673 lid 1 onder a: eindigde zij door opzegging of op verzoek van de werkgever, of zette hij haar niet voort? -/
@[artikel "7:673" 1]
def Transitiedeel.onderA (d : Transitiedeel) (andere : List Arbeidscontract) (opvolgers : List (Nat × Nat)) : Bool := d.geldendInitiatief == .werkgever && match d.wijze with
  | .opgezegd | .ontbonden => true
  | .nietVoortgezet => d.vanRechtswege andere opvolgers && !d.aansluitendVoortgezet andere && !d.opvolgingGesloten andere
  | .wederzijdsGoedvinden => false

/-- Art. 7:673 lid 1 onder b: nam de werknemer het initiatief "als gevolg van ernstig verwijtbaar handelen of nalaten van de werkgever"? -/
@[artikel "7:673" 1]
def Transitiedeel.onderB (d : Transitiedeel) (andere : List Arbeidscontract) (opvolgers : List (Nat × Nat)) : Bool := d.verwijtWerkgever && d.initiatief == .werknemer && match d.wijze with
  | .opgezegd | .ontbonden => true
  | .nietVoortgezet => d.vanRechtswege andere opvolgers && !d.aansluitendVoortgezet andere
  | .wederzijdsGoedvinden => false

/-- Art. 7:673 lid 1: is dit een einde dat recht geeft op een transitievergoeding? Lid 7 maakt daar uitzonderingen op. `andere`: alle overeenkomsten van de werknemer; `opvolgers`: werkgevers die elkaars opvolger zijn. -/
@[artikel "7:673" 1]
def Transitiedeel.lid1 (d : Transitiedeel) (andere : List Arbeidscontract := []) (opvolgers : List (Nat × Nat) := []) : Bool := d.dienst.laatsteDag.isSome && (d.onderA andere opvolgers || d.onderB andere opvolgers)

/-- Een vast contract van 1 juli 2016 tot en met 30 juni 2026 met een maandloon van € 3.600. Elke maand dienst geeft € 100. -/
def voorbeeldTransitiedeel : Transitiedeel := { dienst := { ingang := Datum.nr ⟨2016, 7, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 6, 30⟩) }, maandloon := 360000 }

/-- Een jaarcontract tot en met 30 juni 2026 dat niet is voortgezet. -/
def voorbeeldJaarNietVoortgezet : Transitiedeel := { dienst := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩) }, wijze := .nietVoortgezet, maandloon := 360000 }

/-- **Wie wordt ontslagen, krijgt een vergoeding; wie zelf vertrekt alleen als de werkgever zich ernstig misdroeg.** Dat is hetzelfde bij opzeggen, ontbinden en niet voortzetten. Zolang de overeenkomst loopt, is er niets. -/
theorem art7_673_lid1_wie (w : Arbeidseindewijze) (h : w ≠ .wederzijdsGoedvinden) (b : Bool) : let d := { voorbeeldJaarNietVoortgezet with wijze := w, verwijtWerkgever := b }
    d.lid1 = true ∧ { d with initiatief := .werknemer }.lid1 = b ∧ { d with dienst := { ingang := 1 } }.lid1 = false := by
  cases w <;> cases b <;> first | exact absurd rfl h | decide +kernel

/-- **Gaan partijen samen uit elkaar, dan is er geen wettelijke vergoeding**, wat er verder ook is gebeurd. Daarom moet de werknemer er zelf over onderhandelen. -/
theorem art7_673_lid1_goedvinden (d : Transitiedeel) (h : d.wijze = .wederzijdsGoedvinden) (l : List Arbeidscontract) (o : List (Nat × Nat)) : d.lid1 l o = false := by
  simp [Transitiedeel.lid1, Transitiedeel.onderA, Transitiedeel.onderB, h]

/-- **Met een nieuw contract op zak, ten hoogste zes maanden later, is er geen vergoeding**, als dat contract tussentijds kan worden opgezegd. Kan dat niet, begint het een dag te laat, is het pas na het einde gesloten of is het van een andere werkgever, dan is er wel een vergoeding. -/
theorem art7_673_lid1_a_opvolgend : let eind := Datum.nr ⟨2026, 6, 30⟩; let met (o : Arbeidscontract) := { voorbeeldJaarNietVoortgezet with opvolgend := some o }.lid1
    let o : Arbeidscontract := { ingang := Datum.nr ⟨2027, 1, 1⟩, aangegaan := eind, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩), tussentijds := [.werkgever, .werknemer] }
    met o = false ∧ met { o with ingang := Datum.nr ⟨2027, 1, 2⟩ } = true ∧ met { o with aangegaan := eind + 1 } = true ∧ met { o with tussentijds := [] } = true ∧ met { o with tussentijds := [.werkgever] } = true ∧ met { o with werkgever := 1 } = true ∧
    met { o with duur := .onbepaald, tussentijds := [] } = false ∧ met { o with ingang := eind + 1, tussentijds := [] } = false ∧ met { o with ingang := eind + 1, aangegaan := eind + 1, tussentijds := [], werkgever := 1 } = true := by decide +kernel

/-- **Bij een werknemer die weggaat om wat de werkgever deed, maakt een nieuw contract voor later niet uit.** Alleen wie direct doorwerkt, krijgt niets. -/
theorem art7_673_lid1_b_opvolgend : let eind := Datum.nr ⟨2026, 6, 30⟩; let d (i : Dag) := { voorbeeldJaarNietVoortgezet with initiatief := .werknemer, verwijtWerkgever := true, opvolgend := some { ingang := i, aangegaan := eind } }
    (d (eind + 31)).lid1 = true ∧ (d (eind + 31)).onderA [] [] = false ∧ { d (eind + 31) with initiatief := .werkgever }.lid1 = false ∧ (d (eind + 1)).lid1 = false := by decide +kernel

/-- **Wie opstapt omdat de nieuwe eigenaar de voorwaarden flink verslechtert, krijgt de vergoeding ook** (art. 7:665). Spreekt hij het einde samen met de werkgever af, dan niet. Op een overgang uit een faillissement is art. 7:665 niet van toepassing. -/
theorem art7_673_lid1_en_7_665 : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 3, 1⟩ }; let d (o : Bedrijfsovergang) (w : Arbeidseindewijze) (n : Overgangsnadeel) := { voorbeeldTransitiedeel with wijze := w, initiatief := .werknemer, overgang := some (o, false, n) }.lid1
    d o .opgezegd {} = true ∧ d o .ontbonden {} = true ∧ d o .wederzijdsGoedvinden {} = false ∧ d o .opgezegd { omDieReden := false } = false ∧ d { o with insolventie := .faillissement (Datum.nr ⟨2026, 2, 1⟩) true } .opgezegd {} = false ∧
    { voorbeeldJaarNietVoortgezet with initiatief := .werknemer, overgang := some (o, false, {}) }.lid1 = true ∧ { voorbeeldTransitiedeel with wijze := .nietVoortgezet, initiatief := .werknemer, overgang := some (o, false, {}) }.lid1 = false := by decide +kernel

/-- **Wie al met het nieuwe contract begint terwijl het oude nog loopt, is ook voortgezet**, en krijgt dus niets. Loopt dat andere contract niet door na het einde, was het er al eerder, of is het van een ander bedrijf, dan is er niet voortgezet. -/
theorem art7_673_lid1_overlap : let eind := Datum.nr ⟨2026, 6, 30⟩; let met (o : Arbeidscontract) := { voorbeeldJaarNietVoortgezet with opvolgend := some o }.lid1; let o : Arbeidscontract := { ingang := eind, duur := .totEnMet (eind + 365) }
    met o = false ∧ met { o with ingang := eind - 30 } = false ∧ met { o with ingang := eind + 1 } = false ∧ met { o with ingang := eind + 2 } = true ∧ met { o with ingang := eind - 30, duur := .totEnMet eind } = true ∧
    met { o with ingang := eind - 30, duur := .totEnMet (eind + 1) } = false ∧ met { o with ingang := Datum.nr ⟨2025, 7, 1⟩ } = true ∧ met { o with werkgever := 1 } = true := by decide +kernel

/-- **Alleen een tijdelijk contract waarvan de tijd om is, kan "niet voortgezet" zijn.** Een vast contract dat op een andere manier eindigde, geeft langs deze weg niets, ook niet bij een ernstig verwijt aan de werkgever. Hetzelfde geldt voor een tijdelijk contract dat eerder stopte of dat moest worden opgezegd, zoals na een vast contract dat met wederzijds goedvinden eindigde (art. 7:667 lid 4). -/
theorem art7_673_lid1_vanRechtswege : let d := voorbeeldJaarNietVoortgezet; let vast : Arbeidscontract := { ingang := Datum.nr ⟨2016, 7, 1⟩, andersGeeindigd := some (Datum.nr ⟨2025, 6, 30⟩) }; let boos (d : Transitiedeel) := { d with initiatief := .werknemer, verwijtWerkgever := true }
    d.lid1 = true ∧ (boos d).lid1 = true ∧ { voorbeeldTransitiedeel with wijze := .nietVoortgezet }.lid1 = false ∧ (boos { voorbeeldTransitiedeel with wijze := .nietVoortgezet }).lid1 = false ∧
    { d with dienst := { d.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 3, 31⟩) } }.lid1 = false ∧ { d with vereiste := { schriftelijkBepaald := true } }.lid1 = false ∧
    { d with naVast := [(vast, .wederzijdsGoedvinden)] }.lid1 = false ∧ { d with naVast := [(vast, .ontbonden)] }.lid1 = true ∧
    { d with naVast := [({ vast with werkgever := 1 }, .wederzijdsGoedvinden)] }.lid1 [] [(0, 1)] = false ∧ { d with naVast := [({ vast with werkgever := 1 }, .wederzijdsGoedvinden)] }.lid1 = true := by decide +kernel

/-- **Stilzwijgend doorgaan kost de werknemer de bescherming van zijn vaste contract niet.** Na een vast contract dat met wederzijds goedvinden eindigde, kwam een jaarcontract, en dat liep een jaar door. Ook het tweede jaar eindigt dan niet van rechtswege (art. 7:667 lid 4), zodat er geen vergoeding wegens niet voortzetten is: er loopt nog een overeenkomst. Was het tweede jaar een nieuw contract, dan wel. -/
theorem art7_673_lid1_naVoortzetting : let vast : Arbeidscontract := { ingang := Datum.nr ⟨2016, 7, 1⟩, andersGeeindigd := some (Datum.nr ⟨2024, 6, 30⟩) }; let eerst : Arbeidscontract := { ingang := Datum.nr ⟨2024, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 6, 30⟩) }
    let d := { voorbeeldJaarNietVoortgezet with naVast := [(vast, .wederzijdsGoedvinden)] }
    d.lid1 = true ∧ { d with oorsprong := some eerst }.lid1 = false ∧ { d with oorsprong := some eerst, naVast := [(vast, .ontbonden)] }.lid1 = true := by decide +kernel

/-! ## De werknemer en zijn overeenkomsten -/

/-- Het bedrag van art. 7:673 lid 2, derde zin, en het kalenderjaar waarvoor het geldt: € 106.000 is op 1 januari 2027 ingegaan (Stcrt. 2026, 44362, art. II onder C). -/
@[artikel "7:673" 2, artikel "7:673" 3]
def transitiemaximumInTekst : Nat × Nat := (2027, 10600000)

/-- Art. 7:673 lid 3: de bekende maxima. Een gewijzigd bedrag geldt "uitsluitend (…) indien de arbeidsovereenkomst op of na de datum van de wijziging eindigt of niet wordt voortgezet", dus wie in 2026 uit dienst ging, houdt € 102.000 (Stcrt. 2025, 43567). -/
@[artikel "7:673" 2, artikel "7:673" 3]
def transitiemaxima : List (Nat × Nat) := [(2026, 10200000), transitiemaximumInTekst]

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
  /-- De eerdere arbeidsovereenkomsten, op volgorde van ingang. Is een overeenkomst vaker dan een keer stilzwijgend voortgezet en staat een eerder deel hier apart, zet dan ook elk deel daartussen erbij. -/
  eerdere : List Transitiedeel := []
  geboren : Datum
  /-- De dag waarop hij de AOW-leeftijd bereikt; `none`: voorlopig niet. -/
  aow : Option Dag := none
  /-- De arbeid die hij onder deze overeenkomsten verrichtte. Alleen de dagen voor zijn achttiende verjaardag doen ertoe. -/
  beurten : List Arbeidsbeurt := []
  /-- Lid 4 onder b, tweede zin: werkgevers die "redelijkerwijze geacht moeten worden elkaars opvolger te zijn". -/
  opvolgers : List (Nat × Nat) := []
  /-- Lid 3: het maximumbedrag van elk kalenderjaar dat bekend is. -/
  maxima : List (Nat × Nat) := transitiemaxima
  kosten : List Transitiekosten := []
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Transitiegeval omdat "art. 7:673 lid 7 onder b: de pensioengerechtigde leeftijd"

/-- Alle overeenkomsten van de werknemer, zoals zij tellen voor de vraag of `d` is voortgezet of opgevolgd. Een stilzwijgend voortgezette overeenkomst telt zoals zij was gesloten (lezing 18). Alleen als `d` zelf een eerder deel van diezelfde overeenkomst is, telt het latere deel apart: dat zette `d` voort. -/
@[artikel "7:673" 1, artikel "7:673" 5, artikel "7:668" 4]
def Transitiegeval.dienstenVoor (g : Transitiegeval) (d : Transitiedeel) : List Arbeidscontract :=
  (g.eerdere ++ [g.laatste]).map fun e => if d.zelfdeOvereenkomst e then e.dienst else e.zoalsGesloten

/-- Een volwassen werknemer bij wie alleen dit contract telt. -/
def voorbeeldTransitie (d : Transitiedeel) : Transitiegeval := { laatste := d, geboren := ⟨1980, 5, 1⟩ }

/-! ## De duur (art. 7:673 lid 4) -/

/-- Zet tijdvakken op volgorde van de eerste dag. -/
@[artikel "7:673" 4]
def tijdvakkenOpVolgorde (l : List (Dag × Dag)) : List (Dag × Dag) := l.foldr (fun t rij => rij.takeWhile (·.1 < t.1) ++ t :: rij.dropWhile (·.1 < t.1)) []

/-- Voeg tijdvakken die aansluiten of overlappen samen. De volgorde van de invoer maakt niet uit. -/
@[artikel "7:673" 4]
def aaneengeslotenTijdvakken (l : List (Dag × Dag)) : List (Dag × Dag) := ((tijdvakkenOpVolgorde l).foldl (fun (rij : List (Dag × Dag)) (a, b) => match rij with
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
def Transitiegeval.duurVan (g : Transitiegeval) (reeks : List Arbeidscontract) : Bedragbreuk :=
  ((aaneengeslotenTijdvakken (reeks.filterMap fun d => d.laatsteDag.map (d.ingang, ·))).map g.maandenIn).foldl Bedragbreuk.plus (0, 1)

/-! ## Het bedrag (art. 7:673 lid 2 en 3) -/

/-- Art. 7:673 lid 2 en 3: het vaste maximum voor een overeenkomst die op dag `einde` eindigt of niet wordt voortgezet. Het geldt van 1 januari tot en met 31 december; `none`: het bedrag van dat jaar is niet bekend. -/
@[artikel "7:673" 2, artikel "7:673" 3]
def transitiemaximumOp (maxima : List (Nat × Nat)) (einde : Dag) : Option Nat := (maxima.find? (·.1 == Kalender.jaarVan einde)).map (·.2)

/-- Art. 7:673 lid 3: het nieuwe bedrag per 1 januari. `index`: de geraamde contractlonen in tienduizendsten van die van het jaar ervoor. Afgerond "op het naaste veelvoud van € 1.000". -/
@[artikel "7:673" 3]
def gewijzigdTransitiemaximum (bedrag index : Nat) : Nat := (2 * bedrag * index + 1000000000) / 2000000000 * 100000

/-- Art. 7:673 lid 2: een derde maandloon per jaar, dus een zesendertigste per maand, met ten hoogste het vaste bedrag of het loon over twaalf maanden "indien dat loon hoger is". Tot en met twaalf maandlonen doet het vaste bedrag er niet toe; daarboven is de uitkomst onbekend als het ontbreekt. -/
@[artikel "7:673" 2]
def transitiebedrag (maandloon : Nat) (maanden : Bedragbreuk) (maximum : Option Nat) : Option Bedragbreuk :=
  let b := Bedragbreuk.vereenvoudigd (maandloon * maanden.1, 36 * maanden.2)
  if b.1 ≤ 12 * maandloon * b.2 then some b else maximum.map fun m => Bedragbreuk.laagste b (max m (12 * maandloon), 1)

/-! ## Wanneer niets verschuldigd is (art. 7:673 lid 7 en 8) -/

/-- Art. 7:673 lid 7 onder a: eindigde zij voor de dag waarop hij achttien werd, met gemiddeld ten hoogste twaalf uur per week? -/
@[artikel "7:673" 7]
def Transitiegeval.lid7a (g : Transitiegeval) (d : Transitiedeel) : Bool := d.dienst.laatsteDag.any fun e => decide (e < dagAchttien g.geboren) && (g.omvang d.geheel.ingang e).hoogstensTwaalfUur

/-- Art. 7:673 lid 7 onder b: eindigde zij "in verband met of na het bereiken van" de leeftijd? -/
@[artikel "7:673" 7]
def Transitiegeval.lid7b (g : Transitiegeval) (d : Transitiedeel) : Bool := d.wegensLeeftijd || (d.andereLeeftijd <|> g.aow).any fun l => d.dienst.laatsteDag.any (l ≤ ·)

/-- Art. 7:673 lid 7 onder c met lid 8: staat zijn eigen ernstig verwijtbaar gedrag in de weg? Niet als de kantonrechter toch iets toekende. -/
@[artikel "7:673" 7, artikel "7:673" 8]
def Transitiedeel.lid7c (d : Transitiedeel) : Bool := d.verwijtWerknemer && !(d.onaanvaardbaar && decide (0 < d.toegekend))

/-- Art. 7:673 lid 1, 7 en 8: heeft de werknemer bij dit einde recht op een transitievergoeding? Ging het om zijn eigen ernstig verwijtbaar gedrag, dan alleen als de rechter iets toekent. -/
@[artikel "7:673" 1, artikel "7:673" 7, artikel "7:673" 8]
def Transitiegeval.rechtBij (g : Transitiegeval) (d : Transitiedeel) : Bool :=
  d.lid1 (g.dienstenVoor d) g.opvolgers && !g.lid7a d && !g.lid7b d && !d.lid7c

/-! ## Wat eerder is betaald (art. 7:673 lid 4 en 5) -/

/-- Een einde met wat toen verschuldigd was, voor aftrek van kosten. -/
abbrev Transitiepost := Transitiedeel × Option Bedragbreuk

/-- Ging `later` in terwijl `eerder` nog liep, bij dezelfde of een opvolgende werkgever, en liep zij minstens even lang door? -/
@[artikel "7:673" 4]
def Opvolgmaat.looptOver (m : Opvolgmaat) (eerder later : Arbeidscontract) : Bool := m.verwant eerder.werkgever later.werkgever &&
  eerder.laatsteDag.any fun e => decide (eerder.ingang ≤ later.ingang) && decide (later.ingang ≤ e) && later.laatsteDag.all (e ≤ ·)

/-- **De eerste overeenkomst loopt van dag 10 tot en met 20; een latere loopt eroverheen als zij op een van die dagen ingaat en niet eerder stopt.** Ook als beide op dezelfde dag ingaan of stoppen, en als het einde van de latere nog niet bekend is. Heeft de eerste zelf geen einde, dan is er niets om over te lopen. -/
theorem Opvolgmaat.looptOver_grenzen : let d (i t : Dag) : Arbeidscontract := { ingang := i, duur := .totEnMet t }; let o (i t : Dag) := ({} : Opvolgmaat).looptOver (d 10 20) (d i t)
    o 10 25 = true ∧ o 9 25 = false ∧ o 20 25 = true ∧ o 21 25 = false ∧ o 15 20 = true ∧ o 15 19 = false ∧ ({} : Opvolgmaat).looptOver (d 10 20) { ingang := 15 } = true ∧
    ({} : Opvolgmaat).looptOver { ingang := 10 } (d 15 25) = false ∧ ({} : Opvolgmaat).looptOver (d 10 20) { d 15 25 with werkgever := 1 } = false := by decide

/-- De overeenkomsten die met `laatste` eindigen en worden samengeteld: zij volgden elkaar op (`Opvolgmaat.volgtOp`) of liepen in elkaar over (lezing 2). -/
@[artikel "7:673" 4]
def Opvolgmaat.samengeteld {α : Type} (m : Opvolgmaat) (dienst : α → Arbeidscontract) (eerdere : List α) (laatste : α) : List α :=
  eerdere.foldr (fun v rij => if rij.any fun l => m.volgtOp (dienst v) (dienst l) || m.looptOver (dienst v) (dienst l) then v :: rij else rij) [laatste]

/-- **Zonder overlap is dit dezelfde reeks als bij de ketenregeling** (art. 7:668a): dezelfde zes maanden en dezelfde opvolgende werkgevers. -/
theorem Opvolgmaat.samengeteld_zonderOverlap {α : Type} (m : Opvolgmaat) (dienst : α → Arbeidscontract) (eerdere : List α) (laatste : α)
    (h : (eerdere ++ [laatste]).Pairwise fun v l => m.looptOver (dienst v) (dienst l) = false) : m.samengeteld dienst eerdere laatste = m.reeks dienst eerdere laatste := by
  suffices hs : m.samengeteld dienst eerdere laatste = m.reeks dienst eerdere laatste ∧ ∀ x ∈ m.reeks dienst eerdere laatste, x ∈ eerdere ++ [laatste] from hs.1
  induction eerdere with
  | nil => exact ⟨rfl, fun x hx => hx⟩
  | cons v rest ih =>
    rw [List.cons_append, List.pairwise_cons] at h
    obtain ⟨e, sub⟩ := ih h.2
    have gelijk : (m.reeks dienst rest laatste).any (fun l => m.volgtOp (dienst v) (dienst l) || m.looptOver (dienst v) (dienst l)) = (m.reeks dienst rest laatste).any fun l => m.volgtOp (dienst v) (dienst l) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨l, hl, hv⟩
        exact ⟨l, hl, by simpa [h.1 l (sub l hl)] using hv⟩
      · rintro ⟨l, hl, hv⟩
        exact ⟨l, hl, by simp [hv]⟩
    have s1 : m.samengeteld dienst (v :: rest) laatste = if (m.samengeteld dienst rest laatste).any fun l => m.volgtOp (dienst v) (dienst l) || m.looptOver (dienst v) (dienst l) then v :: m.samengeteld dienst rest laatste else m.samengeteld dienst rest laatste := rfl
    have s2 : m.reeks dienst (v :: rest) laatste = if (m.reeks dienst rest laatste).any fun l => m.volgtOp (dienst v) (dienst l) then v :: m.reeks dienst rest laatste else m.reeks dienst rest laatste := rfl
    rw [s1, s2, e, gelijk]
    refine ⟨rfl, fun x hx => ?_⟩
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (sub x hx)
    · exact List.mem_cons_of_mem _ (sub x hx)

/-- Art. 7:673 lid 4 onder b: de posten die met `d` worden samengeteld, `d` zelf als laatste. -/
@[artikel "7:673" 4]
def Transitiegeval.reeks (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : List Transitiepost :=
  ({ opvolgers := g.opvolgers } : Opvolgmaat).samengeteld (·.1.geheel) eerder (d, some (0, 1))

/-- Art. 7:673 lid 5: wat wegens dit eerdere einde in mindering komt. b: de waarde van de voorziening die de vergoeding verving; er was dan geen transitievergoeding verschuldigd. a: is er betaald, dan wat toen verschuldigd was. -/
@[artikel "7:673" 5, artikel "7:673b" 1]
def Transitiepost.inMindering (p : Transitiepost) : Option Bedragbreuk := match p.1.voorziening with
  | some waarde => some (waarde, 1)
  | none => if p.1.betaald then p.2 else some (0, 1)

/-- Art. 7:673 lid 2 tot en met 4: het bedrag bij dit einde over alle samengetelde overeenkomsten, met het maximum van toen. -/
@[artikel "7:673" 2, artikel "7:673" 3, artikel "7:673" 4]
def Transitiegeval.lid2Bij (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : Option Bedragbreuk :=
  transitiebedrag d.maandloon (g.duurVan ((g.reeks eerder d).map (·.1.geheel))) (d.dienst.laatsteDag.bind (transitiemaximumOp g.maxima))

/-- Art. 7:673 lid 5: alles wat bij dit einde in mindering komt. -/
@[artikel "7:673" 5]
def Transitiegeval.aftrekBij (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : Option Bedragbreuk := Bedragbreuk.som ((g.reeks eerder d).dropLast.map (·.inMindering))

/-- Art. 7:673 lid 1 tot en met 5, 7 en 8: wat bij dit einde verschuldigd is, voor aftrek van kosten. Is het bedrag van lid 2 onbekend, dan is het minstens twaalf maandlonen; blijft wat de rechter toekende daaronder, dan staat de uitkomst toch vast. -/
@[artikel "7:673" 1, artikel "7:673" 5, artikel "7:673" 7, artikel "7:673" 8]
def Transitiegeval.bijEinde (g : Transitiegeval) (eerder : List Transitiepost) (d : Transitiedeel) : Option Bedragbreuk :=
  if g.rechtBij d then
    (g.aftrekBij eerder d).bind fun af => match g.lid2Bij eerder d with
      | some vol =>
        let rest := Bedragbreuk.zonder vol af
        some (if d.verwijtWerknemer then Bedragbreuk.laagste (d.toegekend, 1) rest else rest)
      | none =>
        let minstens := Bedragbreuk.zonder (12 * d.maandloon, 1) af
        if d.verwijtWerknemer && decide (d.toegekend * minstens.2 ≤ minstens.1) then some (d.toegekend, 1) else none
  else some (0, 1)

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
def Transitiegeval.duur (g : Transitiegeval) : Bedragbreuk := g.duurVan ((g.reeks g.posten g.laatste).map (·.1.geheel))

/-- "de transitievergoeding, bedoeld in artikel 673, lid 2": het bedrag van lid 2 tot en met 4, zonder aftrek. Art. 7:671b lid 8 en 7:682 lid 7 rekenen hiermee. -/
@[artikel "7:673" 2, artikel "7:671b" 8, artikel "7:682" 7]
def Transitiegeval.lid2Bedrag (g : Transitiegeval) : Option Bedragbreuk := g.lid2Bij g.posten g.laatste

/-- Wat verschuldigd is voor aftrek van de kosten van lid 6. -/
@[artikel "7:673" 1, artikel "7:673" 5, artikel "7:673e" 2]
def Transitiegeval.voorKosten (g : Transitiegeval) : Option Bedragbreuk := g.bijEinde g.posten g.laatste

/-- Wat voor aftrek van kosten in elk geval verschuldigd is: het bedrag zelf, of als dat onbekend is twaalf maandlonen (`transitiebedrag_ondergrens`) na de aftrek van lid 5. -/
@[artikel "7:673" 2, artikel "7:673" 5, artikel "7:673e" 2]
def Transitiegeval.voorKostenMinstens (g : Transitiegeval) : Bedragbreuk := g.voorKosten.getD ((g.aftrekBij g.posten g.laatste).elim (0, 1) (Bedragbreuk.zonder (12 * g.laatste.maandloon, 1)))

/-- Art. 7:673 lid 6: mogen deze kosten in mindering worden gebracht? -/
@[artikel "7:673" 6]
def Transitiegeval.kostenTellen (g : Transitiegeval) (k : Transitiekosten) : Bool := k.volgensVoorwaarden && match k.soort with
  | .maatregel wegensEinde tegenWerkloosheid => wegensEinde && tegenWerkloosheid
  | .inzetbaarheid op => g.laatste.geheel.loopt op
  | .ander => false

/-- Art. 7:673 lid 6: het bedrag aan kosten dat in mindering mag worden gebracht. -/
@[artikel "7:673" 6, artikel "7:673e" 2]
def Transitiegeval.aftrekbareKosten (g : Transitiegeval) : Nat := ((g.kosten.filter g.kostenTellen).map (·.bedrag)).sum

/-- **Art. 7:673**: de transitievergoeding die de werkgever aan het einde verschuldigd is. -/
@[artikel "7:673" 1, artikel "7:673" 6]
def Transitiegeval.verschuldigd (g : Transitiegeval) : Option Bedragbreuk := g.voorKosten.map fun b => Bedragbreuk.zonder b (g.aftrekbareKosten, 1)

/-! ## Stellingen over de hoogte -/

/-- **Een derde maandloon voor elk jaar**, en voor een deel van een jaar het evenredige deel: bij € 3.600 per maand is dat € 100 per maand dienst. Tien jaar geeft € 12.000, één dag drie euro en een derde in een maand van dertig dagen, en een half jaar en tien dagen van een maand van eenendertig dagen tien eenendertigste meer dan € 600. -/
theorem art7_673_lid2_duur : let v (tot : Datum) := (voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some tot.nr } })
    (voorbeeldTransitie voorbeeldTransitiedeel).duur = (120, 1) ∧ (voorbeeldTransitie voorbeeldTransitiedeel).verschuldigd = some (1200000, 1) ∧ (v ⟨2026, 12, 31⟩).verschuldigd = some (120000, 1) ∧ (v ⟨2026, 1, 1⟩).verschuldigd = some (10000, 31) ∧
    (v ⟨2026, 6, 30⟩).verschuldigd = some (60000, 1) ∧ (v ⟨2026, 7, 10⟩).duur = (6 * 31 + 10, 31) ∧ (v ⟨2026, 7, 10⟩).verschuldigd = some (60000 * 31 + 100000, 31) := by decide +kernel

/-- **Voor elke duur is het een derde van het loon maal het aantal jaren**, zolang het maximum niet is bereikt: driemaal de vergoeding is het loon maal de jaren. Tot en met 36 jaar is dat altijd zo, ook zonder het maximum te kennen. -/
theorem art7_673_lid2_jaren (loon jaren : Nat) (maximum : Option Nat) (h : jaren ≤ 36 ∨ ∃ m, maximum = some m ∧ loon * jaren ≤ 3 * m) :
    ∃ b, transitiebedrag loon (12 * jaren, 1) maximum = some b ∧ 3 * b.1 = loon * jaren * b.2 := by
  have v := Bedragbreuk.vereenvoudigd_gelijk (loon * (12 * jaren)) 36 (by decide)
  have e : loon * (12 * jaren) = 12 * (loon * jaren) := Nat.mul_left_comm ..
  simp only [transitiebedrag, Nat.mul_one]
  generalize Bedragbreuk.vereenvoudigd (loon * (12 * jaren), 36) = x at v ⊢
  have hk : 3 * x.1 = loon * jaren * x.2 := by
    rw [e, Nat.mul_assoc] at v
    omega
  by_cases hc : x.1 ≤ 12 * loon * x.2
  · exact ⟨x, by rw [ite_eq_left hc], hk⟩
  · rcases h with h | ⟨m, rfl, h⟩
    · have h1 : loon * jaren * x.2 ≤ loon * 36 * x.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      have h2 : loon * 36 * x.2 = 3 * (12 * loon * x.2) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm loon 36]
      omega
    · have hm : loon * jaren * x.2 ≤ 3 * max m (12 * loon) * x.2 := Nat.mul_le_mul_right _ (by omega)
      have ha : 3 * max m (12 * loon) * x.2 = 3 * (max m (12 * loon) * x.2) := Nat.mul_assoc ..
      have hx : x.1 ≤ max m (12 * loon) * x.2 := by omega
      refine ⟨x, ?_, hk⟩
      rw [ite_eq_right hc]
      simp only [Option.map_some, Bedragbreuk.laagste, Nat.mul_one]
      rw [ite_eq_left hx]

/-- **Is het maximum niet bekend en doet het ertoe, dan is de vergoeding toch minstens twaalf maandlonen**, hoe hoog het maximum ook blijkt te zijn. -/
theorem transitiebedrag_ondergrens (loon m : Nat) (maanden b : Bedragbreuk) (h : transitiebedrag loon maanden none = none) (hb : transitiebedrag loon maanden (some m) = some b) : 12 * loon * b.2 ≤ b.1 := by
  simp only [transitiebedrag] at h hb
  generalize Bedragbreuk.vereenvoudigd (loon * maanden.1, 36 * maanden.2) = x at h hb
  by_cases hc : x.1 ≤ 12 * loon * x.2
  · simp [hc] at h
  · simp only [hc, ite_false, Option.map_some, Option.some.injEq] at hb
    subst hb
    unfold Bedragbreuk.laagste
    split
    · omega
    · simp only [Nat.mul_one]
      omega

/-- **In 2027 is het nooit meer dan € 106.000, behalve voor wie in een jaar meer verdient.** In 2026 was dat € 102.000: bij € 8.500 per maand is het jaarloon precies dat bedrag; een cent per maand meer, en het jaarloon is de grens. -/
theorem art7_673_lid2_maximum : let in_ (jaar loon jaren : Nat) := transitiebedrag loon (12 * jaren, 1) (transitiemaximumOp transitiemaxima (Datum.nr ⟨jaar, 6, 30⟩)); let b := in_ 2026; let n := in_ 2027
    n 800000 39 = some (10400000, 1) ∧ n 800000 40 = some (10600000, 1) ∧ n 883333 40 = some (10600000, 1) ∧ n 883334 40 = some (10600008, 1) ∧ n 850001 40 = some (10600000, 1) ∧ n 2000000 40 = some (24000000, 1) ∧
    b 800000 38 = some (30400000, 3) ∧ b 800000 39 = some (10200000, 1) ∧ b 850000 40 = some (10200000, 1) ∧ b 850001 40 = some (10200012, 1) ∧ b 2000000 40 = some (24000000, 1) ∧ b 2000000 35 = some (70000000, 3) := by decide +kernel

/-- **Elk jaar op 1 januari stijgt het maximum mee met de lonen, in stappen van € 1.000.** Voor 2027 waren de lonen op 3,8% meer geraamd: € 102.000 werd € 105.876 en dus € 106.000; bij 3,4% op € 105.468 en dus € 105.000. Precies halverwege gaat het omhoog. Wie op 31 december eindigt, krijgt nog het oude maximum. Het bedrag voor 2025 is verzonnen. -/
theorem art7_673_lid3 : gewijzigdTransitiemaximum 10200000 10380 = transitiemaximumInTekst.2 ∧ gewijzigdTransitiemaximum 10200000 10340 = 10500000 ∧ gewijzigdTransitiemaximum 10000000 10050 = 10100000 ∧ gewijzigdTransitiemaximum 10000000 10049 = 10000000 ∧ gewijzigdTransitiemaximum 10200000 10000 = 10200000 ∧
    (let m := (2025, 5000000) :: transitiemaxima; transitiemaximumOp m (Datum.nr ⟨2025, 12, 31⟩) = some 5000000 ∧ transitiemaximumOp m (Datum.nr ⟨2026, 1, 1⟩) = some 10200000 ∧ transitiemaximumOp m (Datum.nr ⟨2026, 12, 31⟩) = some 10200000 ∧ transitiemaximumOp m (Datum.nr ⟨2027, 1, 1⟩) = some 10600000) ∧
    (let g (tot : Datum) := { voorbeeldTransitie { voorbeeldTransitiedeel with maandloon := 840000, dienst := { ingang := Datum.nr ⟨1986, 1, 1⟩, andersGeeindigd := some tot.nr } } with geboren := ⟨1960, 5, 1⟩ };
      (g ⟨2026, 12, 31⟩).verschuldigd = some (10200000, 1) ∧ (g ⟨2027, 1, 1⟩).verschuldigd = some (10600000, 1)) := by decide +kernel

/-- **De maxima voor 2026 en 2027 zijn bekend; voor een ander jaar is het maximum onbekend en niet stil € 106.000.** Wie er na meer dan 36 jaar mee te maken krijgt, heeft dan geen uitkomst. Voor een korter dienstverband maakt het maximum niet uit en is het bedrag gewoon bekend. -/
theorem art7_673_lid3_onbekend : let m := transitiemaximumOp transitiemaxima; let g (van tot : Datum) := { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := van.nr, andersGeeindigd := some tot.nr } } with geboren := ⟨1960, 5, 1⟩ }.verschuldigd
    m (Datum.nr ⟨2025, 12, 31⟩) = none ∧ m (Datum.nr ⟨2026, 1, 1⟩) = some 10200000 ∧ m (Datum.nr ⟨2026, 12, 31⟩) = some 10200000 ∧ m (Datum.nr ⟨2027, 1, 1⟩) = some 10600000 ∧ m (Datum.nr ⟨2027, 12, 31⟩) = some 10600000 ∧ m (Datum.nr ⟨2028, 1, 1⟩) = none ∧
    g ⟨1999, 1, 1⟩ ⟨2034, 12, 31⟩ = some (4320000, 1) ∧ g ⟨1999, 1, 1⟩ ⟨2035, 1, 1⟩ = none ∧ g ⟨1989, 1, 1⟩ ⟨2025, 12, 31⟩ = none ∧ g ⟨1989, 1, 1⟩ ⟨2026, 1, 1⟩ = some (4440000 * 31 + 10000, 31) := by decide +kernel

/-! ## Stellingen over de duur -/

/-- Twee halfjaarcontracten: van 1 januari tot en met 30 juni 2025, en het tweede van `ingang` tot en met `tot` bij werkgever `w`. -/
def voorbeeldTweeTransities (ingang tot : Datum) (w : Nat) (opvolgers : List (Nat × Nat)) : Transitiegeval :=
  { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := ingang.nr, duur := .totEnMet tot.nr, werkgever := w }, wijze := .nietVoortgezet } with
    eerdere := [{ voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 6, 30⟩) }, wijze := .nietVoortgezet }], opvolgers := opvolgers }

/-- **Eerdere contracten tellen mee als er hoogstens zes maanden tussen zaten, maar de maanden ertussen zelf niet.** Een dag langer, en alleen het laatste contract telt. Een andere werkgever telt mee als hij de opvolger is. -/
theorem art7_673_lid4_b : let d (i t : Datum) (w : Nat) (o : List (Nat × Nat)) := (voorbeeldTweeTransities i t w o).duur
    d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 0 [] = (12, 1) ∧ d ⟨2026, 1, 2⟩ ⟨2026, 7, 1⟩ 0 [] = (6, 1) ∧ d ⟨2025, 7, 1⟩ ⟨2025, 12, 31⟩ 0 [] = (12, 1) ∧
    d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 1 [] = (6, 1) ∧ d ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 1 [(0, 1)] = (12, 1) := by decide +kernel

/-- **Overlappen twee contracten, dan tellen beide mee en elke dag één keer.** Het tweede halfjaarcontract gaat een maand, of één dag, voor het einde van het eerste in. Bij een vreemde werkgever telt het eerste niet mee, bij een opvolger wel. Een contract dat binnen een langer contract valt, voegt niets toe. -/
theorem art7_673_lid4_b_overlap : let d (i t : Datum) (w : Nat) (o : List (Nat × Nat)) := (voorbeeldTweeTransities i t w o).duur
    d ⟨2025, 6, 1⟩ ⟨2025, 11, 30⟩ 0 [] = (11, 1) ∧ d ⟨2025, 6, 30⟩ ⟨2025, 12, 31⟩ 0 [] = (12, 1) ∧ d ⟨2025, 6, 1⟩ ⟨2025, 11, 30⟩ 1 [] = (6, 1) ∧ d ⟨2025, 6, 1⟩ ⟨2025, 11, 30⟩ 1 [(1, 0)] = (11, 1) ∧
    d ⟨2025, 1, 1⟩ ⟨2025, 6, 30⟩ 0 [] = (6, 1) ∧ d ⟨2024, 7, 1⟩ ⟨2025, 7, 31⟩ 0 [] = (13, 1) ∧ d ⟨2025, 2, 1⟩ ⟨2025, 3, 31⟩ 0 [] = (2, 1) := by decide +kernel

/-- **Aansluitende en overlappende tijdvakken worden één tijdvak, met een dag ertussen niet.** Zo telt geen dag dubbel en valt geen maand in stukken. -/
theorem aaneengeslotenTijdvakken_grenzen : aaneengeslotenTijdvakken [(1, 10), (11, 20)] = [(1, 20)] ∧ aaneengeslotenTijdvakken [(1, 10), (12, 20)] = [(1, 10), (12, 20)] ∧ aaneengeslotenTijdvakken [(1, 10), (5, 8), (10, 12)] = [(1, 12)] ∧
    aaneengeslotenTijdvakken [(1, 10), (20, 30), (31, 40)] = [(1, 10), (20, 40)] ∧ aaneengeslotenTijdvakken [] = [] := by decide

/-- Een scholier, geboren op 16 maart 2008, die van 1 januari tot en met `tot` 2026 werkt en tot aan zijn achttiende verjaardag elke dag `minuten` minuten maakt. -/
def voorbeeldScholier (tot : Datum) (minuten : Nat) : Transitiegeval :=
  { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet tot.nr } } with
    geboren := ⟨2008, 3, 16⟩, beurten := (List.range 74).map fun n => { op := Datum.nr ⟨2026, 1, 1⟩ + n, minuten := minuten } }

/-- **De maanden met een klein bijbaantje voor de achttiende verjaardag tellen niet mee.** Wie op 16 maart achttien wordt, begint op die dag met tellen: van maart nog 16 van de 31 dagen. Werkte hij gemiddeld meer dan twaalf uur per week, dan tellen alle maanden. Per maand wordt apart gekeken. -/
theorem art7_673_lid4_a : let d (g : Transitiegeval) := g.duur
    d (voorbeeldScholier ⟨2026, 6, 30⟩ 90) = (3 * 31 + 16, 31) ∧ d (voorbeeldScholier ⟨2026, 6, 30⟩ 240) = (6, 1) ∧ d { voorbeeldScholier ⟨2026, 6, 30⟩ 90 with geboren := ⟨2007, 12, 31⟩ } = (6, 1) ∧
    d { voorbeeldScholier ⟨2026, 6, 30⟩ 90 with beurten := (List.range 31).map fun n => { op := Datum.nr ⟨2026, 1, 1⟩ + n, minuten := 120 } } = (4 * 31 + 16, 31) := by decide +kernel

/-- **Of een maand weinig uren telt, hangt alleen af van de dagen van die maand voor zijn verjaardag.** Werk op de laatste dag ervoor telt mee, werk op de dag na de maand niet. -/
theorem Transitiegeval.teltInMaand_grenzen : let g (op : Datum) := { voorbeeldScholier ⟨2026, 6, 30⟩ 0 with beurten := [{ op := op.nr, minuten := 3000 }] }; let telt (g : Transitiegeval) (m : Nat) := g.teltInMaand (dienstmaand (Datum.nr ⟨2026, 1, 1⟩) m) (Datum.nr ⟨2026, 6, 30⟩)
    telt (g ⟨2026, 3, 15⟩) 2 = 31 ∧ telt (g ⟨2026, 3, 16⟩) 2 = 16 ∧ telt (g ⟨2026, 3, 1⟩) 2 = 31 ∧ telt (g ⟨2026, 3, 1⟩) 1 = 0 ∧ telt (g ⟨2026, 2, 28⟩) 1 = 28 ∧ telt (g ⟨2026, 1, 31⟩) 1 = 0 ∧ telt (g ⟨2026, 1, 1⟩) 3 = 30 := by decide +kernel

/-- **In welke volgorde de tijdvakken ook worden ingevoerd, de uitkomst is dezelfde.** Ook twee die op dezelfde dag beginnen, tellen één keer. -/
theorem aaneengeslotenTijdvakken_volgorde : let a := (1, 10); let b := (5, 20); let c := (30, 40)
    (∀ l ∈ [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]], tijdvakkenOpVolgorde l = [a, b, c] ∧ aaneengeslotenTijdvakken l = [(1, 20), (30, 40)]) ∧
    aaneengeslotenTijdvakken [(5, 20), (5, 10)] = [(5, 20)] ∧ aaneengeslotenTijdvakken [(5, 10), (5, 20)] = [(5, 20)] := by decide

/-- **Een contract dat stilzwijgend doorliep, telt vanaf de eerste dag**, en maar één keer, ook als het eerste deel apart bij de eerdere contracten staat en daar iets is betaald. Een opleiding uit het eerste jaar mag eraf. Was het tweede jaar een nieuw contract, dan gaat een opleiding uit het eerste jaar er niet af. Een contract van daarvoor telt ook mee. Ook voor het bijbaantje van een scholier (lid 7 onder a) telt de arbeid uit het hele contract: werkte hij in het eerste deel veel, dan was het gemiddeld meer dan twaalf uur per week en is er recht. -/
theorem art7_673_voortzetting : let eerst : Arbeidscontract := { ingang := Datum.nr ⟨2024, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 6, 30⟩) }; let d := { voorbeeldJaarNietVoortgezet with oorsprong := some eerst }; let apart : Transitiedeel := { voorbeeldJaarNietVoortgezet with dienst := eerst, betaald := true }
    let eerder : Transitiedeel := { voorbeeldJaarNietVoortgezet with dienst := { ingang := Datum.nr ⟨2023, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 12, 31⟩) } }; let cursus : List Transitiekosten := [{ soort := .inzetbaarheid (Datum.nr ⟨2024, 9, 1⟩), bedrag := 50000 }]
    let g := voorbeeldTransitie d; let nieuw := { voorbeeldTransitie voorbeeldJaarNietVoortgezet with eerdere := [apart] }
    g.duur = (24, 1) ∧ g.verschuldigd = some (240000, 1) ∧ { g with eerdere := [apart] }.duur = (24, 1) ∧ { g with eerdere := [apart] }.verschuldigd = some (240000, 1) ∧ { g with eerdere := [eerder] }.duur = (36, 1) ∧
    { g with kosten := cursus }.verschuldigd = some (190000, 1) ∧ nieuw.duur = (24, 1) ∧ { nieuw with kosten := cursus }.verschuldigd = some (240000, 1) ∧
    (let s := voorbeeldScholier ⟨2026, 3, 15⟩ 90; let druk : Transitiegeval := { s with beurten := s.beurten ++ [{ op := Datum.nr ⟨2025, 7, 1⟩, minuten := 60000 }] }; druk.recht = false ∧ ({ druk with laatste := { druk.laatste with oorsprong := some { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 12, 31⟩) } } } : Transitiegeval).recht = true) := by decide +kernel

/-! ## Stellingen over eerder betalen en kosten (art. 7:673 lid 5 en 6) -/

/-- Drie jaarcontracten met telkens twee maanden ertussen, het laatste tot en met 31 mei 2026. Het volgende contract werd pas gesloten op de dag waarop het inging. `een` en `twee` zeggen wat er bij het eerste en het tweede einde gebeurde. -/
def voorbeeldDrieTransities (een twee : Transitiedeel → Transitiedeel) : Transitiegeval :=
  let jaar (van tot : Datum) : Transitiedeel := { voorbeeldTransitiedeel with dienst := { ingang := van.nr, duur := .totEnMet tot.nr }, wijze := .nietVoortgezet }
  { voorbeeldTransitie (jaar ⟨2025, 6, 1⟩ ⟨2026, 5, 31⟩) with eerdere := [een (jaar ⟨2023, 2, 1⟩ ⟨2024, 1, 31⟩), twee (jaar ⟨2024, 4, 1⟩ ⟨2025, 3, 31⟩)] }

/-- **Wat eerder is betaald, gaat eraf, maar geen jaar telt dubbel.** Drie jaren geven € 3.600. Is na elk contract betaald, dan blijft het laatste jaar over, en ook als alleen na het tweede over beide jaren is betaald. Wat verschuldigd was, telt: steeg het loon intussen, dan gaat het oude bedrag eraf, en na een eigen vertrek gaat er niets af. -/
theorem art7_673_lid5_a : let b (d : Transitiedeel) := { d with betaald := true }; let v (g : Transitiegeval) := g.verschuldigd; let g := voorbeeldDrieTransities
    v (g id id) = some (360000, 1) ∧ v (g b b) = some (120000, 1) ∧ v (g id b) = some (120000, 1) ∧ v (g b id) = some (240000, 1) ∧ (g b b).lid2Bedrag = some (360000, 1) ∧ (g b b).posten.map (·.2) = [some (120000, 1), some (120000, 1)] ∧
    v { g b b with laatste := { (g b b).laatste with maandloon := 720000 } } = some (480000, 1) ∧ v (g id fun d => { b d with initiatief := .werknemer }) = some (360000, 1) := by decide +kernel

/-- **Ging het werk na een contract gewoon door, dan was er toen niets verschuldigd en gaat er later niets af**, ook niet als de werkgever wel iets betaalde. Dat volgt uit de contracten zelf. Zo ook als het volgende contract al op tijd was gesloten, tussentijds opzegbaar is en binnen zes maanden inging. Kon het niet worden opgezegd, dan was er wel een vergoeding verschuldigd. -/
theorem art7_673_lid5_a_voortgezet : let b (d : Transitiedeel) := { d with betaald := true }; let g := voorbeeldDrieTransities b b; let toen (g : Transitiegeval) := g.posten.map (·.2)
    let deel (van tot : Datum) (o : Bool) : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, betaald := true, dienst := { ingang := van.nr, aangegaan := van.nr - 150, duur := .totEnMet tot.nr, tussentijds := if o then [.werkgever, .werknemer] else [] } }
    let aan : Transitiegeval := voorbeeldTransitie (deel ⟨2025, 7, 1⟩ ⟨2026, 6, 30⟩ false); let aaneen := { aan with eerdere := [deel ⟨2023, 7, 1⟩ ⟨2024, 6, 30⟩ false, deel ⟨2024, 7, 1⟩ ⟨2025, 6, 30⟩ false] }
    aaneen.verschuldigd = some (360000, 1) ∧ toen aaneen = [some (0, 1), some (0, 1)] ∧ toen { g with eerdere := deel ⟨2023, 4, 1⟩ ⟨2024, 3, 31⟩ false :: g.eerdere.drop 1 } = [some (0, 1), some (240000, 1)] ∧
    { voorbeeldTransitie (deel ⟨2025, 7, 1⟩ ⟨2026, 6, 30⟩ true) with eerdere := [deel ⟨2024, 3, 1⟩ ⟨2025, 2, 28⟩ false] }.verschuldigd = some (240000, 1) ∧
    { voorbeeldTransitie (deel ⟨2025, 7, 1⟩ ⟨2026, 6, 30⟩ false) with eerdere := [deel ⟨2024, 3, 1⟩ ⟨2025, 2, 28⟩ false] }.verschuldigd = some (120000, 1) := by decide +kernel

/-- **Liep het contract na A stilzwijgend door, dan was A nog steeds voortgezet, en gaat wat toen is betaald er niet af.** A liep van 1 juli 2023 tot en met 30 juni 2024 en B begon een dag later; B liep na een jaar stilzwijgend nog een jaar door. Drie jaren geven € 3.600. Zo ook als er drie maanden tussen zaten, maar B al was gesloten voordat A eindigde en tussentijds opzegbaar is. Werd B pas daarna gesloten, dan was er wel een vergoeding verschuldigd en gaat € 1.200 eraf. Een contract dat alleen naast B liep, is door B niet voortgezet. -/
theorem art7_673_lid5_a_naVoortzetting : let j (van tot : Datum) (o : Bool) (gesloten : Datum) : Arbeidscontract := { ingang := van.nr, aangegaan := gesloten.nr, duur := .totEnMet tot.nr, tussentijds := if o then [.werkgever, .werknemer] else [] }
    let deel (d : Arbeidscontract) (oorsprong : Option Arbeidscontract) (b : Bool) : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, betaald := b, dienst := d, oorsprong := oorsprong }
    let met (a : Arbeidscontract) (laatste eerst : Arbeidscontract) : Transitiegeval := { voorbeeldTransitie (deel laatste (some eerst) false) with eerdere := [deel a none true] }; let a := j ⟨2023, 7, 1⟩ ⟨2024, 6, 30⟩ false ⟨2023, 7, 1⟩
    let g := met a (j ⟨2025, 7, 1⟩ ⟨2026, 6, 30⟩ false ⟨2025, 7, 1⟩) (j ⟨2024, 7, 1⟩ ⟨2025, 6, 30⟩ false ⟨2024, 7, 1⟩); let later (gesloten : Datum) := met a (j ⟨2025, 10, 1⟩ ⟨2026, 9, 30⟩ true ⟨2025, 10, 1⟩) (j ⟨2024, 10, 1⟩ ⟨2025, 9, 30⟩ true gesloten)
    let naast := deel (j ⟨2024, 9, 1⟩ ⟨2025, 6, 30⟩ false ⟨2024, 9, 1⟩) none true
    g.duur = (36, 1) ∧ g.verschuldigd = some (360000, 1) ∧ (later ⟨2024, 6, 30⟩).verschuldigd = some (360000, 1) ∧ (later ⟨2024, 7, 1⟩).verschuldigd = some (240000, 1) ∧
    naast.lid1 (g.dienstenVoor naast) = true ∧ (g.eerdere.map fun d => d.lid1 (g.dienstenVoor d)) = [false] ∧
    (let eerst := deel (j ⟨2024, 7, 1⟩ ⟨2025, 6, 30⟩ false ⟨2024, 7, 1⟩) none true; eerst.lid1 (g.dienstenVoor eerst) = false ∧ { eerst with dienst := { eerst.dienst with werkgever := 1 } }.lid1 (g.dienstenVoor { eerst with dienst := { eerst.dienst with werkgever := 1 } }) = true) := by decide +kernel

/-- **Een contract dat pas later vast werd, neemt de vergoeding van toen niet weg.** Op 30 juni 2024 eindigde een jaarcontract en was € 1.200 betaald. B was die dag gesloten, begon op 1 oktober 2024 en kon niet tussentijds worden opgezegd; die vergoeding was dus verschuldigd. B liep een jaar door, werd vast en is opgezegd tegen 31 december 2026: € 3.900 min € 1.200. Was B bij het sluiten al tussentijds opzegbaar of vast, dan was er niets verschuldigd en gaat er niets af, ook als B later niet meer opzegbaar was. -/
theorem art7_673_lid5_a_zoalsGesloten : let beiden : List Arbeidspartij := [.werkgever, .werknemer]; let b (duur : Dienstduur) (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2024, 10, 1⟩, aangegaan := Datum.nr ⟨2024, 6, 30⟩, duur := duur, tussentijds := t }; let jaar := Dienstduur.totEnMet (Datum.nr ⟨2025, 9, 30⟩)
    let g (nu eerst : Arbeidscontract) : Transitiegeval := { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := nu, oorsprong := some eerst } with eerdere := [{ voorbeeldJaarNietVoortgezet with betaald := true, dienst := { ingang := Datum.nr ⟨2023, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2024, 6, 30⟩) } }] }
    let eind := Datum.nr ⟨2026, 12, 31⟩; let vast : Arbeidscontract := { ingang := Datum.nr ⟨2026, 7, 1⟩, andersGeeindigd := some eind }; let star : Arbeidscontract := { ingang := Datum.nr ⟨2025, 10, 1⟩, duur := .totEnMet eind }
    (g vast (b jaar [])).duur = (39, 1) ∧ (g vast (b jaar [])).verschuldigd = some (270000, 1) ∧ (g vast (b jaar [.werkgever])).verschuldigd = some (270000, 1) ∧ (g { star with tussentijds := beiden } (b jaar [])).verschuldigd = some (270000, 1) ∧
    (g vast (b jaar beiden)).verschuldigd = some (390000, 1) ∧ (g vast (b .onbepaald [])).verschuldigd = some (390000, 1) ∧ (g star (b jaar beiden)).verschuldigd = some (390000, 1) := by decide +kernel

/-- **Loopt de voortzetting nog, dan telt de einddatum van toen niet meer.** Naast een jaarcontract dat op 30 juni 2026 eindigt, liep B, gesloten tot en met 31 maart en daarna zonder bekend einde voortgezet. De werknemer is dus voortgezet en er is niets verschuldigd, net als wanneer B een latere einddag heeft. Eindigde B echt op 31 maart, dan wel. Of B bij het sluiten tussentijds opzegbaar was, blijft gelijk. -/
theorem Transitiedeel.zoalsGesloten_looptNog : let a : Transitiedeel := { voorbeeldJaarNietVoortgezet with dienst := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩) } }; let b : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩) }
    let na (duur : Dienstduur) : Transitiedeel := { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 4, 1⟩, duur := duur }, oorsprong := some b }; let recht (e : Transitiedeel) := a.lid1 ({ voorbeeldTransitie a with eerdere := [e] }.dienstenVoor a)
    recht (na .onbepaald) = false ∧ recht (na (.totEnMet (Datum.nr ⟨2026, 12, 31⟩))) = false ∧ recht { voorbeeldTransitiedeel with dienst := b } = true ∧
    (na .onbepaald).zoalsGesloten.laatsteDag = none ∧ (na .onbepaald).zoalsGesloten.tussentijdsOpzegbaar = false ∧ { na .onbepaald with oorsprong := some { b with tussentijds := [.werkgever, .werknemer] } }.zoalsGesloten.tussentijdsOpzegbaar = true ∧ { na .onbepaald with oorsprong := some { b with duur := .onbepaald } }.zoalsGesloten.tussentijdsOpzegbaar = true := by decide +kernel

/-- **Een ander contract dat op dezelfde dag begon als B en eerder eindigde, is geen deel van B.** B liep een jaar en werd een jaar voortgezet. Het eerste jaar van B is wel voortgezet, en ook het tweede als er nog een derde volgt; het andere contract niet, want B liep er al naast. -/
theorem Transitiedeel.zelfdeOvereenkomst_grenzen : let jaar (j : Nat) : Arbeidscontract := { ingang := Datum.nr ⟨j, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨j + 1, 6, 30⟩) }; let deel (c : Arbeidscontract) (o : Option Arbeidscontract) : Transitiedeel := { voorbeeldJaarNietVoortgezet with dienst := c, oorsprong := o }
    let eerst := deel (jaar 2024) none; let twee := deel (jaar 2025) (some (jaar 2024)); let drie := deel (jaar 2026) (some (jaar 2024)); let kort := deel { jaar 2024 with duur := .totEnMet (Datum.nr ⟨2025, 3, 31⟩) } none; let elders := deel { jaar 2024 with werkgever := 1 } none
    let recht (laatste d : Transitiedeel) := d.lid1 ({ voorbeeldTransitie laatste with eerdere := [d] }.dienstenVoor d)
    recht twee eerst = false ∧ recht drie twee = false ∧ recht twee kort = true ∧ recht twee elders = true ∧ eerst.zelfdeOvereenkomst twee = true ∧ twee.zelfdeOvereenkomst drie = true ∧ kort.zelfdeOvereenkomst twee = false ∧ elders.zelfdeOvereenkomst twee = false ∧
    eerst.zelfdeOvereenkomst (deel (jaar 2025) none) = false := by decide +kernel

/-- **Verving een cao de vergoeding, dan gaat alleen de waarde van de voorziening eraf**, ook als de werkgever daarnaast iets betaalde: een transitievergoeding was er toen niet verschuldigd. -/
theorem art7_673_lid5_nietDubbel : let beide (d : Transitiedeel) := { d with betaald := true, voorziening := some 50000 }
    (voorbeeldDrieTransities beide id).verschuldigd = some (310000, 1) ∧ (voorbeeldDrieTransities beide ({ · with betaald := true })).verschuldigd = some (360000 - 50000 - 190000, 1) := by decide +kernel

/-- **Kreeg de werknemer eerder een voorziening uit de cao in plaats van de vergoeding, dan gaat de waarde daarvan eraf**, en is die hoger, dan blijft er niets over. Een einde dat te lang geleden is, telt niet mee en geeft ook geen aftrek. -/
theorem art7_673_lid5_b : let w (n : Nat) (d : Transitiedeel) := { d with voorziening := some n }; let g := voorbeeldDrieTransities
    (g (w 50000) id).verschuldigd = some (310000, 1) ∧ (g (w 50000) (w 20000)).verschuldigd = some (290000, 1) ∧ (g id (w 400000)).verschuldigd = some (0, 1) ∧
    (g (fun d => { w 50000 d with dienst := { ingang := Datum.nr ⟨2022, 10, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 9, 30⟩) } }) id).verschuldigd = some (310000, 1) ∧
    (g (fun d => { w 50000 d with dienst := { ingang := Datum.nr ⟨2022, 10, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 9, 29⟩) } }) id).verschuldigd = some (240000, 1) := by decide +kernel

/-- **Outplacement en een brede opleiding mogen eraf, als aan de voorwaarden is voldaan.** Maatregelen die niets met het einde of met werkloosheid te maken hebben niet, en kosten van voor of na de overeenkomst ook niet. Zijn de kosten hoger dan de vergoeding, dan blijft er niets over. -/
theorem art7_673_lid6 : let v (k : List Transitiekosten) := { voorbeeldTransitie voorbeeldTransitiedeel with kosten := k }.verschuldigd; let m (e w : Bool) : Transitiekosten := { soort := .maatregel e w, bedrag := 200000 }
    let i (op : Datum) : Transitiekosten := { soort := .inzetbaarheid op.nr, bedrag := 300000 }
    v [m true true] = some (1000000, 1) ∧ v [m false true] = some (1200000, 1) ∧ v [m true false] = some (1200000, 1) ∧ v [m true true, i ⟨2020, 1, 1⟩] = some (700000, 1) ∧ v [i ⟨2016, 6, 30⟩] = some (1200000, 1) ∧ v [i ⟨2016, 7, 1⟩] = some (900000, 1) ∧
    v [i ⟨2026, 6, 30⟩] = some (900000, 1) ∧ v [i ⟨2026, 7, 1⟩] = some (1200000, 1) ∧ v [{ m true true with volgensVoorwaarden := false }] = some (1200000, 1) ∧ v [{ m true true with soort := .ander }] = some (1200000, 1) ∧
    v [{ m true true with bedrag := 1300000 }] = some (0, 1) := by decide +kernel

/-! ## Stellingen over de uitzonderingen (art. 7:673 lid 7 tot en met 9) -/

/-- **Een bijbaantje dat eindigt voor de achttiende verjaardag, geeft geen vergoeding.** Eindigt het op de verjaardag zelf, of werkte hij gemiddeld meer dan twaalf uur, dan wel. -/
theorem art7_673_lid7_a : let r (tot : Datum) (m : Nat) := (voorbeeldScholier tot m).verschuldigd
    r ⟨2026, 3, 15⟩ 90 = some (0, 1) ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 90).recht = false ∧ r ⟨2026, 3, 16⟩ 90 = some (10000, 31) ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 240).recht = true ∧ r ⟨2026, 2, 28⟩ 240 = some (20000, 1) ∧
    (voorbeeldScholier ⟨2026, 3, 15⟩ 102).recht = false ∧ (voorbeeldScholier ⟨2026, 3, 15⟩ 103).recht = true := by decide +kernel

/-- **Met pensioen gaan geeft geen vergoeding.** Dat geldt vanaf de dag waarop de leeftijd is bereikt, en ook ervoor als dat de reden van het einde is. Is een andere leeftijd afgesproken, dan telt die, ook als de AOW-leeftijd al eerder kwam. -/
theorem art7_673_lid7_b : let eind := Datum.nr ⟨2026, 6, 30⟩; let r (aow ander : Option Dag) (w : Bool) := { voorbeeldTransitie { voorbeeldTransitiedeel with andereLeeftijd := ander, wegensLeeftijd := w } with aow := aow }.recht
    r (some eind) none false = false ∧ r (some (eind + 1)) none false = true ∧ r (some (eind + 1)) none true = false ∧ r (some (eind + 1)) (some eind) false = false ∧ r (some eind) (some (eind + 1)) false = true ∧ r none none false = true := by decide +kernel

/-- **Wie door eigen ernstig wangedrag wordt ontslagen, krijgt niets, tenzij de rechter dat onaanvaardbaar vindt.** Dan kan hij alles of een deel toekennen, maar niet meer dan de gewone vergoeding. Tegen de leeftijdsgrens of bij een bijbaantje helpt dat niet. -/
theorem art7_673_lid7_c_lid8 : let d (o : Bool) (n : Nat) := { voorbeeldTransitiedeel with verwijtWerknemer := true, onaanvaardbaar := o, toegekend := n }; let v (d : Transitiedeel) := (voorbeeldTransitie d).verschuldigd
    v (d false 0) = some (0, 1) ∧ v (d false 500000) = some (0, 1) ∧ v (d true 500000) = some (500000, 1) ∧ v (d true 1200000) = some (1200000, 1) ∧ v (d true 1200001) = some (1200000, 1) ∧ (voorbeeldTransitie (d true 0)).recht = false ∧ v (d true 1) = some (1, 1) ∧
    v { d true 500000 with wegensLeeftijd := true } = some (0, 1) ∧ (let s := voorbeeldScholier ⟨2026, 3, 15⟩ 90; { s with laatste := { s.laatste with verwijtWerknemer := true, onaanvaardbaar := true, toegekend := 1000 } }.verschuldigd = some (0, 1)) := by decide +kernel

/-- **Kende de rechter minder dan twaalf maandlonen toe, dan staat dat bedrag vast, ook als het maximum onbekend is.** Hier is het maandloon € 3.600 en duurde het dienstverband 41 jaar. Kende hij meer toe, dan hangt het van het maximum af. -/
theorem art7_673_lid8_onbekendMaximum : let g (n : Nat) := { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨1985, 1, 1⟩, andersGeeindigd := some (Datum.nr ⟨2025, 12, 31⟩) }, verwijtWerknemer := true, onaanvaardbaar := true, toegekend := n } with geboren := ⟨1960, 5, 1⟩ }
    (g 4320000).verschuldigd = some (4320000, 1) ∧ (g 4320001).verschuldigd = none ∧ { g 4320001 with maxima := [(2025, 9800000)] }.verschuldigd = some (4320001, 1) ∧ (g 4320001).voorKostenMinstens = (4320000, 1) ∧ (g 100).voorKostenMinstens = (100, 1) ∧
    { g 100 with laatste := { (g 100).laatste with verwijtWerknemer := false } }.verschuldigd = none := by decide +kernel

/-- Wat art. 7:673 lid 9 de kantonrechter toestaat. -/
@[artikel "7:673" 9]
inductive Nietvoortzettingsvergoeding where
  /-- a: een billijke vergoeding "naast de transitievergoeding". -/
  | naast
  /-- b: een billijke vergoeding, hoewel lid 7 onder a, en alleen dat onderdeel, het recht op een transitievergoeding wegneemt. -/
  | alleen
  deriving DecidableEq, Repr

/-- Art. 7:673 lid 9: kan de kantonrechter een billijke vergoeding toekennen, omdat de overeenkomst "na een einde van rechtswege" door ernstig verwijtbaar handelen van de werkgever niet is voortgezet? -/
@[artikel "7:673" 9]
def Transitiegeval.lid9 (g : Transitiegeval) : Option Nietvoortzettingsvergoeding :=
  if g.laatste.wijze == .nietVoortgezet && g.laatste.verwijtWerkgever then
    if g.recht then some .naast else if g.laatste.lid1 (g.dienstenVoor g.laatste) g.opvolgers && g.lid7a g.laatste && !g.lid7b g.laatste && !g.laatste.lid7c then some .alleen else none
  else none

/-- **Wordt een contract niet verlengd omdat de werkgever zich ernstig misdroeg, zoals bij een zwangerschap, dan kan er een billijke vergoeding bij.** Een jonge scholier kan die ook krijgen, al heeft hij geen recht op de transitievergoeding. Bij opzegging geldt dit lid niet, en zonder ernstig verwijt ook niet. -/
theorem art7_673_lid9 : let d := { voorbeeldJaarNietVoortgezet with verwijtWerkgever := true }; let s (m : Nat) := let s := voorbeeldScholier ⟨2026, 3, 15⟩ m; { s with laatste := { s.laatste with wijze := .nietVoortgezet, verwijtWerkgever := true } }
    (voorbeeldTransitie d).lid9 = some .naast ∧ (voorbeeldTransitie { d with initiatief := .werknemer }).lid9 = some .naast ∧ (voorbeeldTransitie { d with verwijtWerkgever := false }).lid9 = none ∧ (voorbeeldTransitie { d with wijze := .opgezegd }).lid9 = none ∧
    (s 90).lid9 = some .alleen ∧ (s 240).lid9 = some .naast ∧ (voorbeeldTransitie { d with wegensLeeftijd := true }).lid9 = none ∧
    { s 90 with laatste := { (s 90).laatste with opvolgend := some { ingang := Datum.nr ⟨2026, 3, 16⟩ } } }.lid9 = none := by decide +kernel

/-- **Een scholier die zelf ook ernstig fout zat, krijgt de billijke vergoeding van onderdeel b niet**: dan neemt niet alleen zijn leeftijd het recht weg. Vond de rechter dat onaanvaardbaar en kende hij iets toe, dan weer wel. Ook wie wegens een afgesproken leeftijd vertrekt, valt erbuiten, en na een vast contract is er geen einde van rechtswege. -/
theorem art7_673_lid9_b_alleenOnderA : let s := voorbeeldScholier ⟨2026, 3, 15⟩ 90; let met (f : Transitiedeel → Transitiedeel) := { s with laatste := f { s.laatste with wijze := .nietVoortgezet, verwijtWerkgever := true } }.lid9
    met id = some .alleen ∧ met ({ · with verwijtWerknemer := true }) = none ∧ met ({ · with verwijtWerknemer := true, onaanvaardbaar := true, toegekend := 1000 }) = some .alleen ∧ met ({ · with wegensLeeftijd := true }) = none ∧
    met ({ · with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 3, 15⟩) } }) = none ∧
    (voorbeeldTransitie { voorbeeldTransitiedeel with wijze := .nietVoortgezet, verwijtWerkgever := true }).lid9 = none := by decide +kernel

/-- **Ook wie in de proeftijd wordt ontslagen, krijgt een transitievergoeding.** De werkgever heeft dan geen redelijke grond nodig (art. 7:669 lid 7), maar lid 7 van art. 7:673 noemt de proeftijd niet. Na twintig dagen in januari is dat twintig eenendertigste van een maand. Vertrekt de werknemer zelf, dan krijgt hij niets. -/
theorem art7_673_proeftijd : let eind := Datum.nr ⟨2026, 1, 20⟩; let d := { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some eind } }
    art7_669_toegestaan none none (some (Datum.nr ⟨2026, 2, 28⟩)) eind = true ∧ art7_669_toegestaan none none none eind = false ∧ (voorbeeldTransitie d).recht = true ∧ (voorbeeldTransitie d).verschuldigd = some (200000, 31) ∧
    (voorbeeldTransitie { d with initiatief := .werknemer }).verschuldigd = some (0, 1) := by decide +kernel

/-- **Zonder recht geen bedrag**, hoe lang het dienstverband ook duurde en welke kosten er ook waren. -/
theorem art7_673_zonderRecht (g : Transitiegeval) (h : g.recht = false) : g.voorKosten = some (0, 1) ∧ g.verschuldigd = some (0, 1) := by
  have e : g.voorKosten = some (0, 1) := by
    have h' : g.rechtBij g.laatste = false := h
    simp [Transitiegeval.voorKosten, Transitiegeval.bijEinde, h']
  refine ⟨e, ?_⟩
  simp [Transitiegeval.verschuldigd, e, Bedragbreuk.zonder, Bedragbreuk.vereenvoudigd]

/-! ## De helft voor de rechter (art. 7:671b lid 8 en 7:682 lid 7) -/

/-- "ten hoogste de helft van de transitievergoeding, bedoeld in artikel 673, lid 2". Dat is het bedrag van lid 2, dus zonder de aftrek van lid 5 en 6 en ook als er geen recht op is (lezing 16). Is dat bedrag onbekend, dan is het minstens twaalf maandlonen (`transitiebedrag_ondergrens`), en staat zes maandlonen dus vast. -/
@[artikel "7:671b" 8, artikel "7:682" 7, artikel "7:673" 2]
def Transitiegeval.hoogstensHelftTransitie (g : Transitiegeval) (bedrag : Nat) : Bool := bedrag == 0 || match g.lid2Bedrag with
  | some b => decide (2 * bedrag * b.2 ≤ b.1)
  | none => decide (bedrag ≤ 6 * g.laatste.maandloon)

/-- **Een combinatie van halve gronden kost de werkgever tot de helft extra, en die helft volgt uit art. 7:673.** Art. 7:671b lid 8 rekent in hele centen; daarvoor mag de transitievergoeding naar beneden worden afgerond, zonder dat de grens verschuift. -/
theorem art7_671b_lid8_en_7_673 (g : Transitiegeval) (b : Nat) (t : Bedragbreuk) (ht : g.lid2Bedrag = some t) (hn : 0 < t.2) : art7_671b_lid8_mogelijk .i (t.1 / t.2) b = g.hoogstensHelftTransitie b := by
  have h : 2 * b ≤ t.1 / t.2 ↔ 2 * b * t.2 ≤ t.1 := Nat.le_div_iff_mul_le hn
  simp [art7_671b_lid8_mogelijk, Transitiegeval.hoogstensHelftTransitie, ht, h]

/-- **Bij € 12.000 is de helft € 6.000, ook als er al € 5.000 aan kosten af mag.** -/
theorem hoogstensHelftTransitie_grens : let g := { voorbeeldTransitie voorbeeldTransitiedeel with kosten := [{ soort := .maatregel true true, bedrag := 500000 }] }
    g.hoogstensHelftTransitie 600000 = true ∧ g.hoogstensHelftTransitie 600001 = false ∧ g.verschuldigd = some (700000, 1) := by decide +kernel

/-- **Ook wie na zijn AOW-leeftijd geen transitievergoeding krijgt, kan de helft krijgen** als de rechter ontbindt om een combinatie van gronden (lezing 16). Is het maximum niet bekend, dan staan zes maandlonen vast, hier € 21.600, en meer niet. Bij hoogstens 36 jaar is het bedrag van lid 2 ook zonder maximum bekend. -/
theorem hoogstensHelftTransitie_zonderRecht : let g := { voorbeeldTransitie voorbeeldTransitiedeel with aow := some (Datum.nr ⟨2026, 1, 1⟩) }; let vanaf (j : Nat) := { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨j, 1, 1⟩, andersGeeindigd := some (Datum.nr ⟨2024, 12, 31⟩) } } with geboren := ⟨1960, 5, 1⟩ }; let oud := vanaf 1980
    g.recht = false ∧ g.verschuldigd = some (0, 1) ∧ g.hoogstensHelftTransitie 600000 = true ∧ g.hoogstensHelftTransitie 600001 = false ∧ oud.lid2Bedrag = none ∧ oud.hoogstensHelftTransitie 2160000 = true ∧ oud.hoogstensHelftTransitie 2160001 = false ∧ oud.hoogstensHelftTransitie 0 = true ∧
    (vanaf 1989).lid2Bedrag = some (4320000, 1) ∧ (vanaf 1995).lid2Bedrag = some (3600000, 1) ∧ (vanaf 1995).hoogstensHelftTransitie 1800000 = true ∧ (vanaf 1995).hoogstensHelftTransitie 1800001 = false := by decide +kernel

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
