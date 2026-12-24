import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 6, hoofdstuk 1: algemene bepalingen (art. 6:1:1–6:1:15 en 6:1:21–6:1:25)

Art. 6:1:16 en 6:1:17 staan in `Boek6/Tenuitvoerlegging.lean`, art. 6:1:18–6:1:20 in `Boek6/Invrijheidstelling.lean`.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. "Onze Minister" is de minister van art. 127a.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (metDerde jaar)

/-- Wat in Boek 6 ten uitvoer wordt gelegd. -/
@[artikel "6:1:1" 1]
inductive UitTeVoeren where
  | rechterlijkeBeslissing
  | strafbeschikking
  | anders
  deriving DecidableEq, Repr

/-- Art. 6:1:1 lid 1: de minister voert rechterlijke beslissingen en strafbeschikkingen uit, niet meer het openbaar ministerie. Art. 74 lid 4 Sr verklaart
dit van overeenkomstige toepassing op transactievoorwaarden. -/
@[artikel "6:1:1" 1]
def UitTeVoeren.doorMinister (u : UitTeVoeren) : Bool := u != .anders

/-- Art. 6:1:1 lid 2 en 3: het openbaar ministerie levert de beslissing uiterlijk veertien dagen nadat zij uitvoerbaar werd, met het advies van de rechter. -/
@[artikel "6:1:1" 2, artikel "6:1:1" 3]
def art6_1_1_verstrekkenTot (uitvoerbaarSinds : Dag) : Dag := uitersteDag uitvoerbaarSinds 14

/-- Belangen bij de uitvoering (art. 6:1:3 en 6:1:10). -/
@[artikel "6:1:2", artikel "6:1:3", artikel "6:1:10" 1, artikel "6:1:10" 2]
inductive Uitvoeringsbelang where
  | veiligheid
  | slachtofferEnNabestaanden
  | resocialisatie
  /-- Alleen in art. 6:1:10: een ander zwaarwegend algemeen belang. -/
  | anderZwaarwegend
  deriving DecidableEq, Repr

/-- Art. 6:1:3: "alle in aanmerking komende belangen"; de genoemde drie altijd. -/
@[artikel "6:1:3"]
def art6_1_3_rekeningGehouden (meegewogen : List Uitvoeringsbelang) : Bool :=
  [Uitvoeringsbelang.veiligheid, .slachtofferEnNabestaanden, .resocialisatie].all meegewogen.contains

/-- Art. 6:1:4: opdragen aan een ambtenaar onder verantwoordelijkheid van de minister, schriftelijk; het is mandaat in de zin van de Awb. -/
@[artikel "6:1:4" 1, artikel "6:1:4" 2, artikel "6:1:4" 3]
def art6_1_4_mandaat (schriftelijk onderVerantwoordelijkheid : Bool) : Bool := schriftelijk && onderVerantwoordelijkheid

/-- Aan wie de minister een last geeft (art. 6:1:5). -/
@[artikel "6:1:5" 1, artikel "6:1:5" 2, artikel "6:1:5" 3, artikel "6:1:5" 4]
inductive Lasthebber where
  | gerechtsdeurwaarder
  | politie
  | marechaussee
  | aangewezenAmbtenaar
  /-- Alleen voor uitvoering aan boord of op een aangewezen installatie. -/
  | schipper
  deriving DecidableEq, Repr

/-- Art. 6:1:5 lid 1–3: beslag op aandelen op naam en registergoederen: alleen de gerechtsdeurwaarder; de schipper alleen aan boord. -/
@[artikel "6:1:5" 1, artikel "6:1:5" 2, artikel "6:1:5" 3]
def Lasthebber.magLast (registergoedOfAandeel aanBoord : Bool) (l : Lasthebber) : Bool :=
  if registergoedOfAandeel then l == .gerechtsdeurwaarder else l != .schipper || aanBoord

/-- Een last tot aanhouding (art. 6:1:6). -/
@[artikel "6:1:6" 1]
structure Aanhoudingslast where
  /-- a -/ persoon : Bool
  /-- b -/ beslissing : Bool
  /-- c -/ bestemming : Bool
  deriving DecidableEq, Repr

@[artikel "6:1:6" 1]
def Aanhoudingslast.volledig (l : Aanhoudingslast) : Bool := l.persoon && l.beslissing && l.bestemming

/-- Art. 6:1:6 lid 2–4 en 6:1:8: onverwijld naar de plaats van bestemming, identiteit vaststellen volgens art. 27a, en bij ontkenning zorgt de minister voor
zekerheid. -/
@[artikel "6:1:6" 2, artikel "6:1:6" 3, artikel "6:1:6" 4, artikel "6:1:8"]
def art6_1_6_identiteitNagaan (_beweertIemandAnders : Bool) : Bool := true

/-- Art. 6:1:7 lid 1: "elke plaats betreden en doorzoeken" om iemand aan te houden. -/
@[artikel "6:1:7" 1]
def art6_1_7_doorzoeken (belastMetTenuitvoerlegging terAanhouding : Bool) : Bool := belastMetTenuitvoerlegging && terAanhouding

/-- Art. 6:1:7 lid 2: opsporingsbevoegdheden om een voortvluchtige te vinden: alleen voor een misdrijf dat zwaar genoeg is voor die bevoegdheid, en met
machtiging als het eigen artikel die vraagt. -/
@[artikel "6:1:7" 2]
def art6_1_7_opsporen (vervolgdOfVrijheidsstraf feitZwaarGenoeg machtigingNodig machtiging bevelVolledig : Bool) : Bool :=
  vervolgdOfVrijheidsstraf && feitZwaarGenoeg && (!machtigingNodig || machtiging) && bevelVolledig

/-- **Wie alleen een geldboete open heeft staan, mag niet worden afgeluisterd of gevolgd om hem te vinden.** -/
theorem art6_1_7_boete (a b c d : Bool) : art6_1_7_opsporen false a b c d = false := rfl

/-- Art. 6:1:9: van iedereen kan worden gevorderd wat redelijkerwijs nodig is, behalve van wie zich kan verschonen (art. 96a lid 3). -/
@[artikel "6:1:9"]
def art6_1_9_inlichtingen (redelijkerwijsNodig verschoningsgerechtigd : Bool) : Bool := redelijkerwijsNodig && !verschoningsgerechtigd

/-- Art. 6:1:11: een geldboete die niet voor gratie in aanmerking komt (hoogstens € 340, art. 6:7:1 lid 3) kan de minister stoppen als doorgaan geen
redelijk doel dient. -/
@[artikel "6:1:11" 1, artikel "6:1:11" 2]
def art6_1_11_beeindigen (gratieMogelijk redelijkDoel : Bool) : Bool := !gratieMogelijk && !redelijkDoel

/-- Art. 6:1:12: kosten en opbrengst zijn voor de staat, behalve de opbrengst van de schadevergoedingsmaatregel. -/
@[artikel "6:1:12" 1, artikel "6:1:12" 2]
def art6_1_12_voorStaat (schadevergoedingsmaatregel : Bool) : Bool := !schadevergoedingsmaatregel

/-- Art. 6:1:13: wat de staat aan een veroordeelde moet betalen, wordt verrekend met zijn openstaande schulden uit onherroepelijke beslissingen. -/
@[artikel "6:1:13" 1, artikel "6:1:13" 2]
def art6_1_13_uitbetaling (tegoed openstaandOnherroepelijk : Nat) : Nat := tegoed - openstaandOnherroepelijk

/-- **De schadevergoeding voor ten onrechte vastzitten gaat eerst naar oude boetes.** -/
theorem art6_1_13_oudeBoete : art6_1_13_uitbetaling 1300 1300 = 0 := rfl

/-- Art. 6:1:14 en 6:1:15: ook voor jeugdigen, met advies van de raad voor de kinderbescherming over de plaats; nadere regels zijn verplicht. -/
@[artikel "6:1:14" 1, artikel "6:1:14" 2, artikel "6:1:15" 1, artikel "6:1:15" 2, artikel "6:1:15" 3, artikel "6:1:15" 4]
def art6_1_14_geldtVoorJeugd (wetBepaaltAnders : Bool) : Bool := !wetBepaaltAnders

/-! ## Einde van de bevoegdheid tot tenuitvoerlegging (art. 6:1:21–6:1:24) -/

/-- Art. 6:1:21: de dood maakt een einde aan elke straf en maatregel, behalve de ontneming. -/
@[artikel "6:1:21"]
def art6_1_21_naDood (ontneming : Bool) : Bool := ontneming

/-- **Art. 6:1:22 lid 2: de tenuitvoerleggingstermijn is een derde langer dan de verjaringstermijn.** In dagen; `none`: het feit verjaart niet, dus is er
ook geen termijn voor de uitvoering. -/
@[artikel "6:1:22" 1, artikel "6:1:22" 2]
def art6_1_22_termijn (verjaringJaren : Option Nat) : Option Nat := verjaringJaren.map fun n => metDerde (jaar n)

/-- De termijnen van art. 70 Sr: drie, zes, twaalf en twintig jaar worden vier, acht, zestien en zesentwintig jaar en acht maanden. -/
theorem art6_1_22_tabel : art6_1_22_termijn (some 3) = some (jaar 4) ∧ art6_1_22_termijn (some 6) = some (jaar 8) ∧
    art6_1_22_termijn (some 12) = some (jaar 16) ∧ art6_1_22_termijn (some 20) = some (jaar 26 + 240) := by decide

/-- De loop van de termijn (art. 6:1:23). -/
@[artikel "6:1:23" 1, artikel "6:1:23" 2, artikel "6:1:23" 3, artikel "6:1:23" 4, artikel "6:1:23" 6]
structure Uitvoeringstermijn where
  uitvoerbaarSinds : Dag
  /-- Lid 2 en 6: ontsnapping, herroeping van de voorwaardelijke invrijheidstelling of afstand door een vreemde staat: de termijn begint opnieuw. -/
  opnieuw : Option Dag := none
  /-- Lid 3, 5, 7 en 8: dagen waarin de termijn stilstond: schorsing, detentie, ongeoorloofde afwezigheid, uitvoering elders, schuldsanering of
  afkoelingsperiode. -/
  stilstand : Nat := 0
  /-- Lid 4: geldboete voor een overtreding met betaling in termijnen of uitstel. -/
  boeteInTermijnen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:1:22 en 6:1:23: de laatste dag waarop de straf nog kan worden uitgevoerd. Lezing: de termijn begint op de dag na die van lid 1, 2 of 6. -/
@[artikel "6:1:22" 1, artikel "6:1:23" 1, artikel "6:1:23" 2, artikel "6:1:23" 3, artikel "6:1:23" 4, artikel "6:1:23" 5, artikel "6:1:23" 6,
  artikel "6:1:23" 7, artikel "6:1:23" 8]
def Uitvoeringstermijn.laatsteDag (t : Uitvoeringstermijn) (verjaringJaren : Option Nat) : Option Dag :=
  (art6_1_22_termijn verjaringJaren).map fun n =>
    let extra : Nat := if t.boeteInTermijnen then jaar 2 else 0
    let start : Nat := t.opnieuw.getD t.uitvoerbaarSinds
    start + n + extra + t.stilstand

/-- **Wie ontsnapt, kan niet op tijd rekenen.** Bij ontsnapping begint een nieuwe termijn, en die loopt niet zolang hij weg is (lid 2 en 3): elke dag op de
vlucht schuift het einde een dag op. -/
theorem Uitvoeringstermijn.voortvluchtig (u o k n : Nat) (weg : Nat) (h : art6_1_22_termijn (some n) = some (k + 1)) :
    ∃ d : Nat, (Uitvoeringstermijn.mk u (some o) weg false).laatsteDag (some n) = some d ∧ o + weg < d := by
  refine ⟨o + (k + 1) + 0 + weg, ?_, by omega⟩
  simp [Uitvoeringstermijn.laatsteDag, h]

/-- Art. 6:1:24: na overdracht van de vervolging geen uitvoering hier, tenzij de andere staat ervan afziet. -/
@[artikel "6:1:24"]
def art6_1_24_uitvoerbaar (vervolgingOvergedragen andereStaatZietAf : Bool) : Bool := !vervolgingOvergedragen || andereStaatZietAf

/-- Art. 6:1:25: de raad voor de kinderbescherming houdt toezicht op de jeugdreclassering; vrijwillige begeleiding kan tot drieëntwintig jaar. -/
@[artikel "6:1:25" 1, artikel "6:1:25" 2]
def art6_1_25_vrijwilligeBegeleiding (leeftijdBijFeit : Nat) : Bool := decide (leeftijdBijFeit < 23)

/-! ## Evenredige vermindering, afgerond naar boven -/

/-- **Een straf die naar evenredigheid afneemt met wat al is voldaan**, "afronding naar boven … tot het naaste aantal gehele dagen" (art. 6:3:3, 6:3:10 en
6:4:7). -/
def evenredigeRest (dagen totaal voldaan : Nat) : Nat := (dagen * (totaal - voldaan) + (totaal - 1)) / totaal

/-- Is er nog iets open, dan blijft er minstens een dag over. -/
theorem evenredigeRest_minstensEen (dagen totaal voldaan : Nat) (hd : 0 < dagen) (h : voldaan < totaal) : 1 ≤ evenredigeRest dagen totaal voldaan := by
  have ht : 0 < totaal := by omega
  have h1 : 1 ≤ dagen * (totaal - voldaan) := Nat.mul_pos hd (by omega)
  exact (Nat.le_div_iff_mul_le ht).mpr (by omega)

/-- Is alles voldaan, dan blijft er niets over. -/
theorem evenredigeRest_voldaan (dagen totaal : Nat) (h : 0 < totaal) : evenredigeRest dagen totaal totaal = 0 := by
  simp only [evenredigeRest, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

end Wetgeving.WetboekVanStrafvordering
