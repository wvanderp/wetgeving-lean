import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging

import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrijking

/-!
# Burgerlijk Wetboek Boek 3, titel 5: bezit en houderschap (art. 3:107–3:125)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Bezit is een feit met rechtsgevolgen: het zegt niets over wie eigenaar is. De feiten (macht, bedoeling naar verkeersopvatting, goede trouw) zijn invoer; hier staat wat er uit volgt.
Titel 6 (Bewind) bestaat alleen uit art. 3:126, "Gereserveerd".
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wie bezit, wie houdt (art. 3:107–3:111) -/

/-- Hoe iemand een goed houdt (art. 3:107). -/
@[artikel "3:107" 1, artikel "3:107" 2, artikel "3:107" 3, artikel "3:107" 4]
structure Houding where
  /-- Voor zichzelf: bezit. Voor een ander: houderschap. -/
  voorZichzelf : Bool
  /-- Iemand anders heeft het goed voor hem onder zich: middellijk. -/
  viaAnder : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:107" 1]
def Houding.bezitter (h : Houding) : Bool := h.voorZichzelf

/-- Een verhuurder is middellijk bezitter, zijn huurder onmiddellijk houder, en wie onderverhuurt middellijk houder. -/
@[artikel "3:107" 2, artikel "3:107" 3, artikel "3:107" 4]
def Houding.onmiddellijk (h : Houding) : Bool := !h.viaAnder

/-- Wat er over het houden vaststaat (art. 3:108–3:111). -/
@[artikel "3:108", artikel "3:109", artikel "3:110", artikel "3:111"]
structure Houdfeiten where
  /-- Art. 3:109: bewezen dat hij het voor een ander houdt, naar verkeersopvatting en uiterlijke feiten (art. 3:108). -/
  bewezenVoorAnder : Bool := false
  /-- Art. 3:110: hij verkreeg ter uitvoering van een rechtsverhouding die strekt tot houden voor de ander. -/
  rechtsverhoudingTotHoudenVoorAnder : Bool := false
  /-- Art. 3:111: begonnen als houder krachtens een rechtsverhouding, zoals huur of lening. -/
  begonnenAlsHouder : Bool := false
  /-- Art. 3:111: veranderd door een handeling van wie hij voor hield, zoals verkoop aan de huurder. -/
  handelingVanDieAnder : Bool := false
  /-- Art. 3:111: hij sprak diens recht tegen. Alleen anders gaan denken is geen tegenspraak. -/
  tegenspraak : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:108–3:111: houdt hij voor zichzelf? Zonder bewijs van het tegendeel wel. -/
@[artikel "3:108", artikel "3:109", artikel "3:110", artikel "3:111"]
def Houdfeiten.voorZichzelf (h : Houdfeiten) : Bool :=
  if h.begonnenAlsHouder then h.handelingVanDieAnder || h.tegenspraak else !(h.bewezenVoorAnder || h.rechtsverhoudingTotHoudenVoorAnder)

/-- **Wie iets leent, wordt niet vanzelf bezitter, hoe lang hij het ook houdt.** Daarvoor moet hij de eigenaar tegenspreken of moet de eigenaar iets doen. -/
theorem art3_111_lener (h : Houdfeiten) (h1 : h.begonnenAlsHouder = true) (h2 : h.handelingVanDieAnder = false) (h3 : h.tegenspraak = false) : h.voorZichzelf = false := by
  simp [Houdfeiten.voorZichzelf, h1, h2, h3]

/-! ## Bezit krijgen en verliezen (art. 3:112–3:117) -/

/-- Hoe men bezit krijgt (art. 3:112). -/
@[artikel "3:112", artikel "3:113" 1, artikel "3:113" 2, artikel "3:114", artikel "3:115", artikel "3:116"]
inductive Bezitsverkrijging where
  /-- Art. 3:113. `feitelijkeMacht`: hij verschafte zich de feitelijke macht. `bijAnderInBezit`: het goed was in het bezit van een ander. `alleenLosseDaden`: enkele op zichzelf staande machtsuitoefeningen. -/
  | inbezitneming (feitelijkeMacht bijAnderInBezit alleenLosseDaden : Bool)
  /-- Art. 3:114: de bezitter stelt de verkrijger in staat dezelfde macht uit te oefenen. -/
  | overdrachtVanMacht (inStaatGesteld : Bool)
  /-- Art. 3:115 onder a: de vervreemder houdt de zaak voortaan voor de verkrijger. -/
  | vervreemderHoudtVoorVerkrijger
  /-- Art. 3:115 onder b: de verkrijger had de zaak al als houder voor de vervreemder. -/
  | verkrijgerWasHouder
  /-- Art. 3:115 onder c: een derde houdt voortaan voor de verkrijger; telt pas na erkenning door of mededeling aan die derde. -/
  | derdeHoudt (erkendOfMeegedeeld : Bool)
  /-- Art. 3:116: opvolging onder algemene titel, met alle hoedanigheden en gebreken. -/
  | algemeneTitel
  deriving DecidableEq, Repr

@[artikel "3:112", artikel "3:113" 1, artikel "3:113" 2, artikel "3:114", artikel "3:115", artikel "3:116"]
def Bezitsverkrijging.geslaagd : Bezitsverkrijging → Bool
  | .inbezitneming macht bijAnder los => macht && !(bijAnder && los)
  | .overdrachtVanMacht b | .derdeHoudt b => b
  | .vervreemderHoudtVoorVerkrijger | .verkrijgerWasHouder | .algemeneTitel => true

/-- De drie wegen van art. 3:115: een tweezijdige verklaring, zonder dat de zaak van plaats verandert. -/
@[artikel "3:115"]
def Bezitsverkrijging.zonderFeitelijkeHandeling : Bezitsverkrijging → Bool
  | .vervreemderHoudtVoorVerkrijger | .verkrijgerWasHouder | .derdeHoudt _ => true
  | _ => false

/-- **De buurman die twee keer het pad oversteekt, neemt de grond niet in bezit.** Staat er niemand anders als bezitter tegenover, dan kan een losse daad wel genoeg zijn. -/
theorem art3_113_pad : (Bezitsverkrijging.inbezitneming true true true).geslaagd = false ∧ (Bezitsverkrijging.inbezitneming true false true).geslaagd = true := by decide

/-- Art. 3:115 onder a met art. 3:90 lid 2: levering waarbij de zaak bij de verkoper blijft, werkt niet tegen iemand met een ouder recht op de zaak. -/
@[artikel "3:115", artikel "3:90" 2]
def Bezitsverkrijging.werktTegenOudere (b : Bezitsverkrijging) (laterInHandenVerkrijger ouderGerechtigdeStemdeIn : Bool) : Bool := b.geslaagd && match b with
  | .vervreemderHoudtVoorVerkrijger => art3_90_lid2_werktTegenOudere laterInHandenVerkrijger ouderGerechtigdeStemdeIn
  | _ => true

/-- **Wie een fiets koopt en hem bij de verkoper laat staan, bezit hem wel, maar kan dat niet tegenwerpen aan iemand met een ouder recht erop.** -/
theorem art3_115_bijVerkoper : Bezitsverkrijging.vervreemderHoudtVoorVerkrijger.geslaagd = true ∧ Bezitsverkrijging.vervreemderHoudtVoorVerkrijger.werktTegenOudere false false = false := by decide

/-- Hoe bezit eindigt (art. 3:117). -/
@[artikel "3:117" 1, artikel "3:117" 2]
inductive Bezitsverlies where
  | kennelijkPrijsgegeven
  | anderKreegBezit
  /-- Iets anders, zoals kwijtraken; het bezit duurt dan voort (lid 2). -/
  | anders
  deriving DecidableEq, Repr

@[artikel "3:117" 1, artikel "3:117" 2]
def Bezitsverlies.eindigt : Bezitsverlies → Bool
  | .kennelijkPrijsgegeven | .anderKreegBezit => true
  | .anders => false

/-- **Wie zijn ring verliest, blijft bezitter tot iemand anders hem in bezit neemt.** -/
theorem art3_117_ring : Bezitsverlies.anders.eindigt = false := rfl

/-! ## Goede trouw en vermoedens (art. 3:118 en 3:119) -/

/-- Art. 3:118 lid 1: hij zag zichzelf als rechthebbende en mocht dat redelijkerwijs ook. -/
@[artikel "3:118" 1]
def art3_118_teGoederTrouw (beschouwtZichAlsRechthebbende mochtDatOok : Bool) : Bool := beschouwtZichAlsRechthebbende && mochtDatOok

/-- Art. 3:118 lid 2 en 3: de goede trouw bij het begin telt, en wie haar betwist moet het ontbreken bewijzen. `ontbrekenBewezenBijBegin`: bewezen dat zij toen ontbrak; wat hij later hoorde doet niet mee. -/
@[artikel "3:118" 2, artikel "3:118" 3]
def art3_118_geldtAlsTeGoederTrouw (ontbrekenBewezenBijBegin _laterGehoord : Bool) : Bool := !ontbrekenBewezenBijBegin

/-- **Later horen dat het goed van een ander is, maakt een bezitter niet te kwader trouw.** Wel telt het moment waarop de rechthebbende zijn recht inroept (art. 3:121 lid 3). -/
theorem art3_118_eenmaal : art3_118_geldtAlsTeGoederTrouw false true = true := rfl

/-- Art. 3:119: de bezitter wordt vermoed rechthebbende te zijn. Bij een registergoed wijkt dat als vaststaat dat de wederpartij of diens voorganger het ooit was, en de bezitter geen latere ingeschreven verkrijging kan tonen. -/
@[artikel "3:119" 1, artikel "3:119" 2]
def art3_119_vermoedRechthebbende (g : Goed) (wederpartijWasOoitRechthebbende bezitterHeeftIngeschrevenTitel : Bool) : Bool :=
  !(g.registergoed && wederpartijWasOoitRechthebbende && !bezitterHeeftIngeschrevenTitel)

/-- **Voor een fiets helpt het de oude eigenaar niet dat hij ooit eigenaar was, voor een huis wel.** Bij de fiets moet hij bewijzen dat de bezitter het niet is. -/
theorem art3_119_fietsEnHuis : art3_119_vermoedRechthebbende voorbeeldFiets true false = true ∧ art3_119_vermoedRechthebbende voorbeeldGrond true false = false := by decide

/-! ## Afrekenen met de rechthebbende (art. 3:120–3:124) -/

/-- Wat er tijdens het bezit is ontvangen en uitgegeven, in centen. Alleen afgescheiden natuurlijke en opeisbare burgerlijke vruchten tellen (`Vruchtsoort.zelfstandig`). -/
@[artikel "3:120" 1, artikel "3:120" 2, artikel "3:121" 1, artikel "3:121" 2, artikel "3:121" 3]
structure Bezitsrekening where
  /-- Vruchten voordat de rechthebbende zijn recht inriep. -/
  vruchtenVoorInroepen : Nat := 0
  /-- Vruchten daarna. -/
  vruchtenNaInroepen : Nat := 0
  overigeVoordelen : Nat := 0
  /-- Kosten ten behoeve van het goed, voor het inroepen. -/
  kosten : Nat := 0
  /-- Schade waarvoor de bezitter uit hoofde van zijn bezit jegens derden aansprakelijk is (titel 3 van Boek 6, nog niet in Lean). -/
  schadeDerden : Nat := 0
  /-- Het deel van de kosten dat de bezitter via ongerechtvaardigde verrijking kan vragen (art. 6:212, zie ook Bezitsrekening.metVerrijking). -/
  kostenAlsVerrijking : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3:120 lid 1 en 3:121 lid 1 en 3: de vruchten die de bezitter moet afgeven. Te goeder trouw houdt hij wat er kwam voordat de rechthebbende zijn recht inriep. -/
@[artikel "3:120" 1, artikel "3:121" 1, artikel "3:121" 3]
def Bezitsrekening.afTeGeven (r : Bezitsrekening) (teGoederTrouw : Bool) : Nat := if teGoederTrouw then r.vruchtenNaInroepen else r.vruchtenVoorInroepen + r.vruchtenNaInroepen

/-- Art. 3:120 lid 2 en 3:121 lid 2: wat de bezitter vergoed krijgt. Te goeder trouw: kosten en schade, voor zover de vruchten en voordelen dat niet al dekken; de rechter kan matigen (`matiging`: het maximum dat hij redelijk vindt). Te kwader trouw: alleen de verrijking. -/
@[artikel "3:120" 2, artikel "3:121" 2]
def Bezitsrekening.vergoeding (r : Bezitsrekening) (teGoederTrouw : Bool) (matiging : Option Nat := none) : Nat :=
  if teGoederTrouw then
    let vol := (r.kosten + r.schadeDerden) - (r.vruchtenVoorInroepen + r.overigeVoordelen)
    matiging.elim vol (min vol)
  else r.kostenAlsVerrijking

/-- Art. 3:121 lid 2 met art. 6:212: bereken de vergoeding van de bezitter te
kwader trouw binnen de grenzen van ongerechtvaardigde verrijking ten koste van hem. -/
@[artikel "3:121" 2]
def Bezitsrekening.metVerrijking (r : Bezitsrekening) (verrijking : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Bezitsrekening :=
  { r with kostenAlsVerrijking := art6_212_vergoeding r.kosten verrijking redelijkMaximum verminderingen }

/-- De bezitter te kwader trouw ontvangt bij verrijking alleen het laagste
bedrag uit gemaakte kosten, verrijking en de redelijke grens. -/
theorem art3_121_ongerechtvaardigdeVerrijking :
    let r : Bezitsrekening := { kosten := 500 }
    (r.metVerrijking 300).vergoeding false = 300 ∧
    (r.metVerrijking 700).vergoeding false = 500 ∧
    (r.metVerrijking 700 (some 250)).vergoeding false = 250 := by decide

/-- **De bezitter te goeder trouw hoeft nooit bij te betalen over de tijd voor de opeising, ook niet als hij meer kreeg dan hij uitgaf.** -/
theorem art3_120_overschot (r : Bezitsrekening) (h : r.vruchtenNaInroepen = 0) (hv : r.kosten + r.schadeDerden ≤ r.vruchtenVoorInroepen) : r.afTeGeven true = 0 ∧ r.vergoeding true = 0 := by
  simp [Bezitsrekening.afTeGeven, Bezitsrekening.vergoeding, h]; omega

/-- **Kwade trouw levert nooit minder afgifte op.** -/
theorem art3_121_meer (r : Bezitsrekening) : r.afTeGeven true ≤ r.afTeGeven false := by simp [Bezitsrekening.afTeGeven]

/-- Art. 3:120 lid 4: ook wie weet dat de levering nog moet gebeuren, maar meent en mocht menen dat hij het bezit rechtmatig heeft, wordt als bezitter te goeder trouw behandeld. -/
@[artikel "3:120" 4]
def art3_120_lid4_alsTeGoederTrouw (teGoederTrouw meentRechtmatigBezit mochtDatMenen : Bool) : Bool := teGoederTrouw || (meentRechtmatigBezit && mochtDatMenen)

/-- **De koper die vast in het huis trekt voor de akte passeert, is geen bezitter te goeder trouw, maar rekent wel zo af.** Hij weet immers dat hij nog geen eigenaar is. -/
theorem art3_120_vroegIngetrokken : art3_118_teGoederTrouw false false = false ∧ art3_120_lid4_alsTeGoederTrouw (art3_118_teGoederTrouw false false) true true = true := by decide

/-- Art. 3:120 lid 3 en 3:122: de bezitter te goeder trouw mag afgifte opschorten tot hij zijn vergoeding heeft. Draagt de rechthebbende het goed op zijn eigen kosten aan hem over, dan moet de bezitter meewerken en is de rechthebbende van de vergoeding af. -/
@[artikel "3:120" 3, artikel "3:122"]
def art3_120_magOpschorten (teGoederTrouw : Bool) (openstaand : Nat) (overdrachtAangeboden : Bool) : Bool := teGoederTrouw && decide (0 < openstaand) && !overdrachtAangeboden

/-- Art. 3:123: in plaats van geld kan de bezitter wat hij aanbracht weghalen, als hij de zaak in de oude toestand brengt. Dit geldt te goeder én te kwader trouw. -/
@[artikel "3:123"]
def art3_123_magWegnemen (herstelt : Bool) : Bool := herstelt

/-- Art. 3:124: eist de rechthebbende het goed bij een houder op, dan gelden art. 3:120–3:123 voor die houder, naar zijn verhouding tot degene voor wie hij hield. `recht`: wat hem in die verhouding toekomt; meer krijgt hij niet. -/
@[artikel "3:124"]
def art3_124_vergoedingHouder (r : Bezitsrekening) (teGoederTrouw : Bool) (recht : Nat) : Nat := min (r.vergoeding teGoederTrouw) recht

/-! ## De bezitsactie (art. 3:125) -/

/-- Een vordering wegens verlies of stoornis van het bezit. -/
@[artikel "3:125" 1, artikel "3:125" 2]
structure Bezitsactie where
  /-- De eiser had het bezit. -/
  eiserHadBezit : Bool := true
  /-- De dag van het verlies of de stoornis. -/
  verliesOp : Dag
  ingesteldOp : Dag
  /-- Lid 2: de verweerder heeft een beter recht. -/
  verweerderBeterRecht : Bool := false
  /-- Lid 2: hij nam of stoorde met geweld of heimelijk. -/
  geweldOfHeimelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:125 lid 1 en 2. De vordering moet binnen een jaar; een beter recht helpt de verweerder niet als hij geweld gebruikte of heimelijk te werk ging. -/
@[artikel "3:125" 1, artikel "3:125" 2]
def Bezitsactie.toewijsbaar (b : Bezitsactie) : Bool :=
  b.eiserHadBezit && decide (b.verliesOp ≤ b.ingesteldOp) && decide (b.ingesteldOp ≤ jarenLater b.verliesOp 1) && (!b.verweerderBeterRecht || b.geweldOfHeimelijk)

/-- **De eigenaar die zijn fiets 's nachts bij de dief terughaalt, verliest de bezitsactie.** De tekst beschermt het bezit, niet het recht: de dief was bezitter en de eigenaar ging heimelijk te werk. (Misbruik van recht, art. 3:13, blijft mogelijk.) -/
theorem art3_125_eigenrichting (d op : Dag) (h1 : d ≤ op) (h2 : op ≤ jarenLater d 1) :
    Bezitsactie.toewijsbaar { verliesOp := d, ingesteldOp := op, verweerderBeterRecht := true, geweldOfHeimelijk := true } = true := by simp [Bezitsactie.toewijsbaar, h1, h2]

/-- Openlijk en zonder geweld terugnemen kan de eigenaar wel. -/
theorem art3_125_openlijk (d op : Dag) : Bezitsactie.toewijsbaar { verliesOp := d, ingesteldOp := op, verweerderBeterRecht := true } = false := by simp [Bezitsactie.toewijsbaar]

/-- Art. 3:125 lid 3: een vordering uit onrechtmatige daad (art. 6:162) staat los van dat jaar, en staat ook open voor een houder zoals een huurder, die de bezitsactie zelf niet heeft. -/
@[artikel "3:125" 3]
def art3_125_lid3_onrechtmatigeDaad (_h : Houding) (grondenAanwezig : Bool) : Bool := grondenAanwezig

theorem art3_125_huurder (g : Bool) : art3_125_lid3_onrechtmatigeDaad { voorZichzelf := false } g = g ∧ (Houding.mk false false).bezitter = false := by simp [art3_125_lid3_onrechtmatigeDaad, Houding.bezitter]

end Wetgeving.BurgerlijkWetboek
