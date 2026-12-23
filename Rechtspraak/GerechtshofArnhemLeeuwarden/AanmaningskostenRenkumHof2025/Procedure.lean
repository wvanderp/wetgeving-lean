import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangsom
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.NietTijdigBeslissen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.Gemeentewet.H15.Belastingen
import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning
import Wetgeving.Rijk.KostenwetInvorderingRijksbelastingen.H01.Kosten

/-!
# Hof Arnhem-Leeuwarden 18 maart 2025: de aanmaning, de termijnen en de dwangsom

De datums en bedragen uit rov. 1.1–1.6 en 2.8, nagerekend met de wet. Het aanslagbedrag, de dagtekening van de aanslag
en de zittingsdag komen uit de uitspraak van de rechtbank
([ECLI:NL:RBGEL:2023:2695](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBGEL:2023:2695), inleiding en rov. 1).
-/

namespace Rechtspraak.AanmaningskostenRenkumHof2025

open Wetgeving Awb

def aanslag : Datum := ⟨2021, 2, 27⟩
@[overweging "1.1"] def aanmaning : Datum := ⟨2022, 5, 28⟩
@[overweging "1.2"] def bezwaar : Datum := ⟨2022, 5, 30⟩
@[overweging "1.3"] def ingebrekestelling : Datum := ⟨2022, 9, 8⟩
@[overweging "1.4"] def beroep : Datum := ⟨2022, 9, 26⟩
@[overweging "1.5"] def uitspraakOpBezwaar : Datum := ⟨2022, 10, 7⟩
@[overweging "1.6"] def dwangsombeschikking : Datum := ⟨2022, 10, 10⟩
@[overweging "2.8"] def tweedeBeroep : Datum := ⟨2022, 11, 25⟩
def zittingRechtbank : Datum := ⟨2023, 3, 2⟩

/-! ## De aanmaning -/

/-- Rov. 2.2 en 2.3: de aanslag was invorderbaar en voor een som van € 307,91 kost een aanmaning in 2022 € 8. -/
@[overweging "2.2", overweging "2.3"]
theorem aanmaning_acht_euro :
    Invorderingswet1990.art9_lid1_invorderbaar aanslag.nr < aanmaning.nr ∧
    KostenwetInvorderingRijksbelastingen.art2_aanmaningskosten
      KostenwetInvorderingRijksbelastingen.tarief2022 30791 = 8 := by decide

/-! ## Niet tijdig beslist -/

def eindeBezwaartermijn : Datum := ⟨2022, 7, 11⟩
def uitersteBeslisdag : Datum := ⟨2022, 8, 22⟩

set_option maxRecDepth 8000 in
/-- De bezwaartermijn loopt tot en met maandag 11 juli 2022 (zes weken eindigen op een zaterdag). Aangenomen is dat de
aanmaning op haar dagtekening is bekendgemaakt. -/
theorem bezwaartermijn :
    art6_8_laatsteDag (AlgemeneWetInzakeRijksbelastingen.art22j_beginpunt aanmaning.nr aanmaning.nr)
      = some eindeBezwaartermijn.nr ∧
    art6_9_tijdig eindeBezwaartermijn.nr ⟨bezwaar.nr, none⟩ = true := by decide

set_option maxRecDepth 8000 in
/-- Rov. 2.5: de beslistermijn van art. 7:10 lid 1 Awb eindigt op 22 augustus 2022, dus vóór de ingebrekestelling. Het
hof noemt die datum niet. Ook hier: zonder adviescommissie en zonder verdaging. -/
@[overweging "2.5"]
theorem nietTijdig_beslist :
    art7_10_uitersteBeslisdag eindeBezwaartermijn.nr false false = some uitersteBeslisdag.nr ∧
    uitersteBeslisdag.nr < ingebrekestelling.nr := by decide

/-- De langere termijn van art. 236 lid 2 Gemeentewet geldt niet: die is voor de heffingsambtenaar, en hier besliste de
invorderingsambtenaar. -/
theorem geenKalenderjaartermijn (b : Bool) :
    Gemeentewet.art236_lid2_vanToepassing (Gemeentewet.art231_lid2_ambtenaar .ontvanger) b = false := rfl

/-- Dat maakt verschil. Met die termijn had er tot en met 31 december 2022 kunnen worden beslist en was het beroep
te vroeg geweest. -/
theorem metKalenderjaartermijn_teVroeg :
    art6_12_kanIndienen (Gemeentewet.art236_lid2_uitersteBeslisdag bezwaar) (some ingebrekestelling.nr) false beroep.nr
      = false := by decide

/-- Rov. 2.6: het beroep van 26 september 2022 kon worden ingesteld: er waren meer dan twee weken verstreken na de
ingebrekestelling. -/
@[overweging "2.6"]
theorem beroep_mogelijk :
    art6_12_kanIndienen uitersteBeslisdag.nr (some ingebrekestelling.nr) false beroep.nr = true := by decide

/-! ## Het beroep tegen de uitspraak op bezwaar -/

def eindeBeroepstermijn : Datum := ⟨2022, 11, 18⟩

set_option maxRecDepth 8000 in
/-- Rov. 2.8: de beroepstermijn eindigt op vrijdag 18 november 2022. Een stuk dat zonder post op 25 november binnenkomt,
is te laat. Aangenomen is dat de uitspraak op haar dagtekening is bekendgemaakt. -/
@[overweging "2.8"]
theorem tweedeBeroep_teLaat :
    art6_8_laatsteDag
      (AlgemeneWetInzakeRijksbelastingen.art26c_beginpunt uitspraakOpBezwaar.nr uitspraakOpBezwaar.nr)
      = some eindeBeroepstermijn.nr ∧
    art6_9_tijdig eindeBeroepstermijn.nr ⟨tweedeBeroep.nr, none⟩ = false := by decide

/-- 25 november is precies de laatste dag waarop een beroepschrift per post nog mag binnenkomen (art. 6:9 lid 2 Awb). Was
het uiterlijk op 18 november gepost en is 25 november de dag van ontvangst, dan was het op tijd. Het hof zegt niet hoe
het is ingediend. -/
theorem tweedeBeroep_perPost_opTijd :
    art6_9_tijdig eindeBeroepstermijn.nr ⟨tweedeBeroep.nr, some eindeBeroepstermijn.nr⟩ = true := by decide

/-- Rov. 2.12: "reeds maanden daarvoor". Tussen de uitspraak op bezwaar en de zitting lagen 146 dagen. -/
@[overweging "2.12"]
theorem zitting_maandenLater : zittingRechtbank.nr - uitspraakOpBezwaar.nr = 146 := by decide

/-! ## De dwangsom -/

/-- De dwangsom in euro als de ingebrekestelling op dag `ontvangen` binnenkwam. -/
def dwangsom (ontvangen : Dag) : Option Nat :=
  (art4_17_eersteDwangsomdag false uitersteBeslisdag.nr ontvangen {}).map (art4_17_dwangsom · uitspraakOpBezwaar.nr)

/-- Rov. 1.6: € 322 is veertien dagen à € 23. Dat klopt als de ingebrekestelling op 9 september 2022 is ontvangen. Bij
ontvangst op 8 september komt er in de telling van `art4_17_eersteDwangsomdag` een vijftiende dag bij: € 357. -/
@[overweging "1.6"]
theorem dwangsom_322 :
    dwangsom (ingebrekestelling.nr + 1) = some 322 ∧ dwangsom ingebrekestelling.nr = some 357 := by decide

/-- De dwangsom is op tijd vastgesteld (art. 4:18 Awb). De laatste dwangsomdag is de dag vóór de uitspraak op
bezwaar. -/
theorem dwangsom_opTijdVastgesteld :
    dwangsombeschikking.nr ≤ art4_18_uitersteVaststelling (uitspraakOpBezwaar.nr - 1) := by decide

end Rechtspraak.AanmaningskostenRenkumHof2025
