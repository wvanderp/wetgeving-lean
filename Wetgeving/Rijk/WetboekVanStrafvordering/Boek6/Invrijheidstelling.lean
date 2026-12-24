import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6: vrijheidsstraffen, voorwaardelijke invrijheidstelling en proeftijd
(art. 6:1:18–6:1:20, 6:2:1–6:2:14, 6:6:8 en 6:6:9)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Straffen in dagen met `jaar` en `maand` van het Wetboek van Strafrecht (een maand
is dertig dagen, een jaar twaalf maanden).
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (jaar maand)

/-! ## Opneming, aanvang en einde (art. 6:2:1–6:2:9) -/

/-- Op grond waarvan iemand wordt opgenomen (art. 6:2:1). -/
@[artikel "6:2:1" 1, artikel "6:2:1" 2, artikel "6:2:1" 3, artikel "6:2:1" 4]
inductive Opnemingstitel where
  | bevel
  | vonnisOfUittreksel
  | lastMinister
  deriving DecidableEq, Repr

/-- Art. 6:2:1: zonder een van deze titels geen opneming. -/
@[artikel "6:2:1" 1]
def art6_2_1_opneming (titel : Option Opnemingstitel) : Bool := titel.isSome

/-- Art. 6:2:2: de straf gaat in op de dag dat het vonnis onherroepelijk wordt voor wie voor dit feit vastzit; anders bij de tenuitvoerlegging. -/
@[artikel "6:2:2"]
def art6_2_2_ingang (inVoorlopigeHechtenisVoorDitFeit : Bool) (onherroepelijk tenuitvoerlegging : Dag) : Dag :=
  if inVoorlopigeHechtenisVoorDitFeit then onherroepelijk else tenuitvoerlegging

/-- Art. 6:2:3: opschorting bij een psychische stoornis die na het vonnis ontstond; een geldstraf loopt door via de curator. -/
@[artikel "6:2:3" 1, artikel "6:2:3" 2, artikel "6:2:3" 3, artikel "6:2:3" 4, artikel "6:2:3" 5]
def art6_2_3_opschorten (stoornisNaVonnis tenuitvoerleggingBegonnen vrijheidsstraf : Bool) : Bool :=
  stoornisNaVonnis && !tenuitvoerleggingBegonnen && vrijheidsstraf

/-- Art. 6:2:4: strafonderbreking in uitzonderlijke gevallen, zo kort mogelijk; voor wie hier niet mag verblijven voor onbepaalde tijd. -/
@[artikel "6:2:4" 1, artikel "6:2:4" 2]
def art6_2_4_onbepaald (zonderRechtmatigVerblijf : Bool) : Bool := zonderRechtmatigVerblijf

/-- Art. 6:2:5: vrij op de laatste dag, bij het vervallen van het bevel, of binnen drie uur na het bevel van de minister. In uren. -/
@[artikel "6:2:5" 1, artikel "6:2:5" 2, artikel "6:2:5" 3, artikel "6:2:5" 4]
def art6_2_5_vrijUiterlijk (bevelOntvangen : Nat) (terugInInrichting : Option Nat) : Nat := max bevelOntvangen (terugInInrichting.getD 0) + 3

/-- Een onherroepelijke vrijheidsstraf die moet worden uitgezeten. -/
structure Vrijheidsstraf where
  dagen : Nat
  /-- Lid 2 onder a: een deel is voorwaardelijk opgelegd. -/
  deelsVoorwaardelijk : Bool := false
  /-- Lid 2 onder b: het gaat om een alsnog uitgevoerde voorwaardelijke straf. -/
  alsnogTenUitvoer : Bool := false
  /-- Vervangende hechtenis telt niet mee bij het samentellen (art. 6:2:6 onder b). -/
  vervangend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:2:6: straffen aaneensluitend; geheel onvoorwaardelijke straffen gelden samen als één straf voor de voorwaardelijke invrijheidstelling. -/
@[artikel "6:2:6"]
def art6_2_6_samen (straffen : List Vrijheidsstraf) : Nat :=
  ((straffen.filter fun s => !s.deelsVoorwaardelijk && !s.alsnogTenUitvoer && !s.vervangend).map (·.dagen)).sum

/-- Art. 6:2:7: detentie in het buitenland op Nederlands verzoek gaat van de straf af, tenzij al op een andere straf in mindering gebracht. -/
@[artikel "6:2:7" 1, artikel "6:2:7" 2]
def art6_2_7_rest (straf buitenland : Nat) (alElders : Bool) : Nat := if alElders then straf else straf - buitenland

/-- Art. 6:2:8 en 6:2:9: plaatsing in een tbs-kliniek bij een stoornis; beroep binnen vier weken bij de RSJ. -/
@[artikel "6:2:8" 1, artikel "6:2:8" 2, artikel "6:2:8" 3, artikel "6:2:8" 4, artikel "6:2:8" 5, artikel "6:2:8" 6, artikel "6:2:9" 1, artikel "6:2:9" 2,
  artikel "6:2:9" 3, artikel "6:2:9" 4]
def art6_2_8_beroepTot (mededeling : Dag) : Dag := uitersteDag mededeling 28

/-! ## Voorwaardelijke invrijheidstelling (art. 6:2:10–6:2:14) -/

/-- **Art. 6:2:10 lid 1: na hoeveel dagen kan iemand voorwaardelijk vrij?** Tot en met een jaar nooit; tot twee jaar na een jaar en een derde van de
rest; daarboven na twee derde, maar niet eerder dan twee jaar voor het einde. -/
@[artikel "6:2:10" 1]
def art6_2_10_viNa (straf : Nat) : Option Nat :=
  if straf ≤ jaar 1 then none
  else if straf ≤ jaar 2 then some (jaar 1 + (straf - jaar 1) / 3)
  else some (max (straf - straf / 3) (straf - jaar 2))

/-- Art. 6:2:10 lid 2: geen voorwaardelijke invrijheidstelling bij een deels voorwaardelijke straf, een alsnog uitgevoerde straf, of zonder rechtmatig
verblijf. -/
@[artikel "6:2:10" 1, artikel "6:2:10" 2]
def Vrijheidsstraf.viNa (s : Vrijheidsstraf) (rechtmatigVerblijf : Bool) : Option Nat :=
  if s.deelsVoorwaardelijk || s.alsnogTenUitvoer || !rechtmatigVerblijf then none else art6_2_10_viNa s.dagen

/-- De twee formules sluiten bij twee jaar op elkaar aan: zestien maanden. -/
theorem art6_2_10_aansluiting : art6_2_10_viNa (jaar 2) = some (maand 16) ∧ jaar 2 - jaar 2 / 3 = maand 16 := by decide

/-- **De voorwaardelijke vrijheid duurt nooit langer dan twee jaar.** -/
theorem art6_2_10_hoogstensTweeJaar (s v : Nat) (h : art6_2_10_viNa s = some v) : s - v ≤ jaar 2 := by
  have e1 : jaar 1 = 360 := rfl
  have e2 : jaar 2 = 720 := rfl
  unfold art6_2_10_viNa at h
  rw [e1, e2] at h
  rw [e2]
  split at h
  · cases h
  · split at h <;> cases h <;> omega

/-- **Bij achttien jaar cel is een negende voorwaardelijk, niet een derde**: vrij na zestien jaar. Tot zes jaar geldt een derde. -/
theorem art6_2_10_langeStraf : art6_2_10_viNa (jaar 18) = some (jaar 16) ∧ art6_2_10_viNa (jaar 6) = some (jaar 4) := by decide

/-- **Een lichter bedoelde straf kan langer cel betekenen.** Drie jaar geheel onvoorwaardelijk: vrij na twee jaar. Drie jaar waarvan een half jaar
voorwaardelijk: tweeënhalf jaar uitzitten, want lid 2 onder a sluit de voorwaardelijke invrijheidstelling uit. -/
theorem art6_2_10_deelsVoorwaardelijk : (Vrijheidsstraf.mk (jaar 3) false false false).viNa true = some (jaar 2) ∧
    (Vrijheidsstraf.mk (jaar 2 + maand 6) true false false).viNa true = none := by decide

/-- Art. 6:2:10 lid 3 en 4: gedrag, risico's en belangen van slachtoffers wegen mee; bij een buitenlandse straf kan het tijdstip vroeger of later. -/
@[artikel "6:2:10" 3, artikel "6:2:10" 4, artikel "6:2:10" 5]
def art6_2_10_buitenland (hier : Nat) (daar : Option Nat) (laterVoorInstemming : Option Nat) : Nat :=
  match laterVoorInstemming with
  | some l => max hier l
  | none => match daar with
    | some d => min hier d
    | none => hier

/-- Gedrag van iemand die voorwaardelijk vrij is (art. 6:2:11 en 6:2:13a). -/
@[artikel "6:2:11" 1, artikel "6:2:11" 2, artikel "6:2:11" 3, artikel "6:2:11" 4]
structure ViGedrag where
  /-- De algemene voorwaarde: ernstige redenen voor het vermoeden van een strafbaar feit. -/
  vermoedenStrafbaarFeit : Bool := false
  /-- Een bijzondere voorwaarde (lid 3, a–n), of het meewerken aan identificatie en toezicht (lid 2). -/
  bijzondereOvertreden : Bool := false
  /-- Art. 6:2:13a lid 3. -/
  verblijfsrechtVerloren : Bool := false
  /-- Naar het oordeel van het openbaar ministerie is een waarschuwing of wijziging genoeg. -/
  waarschuwingVolstaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:2:12 en 6:2:13a: herroept het openbaar ministerie? Het beslist zelf, na advies van directeur en reclassering; een vermoeden is genoeg, ook over
de tijd dat de proeftijd stilstond. -/
@[artikel "6:2:12" 1, artikel "6:2:12" 2, artikel "6:2:13a" 1, artikel "6:2:13a" 2, artikel "6:2:13a" 3, artikel "6:2:13a" 4]
def ViGedrag.herroepen (g : ViGedrag) : Bool :=
  (g.vermoedenStrafbaarFeit || g.bijzondereOvertreden || g.verblijfsrechtVerloren) && !g.waarschuwingVolstaat

/-- **Terug naar de cel zonder rechter**: herroeping vraagt geen veroordeling en geen rechterlijke beslissing; de rechter toetst alleen na bezwaar, en dan
alleen of het openbaar ministerie "in redelijkheid" kon beslissen (art. 6:6:9). -/
theorem art6_2_13a_vermoeden : ({ vermoedenStrafbaarFeit := true } : ViGedrag).herroepen = true := by decide

/-- Art. 6:2:13 lid 1: de beslissing valt uiterlijk vier weken voor het tijdstip; uitstel hoogstens zes maanden. -/
@[artikel "6:2:13" 1]
def art6_2_13_beslissenTot (viDatum : Dag) : Dag := viDatum - 28

/-- Art. 6:2:13 lid 2: na een weigering kan hij na zes maanden opnieuw vragen, en het openbaar ministerie beslist binnen twee maanden. -/
@[artikel "6:2:13" 2]
def art6_2_13_nieuweKans (weigering : Dag) : Dag := weigering + maand 6 + maand 2

/-- **Bij straffen tot twee jaar levert een nieuw verzoek hoogstens vier weken op.** Geweigerd op de laatste dag die mag en daarna meteen opnieuw gevraagd:
de tweede beslissing hoeft pas te vallen als er nog hoogstens achtentwintig dagen straf over zijn. -/
theorem art6_2_13_nieuweKansLaat (s v : Nat) (h : s ≤ jaar 2) (hv : art6_2_10_viNa s = some v) :
    (s : Nat) ≤ art6_2_13_nieuweKans (art6_2_13_beslissenTot v) + 28 := by
  have e1 : jaar 1 = 360 := rfl
  have e2 : jaar 2 = 720 := rfl
  show s ≤ v - 28 + 180 + 60 + 28
  unfold art6_2_10_viNa at hv
  rw [e1, e2] at hv
  rw [e2] at h
  split at hv
  · cases hv
  · cases hv; omega

/-- Art. 6:2:13b: na aanhouding beslist het openbaar ministerie binnen drie dagen; bij herroeping telt de straf door vanaf de aanhouding. -/
@[artikel "6:2:13b" 1, artikel "6:2:13b" 2, artikel "6:2:13b" 3, artikel "6:2:13b" 4, artikel "6:2:13b" 5]
def art6_2_13b_beslissenTot (aanhouding : Dag) : Dag := uitersteDag aanhouding 3

/-- Art. 6:2:13c en 6:2:14: niet voor wie volgens het jeugdstrafrecht is berecht. -/
@[artikel "6:2:13c", artikel "6:2:14"]
def art6_2_13c_vanToepassing (jeugdstrafrecht : Bool) : Bool := !jeugdstrafrecht

/-! ## Bezwaar bij de rechtbank (art. 6:6:8 en 6:6:9) -/

/-- Een beslissing over de voorwaardelijke invrijheidstelling waartegen bezwaar openstaat (art. 6:6:8 lid 1). -/
@[artikel "6:6:8" 1]
inductive ViBeslissing where
  | geweigerd
  | uitgesteld
  | herroepen
  /-- De voorwaarden: niet in de lijst. -/
  | voorwaardenGesteld
  deriving DecidableEq, Repr

/-- Art. 6:6:8: **tegen de voorwaarden zelf staat geen bezwaar open**, ook niet tegen een plicht om te verhuizen (art. 6:2:11 lid 3 onder m). -/
@[artikel "6:6:8" 1, artikel "6:6:8" 3, artikel "6:6:8" 4]
def ViBeslissing.bezwaarOpen (b : ViBeslissing) : Bool := b != .voorwaardenGesteld

/-- Art. 6:6:8 lid 2: binnen twee weken na de betekening van de kennisgeving. De tekst wijst voor de herroeping naar "artikel 6:2:13a, derde lid", dat over
verblijfsrecht gaat; de kennisgeving staat in art. 6:2:12 lid 1. -/
@[artikel "6:6:8" 2]
def art6_6_8_bezwaarTot (betekening : Dag) : Dag := uitersteDag betekening 14

/-- Art. 6:6:9: de rechtbank toetst of het openbaar ministerie in redelijkheid zo kon beslissen, en bepaalt bij gegrondheid zelf de datum. Tot dan blijft hij
vast. -/
@[artikel "6:6:9" 1, artikel "6:6:9" 2, artikel "6:6:9" 3]
def art6_6_9_vrijOp (inRedelijkheid : Bool) (doorRechtbankBepaald : Dag) : Option Dag := if inRedelijkheid then none else some doorRechtbankBepaald

/-! ## Proeftijden en termijnen die stilstaan (art. 6:1:18–6:1:20) -/

/-- Art. 6:1:18 lid 1: de proeftijd van een voorwaardelijke straf begint bij onherroepelijkheid, bij de uitspraak als die dadelijk uitvoerbaar is, of op de
vijftiende dag als beide partijen afzien van een rechtsmiddel. -/
@[artikel "6:1:18" 1]
def art6_1_18_begin (uitspraak onherroepelijk : Dag) (dadelijkUitvoerbaar beidenAfgezien : Bool) : Dag :=
  if dadelijkUitvoerbaar then uitspraak else if beidenAfgezien then uitspraak + 15 else onherroepelijk

/-- Art. 6:1:18 lid 2: de proeftijd bij voorwaardelijke invrijheidstelling: zo lang als de vrije periode, minstens een jaar; de rechter kan twee jaar
verlengen, bij gevaar telkens opnieuw. -/
@[artikel "6:1:18" 2]
def art6_1_18_viProeftijd (vrijePeriode : Nat) : Nat := max vrijePeriode (jaar 1)

/-- **Na een korte straf duurt de proeftijd langer dan de straf zelf nog zou duren.** Bij achttien maanden is hij na veertien maanden vrij; er resten vier
maanden, maar hij staat een jaar onder voorwaarden. -/
theorem art6_1_18_langerDanStraf : art6_2_10_viNa (maand 18) = some (maand 14) ∧ art6_1_18_viProeftijd (maand 18 - maand 14) = maand 12 := by decide

/-- Art. 6:1:18 lid 2: een verlenging per keer. Boven twee jaar kan zij niet; een maximum aan het aantal bij ernstig gevaar is er niet. -/
@[artikel "6:1:18" 2]
def art6_1_18_verlengd (proeftijd : Nat) (verlengingen : List Nat) (ernstigGevaar : Bool) : Option Nat :=
  if verlengingen.all (fun v => decide (v ≤ jaar 2)) && (ernstigGevaar || decide (verlengingen.length ≤ 1)) then some (proeftijd + verlengingen.sum)
  else none

/-- Een maatregel waarvan de termijn door afwezigheid stilstaat. -/
@[artikel "6:1:19" 1, artikel "6:1:20"]
inductive Langdurigemaatregel where
  | tbs
  /-- Inrichting voor stelselmatige daders. -/
  | isd
  deriving DecidableEq, Repr

/-- Art. 6:1:18 lid 3, 6:1:19 en 6:1:20: staat de termijn stil? Bij andere detentie wel, tenzij de tbs-gestelde dan in een kliniek zit; bij ongeoorloofde
afwezigheid na een week (tbs) of na een dag (ISD). Lid 1 onder a laat bij tbs ook de afwezigheid uit andere detentie meetellen. -/
@[artikel "6:1:18" 3, artikel "6:1:19" 1, artikel "6:1:19" 2, artikel "6:1:20"]
def Langdurigemaatregel.staatStil (m : Langdurigemaatregel) (andereDetentie inKliniek : Bool) (dagenWeg : Nat) : Bool :=
  match m with
  | .tbs => (andereDetentie && !inKliniek) || decide (7 < dagenWeg)
  | .isd => andereDetentie || decide (1 < dagenWeg)

/-- **Drie dagen weglopen kost een veelpleger tijd, een tbs-gestelde niet.** -/
theorem art6_1_20_strenger : Langdurigemaatregel.isd.staatStil false false 3 = true ∧ Langdurigemaatregel.tbs.staatStil false false 3 = false := by decide

end Wetgeving.WetboekVanStrafvordering
