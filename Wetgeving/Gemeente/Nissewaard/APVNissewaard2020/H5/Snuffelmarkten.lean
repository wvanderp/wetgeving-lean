import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Evenement
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 5, afdeling "5." — Snuffelmarkten (art. 5:22 – 5:23)

Brontekst: `bron/tekst/H5.md`. (Deze afdeling en "Openbaar water" heten allebei afdeling 5;
zie BEVINDINGEN.md #9.)

Verwijzingen gecontroleerd:
* 5:22 lid 2 onder b → art. 2:24 (evenement): bestaat. Omgekeerd sluit 2:24 lid 1 onder c
  "markten als bedoeld in … artikel 5:22" uit van het begrip evenement. Voor
  gemengde gevallen geldt de keuze van `H2.art2_24_isEvenement`.
* 5:22 lid 2 onder a noemt "artikel 160, eerste lid, aanhef en onder h, van de Gemeentewet";
  2:24 lid 1 onder c noemt voor hetzelfde begrip "onder g". Zie BEVINDINGEN_H5.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-! De definitie van 5:22 staat in `Evenement.lean` (`art5_22_snuffelmarkt`), omdat zij 2:24 nodig heeft. -/

/-! ## APV 5:23 Organiseren van een snuffelmarkt -/

/-- APV 5:23 lid 1: de burgemeester beslist op de vergunningaanvraag. -/
@[artikel "5:23" 1]
def art5_23_lid1_vergunningorgaan : Bestuursorgaan := .burgemeester

/-- Hoe de ruimte van de markt wordt gebruikt (5:23 lid 2). -/
structure Marktruimte where
  /-- Voor het begrip winkel van de Winkeltijdenwet. -/
  ruimte : Wetgeving.Winkeltijdenwet.Ruimte
  /-- Uitsluitend of nagenoeg geheel als winkel in gebruik (open norm). -/
  nagenoegGeheelAlsWinkel : Bool := false
  /-- Voortdurend als winkel in gebruik (open norm). -/
  voortdurend : Bool := false
  deriving DecidableEq, Repr

/-- APV 5:23 lid 2: het verbod geldt niet voor ruimten die (nagenoeg) geheel en voortdurend als
winkel in de zin van de Winkeltijdenwet in gebruik zijn. -/
@[artikel "5:23" 2]
def art5_23_lid2_uitgezonderd (r : Marktruimte) : Bool :=
  Wetgeving.Winkeltijdenwet.voortdurendWinkelruimte r.ruimte r.nagenoegGeheelAlsWinkel r.voortdurend

/-- APV 5:23 lid 1 en 2: op dag `op` organiseren zonder vergunning van de burgemeester. -/
@[artikel "5:23"]
def art5_23_overtreding (op : Datum) (a : H2.Art2_24_Activiteit) (r : Marktruimte)
    (organiseert vergunning : Bool) : Bool :=
  organiseert && art5_22_snuffelmarkt op a && !art5_23_lid2_uitgezonderd r && !vergunning

/-- APV 5:23 lid 3: de burgemeester weigert de vergunning bij strijd met het omgevingsplan
(dwingend). `d` is het deel van het plan dat per perceel verschilt en in het Omgevingsloket staat;
de rijksregels zitten al in het plan. Verdere weigeringsgronden volgen uit art. 1:8. -/
@[artikel "5:23" 3]
def art5_23_lid3_moetWeigeren (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie)
    (dag : Dag) (l : Locatie) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan d dag l
    { gebruik := .snuffelmarkt, feiten := { plaats := .bouwwerk } }

/-- APV 5:23 zwijgt over paragraaf 4.1.3.3 Awb. -/
@[artikel "5:23"]
def art5_23_fictie := fictieBijZwijgen

/-- Een sporthal: publiek toegankelijk, maar er worden gewoonlijk geen goederen verkocht. -/
@[artikel "5:23"]
def art5_23_voorbeeldRuimte : Marktruimte := { ruimte := ⟨true, true, false⟩ }

/-- Zonder vergunning mag de markt niet in de sporthal. Als braderie valt zij niet onder 5:23 (wel onder
2:25). Het mag wel in een ruimte die voortdurend een
winkel is. Bij een ruimte waar alleen diensten worden verkocht helpt lid 2 niet: dat is volgens de
Winkeltijdenwet geen winkel. -/
theorem art5_23_lid2_alleenWinkel :
    let winkel : Marktruimte := ⟨⟨true, true, true⟩, true, true⟩
    let kapper : Marktruimte := ⟨⟨true, true, false⟩, true, true⟩
    let markt := marktZonderVermaak art5_22_voorbeeldSporthal
    let zonder (a : H2.Art2_24_Activiteit) (r : Marktruimte) :=
      art5_23_overtreding voorbeelddag a r true false
    zonder markt art5_23_voorbeeldRuimte = true ∧
    zonder { markt with mede := some .braderie } art5_23_voorbeeldRuimte = false ∧
    zonder markt winkel = false ∧ zonder markt kapper = true := by decide +kernel

/-- Verzonnen bestemmingsplan dat op één perceel alleen een ander gebruik toelaat. -/
def voorbeeldPlan (perceel : Locatie) : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie :=
  { besluiten :=
      [⟨.bestemmingsplan,
        [⟨"verzonnen", (· == perceel), .functie fun a => a.gebruik == .ander⟩], 0⟩] }

/-- Op dat perceel moet de burgemeester weigeren, op een ander niet. -/
theorem art5_23_lid3_planBeslist : art5_23_lid3_moetWeigeren (voorbeeldPlan "sporthal") voorbeelddag.nr "sporthal" = true ∧
    art5_23_lid3_moetWeigeren (voorbeeldPlan "sporthal") voorbeelddag.nr "elders" = false := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H5
