import ApvNissewaard.H5.Gemeenschappelijk
import wetgeving.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 5, afdeling "5." — Snuffelmarkten (art. 5:22 – 5:23)

Brontekst: `bron/tekst/H5.md`. (Deze afdeling en "Openbaar water" heten allebei afdeling 5;
zie BEVINDINGEN.md #9.)

Verwijzingen gecontroleerd:
* 5:22 lid 2 onder b → art. 2:24 (evenement): bestaat. Omgekeerd sluit 2:24 lid 1 onder c
  "markten als bedoeld in … artikel 5:22" uit van het begrip evenement. De kwalificatie
  van gemengde gevallen komt uit het dossier.
* 5:22 lid 2 onder a noemt "artikel 160, eerste lid, aanhef en onder h, van de Gemeentewet";
  2:24 lid 1 onder c noemt voor hetzelfde begrip "onder g". Zie BEVINDINGEN_H5.
-/

namespace Apv.H5

open Apv

/-! ## APV 5:22 Definitie -/

/-- APV 5:22 lid 1 en 2: "een markt in een voor het publiek toegankelijk gebouw waar
hoofdzakelijk tweedehands en incourante goederen worden verhandeld of diensten worden
aangeboden", maar niet een markt van het college (lid 2 onder a) of een evenement (lid 2
onder b). -/
def art5_22_snuffelmarkt (m : Markt) : Bool :=
  m.publiekToegankelijk && decide (H1.art1_1_gebouw m.bouwsel) &&
    (m.hoofdzakelijkTweedehands || m.hoofdzakelijkDiensten) &&
    !m.opGemeentewetMarkt && !m.isEvenement

/-! ## APV 5:23 Organiseren van een snuffelmarkt -/

/-- APV 5:23 lid 1: de burgemeester beslist op de vergunningaanvraag. -/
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
def art5_23_lid2_uitgezonderd (r : Marktruimte) : Bool :=
  Wetgeving.Winkeltijdenwet.voortdurendWinkelruimte r.ruimte r.nagenoegGeheelAlsWinkel r.voortdurend

/-- APV 5:23 lid 1 en 2: organiseren zonder vergunning van de burgemeester. -/
def art5_23_overtreding (m : Markt) (r : Marktruimte) (organiseert vergunning : Bool) : Bool :=
  organiseert && art5_22_snuffelmarkt m && !art5_23_lid2_uitgezonderd r && !vergunning

/-- APV 5:23 lid 3: de burgemeester weigert de vergunning bij strijd met het omgevingsplan
(dwingend). `d` is het deel van het plan dat per perceel verschilt en in het Omgevingsloket staat;
de rijksregels zitten al in het plan. Verdere weigeringsgronden volgen uit art. 1:8. -/
def art5_23_lid3_moetWeigeren (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie)
    (dag : Dag) (l : Locatie) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan d dag l
    { gebruik := .snuffelmarkt, feiten := { plaats := .bouwwerk } }

/-- APV 5:23 zwijgt over paragraaf 4.1.3.3 Awb. -/
def art5_23_fictie := fictieBijZwijgen

/-- Voorbeeld: een rommelmarkt in een sporthal. -/
def art5_22_voorbeeldSporthal : Markt :=
  { bouwsel := H1.voorbeeldSchuur, hoofdzakelijkTweedehands := true }

/-- Een sporthal: publiek toegankelijk, maar er worden gewoonlijk geen goederen verkocht. -/
def art5_23_voorbeeldRuimte : Marktruimte := { ruimte := ⟨true, true, false⟩ }

/-- De rommelmarkt in de sporthal is een snuffelmarkt, dezelfde markt als evenement niet, en een
overkapping zonder wanden (geen gebouw) ook niet. -/
example : art5_22_snuffelmarkt art5_22_voorbeeldSporthal = true ∧
    art5_22_snuffelmarkt { art5_22_voorbeeldSporthal with isEvenement := true } = false ∧
    art5_22_snuffelmarkt { art5_22_voorbeeldSporthal with
      bouwsel := { H1.voorbeeldSchuur with ruimte := ⟨true, true, false⟩ } } = false := by decide

/-- Zonder vergunning mag de markt niet in de sporthal, wel in een ruimte die voortdurend een
winkel is. Bij een ruimte waar alleen diensten worden verkocht helpt lid 2 niet: dat is volgens de
Winkeltijdenwet geen winkel. -/
example :
    let winkel : Marktruimte := ⟨⟨true, true, true⟩, true, true⟩
    let kapper : Marktruimte := ⟨⟨true, true, false⟩, true, true⟩
    art5_23_overtreding art5_22_voorbeeldSporthal art5_23_voorbeeldRuimte true false = true ∧
    art5_23_overtreding art5_22_voorbeeldSporthal winkel true false = false ∧
    art5_23_overtreding art5_22_voorbeeldSporthal kapper true false = true := by decide

/-- Verzonnen bestemmingsplan dat op één perceel alleen een ander gebruik toelaat. -/
def voorbeeldPlan (perceel : Locatie) : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie :=
  { besluiten :=
      [⟨.bestemmingsplan,
        [⟨"verzonnen", (· == perceel), .functie fun a => a.gebruik == .ander⟩], 0⟩] }

/-- Op dat perceel moet de burgemeester weigeren, op een ander niet. -/
example : art5_23_lid3_moetWeigeren (voorbeeldPlan "sporthal") peildatum.nr "sporthal" = true ∧
    art5_23_lid3_moetWeigeren (voorbeeldPlan "sporthal") peildatum.nr "elders" = false := by
  decide +kernel

end Apv.H5
