import Wetgeving.Rijk.Omgevingswet.H01.Begrippen
import Wetgeving.Rijk.Omgevingswet.H22.Overgangsrecht
import Wetgeving.Rijk.WetAlgemeneBepalingenOmgevingsrecht.H02.LokaleVergunningen

/-!
# Omgevingsbesluit, art. 2.1 en 2.1a: regels die alleen in het omgevingsplan mogen staan

Toestand `BWBR0041278_2024-01-01_0`. Samen met art. 2.7 lid 1 en 22.8 Omgevingswet bepaalt dit
welke APV-vergunningen op 9 februari 2024 omgevingsvergunningen zijn.
-/

namespace Wetgeving.Omgevingsbesluit

open Wetgeving.Omgevingswet
open Wetgeving.WetAlgemeneBepalingenOmgevingsrecht (LokaleActiviteit art2_2_activiteit)

/-- Art. 2.1 lid 1: regels over activiteiten die onderdelen van de fysieke leefomgeving wijzigen
(art. 1.2 lid 3 onder a Ow) staan alleen in het omgevingsplan. -/
def art2_1_lid1_alleenInOmgevingsplan (wijzigtFysiekeLeefomgeving : Bool) : Bool :=
  wijzigtFysiekeLeefomgeving

/-- Art. 2.1 lid 2: Gemeentewetbepalingen waarop regels berusten die juist *niet* in het
omgevingsplan mogen staan. -/
inductive Art2_1_Uitgesloten where
  /-- Onder a: seksinrichtingen (151a), veiligheidsrisicogebied (151b), cameratoezicht (151c),
  woonoverlast (151d) en bestuurlijke ophouding (154a). -/
  | art151a | art151b | art151c | art151d | art154a
  /-- Onder b: strafbepaling (154) en bestuurlijke boete (154b). -/
  | art154 | art154b
  /-- Onder c: bevoegdheden van de burgemeester (172 lid 2, 174 lid 3). -/
  | art172lid2 | art174lid3
  /-- Onder d: belastingen. -/
  | art216
  deriving DecidableEq, Repr

/-- Art. 2.1a: zolang het tijdstip van art. 22.4 Ow niet is bereikt, telt voor art. 22.8 Ow alleen
of het gaat om een activiteit van art. 2.2 Wabo, zoals die gold tot 1 januari 2024. Onderdeel a
beperkt art. 2.1 lid 1 en onderdeel b breidt het uit; samen valt het criterium van art. 2.1
lid 1 weg. -/
def art2_1a_alleenInOmgevingsplan (tijdstipArt22_4Bereikt wijzigtFysiekeLeefomgeving : Bool)
    (a : LokaleActiviteit) : Bool :=
  if tijdstipArt22_4Bereikt then art2_1_lid1_alleenInOmgevingsplan wijzigtFysiekeLeefomgeving
  else art2_2_activiteit a

/-- Art. 2.1a jo. art. 22.8 Ow op de peildatum: de lokale vergunning (of ontheffing) voor deze
activiteit is een omgevingsvergunning. Koppelpunt voor APV 1:2 lid 3, 1:4 lid 3, 1:5 lid 2, 1:6
lid 2 en 2:10 lid 8 (soort vergunning) en 1:1 (bevoegd gezag). -/
def art2_1a_isOmgevingsvergunning (a : LokaleActiviteit) : Bool :=
  art22_8_isOmgevingsvergunning true (art2_1a_alleenInOmgevingsplan false true a)

/-- De APV-vergunningen: kappen (4:11) en een uitweg (2:12) zijn omgevingsvergunningen; een weg
aanleggen (2:11) alleen als ook het ruimtelijk plan een vergunning eist. Een evenement of terras
is het niet. -/
theorem art2_1a_apv :
    art2_1a_isOmgevingsvergunning .houtopstandVellen = true ∧
    art2_1a_isOmgevingsvergunning .uitweg = true ∧
    art2_1a_isOmgevingsvergunning (.wegAanleggenOfVeranderen true) = true ∧
    art2_1a_isOmgevingsvergunning (.wegAanleggenOfVeranderen false) = false ∧
    art2_1a_isOmgevingsvergunning .anders = false := by decide

/-- In de overgangsfase doet het er niet toe of de activiteit de leefomgeving wijzigt. -/
theorem art2_1a_wijziging_irrelevant (w w' : Bool) (a : LokaleActiviteit) :
    art2_1a_alleenInOmgevingsplan false w a = art2_1a_alleenInOmgevingsplan false w' a := rfl

end Wetgeving.Omgevingsbesluit
