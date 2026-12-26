import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H06.Asiel
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H08.Weigering

/-!
# Wet arbeid vreemdelingen, art. 1–4 en 18: werken met of zonder tewerkstellingsvergunning

Bron: BWBR0007149, toestand 12 juni 2026. <https://wetten.overheid.nl/BWBR0007149/2026-06-12>

De wet heeft geen hoofdstukken; alles staat in `H01`. Het verbod van art. 2 richt zich tot de
**werkgever**, niet tot de vreemdeling.
-/

namespace Wetgeving.WetArbeidVreemdelingen

open Wetgeving.Vreemdelingenwet2000 (Verblijf art1_vreemdeling art8_rechtmatigVerblijf)
open Wetgeving.BesluitUitvoeringWav2022 (Categoriefeiten vrijgesteldeCategorie art8_1_geweigerd heeft)

/-- Art. 1 lid 1 b: wie een ander arbeid laat verrichten, en in welke hoedanigheid. -/
@[artikel "1" 1]
inductive Opdrachtgever where
  /-- 1° in de uitoefening van een ambt, beroep of bedrijf. -/
  | ambtBeroepBedrijf
  /-- 2° een natuurlijk persoon; `huishoudelijkOfPersoonlijk`: de diensten zijn van die aard. -/
  | natuurlijkPersoon (huishoudelijkOfPersoonlijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 1 b: werkgever. Een arbeidsovereenkomst is niet nodig: de exploitant bij wie een zelfstandige
werkt, is ook werkgever. -/
@[artikel "1"]
def art1_werkgever : Opdrachtgever → Bool
  | .ambtBeroepBedrijf => true
  | .natuurlijkPersoon dienst => dienst

/-- De arbeid die een vreemdeling bij een opdrachtgever verricht. -/
structure Arbeid where
  opdrachtgever : Opdrachtgever := .ambtBeroepBedrijf
  /-- Verricht de arbeid als zelfstandige. -/
  alsZelfstandige : Bool := false
  /-- Er is een tewerkstellingsvergunning, of een gecombineerde vergunning voor deze werkgever
  (art. 2 lid 1). -/
  vergunning : Bool := false
  /-- Art. 2 lid 2: een andere werkgever heeft zo'n vergunning voor deze arbeid. -/
  vergunningAndereWerkgever : Bool := false
  /-- Art. 3 lid 1 a: een verdrag of besluit van een volkenrechtelijke organisatie verbiedt een
  vergunning te verlangen, zoals het vrije verkeer van werknemers. Die verdragen zijn hier niet
  uitgewerkt. -/
  verdragsvrijstelling : Bool := false
  /-- Art. 4 lid 1: de verblijfsvergunning draagt de aantekening dat geen beperkingen voor arbeid
  gelden. Zie `BesluitUitvoeringWav2022.art7_aantekening` en `art4_lid2_afgifte`. -/
  aantekeningVrijeArbeid : Bool := false
  categorie : Categoriefeiten := {}
  deriving DecidableEq, Repr

/-- Art. 2: er is een vergunning die deze arbeid dekt. Voor seksuele handelingen met of voor derden moet
elke vergunning worden geweigerd (Besluit art. 8.1); een vergunning voor ander werk dekt ze niet. -/
@[artikel "2"]
def art2_vergund (a : Arbeid) : Bool :=
  (a.vergunning || a.vergunningAndereWerkgever) && !art8_1_geweigerd a.categorie.seksueleHandelingen

/-- Art. 3 lid 1. -/
@[artikel "3" 1]
def art3_uitgezonderd (v : Verblijf) (d : Dag) (a : Arbeid) : Bool :=
  a.verdragsvrijstelling ||
    (a.alsZelfstandige && heeft v d (· == .regulierBepaald .zelfstandige)) ||
    vrijgesteldeCategorie v d a.categorie

/-- Art. 4 lid 1: een verblijfsvergunning met de aantekening. -/
@[artikel "4" 1]
def art4_lid1_vrij (v : Verblijf) (d : Dag) (a : Arbeid) : Bool :=
  heeft v d (fun _ => true) && a.aantekeningVrijeArbeid

/-- Art. 4 lid 2: de aantekening wordt afgegeven. -/
@[artikel "4" 2]
def art4_lid2_afgifte (v : Verblijf) (d : Dag) (vijfJaarArbeidsvergunning categorieBesluit : Bool) :
    Bool :=
  (Vreemdelingenwet2000.art8_gronden v d).any (fun grond => grond == .b || grond == .d) ||
    vijfJaarArbeidsvergunning || categorieBesluit

/-- **Wie de oude asielvergunning voor onbepaalde tijd heeft, mag vrij werken, maar dat moet op zijn document staan.** De vrijstelling van art. 6.1 van het
Besluit uitvoering Wav 2022 geldt alleen voor de vergunning van art. 28. Voor een vergunning van art. 33 van de Vreemdelingenwet 2000 (oud) loopt de
vrijheid via de aantekening van art. 4, die de minister moet afgeven. -/
theorem asielOnbepaald_aantekening (vanaf d : Dag) (h : vanaf ≤ d) (hv : vanaf < Vreemdelingenwet2000.pactdatum.nr) (b c : Bool) :
    let oud : Verblijf := { status := .andere, vergunningen := [⟨.asielOnbepaald, vanaf, none⟩] }
    art3_uitgezonderd oud d {} = false ∧ art4_lid2_afgifte oud d b c = true ∧ art4_lid1_vrij oud d { aantekeningVrijeArbeid := true } = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art3_uitgezonderd, vrijgesteldeCategorie, BesluitUitvoeringWav2022.art2_1_kennismigrant, BesluitUitvoeringWav2022.art2_2_blauweKaart,
      BesluitUitvoeringWav2022.art6_1_asiel, BesluitUitvoeringWav2022.art6_5_tijdelijkeBescherming, BesluitUitvoeringWav2022.art7_10_vrijgesteld, heeft]
  · unfold art4_lid2_afgifte
    rw [Vreemdelingenwet2000.asielOnbepaald_overgang vanaf d h]
    simp [hv]
  · simp [art4_lid1_vrij, heeft, Vreemdelingenwet2000.Vergunning.geldtOp, h]

/-- **Koppelpunt APV 2:28b lid 2 c** (`illegaleArbeid`, onderdeel Wav): de opdrachtgever laat een
vreemdeling arbeid verrichten in strijd met art. 2 lid 1. -/
@[artikel "2" 1]
def art2_lid1_overtreding (v : Verblijf) (d : Dag) (a : Arbeid) : Bool :=
  art1_vreemdeling v.status && art1_werkgever a.opdrachtgever && !art2_vergund a &&
    !art3_uitgezonderd v d a && !art4_lid1_vrij v d a

/-- **Koppelpunt APV 2:28b lid 2 c**: in de inrichting werkt iemand in strijd met de Wav of de
Vreemdelingenwet 2000. -/
def werktInStrijdMetWavOfVw (v : Verblijf) (d : Dag) (a : Arbeid) (arbeidBuitenBeperking : Bool) :
    Bool :=
  art2_lid1_overtreding v d a ||
    Vreemdelingenwet2000.verblijftOfWerktInStrijd v d arbeidBuitenBeperking

/-- **Koppelpunt APV 2:28a lid 2 c** (`bewijsArbeid`): gerechtigd om in Nederland arbeid te
verrichten. Werkt iemand voor eigen rekening zonder werkgever, dan zegt de Wav niets en telt de
arbeidsaantekening op het verblijfsdocument (art. 4.21 lid 3 Vreemdelingenbesluit 2000),
`eigenOndernemingToegestaan`. -/
def gerechtigdTotArbeid (v : Verblijf) (d : Dag) (bijWerkgever : Option Arbeid)
    (eigenOndernemingToegestaan : Bool) : Bool :=
  !art1_vreemdeling v.status ||
    (art8_rechtmatigVerblijf v d &&
      match bijWerkgever with
      | some a => !art2_lid1_overtreding v d a
      | none => eigenOndernemingToegestaan)

theorem nederlander_altijdGerechtigd (v : Verblijf) (h : v.status = .nederlander) (d : Dag)
    (a : Option Arbeid) (e : Bool) : gerechtigdTotArbeid v d a e = true := by
  simp [gerechtigdTotArbeid, h, art1_vreemdeling]

/-- Voor seksuele handelingen met of voor derden bestaat geen route via een tewerkstellingsvergunning:
wie geen verdragsvrijstelling, vrijgestelde categorie, zelfstandigenvergunning of vrije aantekening
heeft, kan daar niet legaal bij een exploitant werken. -/
theorem seksueleHandelingen_geenVergunning (v : Verblijf) (d : Dag) (a : Arbeid)
    (hv : art1_vreemdeling v.status = true) (hw : art1_werkgever a.opdrachtgever = true)
    (hs : a.categorie.seksueleHandelingen = true) (h3 : art3_uitgezonderd v d a = false)
    (h4 : art4_lid1_vrij v d a = false) : art2_lid1_overtreding v d a = true := by
  simp [art2_lid1_overtreding, art2_vergund, art8_1_geweigerd, hv, hw, hs, h3, h4]

/-- Een student met een geldige verblijfsvergunning die in de prostitutie werkt. -/
def student : Verblijf :=
  { status := .andere, vergunningen := [⟨.regulierBepaald .studie, 0, none⟩] }

/-- De exploitant overtreedt de Wav, maar de student verblijft rechtmatig. APV 3:7 lid 1 g en 3:14
lid 1 b noemen alleen de Vreemdelingenwet 2000, niet de Wav (2:28b lid 2 c noemt beide). Treft de
APV dit geval, dan is dat alleen via "werken in strijd met" de beperking van de vergunning. -/
theorem student_alleenWav :
    let a : Arbeid := { vergunning := true, categorie := { seksueleHandelingen := true } }
    art2_lid1_overtreding student 1 a = true ∧
      Vreemdelingenwet2000.verblijftInStrijd student 1 = false ∧
      Vreemdelingenwet2000.verblijftOfWerktInStrijd student 1 true = true := by decide

/-- Dezelfde student met een tewerkstellingsvergunning in de bediening werkt legaal; een houder van een
asielvergunning heeft geen vergunning nodig. -/
example :
    art2_lid1_overtreding student 1 { vergunning := true } = false ∧
    art2_lid1_overtreding student 1 {} = true ∧
    art2_lid1_overtreding { status := .andere, vergunningen := [⟨.asiel, 0, none⟩] } 1 {} =
      false := by decide

/-! ## Art. 18: handhaving

Art. 18 merkt overtreding van art. 2 lid 1 aan als bestuurlijk beboetbaar feit; art. 19d regelt de
bestuurlijke boete. -/

/-- De afdoening van een overtreding van art. 2 lid 1. -/
inductive Afdoening where
  | bestuurlijkeBoete
  | rechterlijkeVeroordeling
  deriving DecidableEq, Repr

/-- Art. 18 en 19d: de wet zelf voorziet alleen in een bestuurlijke boete. APV 3:7 lid 1 i telt
rechterlijke uitspraken en strafbeschikkingen "wegens overtreding van" onder meer de Wav, en grijpt
daarom bij een gewone Wav-boete niet aan. De Wet op de economische delicten stelt alleen art. 17b lid 6
(een bevel tot staken) strafbaar: `Wetgeving.WetEconomischeDelicten.art1_onder1`. -/
@[artikel "18"]
def art18_voorziet : Afdoening → Bool
  | .bestuurlijkeBoete => true
  | .rechterlijkeVeroordeling => false

end Wetgeving.WetArbeidVreemdelingen
