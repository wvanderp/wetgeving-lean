import Wetgeving.Rijk.WetOpenOverheid.H04.Termijn
import Wetgeving.Rijk.WetOpenOverheid.H04.Verzoek

/-!
# Scenario: een omwonende vraagt de uitstoot van een fabriek op

Op maandag 2 november 2026 ontvangt een gemeente een brief van een omwonende. Die wil weten wat een fabriek uitstoot. In het dossier zitten drie
dingen:

* de gemeten uitstoot, die de fabriek "strikt vertrouwelijk" noemt;
* het recept van het product, dat de fabriek vertrouwelijk aan de gemeente gaf;
* een nota voor het college, waarin een ambtenaar aanraadt om niet op te treden.

De gemeente vraagt de fabriek op 5 november om een zienswijze en meldt dat dezelfde dag aan de omwonende. De fabriek antwoordt op 19 november en
wil niet dat er iets naar buiten gaat. **Wat krijgt de omwonende, en wanneer?**

Artikelen: 4.1, 4.4, 5.1, 5.2 en 8.2 van de Wet open overheid; art. 4:8, 4:15 en 4:17 van de Algemene wet bestuursrecht.
-/

namespace Wetgeving.WetOpenOverheid.Scenarios.VraagtUitstootVanFabriek

def verzoek : Verzoek := { onderwerpVermeld := true }

def ontvangen : Dag := Datum.nr ⟨2026, 11, 2⟩

/-- De fabriek beroept zich op vertrouwelijke bedrijfsgegevens. -/
def bezwaarFabriek : Belang := { grond := .vertrouwelijkeBedrijfsgegevens true }

def uitstoot : Passage := { soort := .emissies, belangen := [bezwaarFabriek] }

/-- Het recept is geen milieu-informatie. -/
def recept : Passage := { belangen := [bezwaarFabriek] }

/-- Een persoonlijk advies, geschreven voor een besluit van burgemeester en wethouders. -/
def advies : Opvatting := { internBeraad := true, objectief := false, formeleBesluitvorming := true }

def nota : Passage := { opvatting := some advies }

/-- De termijn staat stil van 6 tot en met 19 november. -/
def zienswijze : Awb.Opschorting := art4_4_lid3_opschorting (Datum.nr ⟨2026, 11, 5⟩) (some (Datum.nr ⟨2026, 11, 19⟩))

def uitersteDag : Option Dag := art4_4_uitersteDag ontvangen 0 [zienswijze] (Datum.nr ⟨2027, 1, 31⟩)

/-- Het besluit van 14 december. De fabriek zal bezwaar hebben. -/
def besluit : Verstrekkingsbesluit := { bekendgemaakt := Datum.nr ⟨2026, 12, 14⟩, bezwaarVerwacht := true }

set_option maxRecDepth 8000 in
/-- **De omwonende krijgt de uitstoot en het advies zonder de naam van de ambtenaar, maar niet het recept.** De gemeente moet uiterlijk op maandag
14 december beslissen. Vraagt de fabriek de rechter niet om in te grijpen, dan komt alles op 28 december vrij. Beslist de gemeente te laat, dan
kost dat haar zonder rechter niets. -/
theorem uitkomst :
    verzoek.inOrde = true ∧ uitstoot.moetOpenbaar = true ∧ recept.moetOpenbaar = false ∧ nota.moetOpenbaar = true ∧
      advies.tenHoogste .gewoon = .zonderNamen ∧
      uitersteDag.map Kalender.datumVan = some ⟨2026, 12, 14⟩ ∧
      besluit.verstrekkingOp.map Kalender.datumVan = some ⟨2026, 12, 28⟩ ∧
      art8_2_dwangsom true (Datum.nr ⟨2027, 1, 4⟩) (Datum.nr ⟨2027, 2, 15⟩) = 0 := by decide +kernel

end Wetgeving.WetOpenOverheid.Scenarios.VraagtUitstootVanFabriek
