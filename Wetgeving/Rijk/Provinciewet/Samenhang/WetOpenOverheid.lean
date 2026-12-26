import Wetgeving.Rijk.Provinciewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# Geheimhouding in de provincie en de Wet open overheid

Art. 84 leent zijn gronden uit art. 5.1 van de Wet open overheid; de bijlage bij art. 8.8 van die wet laat de geheimhouding van de Provinciewet voorgaan.
-/

namespace Wetgeving.Provinciewet

/-- De regel in de bijlage bij de Wet open overheid over deze wet, met haar citeertitel van art. 297. -/
def bijlageregels : List WetOpenOverheid.Bijlageregel := WetOpenOverheid.bijlage.filter (·.regeling == art297_citeertitel)

/-- De bijlage noemt de Provinciewet één keer, met de artikelen over geheimhouding (84–86), besloten vergaderingen (23), besluitenlijsten (60), de benoeming van de commissaris (61c) en de rekenkamer (186). -/
theorem bijlage_provinciewet : bijlageregels.map (·.bepalingen) =
    ["de artikelen 23, vierde, vijfde en zesde lid, tweede volzin, 60, derde lid, tweede volzin, 61c, 84, 85, 86, en artikel 186, eerste, derde en zesde lid"] := by decide +kernel

/-- **Met geheimhouding kan een provincie uitstootgegevens achterhouden die zij volgens de Woo zou moeten geven.** Art. 84 vraagt alleen een belang van art. 5.1 en zondert zulke gegevens niet uit; door de bijlage stuit een verzoek dan
op de geheimhouding. -/
theorem art84_uitstootgegevens (l : List WetOpenOverheid.Belang) : art84_mag (.orgaan .gedeputeerdeStaten) true (.vertrouwelijkeBedrijfsgegevens false) = true ∧
    ({ soort := .emissies, belangen := l } : WetOpenOverheid.Passage).moetOpenbaar = true ∧
    ({ soort := .emissies, belangen := l, bijlagebepaling := bijlageregels.length == 1 } : WetOpenOverheid.Passage).moetOpenbaar = false := by
  have h : (bijlageregels.length == 1) = true := by decide +kernel
  exact ⟨by decide, WetOpenOverheid.emissies_openbaar l, by rw [h]; rfl⟩

end Wetgeving.Provinciewet
