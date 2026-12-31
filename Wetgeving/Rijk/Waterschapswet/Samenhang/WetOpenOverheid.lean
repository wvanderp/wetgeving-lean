import Wetgeving.Rijk.Waterschapswet.H04.DigitaalVergaderen
import Wetgeving.Rijk.Waterschapswet.H08a.Geheimhouding
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen

/-!
# Geheimhouding van het waterschap en de Wet open overheid

De bijlage bij de Wet open overheid noemt de bepalingen waarvoor een verzoek afstuit op de geheimhouding zelf.
-/

namespace Wetgeving.Waterschapswet

/-- De regel in de bijlage bij de Wet open overheid over deze wet. -/
def bijlageregels : List WetOpenOverheid.Bijlageregel := WetOpenOverheid.bijlage.filter (·.regeling == "Waterschapswet")

/-- **De bijlage noemt art. 35 lid 4 en 5; sinds 1 januari 2027 zijn dat andere leden.** Lid 5 is nu de geheimhouding, maar het verslag van lid 6 valt erbuiten, en lid 4 gaat over het besluit om de deuren dicht te houden. -/
theorem bijlage_waterschapswet : bijlageregels.map (·.bepalingen) = ["de artikelen 35, vierde en vijfde lid, 55b, 55c en 55d"] ∧ [4, 5].filterMap (art35_lid ⟨2026, 12, 31⟩) = [.geheimhouding, .apartVerslag] ∧ [4, 5].filterMap (art35_lid ⟨2027, 1, 1⟩) = [.besluitOverBeslotenheid, .geheimhouding] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Met geheimhouding kan een waterschap gegevens over lozingen achterhouden die het volgens de Woo zou moeten geven**, net als een provincie. Art. 55b zondert zulke gegevens niet uit. -/
theorem art55b_uitstootgegevens (l : List WetOpenOverheid.Belang) : art55b_mag (.orgaan .dagelijksBestuur) true (.vertrouwelijkeBedrijfsgegevens false) = true ∧ ({ soort := .emissies, belangen := l } : WetOpenOverheid.Passage).moetOpenbaar = true ∧
    ({ soort := .emissies, belangen := l, bijlagebepaling := bijlageregels.length == 1 } : WetOpenOverheid.Passage).moetOpenbaar = false := by
  have h : (bijlageregels.length == 1) = true := by decide +kernel
  exact ⟨by decide, WetOpenOverheid.emissies_openbaar l, by rw [h]; rfl⟩

end Wetgeving.Waterschapswet
