import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H02.Openbaarmaking
import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H05.Slotbepalingen
import Wetgeving.Rijk.WetOpenOverheid.H03.Actief
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# De onafhankelijke risicobeoordeling en de Wet open overheid
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- **Art. 4 lid 3 gaat verder dan de Woo.** Volgens art. 3.1 Woo hoeft openbaarmaking uit eigen beweging niet als zij onevenredig veel inspanning
kost. Voor een risicobeoordeling of advies van de NVWA is dat geen reden: niet openbaar maken is altijd te laat. -/
theorem woo3_1_harderePlicht (p : WetOpenOverheid.Passage) (belang z : Bool) (s : Stuk) (h : art4_geldtVoor s = true) (d : Dag) :
    WetOpenOverheid.art3_1_moet p false belang = false ∧ art4_lid3_opTijd s d none z = false :=
  ⟨by simp [WetOpenOverheid.art3_1_moet], art4_lid3_nooitGeheim s h d z⟩

/-- **De bijlage bij de Woo noemt deze wet niet.** Art. 4 lid 3 kent zelf geen uitzondering, bijvoorbeeld voor bedrijfsgeheimen; art. 8.8 Woo zet
haar uitzonderingsgronden voor deze wet niet opzij. Hoe de twee zich dan verhouden, zegt geen van beide. -/
theorem woo8_8_nietInBijlage : (WetOpenOverheid.bijlage.any fun r => r.regeling == art14_citeertitel) = false := by decide +kernel

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
