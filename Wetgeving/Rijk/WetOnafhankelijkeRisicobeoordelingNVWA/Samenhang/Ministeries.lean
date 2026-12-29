import Bronnen.Ministeries.H01.Geschiedenis
import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H01.Begrippen

/-!
# De minister van art. 1 en de ministeries van nu
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

open Wetgeving.Ministeries Bekendmakingen

/-- **Art. 1 noemt een minister die niet meer zo heet.** Het ministerie van Landbouw, Natuur en Voedselkwaliteit bestond toen de omschrijving op 1 januari
2019 inging, maar kreeg in 2024 een andere naam. Bedoeld is nu de minister van Landbouw, Visserij, Voedselzekerheid en Natuur. -/
theorem art1_a_oudeNaam :
    (Bronnen.Ministeries.standOp ⟨2019, 1, 1⟩).bestaat art1_a_onzeMinister = true ∧
      art1_a_onzeMinister ∉ Bronnen.Ministeries.ministeriesNu ∧
      NaamswijzigingLandbouw2024.enig_naam = [.naamswijziging art1_a_onzeMinister .landbouwVisserijVoedselzekerheidNatuur] ∧
      .landbouwVisserijVoedselzekerheidNatuur ∈ Bronnen.Ministeries.ministeriesNu := by decide +kernel

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
