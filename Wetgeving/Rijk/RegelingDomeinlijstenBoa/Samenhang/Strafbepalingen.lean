import Wetgeving.Rijk.RegelingDomeinlijstenBoa.H01.Domeinen
import Wetgeving.Rijk.WetMilieubeheer.Samenhang.Vuurwerkverbod
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.VeiligheidEnOrde

/-!
# Samenhang: Domein I naast de strafbepalingen waarnaar het verwijst

De versie van 8 september 2026 volgt het vuurwerkverbod in de Wet milieubeheer en de nieuwe nummers in het Wetboek van Strafrecht.
-/

namespace Wetgeving.RegelingDomeinlijstenBoa

open WetboekVanStrafrecht

/-- **Een boa Openbare ruimte mag het vuurwerkverbod handhaven.** Wie zonder vakkennis of ontheffing vuurwerk van categorie F2 of F3
heeft of afsteekt, begaat een strafbaar feit dat bij Domein I hoort. Voor F1 is er geen feit. -/
theorem vuurwerkverbod (c : Vuurwerkbesluit.Categorie) (aangewezen opzet : Bool) :
    domeinI_magOpsporen .wetMilieubeheerArt9_2_2_1a true false = true ∧
      (WetMilieubeheer.art9_2_2_1a_lid1_feit c aangewezen false false opzet).isSome = (c == .f2 || c == .f3) := by
  refine ⟨rfl, ?_⟩
  rw [WetMilieubeheer.art9_2_2_1a_strafbaar, (WetMilieubeheer.art9_2_2_1a_burger c aangewezen 12 31).1]
  cases c <;> rfl

/-- Dronkenschap op de openbare weg en aanstootgevend seksueel gedrag kregen op 1 juli 2024 een nieuw artikelnummer. Domein I noemt nu de
nieuwe nummers, en niet meer de oude (453 en 239). -/
theorem nieuweNummers :
    domeinI_omvat (.strafrecht art430b.plaats.artikel) = true ∧ domeinI_omvat (.strafrecht art254b.plaats.artikel) = true ∧
      domeinI_omvat (.strafrecht sr!"453") = false ∧ domeinI_omvat (.strafrecht sr!"239") = false := by decide +kernel

end Wetgeving.RegelingDomeinlijstenBoa
