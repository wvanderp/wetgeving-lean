import Wetgeving.Rijk.FinancieleVerhoudingswet.H02.SpecifiekeUitkeringen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Financien

/-! # Wet gemeenschappelijke regelingen en Financiële-verhoudingswet: wat is rijksgeld? (art. 34a, 47a en 58a) -/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Een bijdrage die het samenwerkingsverband rechtstreeks van het Rijk krijgt. Zij telt als het een specifieke uitkering is in de zin van art. 15a Financiële-verhoudingswet. -/
def Rijksgeld.rechtstreeks (b : FinancieleVerhoudingswet.Bijdrage) : Rijksgeld := ⟨FinancieleVerhoudingswet.art15a_specifiekeUitkering b, false⟩

/-- **Een samenwerkingsverband dat als gewone werkgever of huurder subsidie krijgt, hoeft die niet apart te verantwoorden**, een specifieke uitkering wel. -/
theorem rijksgeld_alleenSpecifiek (b : FinancieleVerhoudingswet.Bijdrage) (h : Hoofdstuk) :
    (Rijksgeld.rechtstreeks { b with zoalsIederAnder := true }).verantwoorden h = false ∧ (Rijksgeld.rechtstreeks {}).verantwoorden .gemeenten = true ∧
    (Rijksgeld.rechtstreeks b).verantwoorden .provincies = FinancieleVerhoudingswet.art15a_specifiekeUitkering b := by
  refine ⟨?_, by decide, ?_⟩
  · simp [Rijksgeld.rechtstreeks, Rijksgeld.verantwoorden, FinancieleVerhoudingswet.art15a_specifiekeUitkering]
  · cases hb : FinancieleVerhoudingswet.art15a_specifiekeUitkering b <;> simp [Rijksgeld.rechtstreeks, Rijksgeld.verantwoorden, hb]

end Wetgeving.WetGemeenschappelijkeRegelingen
