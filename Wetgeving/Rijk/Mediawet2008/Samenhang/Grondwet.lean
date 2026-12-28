import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.Mediawet2008.H02.Intrekking

/-!
# De Mediawet 2008 en art. 7 Grondwet

Art. 7 lid 2 Grondwet laat de wet regels stellen over radio en televisie, maar verbiedt voorafgaand toezicht op de inhoud. De Mediawet 2008 is die wet.
Of een intrekking in een concreet geval te ver gaat voor de persvrijheid (art. 10 EVRM), is een oordeel van de rechter en staat hier niet.
-/

namespace Wetgeving.Mediawet2008

/-- De opdracht van art. 7 lid 2 Grondwet is met een wet in formele zin nageleefd, en art. 7.20 lid 2 Mediawet 2008 verbiedt het Commissariaat precies het
toezicht dat de Grondwet bij radio en televisie verbiedt. -/
theorem geenVoorafgaandToezicht (u : Grondwet.Art7_Uiting) (hu : Grondwet.art7_beschermd u = true) (hm : u.middel = .radioTelevisie) (inhoud : Bool) :
    Grondwet.art7_lid2_regels.verplicht = true ∧
      Grondwet.art7_voorafgaandeEisVerboden u ⟨inhoud⟩ = !art7_20_lid2_toezichtToegestaan true inhoud := by
  refine ⟨rfl, ?_⟩
  cases inhoud <;> simp [Grondwet.art7_voorafgaandeEisVerboden, hu, hm, art7_20_lid2_toezichtToegestaan]

end Wetgeving.Mediawet2008
