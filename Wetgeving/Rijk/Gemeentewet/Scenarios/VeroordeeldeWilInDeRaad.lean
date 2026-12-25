import Wetgeving.Rijk.Gemeentewet.Samenhang.Raadszetel

/-!
# Scenario: een veroordeelde wil in de raad

Een inwoner krijgt achttien maanden gevangenisstraf en wordt ontzet van het kiesrecht. In maart 2022 is er een
raadsverkiezing, in maart 2026 weer een. Mag hij stemmen, en wanneer kan hij raadslid worden?

De persoon en het vonnis zijn verzonnen. Het scenario loopt door het Wetboek van Strafrecht (art. 28 en 31), de Kieswet (art. B 3 en
B 5) en de Gemeentewet (art. 10).
-/

namespace Wetgeving.Gemeentewet.Scenarios.VeroordeeldeWilInDeRaad

open WetboekVanStrafrecht (Ontzettingsvonnis maand jaar)

/-- Het vonnis: achttien maanden gevangenisstraf en ontzetting van het kiesrecht, onherroepelijk op 1 juni 2021. De ontzetting
duurt twee jaar langer dan de straf, de kortste duur van art. 31. -/
def vonnis : Ontzettingsvonnis where
  ontzetting := { recht := .kiesrecht, bijDeWetGenoemd := true, gevangenisstraf := some (maand 18) }
  onherroepelijkOp := some (Datum.nr ⟨2021, 6, 1⟩)
  duur := some (maand 18 + jaar 2)

/-- De inwoner van gemeente 1. -/
def inwoner : Kieswet.Persoon Nat where
  geboren := ⟨1980, 5, 4⟩
  nederlander := true
  unieburger := true
  woonplaats := .gemeente 1
  ontzettingen := [vonnis]

/-- Bij de raadsverkiezing van maart 2022 staat hij buiten. Op 11 november 2024 is de laatste dag van de ontzetting; een dag later kan hij
weer raadslid worden, en in maart 2026 stemt hij mee. Zonder ontzetting had dezelfde straf hem zijn stem niet gekost. -/
theorem uitkomst :
    vonnis.volgensDeWet = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) inwoner ⟨⟨2022, 1, 31⟩, ⟨2022, 3, 16⟩⟩ = false ∧
    art10_vereisten inwoner 1 ⟨2024, 11, 11⟩ = false ∧ art10_vereisten inwoner 1 ⟨2024, 11, 12⟩ = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) inwoner ⟨⟨2026, 2, 2⟩, ⟨2026, 3, 18⟩⟩ = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) { inwoner with ontzettingen := [] } ⟨⟨2022, 1, 31⟩, ⟨2022, 3, 16⟩⟩ = true := by
  decide

end Wetgeving.Gemeentewet.Scenarios.VeroordeeldeWilInDeRaad
