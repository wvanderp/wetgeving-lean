import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.HogeRaad
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting

/-!
# Wet op de rechterlijke organisatie, art. 76, naast art. 44 Wetboek van Strafrecht

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- **Wie dankzij zijn ambt een gewoon misdrijf pleegt, riskeert een derde meer straf én verliest hoger beroep en cassatie.** De verhoging is die
van art. 44 Wetboek van Strafrecht. -/
theorem art76_verzwaring (d : Ambtsdrager) (h : d ≠ .ander) (s : WetboekVanStrafrecht.Strafbedreiging) :
    art76_bevoegd d false true = true ∧ WetboekVanStrafrecht.art44_straf s true true = s.vrijheidsstrafDerdeHoger .ambtsplicht := by
  refine ⟨?_, rfl⟩
  cases d <;> first | rfl | exact absurd rfl h

end Wetgeving.WetOpDeRechterlijkeOrganisatie
