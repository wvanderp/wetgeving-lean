import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 5 en 6 (art. 145 en 146): opleiding en citeertitel

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Art. 145 lid 1: ambten die de minister zelf benoemt. -/
@[artikel "145" 1]
def art145_doorMinister (a : Ambt) : Bool := a.onderdeel == 10

/-- Wie de minister benoemt, spreekt nooit zelf recht. Rechters worden bij koninklijk besluit benoemd (art. 117 Grondwet). -/
theorem opleiding_geenRechter (a : Ambt) (h : art145_doorMinister a = true) : a.metRechtspraakBelast = false := by
  cases a <;> first | rfl | exact absurd h (by decide)

/-- Art. 146. -/
@[artikel "146"]
def art146_citeertitel : String := "Wet op de rechterlijke organisatie"

end Wetgeving.WetOpDeRechterlijkeOrganisatie
