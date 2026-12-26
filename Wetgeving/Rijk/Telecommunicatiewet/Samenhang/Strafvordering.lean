import Wetgeving.Rijk.Telecommunicatiewet.H13.Medewerking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.BijzondereOpsporing

/-!
# De Telecommunicatiewet en het Wetboek van Strafvordering: op welke vordering een aanbieder moet ingaan

Het Wetboek van Strafvordering kent elke bevoegdheid in drie vormen: bij verdenking, bij georganiseerde misdaad en bij terrorisme. Art.
13.4 noemt de artikelen een voor een.
-/

namespace Wetgeving.Telecommunicatiewet

open WetboekVanStrafvordering (Opsporingsbevoegdheid Regime)

/-- Moet een openbare aanbieder meewerken aan deze bevoegdheid in dit regime? -/
def verplichtBij (b : Opsporingsbevoegdheid) (r : Regime) (m : Medewerking) : Bool :=
  (b.artikel r).any fun a => medewerkingVerplicht true (.strafvordering a) m

/-- Aan een tap en aan het geven van naam, adres en nummer moet een aanbieder in elk regime meewerken. -/
theorem tapEnGebruikersgegevens_altijd (r : Regime) :
    verplichtBij .tap r .tap = true ∧ verplichtBij .gebruikersgegevens r .gebruikersgegevens = true ∧
    verplichtBij .gebruikersgegevens r .achterhalen = true := by cases r <;> decide

/-- **Bij terrorisme ontbreekt de vordering van verkeersgegevens.** Art. 13.4 lid 1 noemt art. 126n en 126u, maar niet art. 126zh. -/
theorem verkeersgegevens_terrorisme (r : Regime) :
    verplichtBij .verkeersgegevens r .verkeersgegevens = false ↔ r = .terrorisme := by cases r <;> decide

end Wetgeving.Telecommunicatiewet
