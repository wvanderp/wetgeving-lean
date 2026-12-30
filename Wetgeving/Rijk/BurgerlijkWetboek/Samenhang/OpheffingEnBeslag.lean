import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek3.BeslagTussenEchtgenoten

/-!
# Boek 1 Burgerlijk Wetboek en het Wetboek van Burgerlijke Rechtsvordering: opheffing van de gemeenschap

Wie opheffing van de gemeenschap verzoekt, kan maatregelen nemen "tot behoud van zijn recht" (art. 1:110). Welke dat zijn, staat in art. 768 Wetboek van
Burgerlijke Rechtsvordering.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetboekVanBurgerlijkeRechtsvordering (Bewaarmaatregel Verlofverzoek Verlofrechter art768_lid2_rechter)

/-- Art. 1:110: kan een echtgenoot die op deze gronden opheffing verzoekt, deze maatregel nemen? Hij is in gemeenschap getrouwd, anders valt er niets
op te heffen. Dat een grond ook de vrees voor verduistering aantoont, is een oordeel van de rechter. -/
@[artikel "1:110"]
def art1_110_maatregel (gronden : List Opheffingsgrond) (m : Bewaarmaatregel) (vrees : Bool) : Bool :=
  art1_109_kan gronden && ({ maatregel := m, inGemeenschap := true, vreesVoorVerduistering := vrees } : Verlofverzoek).kan

/-- **Een verkwistende echtgenoot is nog geen verduisteraar.** Verspilling is genoeg voor opheffing, verzegeling en een boedelbeschrijving. Voor beslag moet
de ander ook aantonen dat hij goederen dreigt weg te maken. Het verlof komt van de rechtbank waar het verzoek al loopt. -/
theorem verspilling_geenBeslag (vrees : Bool) : art1_109_kan [.verspilling] = true ∧
    art1_110_maatregel [.verspilling] .boedelbeschrijving false = true ∧ art1_110_maatregel [.verspilling] .conservatoirBeslag vrees = vrees ∧
    art1_110_maatregel [] .boedelbeschrijving true = false ∧ art768_lid2_rechter true = .waarHetVerzoekLoopt ∧
    art768_lid2_rechter false = .waarHetGoedIs := by cases vrees <;> decide

end Wetgeving.BurgerlijkWetboek
