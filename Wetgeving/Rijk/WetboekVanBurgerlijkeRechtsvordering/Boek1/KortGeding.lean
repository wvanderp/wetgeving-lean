import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 254 en 257: het kort geding

Bron: BWBR0001827, toestand 1 januari 2024 (`BWBR0001827_2024-01-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001827/2024-02-09>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Art. 254 lid 1: de voorzieningenrechter is bevoegd "in alle spoedeisende zaken waarin, gelet op de
belangen van partijen, een onmiddellijke voorziening bij voorraad wordt vereist" (open norm). -/
@[artikel "254" 1]
def art254_lid1_bevoegd (spoedeisend : Bool) : Bool := spoedeisend

/-- Art. 257: "De beslissingen bij voorraad brengen geen nadeel toe aan de zaak ten principale." De
bodemrechter oordeelt zelf (`eigenOordeel`), wat er in kort geding ook is beslist. -/
@[artikel "257"]
def art257_bodemoordeel (_inKortGeding eigenOordeel : Bool) : Bool := eigenOordeel

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
