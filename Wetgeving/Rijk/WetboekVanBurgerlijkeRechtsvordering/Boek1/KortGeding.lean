import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 254 en 257: het kort geding

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>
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

/-- **Winnen in kort geding bindt de bodemrechter niet**: zijn oordeel is hetzelfde, wat de voorzieningenrechter ook besliste. -/
theorem art257_ongebonden (kortGeding eigenOordeel : Bool) :
    art257_bodemoordeel kortGeding eigenOordeel = art257_bodemoordeel (!kortGeding) eigenOordeel := rfl

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
