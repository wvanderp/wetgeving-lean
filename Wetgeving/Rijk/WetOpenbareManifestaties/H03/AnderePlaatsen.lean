import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Bevoegdheden

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 8 lid 1: het bereik van de regeling voor vergaderingen en betogingen
die publiek toegankelijk zijn en plaatsvinden op een andere dan openbare plaats. -/
@[artikel "8" 1]
def art8_lid1_bereik (openbarePlaats publiekToegankelijk : Bool) (soort : Manifestatie) : Bool :=
  !openbarePlaats && publiekToegankelijk && (decide (soort = .vergadering) || decide (soort = .betoging))

/-- Wom art. 8 lid 1: gronden voor een opdracht tot beëindiging en uiteengaan. -/
@[artikel "8" 1]
def art8_lid1_grondVoorBeëindiging (openbarePlaats publiekToegankelijk : Bool)
    (soort : Manifestatie) (b : Art2_Belangen) : Bool :=
  art8_lid1_bereik openbarePlaats publiekToegankelijk soort && (b.gezondheid || b.wanordelijkheden)

/-- Wom art. 8 lid 2: de burgemeester en door hem aangewezen personen hebben toegang
tot de in lid 1 bedoelde vergaderingen en betogingen. -/
@[artikel "8" 2]
def art8_lid2_heeftToegang (openbarePlaats publiekToegankelijk burgemeesterOfAangewezen : Bool)
    (soort : Manifestatie) : Bool :=
  art8_lid1_bereik openbarePlaats publiekToegankelijk soort && burgemeesterOfAangewezen

example : art2_belangVordertMaatregel { verkeer := true } = true ∧
    art8_lid1_grondVoorBeëindiging false true .betoging { verkeer := true } = false := by
  decide

end Wetgeving.WetOpenbareManifestaties
