import Basis.Regeling
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Bewijs
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Inzage
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.KortGeding
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Uitspraak
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Verzet
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.Dwangsom
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.ExecutorialeTitel
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek3.BeslagTussenEchtgenoten
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek3.BuitenlandseBeslissing
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Samenhang.AVG
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Samenhang.WetOpenOverheid
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Samenhang.WetboekVanStrafvordering
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Verwijzingen

/-! # Wetboek van Burgerlijke Rechtsvordering -/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

def regeling : Regelingsgegevens where
  naam := "Wetboek van Burgerlijke Rechtsvordering"
  soort := .wet
  id := some "BWBR0001827"
  toestand := some "2026-07-14"
  bron := some "https://wetten.overheid.nl/BWBR0001827/2026-07-14"
  staatsblad := [{ jaar := 1828, nummer := "14", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001039001:00086" }]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
