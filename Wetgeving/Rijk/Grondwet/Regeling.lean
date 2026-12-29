import Basis.Regeling
import Wetgeving.Rijk.Grondwet.Additioneel.AdditioneleArtikelen
import Wetgeving.Rijk.Grondwet.H01.Gelijkheid
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.Grondwet.H01.Proces
import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.Grondwet.H02.Erfopvolging
import Wetgeving.Rijk.Grondwet.H02.KoninklijkGezag
import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Grondwet.H03.Werkwijze
import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.Grondwet.H05.Bestuur
import Wetgeving.Rijk.Grondwet.H05.Buitenland
import Wetgeving.Rijk.Grondwet.H05.Wetgeving
import Wetgeving.Rijk.Grondwet.H06.RechterlijkeMacht
import Wetgeving.Rijk.Grondwet.H06.Rechtspraak
import Wetgeving.Rijk.Grondwet.H07.Decentraal
import Wetgeving.Rijk.Grondwet.H08.Herziening
import Wetgeving.Rijk.Grondwet.Samenhang.Arbeid
import Wetgeving.Rijk.Grondwet.Samenhang.Delegatie
import Wetgeving.Rijk.Grondwet.Samenhang.Meerderheden
import Wetgeving.Rijk.Grondwet.Samenhang.Persoonsgegevens
import Wetgeving.Rijk.Grondwet.Samenhang.Wetboeken

/-! # Grondwet -/

namespace Wetgeving.Grondwet

def regeling : Regelingsgegevens where
  naam := "Grondwet"
  soort := .grondwet
  id := some "BWBR0001840"
  toestand := some "2023-02-22"
  bron := some "https://wetten.overheid.nl/BWBR0001840/2024-02-09"
  staatsblad := [
    { jaar := 1815, nummer := "45", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001026001:00311" },
    { jaar := 1840, nummer := "54", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001051001:00269" }]

end Wetgeving.Grondwet
