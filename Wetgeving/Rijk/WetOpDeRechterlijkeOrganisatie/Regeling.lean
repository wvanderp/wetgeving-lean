import Basis.Regeling
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Stemming
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Algemeen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bekostiging
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bestuur
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bevoegdheid
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.DeskundigeLeden
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.HogeRaad
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Instemming
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Jurisdictiegeschil
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Klachten
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Onafhankelijkheid
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.RaadVoorDeRechtspraak
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Zittingsplaatsen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H03.ProcureurGeneraal
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04.Inrichting
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04.Taken
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04a.Eom
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H05.OpleidingEnSlot
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Ambtsmisdrijf
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Bestuursrechter
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Comptabiliteitswet
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Delegatie
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Eom
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Ondernemingskamer
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Samenhang.Ondernemingsraden
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.Verwijzingen

/-! # Wet op de rechterlijke organisatie -/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

def regeling : Regelingsgegevens where
  naam := "Wet op de rechterlijke organisatie"
  soort := .wet
  id := some "BWBR0001830"
  toestand := some "2025-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0001830/2025-07-01"
  staatsblad := [{ jaar := 1827, nummer := "20", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001037001:00251" }]

end Wetgeving.WetOpDeRechterlijkeOrganisatie
