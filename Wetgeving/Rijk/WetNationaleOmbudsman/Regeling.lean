import Basis.Regeling
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.EigenVoorziening
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.Toepassingsbereik
import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Ambt
import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Substituut
import Wetgeving.Rijk.WetNationaleOmbudsman.H02a.Kinderombudsman
import Wetgeving.Rijk.WetNationaleOmbudsman.H02b.Veteranenombudsman
import Wetgeving.Rijk.WetNationaleOmbudsman.H03.Onderzoek
import Wetgeving.Rijk.WetNationaleOmbudsman.H04.Slotbepalingen
import Wetgeving.Rijk.WetNationaleOmbudsman.Samenhang.Decentraal
import Wetgeving.Rijk.WetNationaleOmbudsman.Samenhang.Ontslag
import Wetgeving.Rijk.WetNationaleOmbudsman.Samenhang.Rijk
import Wetgeving.Rijk.WetNationaleOmbudsman.Scenarios.MeisjeBeltOverLeerplichtambtenaar

/-! # Wet Nationale ombudsman -/

namespace Wetgeving.WetNationaleOmbudsman

def regeling : Regelingsgegevens where
  naam := "Wet Nationale ombudsman"
  soort := .wet
  id := some "BWBR0003372"
  toestand := some "2022-07-01"
  staatsblad := [{ jaar := 1981, nummer := "35", link := some "https://zoek.officielebekendmakingen.nl/stb-1981-35.html" }]

end Wetgeving.WetNationaleOmbudsman
