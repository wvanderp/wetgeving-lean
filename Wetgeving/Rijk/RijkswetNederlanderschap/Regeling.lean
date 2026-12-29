import Basis.Regeling
import Wetgeving.Rijk.RijkswetNederlanderschap.H01.Begrippen
import Wetgeving.Rijk.RijkswetNederlanderschap.H02.VanRechtswege
import Wetgeving.Rijk.RijkswetNederlanderschap.H03.Optie
import Wetgeving.Rijk.RijkswetNederlanderschap.H04.Naturalisatie
import Wetgeving.Rijk.RijkswetNederlanderschap.H05.Verlies
import Wetgeving.Rijk.RijkswetNederlanderschap.H06.Vaststelling
import Wetgeving.Rijk.RijkswetNederlanderschap.H07.Rechtsbescherming
import Wetgeving.Rijk.RijkswetNederlanderschap.H08.Slotbepalingen
import Wetgeving.Rijk.RijkswetNederlanderschap.Samenhang.ErkenningBuitenland
import Wetgeving.Rijk.RijkswetNederlanderschap.Samenhang.Grondwet
import Wetgeving.Rijk.RijkswetNederlanderschap.Samenhang.Vreemdelingenwet
import Wetgeving.Rijk.RijkswetNederlanderschap.Verwijzingen

/-! # Rijkswet op het Nederlanderschap -/

namespace Wetgeving.RijkswetNederlanderschap

def regeling : Regelingsgegevens where
  naam := "Rijkswet op het Nederlanderschap"
  soort := .wet
  id := some "BWBR0003738"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0003738/2026-10-01"
  staatsblad := [{ jaar := 1984, nummer := "628", link := some "https://zoek.officielebekendmakingen.nl/stb-1984-628.html" }]

end Wetgeving.RijkswetNederlanderschap
