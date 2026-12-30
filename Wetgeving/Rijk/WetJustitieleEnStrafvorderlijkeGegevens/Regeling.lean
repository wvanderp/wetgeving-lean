import Basis.Regeling
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.RechtenBetrokkene
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag

/-! # Wet justitiële en strafvorderlijke gegevens -/

namespace Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens

def regeling : Regelingsgegevens where
  naam := "Wet justitiële en strafvorderlijke gegevens"
  soort := .wet
  id := some "BWBR0014194"
  toestand := some "2026-09-01"
  bron := some "https://wetten.overheid.nl/BWBR0014194/2026-09-01"
  staatsblad := [{ jaar := 2002, nummer := "552", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-552.html" }]

end Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens
