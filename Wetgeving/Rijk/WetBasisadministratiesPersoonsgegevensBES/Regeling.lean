import Basis.Regeling
import Wetgeving.Rijk.WetBasisadministratiesPersoonsgegevensBES.H02.Persoonslijst

/-! # Wet basisadministraties persoonsgegevens BES -/

namespace Wetgeving.WetBasisadministratiesPersoonsgegevensBES

def regeling : Regelingsgegevens where
  naam := "Wet basisadministraties persoonsgegevens BES"
  soort := .wet
  id := some "BWBR0028208"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0028208/2026-10-01"
  staatsblad := [{ jaar := 2010, nummer := "403", link := some "https://zoek.officielebekendmakingen.nl/stb-2010-403.html" }]

end Wetgeving.WetBasisadministratiesPersoonsgegevensBES
