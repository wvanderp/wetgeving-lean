import Basis.Regeling
import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning
import Wetgeving.Rijk.Invorderingswet1990.H02.Naheffing2026
import Wetgeving.Rijk.Invorderingswet1990.H10.UitstelOpenCv

/-! # Invorderingswet 1990 -/

namespace Wetgeving.Invorderingswet1990

def regeling : Regelingsgegevens where
  naam := "Invorderingswet 1990"
  soort := .wet
  id := some "BWBR0004770"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0004770/2027-01-01"
  staatsblad := [{ jaar := 1990, nummer := "221", link := some "https://zoek.officielebekendmakingen.nl/stb-1990-221.html" }]

end Wetgeving.Invorderingswet1990
