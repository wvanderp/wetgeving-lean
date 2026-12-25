import Basis.Regeling
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Grondwaterbescherming
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Stiltegebieden
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Vaarwegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Wegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H15.Overgang

/-! # Zuid-Hollandse Omgevingsverordening -/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

def regeling : Regelingsgegevens where
  naam := "Zuid-Hollandse Omgevingsverordening"
  soort := .verordening
  id := some "CVDR703362"
  vervallen := some "2025-01-01"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR703362/1"

end Wetgeving.ZuidHollandseOmgevingsverordening
