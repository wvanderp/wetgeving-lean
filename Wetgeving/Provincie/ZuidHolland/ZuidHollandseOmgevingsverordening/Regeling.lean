import Basis.Regeling
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Grondwaterbescherming
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Stiltegebieden
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Vaarwegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Wegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H15.Overgang
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.Verwijzingen

/-! # Zuid-Hollandse Omgevingsverordening -/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

def regeling : Regelingsgegevens where
  naam := "Zuid-Hollandse Omgevingsverordening"
  soort := .verordening
  id := some "CVDR730926"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR730926/5"

end Wetgeving.ZuidHollandseOmgevingsverordening
