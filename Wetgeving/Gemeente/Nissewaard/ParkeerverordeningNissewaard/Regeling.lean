import Basis.Regeling
import Wetgeving.Gemeente.Nissewaard.ParkeerverordeningNissewaard.H01.Parkeertijden
import Wetgeving.Gemeente.Nissewaard.ParkeerverordeningNissewaard.H05.Tarieven
import Wetgeving.Gemeente.Nissewaard.ParkeerverordeningNissewaard.Samenhang.Naheffingskosten

/-! # Parkeer- en parkeerbelastingverordening Nissewaard -/

namespace Wetgeving.ParkeerverordeningNissewaard

def regeling : Regelingsgegevens where
  naam := "Parkeer- en parkeerbelastingverordening Nissewaard"
  soort := .verordening
  id := some "CVDR431849"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR431849/17"

end Wetgeving.ParkeerverordeningNissewaard
