import Basis.Regeling
import Wetgeving.Europa.HandvestGrondrechten.T02.Vrijheden
import Wetgeving.Europa.HandvestGrondrechten.T06.Rechtspleging

/-! # Handvest van de grondrechten van de Europese Unie -/

namespace Wetgeving.HandvestGrondrechten

def regeling : Regelingsgegevens where
  naam := "Handvest van de grondrechten van de Europese Unie"
  soort := .verdrag
  id := some "CELEX:12016P/TXT"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A12016P%2FTXT"

end Wetgeving.HandvestGrondrechten
