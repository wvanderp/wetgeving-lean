-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.MarktverordeningNissewaard.H01.Weekmarkt

/-!
# Marktverordening Nissewaard 2015

Verwijzingen en taken: `wetgeving/MarktverordeningNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/MarktverordeningNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.MarktverordeningNissewaard

def regeling : Regelingsgegevens where
  map := "MarktverordeningNissewaard"
  naam := "Marktverordening Nissewaard 2015"
  id := some "CVDR353987"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR353987/1"

end Wetgeving.MarktverordeningNissewaard
