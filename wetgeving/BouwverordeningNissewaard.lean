-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Bouwverordening gemeente Nissewaard 2016

Verwijzingen en taken: `wetgeving/BouwverordeningNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/BouwverordeningNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BouwverordeningNissewaard

def regeling : Regelingsgegevens where
  map := "BouwverordeningNissewaard"
  naam := "Bouwverordening gemeente Nissewaard 2016"
  id := some "CVDR395246"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR395246/1"

end Wetgeving.BouwverordeningNissewaard
