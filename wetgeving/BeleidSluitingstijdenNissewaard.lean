-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BeleidSluitingstijdenNissewaard.H01.Sluitingstijden

/-!
# Beleid sluitingstijden openbare inrichtingen Nissewaard

Verwijzingen en taken: `wetgeving/BeleidSluitingstijdenNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/BeleidSluitingstijdenNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BeleidSluitingstijdenNissewaard

def regeling : Regelingsgegevens where
  map := "BeleidSluitingstijdenNissewaard"
  naam := "Beleid sluitingstijden openbare inrichtingen Nissewaard"
  id := some "CVDR427013"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR427013/1"

end Wetgeving.BeleidSluitingstijdenNissewaard
