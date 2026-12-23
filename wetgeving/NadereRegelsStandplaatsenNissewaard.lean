-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.NadereRegelsStandplaatsenNissewaard.H01.Standplaatsen

/-!
# Nadere regels standplaatsen Nissewaard 2023

Verwijzingen en taken: `wetgeving/NadereRegelsStandplaatsenNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/NadereRegelsStandplaatsenNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.NadereRegelsStandplaatsenNissewaard

def regeling : Regelingsgegevens where
  map := "NadereRegelsStandplaatsenNissewaard"
  naam := "Nadere regels standplaatsen Nissewaard 2023"
  id := some "CVDR701460"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR701460/2"

end Wetgeving.NadereRegelsStandplaatsenNissewaard
