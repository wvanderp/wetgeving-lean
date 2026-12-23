-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.OmgevingsplanNissewaard.H22.Plan

/-!
# Omgevingsplan gemeente Nissewaard

Verwijzingen en taken: `wetgeving/OmgevingsplanNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/OmgevingsplanNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.OmgevingsplanNissewaard

def regeling : Regelingsgegevens where
  map := "OmgevingsplanNissewaard"
  naam := "Omgevingsplan gemeente Nissewaard"
  id := some "CVDR696526"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR696526/1"

end Wetgeving.OmgevingsplanNissewaard
