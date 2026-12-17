-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Nadere regels plaatsing voorwerpen op of aan de openbare plaats

Verwijzingen en taken: `wetgeving/NadereRegelsOpenbarePlaats/README.md`. Formalisering per hoofdstuk in
`wetgeving/NadereRegelsOpenbarePlaats/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.NadereRegelsOpenbarePlaats

def regeling : Regelingsgegevens where
  map := "NadereRegelsOpenbarePlaats"
  naam := "Nadere regels plaatsing voorwerpen op of aan de openbare plaats"
  id := some "CVDR448079"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR448079/1"

end Wetgeving.NadereRegelsOpenbarePlaats
