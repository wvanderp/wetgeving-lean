-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.H01.Aanwijzing

/-!
# Aanwijzingsbesluit parkeerexcessen grote voertuigen Nissewaard 2016

Verwijzingen en taken: `wetgeving/ParkeerexcessenGroteVoertuigenNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/ParkeerexcessenGroteVoertuigenNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard

def regeling : Regelingsgegevens where
  map := "ParkeerexcessenGroteVoertuigenNissewaard"
  naam := "Aanwijzingsbesluit parkeerexcessen grote voertuigen Nissewaard 2016"
  id := some "CVDR404478"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR404478/1"

end Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard
