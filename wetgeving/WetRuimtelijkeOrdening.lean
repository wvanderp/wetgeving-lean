-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetRuimtelijkeOrdening.H03.Planfiguren

/-!
# Wet ruimtelijke ordening

Verwijzingen en taken: `wetgeving/WetRuimtelijkeOrdening/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetRuimtelijkeOrdening/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetRuimtelijkeOrdening

def regeling : Regelingsgegevens where
  map := "WetRuimtelijkeOrdening"
  naam := "Wet ruimtelijke ordening"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.WetRuimtelijkeOrdening
