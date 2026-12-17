-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet natuurbescherming

Verwijzingen en taken: `wetgeving/WetNatuurbescherming/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetNatuurbescherming/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetNatuurbescherming

def regeling : Regelingsgegevens where
  map := "WetNatuurbescherming"
  naam := "Wet natuurbescherming"
  id := some "BWBR0037552"
  bron := some "https://wetten.overheid.nl/BWBR0037552/2023-12-31"

end Wetgeving.WetNatuurbescherming
