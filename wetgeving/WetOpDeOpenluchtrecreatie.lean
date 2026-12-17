-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet op de openluchtrecreatie

Verwijzingen en taken: `wetgeving/WetOpDeOpenluchtrecreatie/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpDeOpenluchtrecreatie/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpDeOpenluchtrecreatie

def regeling : Regelingsgegevens where
  map := "WetOpDeOpenluchtrecreatie"
  naam := "Wet op de openluchtrecreatie"
  id := some "BWBR0006548"
  bron := some "https://wetten.overheid.nl/BWBR0006548/2007-12-31"

end Wetgeving.WetOpDeOpenluchtrecreatie
