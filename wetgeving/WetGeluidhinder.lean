-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetGeluidhinder.H01.Begrippen

/-!
# Wet geluidhinder

Verwijzingen en taken: `wetgeving/WetGeluidhinder/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetGeluidhinder/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetGeluidhinder

def regeling : Regelingsgegevens where
  map := "WetGeluidhinder"
  naam := "Wet geluidhinder"
  id := some "BWBR0003227"
  bron := some "https://wetten.overheid.nl/BWBR0003227/2023-12-31"

end Wetgeving.WetGeluidhinder
