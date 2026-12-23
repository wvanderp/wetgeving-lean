-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetOpDeKansspelen.Titel1.Kansspel
import wetgeving.WetOpDeKansspelen.Titel5a.Speelautomaten

/-!
# Wet op de kansspelen

Verwijzingen en taken: `wetgeving/WetOpDeKansspelen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpDeKansspelen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpDeKansspelen

def regeling : Regelingsgegevens where
  map := "WetOpDeKansspelen"
  naam := "Wet op de kansspelen"
  id := some "BWBR0002469"
  bron := some "https://wetten.overheid.nl/BWBR0002469/2024-02-09"

end Wetgeving.WetOpDeKansspelen
