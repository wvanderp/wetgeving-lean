-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Wet op de identificatieplicht

Verwijzingen en taken: `wetgeving/WetOpDeIdentificatieplicht/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpDeIdentificatieplicht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpDeIdentificatieplicht

def regeling : Regelingsgegevens where
  map := "WetOpDeIdentificatieplicht"
  naam := "Wet op de identificatieplicht"
  id := some "BWBR0005212"
  bron := some "https://wetten.overheid.nl/BWBR0005212/2024-02-09"

end Wetgeving.WetOpDeIdentificatieplicht
