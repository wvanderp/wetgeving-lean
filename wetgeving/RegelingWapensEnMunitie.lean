-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RegelingWapensEnMunitie.H01.Aanwijzing

/-!
# Regeling wapens en munitie

Verwijzingen en taken: `wetgeving/RegelingWapensEnMunitie/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingWapensEnMunitie/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingWapensEnMunitie

def regeling : Regelingsgegevens where
  map := "RegelingWapensEnMunitie"
  naam := "Regeling wapens en munitie"
  id := some "BWBR0008800"
  bron := some "https://wetten.overheid.nl/BWBR0008800/2024-02-09"

end Wetgeving.RegelingWapensEnMunitie
