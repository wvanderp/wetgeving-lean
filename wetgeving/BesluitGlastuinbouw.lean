-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Besluit glastuinbouw

Verwijzingen en taken: `wetgeving/BesluitGlastuinbouw/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitGlastuinbouw/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitGlastuinbouw

def regeling : Regelingsgegevens where
  map := "BesluitGlastuinbouw"
  naam := "Besluit glastuinbouw"
  id := some "BWBR0013430"
  bron := some "https://wetten.overheid.nl/BWBR0013430"

end Wetgeving.BesluitGlastuinbouw
