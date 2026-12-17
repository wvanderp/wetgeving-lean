-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Natuurbeschermingswet 1998

Verwijzingen en taken: `wetgeving/Natuurbeschermingswet1998/README.md`. Formalisering per hoofdstuk in
`wetgeving/Natuurbeschermingswet1998/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Natuurbeschermingswet1998

def regeling : Regelingsgegevens where
  map := "Natuurbeschermingswet1998"
  naam := "Natuurbeschermingswet 1998"
  id := some "BWBR0010603"
  bron := some "https://wetten.overheid.nl/BWBR0010603/2016-12-31"

end Wetgeving.Natuurbeschermingswet1998
