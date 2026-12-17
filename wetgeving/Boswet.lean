-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Boswet

Verwijzingen en taken: `wetgeving/Boswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Boswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Boswet

def regeling : Regelingsgegevens where
  map := "Boswet"
  naam := "Boswet"
  id := some "BWBR0002357"
  bron := some "https://wetten.overheid.nl/BWBR0002357/2016-12-31"

end Wetgeving.Boswet
