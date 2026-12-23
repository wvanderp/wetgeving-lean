-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Politiewet2012.H01.Politie
import wetgeving.Politiewet2012.H02.Gezag

/-!
# Politiewet 2012 en historische Politiewet 1993

Verwijzingen en taken: `wetgeving/Politiewet2012/README.md`. Formalisering per hoofdstuk in
`wetgeving/Politiewet2012/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Politiewet2012

def regeling : Regelingsgegevens where
  map := "Politiewet2012"
  naam := "Politiewet 2012 en historische Politiewet 1993"
  id := some "BWBR0031788"
  bron := some "https://wetten.overheid.nl/BWBR0031788/2024-02-09"

end Wetgeving.Politiewet2012
