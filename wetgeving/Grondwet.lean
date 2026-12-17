-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Grondwet.H01.Grondrechten

/-!
# Grondwet

Verwijzingen en taken: `wetgeving/Grondwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Grondwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Grondwet

def regeling : Regelingsgegevens where
  map := "Grondwet"
  naam := "Grondwet"
  id := some "BWBR0001840"
  bron := some "https://wetten.overheid.nl/BWBR0001840/2024-02-09"

end Wetgeving.Grondwet
