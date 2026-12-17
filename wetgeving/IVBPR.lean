-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Internationaal Verdrag inzake burgerrechten en politieke rechten

Verwijzingen en taken: `wetgeving/IVBPR/README.md`. Formalisering per hoofdstuk in
`wetgeving/IVBPR/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.IVBPR

def regeling : Regelingsgegevens where
  map := "IVBPR"
  naam := "Internationaal Verdrag inzake burgerrechten en politieke rechten"
  id := none
  bron := some "https://wetten.overheid.nl/BWBV0001017"

end Wetgeving.IVBPR
