-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Flora- en faunawet

Verwijzingen en taken: `wetgeving/FloraEnFaunawet/README.md`. Formalisering per hoofdstuk in
`wetgeving/FloraEnFaunawet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.FloraEnFaunawet

def regeling : Regelingsgegevens where
  map := "FloraEnFaunawet"
  naam := "Flora- en faunawet"
  id := some "BWBR0009640"
  bron := some "https://wetten.overheid.nl/BWBR0009640/2016-12-31"

end Wetgeving.FloraEnFaunawet
