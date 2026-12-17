-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet basisregistratie personen

Verwijzingen en taken: `wetgeving/WetBasisregistratiePersonen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetBasisregistratiePersonen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetBasisregistratiePersonen

def regeling : Regelingsgegevens where
  map := "WetBasisregistratiePersonen"
  naam := "Wet basisregistratie personen"
  id := some "BWBR0033715"
  bron := some "https://wetten.overheid.nl/BWBR0033715/2024-02-09"

end Wetgeving.WetBasisregistratiePersonen
