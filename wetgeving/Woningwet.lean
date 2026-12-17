-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Woningwet

Verwijzingen en taken: `wetgeving/Woningwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Woningwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Woningwet

def regeling : Regelingsgegevens where
  map := "Woningwet"
  naam := "Woningwet"
  id := some "BWBR0005181"
  bron := some "https://wetten.overheid.nl/BWBR0005181/2024-02-09"

end Wetgeving.Woningwet
