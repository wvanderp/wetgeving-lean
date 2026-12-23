-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitGeluidhinder.H01.Begrippen

/-!
# Besluit geluidhinder

Verwijzingen en taken: `wetgeving/BesluitGeluidhinder/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitGeluidhinder/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitGeluidhinder

def regeling : Regelingsgegevens where
  map := "BesluitGeluidhinder"
  naam := "Besluit geluidhinder"
  id := some "BWBR0020445"
  bron := some "https://wetten.overheid.nl/BWBR0020445/2023-12-31"

end Wetgeving.BesluitGeluidhinder
