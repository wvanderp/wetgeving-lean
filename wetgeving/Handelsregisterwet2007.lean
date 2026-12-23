-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Handelsregisterwet2007.H02.Inschrijving

/-!
# Handelsregisterwet 2007

Verwijzingen en taken: `wetgeving/Handelsregisterwet2007/README.md`. Formalisering per hoofdstuk in
`wetgeving/Handelsregisterwet2007/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Handelsregisterwet2007

def regeling : Regelingsgegevens where
  map := "Handelsregisterwet2007"
  naam := "Handelsregisterwet 2007"
  id := some "BWBR0021777"
  bron := some "https://wetten.overheid.nl/BWBR0021777/2024-02-09"

end Wetgeving.Handelsregisterwet2007
