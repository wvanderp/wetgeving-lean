-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RegelingGeluidproduktieSportmotoren.H01.Grenswaarden

/-!
# Regeling geluidproduktie sportmotoren

Verwijzingen en taken: `wetgeving/RegelingGeluidproduktieSportmotoren/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingGeluidproduktieSportmotoren/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingGeluidproduktieSportmotoren

def regeling : Regelingsgegevens where
  map := "RegelingGeluidproduktieSportmotoren"
  naam := "Regeling geluidproduktie sportmotoren"
  id := some "BWBR0007977"
  bron := some "https://wetten.overheid.nl/BWBR0007977/2024-02-09"

end Wetgeving.RegelingGeluidproduktieSportmotoren
