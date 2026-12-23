-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitGeluidproduktieSportmotoren.H01.Sportmotoren

/-!
# Besluit geluidproduktie sportmotoren

Verwijzingen en taken: `wetgeving/BesluitGeluidproduktieSportmotoren/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitGeluidproduktieSportmotoren/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitGeluidproduktieSportmotoren

def regeling : Regelingsgegevens where
  map := "BesluitGeluidproduktieSportmotoren"
  naam := "Besluit geluidproduktie sportmotoren"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.BesluitGeluidproduktieSportmotoren
