-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Omgevingsbesluit.H02.GemeentelijkeRegels
import wetgeving.Omgevingsbesluit.H04.BevoegdGezag

/-!
# Omgevingsbesluit

Verwijzingen en taken: `wetgeving/Omgevingsbesluit/README.md`. Formalisering per hoofdstuk in
`wetgeving/Omgevingsbesluit/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Omgevingsbesluit

def regeling : Regelingsgegevens where
  map := "Omgevingsbesluit"
  naam := "Omgevingsbesluit"
  id := some "BWBR0041278"
  bron := some "https://wetten.overheid.nl/BWBR0041278/2024-02-09"

end Wetgeving.Omgevingsbesluit
