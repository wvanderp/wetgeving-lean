-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Opiumwet.H01.Lijsten
import wetgeving.Opiumwet.H01.Middelen
import wetgeving.Opiumwet.H01.Sluiting

/-!
# Opiumwet

Verwijzingen en taken: `wetgeving/Opiumwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Opiumwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Opiumwet

def regeling : Regelingsgegevens where
  map := "Opiumwet"
  naam := "Opiumwet"
  id := some "BWBR0001941"
  bron := some "https://wetten.overheid.nl/BWBR0001941/2024-02-09"

end Wetgeving.Opiumwet
