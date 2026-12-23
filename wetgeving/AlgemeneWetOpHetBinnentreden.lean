-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AlgemeneWetOpHetBinnentreden.H01.Binnentreden

/-!
# Algemene wet op het binnentreden

Verwijzingen en taken: `wetgeving/AlgemeneWetOpHetBinnentreden/README.md`. Formalisering per hoofdstuk in
`wetgeving/AlgemeneWetOpHetBinnentreden/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AlgemeneWetOpHetBinnentreden

def regeling : Regelingsgegevens where
  map := "AlgemeneWetOpHetBinnentreden"
  naam := "Algemene wet op het binnentreden"
  id := some "BWBR0006763"
  bron := some "https://wetten.overheid.nl/BWBR0006763/2024-02-09"

end Wetgeving.AlgemeneWetOpHetBinnentreden
