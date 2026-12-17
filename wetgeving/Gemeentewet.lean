-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Gemeentewet.H11.Burgemeester

/-!
# Gemeentewet

Verwijzingen en taken: `wetgeving/Gemeentewet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Gemeentewet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Gemeentewet

def regeling : Regelingsgegevens where
  map := "Gemeentewet"
  naam := "Gemeentewet"
  id := some "BWBR0005416"
  bron := some "https://wetten.overheid.nl/BWBR0005416/2024-02-09"

end Wetgeving.Gemeentewet
