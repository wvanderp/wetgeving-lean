-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Gemeentewet.H01.Gemeentebestuur
import wetgeving.Gemeentewet.H03.College
import wetgeving.Gemeentewet.H08.AlgemeneBepalingen
import wetgeving.Gemeentewet.H09.Bekendmaking2020
import wetgeving.Gemeentewet.H09.Raad
import wetgeving.Gemeentewet.H10.College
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
