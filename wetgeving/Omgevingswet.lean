-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Omgevingswet.H01.Begrippen
import wetgeving.Omgevingswet.H05.Vergunning
import wetgeving.Omgevingswet.H22.Overgangsrecht

/-!
# Omgevingswet

Verwijzingen en taken: `wetgeving/Omgevingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Omgevingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Omgevingswet

def regeling : Regelingsgegevens where
  map := "Omgevingswet"
  naam := "Omgevingswet"
  id := some "BWBR0037885"
  bron := some "https://wetten.overheid.nl/BWBR0037885/2024-02-09"

end Wetgeving.Omgevingswet
