-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Telecommunicatiewet.H05.Kabels

/-!
# Telecommunicatiewet

Verwijzingen en taken: `wetgeving/Telecommunicatiewet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Telecommunicatiewet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Telecommunicatiewet

def regeling : Regelingsgegevens where
  map := "Telecommunicatiewet"
  naam := "Telecommunicatiewet"
  id := some "BWBR0009950"
  bron := some "https://wetten.overheid.nl/BWBR0009950/2024-02-09"

end Wetgeving.Telecommunicatiewet
