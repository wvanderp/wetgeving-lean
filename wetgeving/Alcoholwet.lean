-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Alcoholwet.H01.Begrippen
import wetgeving.Alcoholwet.H01.Vergunning

/-!
# Alcoholwet (voorheen Drank- en Horecawet)

Verwijzingen en taken: `wetgeving/Alcoholwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Alcoholwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Alcoholwet

def regeling : Regelingsgegevens where
  map := "Alcoholwet"
  naam := "Alcoholwet (voorheen Drank- en Horecawet)"
  id := some "BWBR0002458"
  bron := some "https://wetten.overheid.nl/BWBR0002458/2024-02-09"

end Wetgeving.Alcoholwet
