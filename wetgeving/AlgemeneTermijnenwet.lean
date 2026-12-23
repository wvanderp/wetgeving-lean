-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AlgemeneTermijnenwet.H01.Kalender
import wetgeving.AlgemeneTermijnenwet.H01.Termijnen

/-!
# Algemene termijnenwet

Verwijzingen en taken: `wetgeving/AlgemeneTermijnenwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/AlgemeneTermijnenwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AlgemeneTermijnenwet

def regeling : Regelingsgegevens where
  map := "AlgemeneTermijnenwet"
  naam := "Algemene termijnenwet"
  id := some "BWBR0002448"
  bron := some "https://wetten.overheid.nl/BWBR0002448/2024-02-09"

end Wetgeving.AlgemeneTermijnenwet
