-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitOmgevingsrecht.H02.Inrichting
import wetgeving.BesluitOmgevingsrecht.H02.Vergunningplicht

/-!
# Besluit omgevingsrecht

Verwijzingen en taken: `wetgeving/BesluitOmgevingsrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitOmgevingsrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitOmgevingsrecht

def regeling : Regelingsgegevens where
  map := "BesluitOmgevingsrecht"
  naam := "Besluit omgevingsrecht"
  id := some "BWBR0027464"
  bron := some "https://wetten.overheid.nl/BWBR0027464/2023-12-31"

end Wetgeving.BesluitOmgevingsrecht
