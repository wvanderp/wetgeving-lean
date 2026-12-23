-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetAlgemeneBepalingenOmgevingsrecht.H02.LokaleVergunningen

/-!
# Wet algemene bepalingen omgevingsrecht

Verwijzingen en taken: `wetgeving/WetAlgemeneBepalingenOmgevingsrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetAlgemeneBepalingenOmgevingsrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetAlgemeneBepalingenOmgevingsrecht

def regeling : Regelingsgegevens where
  map := "WetAlgemeneBepalingenOmgevingsrecht"
  naam := "Wet algemene bepalingen omgevingsrecht"
  id := some "BWBR0024779"
  bron := some "https://wetten.overheid.nl/BWBR0024779/2023-12-31"

end Wetgeving.WetAlgemeneBepalingenOmgevingsrecht
