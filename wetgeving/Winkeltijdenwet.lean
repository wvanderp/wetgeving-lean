-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Winkeltijdenwet.H01.Kalender
import wetgeving.Winkeltijdenwet.H01.Verboden
import wetgeving.Winkeltijdenwet.H01.Winkel

/-!
# Winkeltijdenwet

Verwijzingen en taken: `wetgeving/Winkeltijdenwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Winkeltijdenwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Winkeltijdenwet

def regeling : Regelingsgegevens where
  map := "Winkeltijdenwet"
  naam := "Winkeltijdenwet"
  id := some "BWBR0007952"
  bron := some "https://wetten.overheid.nl/BWBR0007952/2024-02-09"

end Wetgeving.Winkeltijdenwet
