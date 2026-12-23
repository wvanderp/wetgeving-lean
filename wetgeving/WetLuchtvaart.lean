-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetLuchtvaart.H01.Luchtvaartuig

/-!
# Wet luchtvaart

Verwijzingen en taken: `wetgeving/WetLuchtvaart/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetLuchtvaart/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetLuchtvaart

def regeling : Regelingsgegevens where
  map := "WetLuchtvaart"
  naam := "Wet luchtvaart"
  id := some "BWBR0005555"
  bron := some "https://wetten.overheid.nl/BWBR0005555/2024-02-09"

end Wetgeving.WetLuchtvaart
