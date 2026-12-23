-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetWapensEnMunitie.H01.Wapens
import wetgeving.WetWapensEnMunitie.H06.Verboden

/-!
# Wet wapens en munitie

Verwijzingen en taken: `wetgeving/WetWapensEnMunitie/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetWapensEnMunitie/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetWapensEnMunitie

def regeling : Regelingsgegevens where
  map := "WetWapensEnMunitie"
  naam := "Wet wapens en munitie"
  id := some "BWBR0008804"
  bron := some "https://wetten.overheid.nl/BWBR0008804/2024-02-09"

end Wetgeving.WetWapensEnMunitie
