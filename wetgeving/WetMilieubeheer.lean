-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetMilieubeheer.H01.Inrichting
import wetgeving.WetMilieubeheer.H10.Afvalstoffen

/-!
# Wet milieubeheer

Verwijzingen en taken: `wetgeving/WetMilieubeheer/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetMilieubeheer/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetMilieubeheer

def regeling : Regelingsgegevens where
  map := "WetMilieubeheer"
  naam := "Wet milieubeheer"
  id := some "BWBR0003245"
  bron := some "https://wetten.overheid.nl/BWBR0003245/2024-02-09"

end Wetgeving.WetMilieubeheer
