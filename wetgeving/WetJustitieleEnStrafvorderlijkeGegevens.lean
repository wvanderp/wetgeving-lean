-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag

/-!
# Wet justitiële en strafvorderlijke gegevens

Verwijzingen en taken: `wetgeving/WetJustitieleEnStrafvorderlijkeGegevens/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetJustitieleEnStrafvorderlijkeGegevens/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens

def regeling : Regelingsgegevens where
  map := "WetJustitieleEnStrafvorderlijkeGegevens"
  naam := "Wet justitiële en strafvorderlijke gegevens"
  id := some "BWBR0014194"
  bron := some "https://wetten.overheid.nl/BWBR0014194/2024-02-09"

end Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens
