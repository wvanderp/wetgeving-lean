-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetboekVanStrafrecht.Boek1.Straffen
import wetgeving.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import wetgeving.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel
import wetgeving.WetboekVanStrafrecht.Boek3.Overtredingen

/-!
# Wetboek van Strafrecht

Verwijzingen en taken: `wetgeving/WetboekVanStrafrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetboekVanStrafrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetboekVanStrafrecht

def regeling : Regelingsgegevens where
  map := "WetboekVanStrafrecht"
  naam := "Wetboek van Strafrecht"
  id := some "BWBR0001854"
  bron := some "https://wetten.overheid.nl/BWBR0001854/2024-02-09"

end Wetgeving.WetboekVanStrafrecht
