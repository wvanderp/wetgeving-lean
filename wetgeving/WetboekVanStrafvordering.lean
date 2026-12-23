-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren
import wetgeving.WetboekVanStrafvordering.Boek2.Strafbeschikking
import wetgeving.WetboekVanStrafvordering.Boek3.Rechtsmiddelen
import wetgeving.WetboekVanStrafvordering.Boek4.ToegangHandelaar
import wetgeving.WetboekVanStrafvordering.Boek6.Tenuitvoerlegging

/-!
# Wetboek van Strafvordering

Verwijzingen en taken: `wetgeving/WetboekVanStrafvordering/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetboekVanStrafvordering/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetboekVanStrafvordering

def regeling : Regelingsgegevens where
  map := "WetboekVanStrafvordering"
  naam := "Wetboek van Strafvordering"
  id := some "BWBR0001903"
  bron := some "https://wetten.overheid.nl/BWBR0001903/2024-02-09"

end Wetgeving.WetboekVanStrafvordering
