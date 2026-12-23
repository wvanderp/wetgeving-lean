-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte

/-!
# Wet vervoer gevaarlijke stoffen

Verwijzingen en taken: `wetgeving/WetVervoerGevaarlijkeStoffen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetVervoerGevaarlijkeStoffen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetVervoerGevaarlijkeStoffen

def regeling : Regelingsgegevens where
  map := "WetVervoerGevaarlijkeStoffen"
  naam := "Wet vervoer gevaarlijke stoffen"
  id := some "BWBR0007606"
  bron := some "https://wetten.overheid.nl/BWBR0007606/2024-02-09"

end Wetgeving.WetVervoerGevaarlijkeStoffen
