-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Burgerlijk Wetboek

Verwijzingen en taken: `wetgeving/BurgerlijkWetboek/README.md`. Formalisering per hoofdstuk in
`wetgeving/BurgerlijkWetboek/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BurgerlijkWetboek

def regeling : Regelingsgegevens where
  map := "BurgerlijkWetboek"
  naam := "Burgerlijk Wetboek"
  id := some "BWBR0005288"
  bron := some "https://wetten.overheid.nl/BWBR0005288/2024-02-09"

end Wetgeving.BurgerlijkWetboek
