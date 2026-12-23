-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BurgerlijkWetboek.Boek1.CurateleEnGezag
import wetgeving.BurgerlijkWetboek.Boek2.Administratie
import wetgeving.BurgerlijkWetboek.Boek2.Rechtspersonen
import wetgeving.BurgerlijkWetboek.Boek3.Zaken
import wetgeving.BurgerlijkWetboek.Boek5.Rechten
import wetgeving.BurgerlijkWetboek.Boek7.HuurEnPacht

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
