-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitVervoerGevaarlijkeStoffen.H01.Vrijstellingen

/-!
# Besluit vervoer gevaarlijke stoffen

Verwijzingen en taken: `wetgeving/BesluitVervoerGevaarlijkeStoffen/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitVervoerGevaarlijkeStoffen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitVervoerGevaarlijkeStoffen

def regeling : Regelingsgegevens where
  map := "BesluitVervoerGevaarlijkeStoffen"
  naam := "Besluit vervoer gevaarlijke stoffen"
  id := some "BWBR0008080"
  bron := some "https://wetten.overheid.nl/BWBR0008080/2024-02-09"

end Wetgeving.BesluitVervoerGevaarlijkeStoffen
