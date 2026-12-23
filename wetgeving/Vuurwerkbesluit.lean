-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Vuurwerkbesluit.H01.Begrippen
import wetgeving.Vuurwerkbesluit.H01A.Categorie
import wetgeving.Vuurwerkbesluit.H02.Consumentenvuurwerk

/-!
# Vuurwerkbesluit

Verwijzingen en taken: `wetgeving/Vuurwerkbesluit/README.md`. Formalisering per hoofdstuk in
`wetgeving/Vuurwerkbesluit/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Vuurwerkbesluit

def regeling : Regelingsgegevens where
  map := "Vuurwerkbesluit"
  naam := "Vuurwerkbesluit"
  id := some "BWBR0013360"
  bron := some "https://wetten.overheid.nl/BWBR0013360/2024-02-09"

end Wetgeving.Vuurwerkbesluit
