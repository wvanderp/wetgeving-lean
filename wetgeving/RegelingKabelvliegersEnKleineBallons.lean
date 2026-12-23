-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RegelingKabelvliegersEnKleineBallons.H01.Ballons

/-!
# Regeling kabelvliegers en kleine ballons

Verwijzingen en taken: `wetgeving/RegelingKabelvliegersEnKleineBallons/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingKabelvliegersEnKleineBallons/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingKabelvliegersEnKleineBallons

def regeling : Regelingsgegevens where
  map := "RegelingKabelvliegersEnKleineBallons"
  naam := "Regeling kabelvliegers en kleine ballons"
  id := some "BWBR0007094"
  bron := some "https://wetten.overheid.nl/BWBR0007094/2024-02-09"

end Wetgeving.RegelingKabelvliegersEnKleineBallons
