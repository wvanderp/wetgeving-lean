-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetEconomischeDelicten.H01.Artikel1
import wetgeving.WetEconomischeDelicten.H01.Delicten

/-!
# Wet op de economische delicten

Verwijzingen en taken: `wetgeving/WetEconomischeDelicten/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetEconomischeDelicten/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetEconomischeDelicten

def regeling : Regelingsgegevens where
  map := "WetEconomischeDelicten"
  naam := "Wet op de economische delicten"
  id := some "BWBR0002063"
  bron := some "https://wetten.overheid.nl/BWBR0002063/2024-02-09"

end Wetgeving.WetEconomischeDelicten
