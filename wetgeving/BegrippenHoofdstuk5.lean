-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Dossierbegrippen bij APV-hoofdstuk 5

Verwijzingen en taken: `wetgeving/BegrippenHoofdstuk5/README.md`. Formalisering per hoofdstuk in
`wetgeving/BegrippenHoofdstuk5/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BegrippenHoofdstuk5

def regeling : Regelingsgegevens where
  map := "BegrippenHoofdstuk5"
  naam := "Dossierbegrippen bij APV-hoofdstuk 5"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.BegrippenHoofdstuk5
