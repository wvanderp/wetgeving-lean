-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RegelingOptischeEnGeluidssignalen2009.H01.Hulpverleningsdiensten

/-!
# Regeling optische en geluidssignalen 2009

Verwijzingen en taken: `wetgeving/RegelingOptischeEnGeluidssignalen2009/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingOptischeEnGeluidssignalen2009/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingOptischeEnGeluidssignalen2009

def regeling : Regelingsgegevens where
  map := "RegelingOptischeEnGeluidssignalen2009"
  naam := "Regeling optische en geluidssignalen 2009"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.RegelingOptischeEnGeluidssignalen2009
