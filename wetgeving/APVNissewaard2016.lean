-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Algemene plaatselijke verordening Nissewaard 2016

Verwijzingen en taken: `wetgeving/APVNissewaard2016/README.md`. Formalisering per hoofdstuk in
`wetgeving/APVNissewaard2016/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.APVNissewaard2016

def regeling : Regelingsgegevens where
  map := "APVNissewaard2016"
  naam := "Algemene plaatselijke verordening Nissewaard 2016"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.APVNissewaard2016
