-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.APVNissewaard2016.H01.Overgang

/-!
# Algemene plaatselijke verordening Nissewaard 2016

Verwijzingen en taken: `wetgeving/APVNissewaard2016/README.md`. Formalisering per hoofdstuk in
`wetgeving/APVNissewaard2016/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.APVNissewaard2016

def regeling : Regelingsgegevens where
  map := "APVNissewaard2016"
  naam := "Algemene plaatselijke verordening Nissewaard 2016"
  id := some "CVDR445575"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR445575/3"

end Wetgeving.APVNissewaard2016
