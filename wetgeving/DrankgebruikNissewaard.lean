-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.DrankgebruikNissewaard.H01.Aanwijzing

/-!
# Aanwijzingsbesluit gebieden verboden drankgebruik Nissewaard 2022

Verwijzingen en taken: `wetgeving/DrankgebruikNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/DrankgebruikNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.DrankgebruikNissewaard

def regeling : Regelingsgegevens where
  map := "DrankgebruikNissewaard"
  naam := "Aanwijzingsbesluit gebieden verboden drankgebruik Nissewaard 2022"
  id := some "CVDR680095"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR680095/1"

end Wetgeving.DrankgebruikNissewaard
