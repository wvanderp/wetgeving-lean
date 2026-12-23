-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.ZuidHollandseOmgevingsverordening.H02.Locaties
import wetgeving.ZuidHollandseOmgevingsverordening.H03.Grondwaterbescherming
import wetgeving.ZuidHollandseOmgevingsverordening.H03.Stiltegebieden
import wetgeving.ZuidHollandseOmgevingsverordening.H03.Vaarwegen
import wetgeving.ZuidHollandseOmgevingsverordening.H03.Wegen
import wetgeving.ZuidHollandseOmgevingsverordening.H15.Overgang

/-!
# Zuid-Hollandse Omgevingsverordening

Verwijzingen en taken: `wetgeving/ZuidHollandseOmgevingsverordening/README.md`. Formalisering per hoofdstuk in
`wetgeving/ZuidHollandseOmgevingsverordening/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

def regeling : Regelingsgegevens where
  map := "ZuidHollandseOmgevingsverordening"
  naam := "Zuid-Hollandse Omgevingsverordening"
  id := some "CVDR703362"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR703362/1"

end Wetgeving.ZuidHollandseOmgevingsverordening
