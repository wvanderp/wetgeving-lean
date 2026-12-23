-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.TelecommunicatieverordeningNissewaard.H01.Werkzaamheden

/-!
# Telecommunicatieverordening Nissewaard

Verwijzingen en taken: `wetgeving/TelecommunicatieverordeningNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/TelecommunicatieverordeningNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.TelecommunicatieverordeningNissewaard

def regeling : Regelingsgegevens where
  map := "TelecommunicatieverordeningNissewaard"
  naam := "Telecommunicatieverordening Nissewaard"
  id := some "CVDR406428"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR406428/1"

end Wetgeving.TelecommunicatieverordeningNissewaard
