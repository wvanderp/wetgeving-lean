-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Waterschapsverordening Hollandse Delta

Verwijzingen en taken: `wetgeving/WaterschapsverordeningHollandseDelta/README.md`. Formalisering per hoofdstuk in
`wetgeving/WaterschapsverordeningHollandseDelta/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WaterschapsverordeningHollandseDelta

def regeling : Regelingsgegevens where
  map := "WaterschapsverordeningHollandseDelta"
  naam := "Waterschapsverordening Hollandse Delta"
  id := some "CVDR706094"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR706094/2"

end Wetgeving.WaterschapsverordeningHollandseDelta
