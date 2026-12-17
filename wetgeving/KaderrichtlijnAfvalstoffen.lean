-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Kaderrichtlijn afvalstoffen

Verwijzingen en taken: `wetgeving/KaderrichtlijnAfvalstoffen/README.md`. Formalisering per hoofdstuk in
`wetgeving/KaderrichtlijnAfvalstoffen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.KaderrichtlijnAfvalstoffen

def regeling : Regelingsgegevens where
  map := "KaderrichtlijnAfvalstoffen"
  naam := "Kaderrichtlijn afvalstoffen"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.KaderrichtlijnAfvalstoffen
