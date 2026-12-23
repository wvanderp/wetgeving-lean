-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.HygienerichtlijnSeksbedrijven.H01.Normen

/-!
# Hygiënerichtlijn voor seksbedrijven en sekswerkers

Verwijzingen en taken: `wetgeving/HygienerichtlijnSeksbedrijven/README.md`. Formalisering per hoofdstuk in
`wetgeving/HygienerichtlijnSeksbedrijven/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.HygienerichtlijnSeksbedrijven

def regeling : Regelingsgegevens where
  map := "HygienerichtlijnSeksbedrijven"
  naam := "Hygiënerichtlijn voor seksbedrijven en sekswerkers"
  id := none
  bron := some "https://www.rivm.nl/hygienerichtlijnen/seksbedrijven-sekswerkers"

end Wetgeving.HygienerichtlijnSeksbedrijven
