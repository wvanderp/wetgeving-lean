-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.VerordeningNautischBeheerZuidHolland2022.H01.NautischBeheer

/-!
# Verordening nautisch beheer Zuid-Holland 2022

Verwijzingen en taken: `wetgeving/VerordeningNautischBeheerZuidHolland2022/README.md`. Formalisering per hoofdstuk in
`wetgeving/VerordeningNautischBeheerZuidHolland2022/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VerordeningNautischBeheerZuidHolland2022

def regeling : Regelingsgegevens where
  map := "VerordeningNautischBeheerZuidHolland2022"
  naam := "Verordening nautisch beheer Zuid-Holland 2022"
  id := some "CVDR703364"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR703364/1"

end Wetgeving.VerordeningNautischBeheerZuidHolland2022
