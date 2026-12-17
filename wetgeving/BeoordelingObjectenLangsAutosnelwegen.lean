-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Beoordeling van objecten langs auto(snel)wegen

Verwijzingen en taken: `wetgeving/BeoordelingObjectenLangsAutosnelwegen/README.md`. Formalisering per hoofdstuk in
`wetgeving/BeoordelingObjectenLangsAutosnelwegen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BeoordelingObjectenLangsAutosnelwegen

def regeling : Regelingsgegevens where
  map := "BeoordelingObjectenLangsAutosnelwegen"
  naam := "Beoordeling van objecten langs auto(snel)wegen"
  id := none
  bron := some "https://open.rijkswaterstaat.nl/open-overheid/onderzoeksrapporten/%4031753/beoordeling-objecten-langs-auto-snel/"

end Wetgeving.BeoordelingObjectenLangsAutosnelwegen
