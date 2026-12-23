-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitVoertuigen.H03.Keuringsplicht

/-!
# Besluit voertuigen

Verwijzingen en taken: `wetgeving/BesluitVoertuigen/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitVoertuigen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitVoertuigen

def regeling : Regelingsgegevens where
  map := "BesluitVoertuigen"
  naam := "Besluit voertuigen"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.BesluitVoertuigen
