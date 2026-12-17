-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Besluit beheer autowrakken

Verwijzingen en taken: `wetgeving/BesluitBeheerAutowrakken/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitBeheerAutowrakken/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitBeheerAutowrakken

def regeling : Regelingsgegevens where
  map := "BesluitBeheerAutowrakken"
  naam := "Besluit beheer autowrakken"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.BesluitBeheerAutowrakken
