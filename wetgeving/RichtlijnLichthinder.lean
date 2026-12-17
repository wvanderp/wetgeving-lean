-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# NSVV Richtlijn Lichthinder

Verwijzingen en taken: `wetgeving/RichtlijnLichthinder/README.md`. Formalisering per hoofdstuk in
`wetgeving/RichtlijnLichthinder/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RichtlijnLichthinder

def regeling : Regelingsgegevens where
  map := "RichtlijnLichthinder"
  naam := "NSVV Richtlijn Lichthinder"
  id := none
  bron := some "https://www.nsvv.nl/publicaties/nsvv-richtlijn-lichthinder-2020/"

end Wetgeving.RichtlijnLichthinder
