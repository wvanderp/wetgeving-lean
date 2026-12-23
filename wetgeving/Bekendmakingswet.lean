-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Bekendmakingswet.H01.Bekendmaking

/-!
# Bekendmakingswet

Verwijzingen en taken: `wetgeving/Bekendmakingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Bekendmakingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Bekendmakingswet

def regeling : Regelingsgegevens where
  map := "Bekendmakingswet"
  naam := "Bekendmakingswet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Bekendmakingswet
