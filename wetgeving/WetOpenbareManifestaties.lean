-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetOpenbareManifestaties.H01.Begrippen
import wetgeving.WetOpenbareManifestaties.H02.Bevoegdheden
import wetgeving.WetOpenbareManifestaties.H02.Kennisgeving
import wetgeving.WetOpenbareManifestaties.H03.AnderePlaatsen
import wetgeving.WetOpenbareManifestaties.H04.BijzondereBepalingen
import wetgeving.WetOpenbareManifestaties.H04.Voorziening
import wetgeving.WetOpenbareManifestaties.H05.Strafbepaling

/-!
# Wet openbare manifestaties

Verwijzingen en taken: `wetgeving/WetOpenbareManifestaties/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpenbareManifestaties/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpenbareManifestaties

def regeling : Regelingsgegevens where
  map := "WetOpenbareManifestaties"
  naam := "Wet openbare manifestaties"
  id := some "BWBR0004318"
  bron := some "https://wetten.overheid.nl/BWBR0004318/2024-02-09"

end Wetgeving.WetOpenbareManifestaties
