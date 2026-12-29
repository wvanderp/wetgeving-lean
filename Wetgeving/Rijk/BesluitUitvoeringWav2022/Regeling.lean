import Basis.Regeling
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H02.Kennismigrant
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H06.Asiel
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H06.AsielzoekerMetVergunning
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H07.Aantekening
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H08.Weigering
import Wetgeving.Rijk.BesluitUitvoeringWav2022.Verwijzingen

/-! # Besluit uitvoering Wet arbeid vreemdelingen 2022 -/

namespace Wetgeving.BesluitUitvoeringWav2022

def regeling : Regelingsgegevens where
  naam := "Besluit uitvoering Wet arbeid vreemdelingen 2022"
  soort := .amvb
  id := some "BWBR0046078"
  toestand := some "2026-08-01"
  bron := some "https://wetten.overheid.nl/BWBR0046078/2026-08-01"
  staatsblad := [{ jaar := 2021, nummer := "608", link := some "https://zoek.officielebekendmakingen.nl/stb-2021-608.html" }]

end Wetgeving.BesluitUitvoeringWav2022
