import Basis.Regeling

/-! # Besluit naturalisatietoets -/

namespace Wetgeving.BesluitNaturalisatietoets

def regeling : Regelingsgegevens where
  naam := "Besluit naturalisatietoets"
  soort := .amvb
  id := some "BWBR0013604"
  toestand := some "2022-05-26"
  bron := some "https://wetten.overheid.nl/BWBR0013604/2024-02-09"
  staatsblad := [{ jaar := 2002, nummer := "197", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-197.html" }]

end Wetgeving.BesluitNaturalisatietoets
