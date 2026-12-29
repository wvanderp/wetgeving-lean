import Basis.Regeling
import Wetgeving.Rijk.BesluitVaststellingZomertijd.H01.Zomertijd

/-! # Besluit vaststelling zomertijd -/

namespace Wetgeving.BesluitVaststellingZomertijd

def regeling : Regelingsgegevens where
  naam := "Besluit vaststelling zomertijd"
  soort := .amvb
  id := some "BWBR0013087"
  toestand := some "2001-12-19"
  bron := some "https://wetten.overheid.nl/BWBR0013087/2024-02-09"
  staatsblad := [{ jaar := 2001, nummer := "612", link := some "https://zoek.officielebekendmakingen.nl/stb-2001-612.html" }]

end Wetgeving.BesluitVaststellingZomertijd
