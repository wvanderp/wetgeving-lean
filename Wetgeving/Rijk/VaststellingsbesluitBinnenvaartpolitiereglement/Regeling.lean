import Basis.Regeling
import Wetgeving.Rijk.VaststellingsbesluitBinnenvaartpolitiereglement.H01.Toepassingsgebied
import Wetgeving.Rijk.VaststellingsbesluitBinnenvaartpolitiereglement.Verwijzingen

/-! # Vaststellingsbesluit Binnenvaartpolitiereglement -/

namespace Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement

def regeling : Regelingsgegevens where
  naam := "Vaststellingsbesluit Binnenvaartpolitiereglement"
  soort := .amvb
  id := some "BWBR0003627"
  toestand := some "2025-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0003627/2025-01-01"
  staatsblad := [{ jaar := 1983, nummer := "682", link := some "https://zoek.officielebekendmakingen.nl/stb-1983-682.html" }]

end Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement
