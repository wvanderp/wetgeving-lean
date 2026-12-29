import Basis.Regeling
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Activiteit
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Geluid
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Opslag
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H08.VergunningVanRechtswege

/-! # Invoeringsbesluit Omgevingswet -/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

def regeling : Regelingsgegevens where
  naam := "Invoeringsbesluit Omgevingswet"
  soort := .amvb
  id := some "BWBR0044923"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0044923/2026-10-01"
  staatsblad := [{ jaar := 2020, nummer := "400", link := some "https://zoek.officielebekendmakingen.nl/stb-2020-400.html" }]

end Wetgeving.InvoeringsbesluitOmgevingswet
