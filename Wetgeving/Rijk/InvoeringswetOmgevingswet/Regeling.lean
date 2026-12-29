import Basis.Regeling
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.Exploitatieplannen
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.LopendeAanvragen
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.Omgevingsplan
import Wetgeving.Rijk.InvoeringswetOmgevingswet.Verwijzingen

/-! # Invoeringswet Omgevingswet -/

namespace Wetgeving.InvoeringswetOmgevingswet

def regeling : Regelingsgegevens where
  naam := "Invoeringswet Omgevingswet"
  soort := .wet
  id := some "BWBR0043660"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0043660/2026-07-01"
  staatsblad := [{ jaar := 2020, nummer := "172", link := some "https://zoek.officielebekendmakingen.nl/stb-2020-172.html" }]

end Wetgeving.InvoeringswetOmgevingswet
