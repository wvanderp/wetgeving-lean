import Basis.Regeling
import Wetgeving.Rijk.FinancieleVerhoudingswet.H02.SpecifiekeUitkeringen
import Wetgeving.Rijk.FinancieleVerhoudingswet.Samenhang.Grondwet

/-! # Financiële-verhoudingswet -/

namespace Wetgeving.FinancieleVerhoudingswet

def regeling : Regelingsgegevens where
  naam := "Financiële-verhoudingswet"
  soort := .wet
  id := some "BWBR0008290"
  toestand := some "2024-01-01"
  staatsblad := [{ jaar := 1996, nummer := "576", link := some "https://zoek.officielebekendmakingen.nl/stb-1996-576.html" }]

end Wetgeving.FinancieleVerhoudingswet
