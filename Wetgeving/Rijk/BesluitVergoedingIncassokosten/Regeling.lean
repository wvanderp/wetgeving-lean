import Basis.Regeling
import Wetgeving.Rijk.BesluitVergoedingIncassokosten.H01.Vergoeding
import Wetgeving.Rijk.BesluitVergoedingIncassokosten.Samenhang.BurgerlijkWetboek
import Wetgeving.Rijk.BesluitVergoedingIncassokosten.Samenhang.Verzuim

/-! # Besluit vergoeding voor buitengerechtelijke incassokosten -/

namespace Wetgeving.BesluitVergoedingIncassokosten

def regeling : Regelingsgegevens where
  naam := "Besluit vergoeding voor buitengerechtelijke incassokosten"
  soort := .amvb
  id := some "BWBR0031432"
  toestand := some "2024-10-01"
  staatsblad := [{ jaar := 2012, nummer := "141", link := some "https://zoek.officielebekendmakingen.nl/stb-2012-141.html" }]

end Wetgeving.BesluitVergoedingIncassokosten
