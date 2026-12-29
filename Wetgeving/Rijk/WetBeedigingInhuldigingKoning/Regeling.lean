import Basis.Regeling

/-! # Wet beëdiging en inhuldiging van de Koning -/

namespace Wetgeving.WetBeedigingInhuldigingKoning

def regeling : Regelingsgegevens where
  naam := "Wet beëdiging en inhuldiging van de Koning"
  soort := .wet
  id := some "BWBR0005431"
  toestand := some "2010-10-10"
  staatsblad := [{ jaar := 1992, nummer := "121", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-121.html" }]

end Wetgeving.WetBeedigingInhuldigingKoning
