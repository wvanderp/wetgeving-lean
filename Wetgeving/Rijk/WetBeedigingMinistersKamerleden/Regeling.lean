import Basis.Regeling

/-! # Wet beëdiging ministers en leden Staten-Generaal -/

namespace Wetgeving.WetBeedigingMinistersKamerleden

def regeling : Regelingsgegevens where
  naam := "Wet beëdiging ministers en leden Staten-Generaal"
  soort := .wet
  id := some "BWBR0005430"
  toestand := some "1992-03-25"
  staatsblad := [{ jaar := 1992, nummer := "120", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-120.html" }]

end Wetgeving.WetBeedigingMinistersKamerleden
