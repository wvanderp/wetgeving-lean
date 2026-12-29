import Basis.Regeling

/-! # Wet op de parlementaire enquête 2008 -/

namespace Wetgeving.WetParlementaireEnquete2008

def regeling : Regelingsgegevens where
  naam := "Wet op de parlementaire enquête 2008"
  soort := .wet
  id := some "BWBR0023825"
  toestand := some "2025-02-12"
  staatsblad := [{ jaar := 2008, nummer := "148", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-148.html" }]

end Wetgeving.WetParlementaireEnquete2008
