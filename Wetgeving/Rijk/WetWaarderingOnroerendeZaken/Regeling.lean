import Basis.Regeling

/-! # Wet waardering onroerende zaken -/

namespace Wetgeving.WetWaarderingOnroerendeZaken

def regeling : Regelingsgegevens where
  naam := "Wet waardering onroerende zaken"
  soort := .wet
  id := some "BWBR0007119"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 1994, nummer := "874", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-874.html" }]

end Wetgeving.WetWaarderingOnroerendeZaken
