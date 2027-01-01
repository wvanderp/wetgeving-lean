import Basis.Regeling

/-! # Woningwet -/

namespace Wetgeving.Woningwet

def regeling : Regelingsgegevens where
  naam := "Woningwet"
  soort := .wet
  id := some "BWBR0005181"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 1991, nummer := "439", link := some "https://zoek.officielebekendmakingen.nl/stb-1991-439.html" }]

end Wetgeving.Woningwet
