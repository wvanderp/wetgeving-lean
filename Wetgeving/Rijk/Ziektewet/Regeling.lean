import Basis.Regeling

/-! # Ziektewet -/

namespace Wetgeving.Ziektewet

def regeling : Regelingsgegevens where
  naam := "Ziektewet"
  soort := .wet
  id := some "BWBR0001888"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 1913, nummer := "204", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001138004:00193" }]

end Wetgeving.Ziektewet
