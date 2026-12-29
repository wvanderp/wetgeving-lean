import Basis.Regeling

/-! # Kaderwet dienstplicht -/

namespace Wetgeving.KaderwetDienstplicht

def regeling : Regelingsgegevens where
  naam := "Kaderwet dienstplicht"
  soort := .wet
  id := some "BWBR0008589"
  toestand := some "2020-01-01"
  staatsblad := [{ jaar := 1997, nummer := "139", link := some "https://zoek.officielebekendmakingen.nl/stb-1997-139.html" }]

end Wetgeving.KaderwetDienstplicht
