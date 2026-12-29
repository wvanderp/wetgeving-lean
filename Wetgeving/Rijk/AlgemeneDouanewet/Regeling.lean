import Basis.Regeling

/-! # Algemene douanewet -/

namespace Wetgeving.AlgemeneDouanewet

def regeling : Regelingsgegevens where
  naam := "Algemene douanewet"
  soort := .wet
  id := some "BWBR0023746"
  toestand := some "2026-07-01"
  staatsblad := [{ jaar := 2008, nummer := "111", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-111.html" }]

end Wetgeving.AlgemeneDouanewet
