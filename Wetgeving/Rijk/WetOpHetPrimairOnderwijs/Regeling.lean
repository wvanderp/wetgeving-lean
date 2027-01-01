import Basis.Regeling

/-! # Wet op het primair onderwijs -/

namespace Wetgeving.WetOpHetPrimairOnderwijs

def regeling : Regelingsgegevens where
  naam := "Wet op het primair onderwijs"
  soort := .wet
  id := some "BWBR0003420"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 1981, nummer := "468", link := some "https://zoek.officielebekendmakingen.nl/stb-1981-468.html" }]

end Wetgeving.WetOpHetPrimairOnderwijs
