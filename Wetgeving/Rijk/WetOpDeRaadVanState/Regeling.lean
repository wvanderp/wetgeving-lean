import Basis.Regeling

/-! # Wet op de Raad van State -/

namespace Wetgeving.WetOpDeRaadVanState

def regeling : Regelingsgegevens where
  naam := "Wet op de Raad van State"
  soort := .wet
  id := some "BWBR0002367"
  toestand := some "2022-05-01"
  staatsblad := [{ jaar := 1962, nummer := "88", link := some "https://zoek.officielebekendmakingen.nl/stb-1962-88.html" }]

end Wetgeving.WetOpDeRaadVanState
