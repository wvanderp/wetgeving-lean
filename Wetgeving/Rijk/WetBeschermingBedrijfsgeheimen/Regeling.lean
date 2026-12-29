import Basis.Regeling

/-! # Wet bescherming bedrijfsgeheimen -/

namespace Wetgeving.WetBeschermingBedrijfsgeheimen

def regeling : Regelingsgegevens where
  naam := "Wet bescherming bedrijfsgeheimen"
  soort := .wet
  id := some "BWBR0041459"
  toestand := some "2023-02-18"
  staatsblad := [{ jaar := 2018, nummer := "369", link := some "https://zoek.officielebekendmakingen.nl/stb-2018-369.html" }]

end Wetgeving.WetBeschermingBedrijfsgeheimen
