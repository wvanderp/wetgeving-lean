import Basis.Regeling

/-! # Wet verplichte beroepspensioenregeling -/

namespace Wetgeving.WetVerplichteBeroepspensioenregeling

def regeling : Regelingsgegevens where
  naam := "Wet verplichte beroepspensioenregeling"
  soort := .wet
  id := some "BWBR0018831"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2005, nummer := "526", link := some "https://zoek.officielebekendmakingen.nl/stb-2005-526.html" }]

end Wetgeving.WetVerplichteBeroepspensioenregeling
