import Basis.Regeling

/-! # Wet Incompatibiliteiten Staten-Generaal en Europees Parlement -/

namespace Wetgeving.WetIncompatibiliteiten

def regeling : Regelingsgegevens where
  naam := "Wet Incompatibiliteiten Staten-Generaal en Europees Parlement"
  soort := .wet
  id := some "BWBR0006612"
  toestand := some "2024-12-11"
  staatsblad := [{ jaar := 1994, nummer := "295", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-295.html" }]

end Wetgeving.WetIncompatibiliteiten
