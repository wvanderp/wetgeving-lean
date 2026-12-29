import Basis.Regeling

/-! # Wet handhaving consumentenbescherming -/

namespace Wetgeving.WetHandhavingConsumentenbescherming

def regeling : Regelingsgegevens where
  naam := "Wet handhaving consumentenbescherming"
  soort := .wet
  id := some "BWBR0020586"
  toestand := some "2026-06-25"
  staatsblad := [{ jaar := 2006, nummer := "591", link := some "https://zoek.officielebekendmakingen.nl/stb-2006-591.html" }]

end Wetgeving.WetHandhavingConsumentenbescherming
