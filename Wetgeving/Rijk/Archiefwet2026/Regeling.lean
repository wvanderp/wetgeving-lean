import Basis.Regeling
import Wetgeving.Rijk.Archiefwet2026.H06.Archiefdiensten

/-! # Archiefwet 2026 -/

namespace Wetgeving.Archiefwet2026

def regeling : Regelingsgegevens where
  naam := "Archiefwet 2026"
  soort := .wet
  id := some "BWBR0052739"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0052739/2027-01-01"
  staatsblad := [{ jaar := 2026, nummer := "149", link := some "https://zoek.officielebekendmakingen.nl/stb-2026-149.html" }]

end Wetgeving.Archiefwet2026
