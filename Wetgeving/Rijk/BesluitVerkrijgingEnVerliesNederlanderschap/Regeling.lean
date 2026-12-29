import Basis.Regeling

/-! # Besluit verkrijging en verlies Nederlanderschap -/

namespace Wetgeving.BesluitVerkrijgingEnVerliesNederlanderschap

def regeling : Regelingsgegevens where
  naam := "Besluit verkrijging en verlies Nederlanderschap"
  soort := .amvb
  id := some "BWBR0013605"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0013605/2026-10-01"
  staatsblad := [{ jaar := 2002, nummer := "231", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-231.html" }]

end Wetgeving.BesluitVerkrijgingEnVerliesNederlanderschap
