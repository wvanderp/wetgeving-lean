import Basis.Regeling
import Wetgeving.Rijk.BesluitVervoerGevaarlijkeStoffen.H01.Vrijstellingen

/-! # Besluit vervoer gevaarlijke stoffen -/

namespace Wetgeving.BesluitVervoerGevaarlijkeStoffen

def regeling : Regelingsgegevens where
  naam := "Besluit vervoer gevaarlijke stoffen"
  soort := .amvb
  id := some "BWBR0008080"
  toestand := some "2026-08-01"
  bron := some "https://wetten.overheid.nl/BWBR0008080/2026-08-01"
  staatsblad := [{ jaar := 1996, nummer := "297", link := some "https://zoek.officielebekendmakingen.nl/stb-1996-297.html" }]

end Wetgeving.BesluitVervoerGevaarlijkeStoffen
