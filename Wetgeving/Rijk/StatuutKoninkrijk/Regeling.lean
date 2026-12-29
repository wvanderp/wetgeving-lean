import Basis.Regeling

/-! # Statuut voor het Koninkrijk der Nederlanden -/

namespace Wetgeving.StatuutKoninkrijk

def regeling : Regelingsgegevens where
  naam := "Statuut voor het Koninkrijk der Nederlanden"
  soort := .wet
  id := some "BWBR0002154"
  toestand := some "2024-01-01"
  staatsblad := [{ jaar := 1954, nummer := "503", link := some "https://zoek.officielebekendmakingen.nl/stb-1954-503.html" }]

end Wetgeving.StatuutKoninkrijk
