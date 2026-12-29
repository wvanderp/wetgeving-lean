import Basis.Regeling

/-! # Wet financieel statuut van het Koninklijk Huis -/

namespace Wetgeving.WetFinancieelStatuutKoninklijkHuis

def regeling : Regelingsgegevens where
  naam := "Wet financieel statuut van het Koninklijk Huis"
  soort := .wet
  id := some "BWBR0002845"
  toestand := some "2024-01-01"
  staatsblad := [{ jaar := 1972, nummer := "701", link := some "https://zoek.officielebekendmakingen.nl/stb-1972-701.html" }]

end Wetgeving.WetFinancieelStatuutKoninklijkHuis
