import Basis.Regeling
import Wetgeving.Rijk.WetAlgemeneBepalingenOmgevingsrecht.H02.LokaleVergunningen
import Wetgeving.Rijk.WetAlgemeneBepalingenOmgevingsrecht.H02.Weigering

/-! # Wet algemene bepalingen omgevingsrecht -/

namespace Wetgeving.WetAlgemeneBepalingenOmgevingsrecht

def regeling : Regelingsgegevens where
  naam := "Wet algemene bepalingen omgevingsrecht"
  soort := .wet
  id := some "BWBR0024779"
  vervallen := some "2024-01-01"
  toestand := some "2023-04-19"
  bron := some "https://wetten.overheid.nl/BWBR0024779/2023-12-31"
  staatsblad := [{ jaar := 2008, nummer := "496", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-496.html" }]

end Wetgeving.WetAlgemeneBepalingenOmgevingsrecht
