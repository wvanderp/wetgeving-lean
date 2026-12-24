import Basis.Regeling

/-! # Wet open overheid -/

namespace Wetgeving.WetOpenOverheid

def regeling : Regelingsgegevens where
  naam := "Wet open overheid"
  soort := .wet
  id := some "BWBR0045754"
  toestand := some "2023-04-01"
  bron := some "https://wetten.overheid.nl/BWBR0045754/2024-02-09"

end Wetgeving.WetOpenOverheid
