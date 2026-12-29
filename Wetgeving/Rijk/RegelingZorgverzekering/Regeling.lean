import Basis.Regeling
import Wetgeving.Rijk.RegelingZorgverzekering.H02.Bijlage0

/-! # Regeling zorgverzekering -/

namespace Wetgeving.RegelingZorgverzekering

def regeling : Regelingsgegevens where
  naam := "Regeling zorgverzekering"
  soort := .ministerieleRegeling
  id := some "BWBR0018715"
  toestand := some "2026-12-23"
  bron := some "https://wetten.overheid.nl/BWBR0018715/2026-12-23"

end Wetgeving.RegelingZorgverzekering
