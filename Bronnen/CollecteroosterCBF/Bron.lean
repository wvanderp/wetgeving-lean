import Basis.Regeling
import Bronnen.CollecteroosterCBF.H01.Rooster2024
import Bronnen.CollecteroosterCBF.H01.Rooster2025
import Bronnen.CollecteroosterCBF.H01.Rooster2026
import Bronnen.CollecteroosterCBF.H01.Rooster2027
import Bronnen.CollecteroosterCBF.H01.Toewijzing

/-! # Landelijk collecterooster CBF -/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

def regeling : Regelingsgegevens where
  naam := "Landelijk collecterooster CBF"
  soort := .overig
  bron := some "https://cbf.nl/collecterooster"

end Bronnen.CollecteroosterCBF
