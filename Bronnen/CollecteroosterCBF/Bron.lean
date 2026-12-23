import Basis.Regeling
import Bronnen.CollecteroosterCBF.H01.Rooster2024

/-! # Landelijk collecterooster CBF -/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

def regeling : Regelingsgegevens where
  naam := "Landelijk collecterooster CBF"
  soort := .overig
  bron := some "https://cbf.nl/collecterooster"

end Bronnen.CollecteroosterCBF
