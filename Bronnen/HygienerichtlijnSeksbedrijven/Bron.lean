import Basis.Regeling
import Bronnen.HygienerichtlijnSeksbedrijven.H01.Normen

/-! # Hygiënerichtlijn voor seksbedrijven en sekswerkers -/

namespace Bronnen.HygienerichtlijnSeksbedrijven

open Wetgeving

def regeling : Regelingsgegevens where
  naam := "Hygiënerichtlijn voor seksbedrijven en sekswerkers"
  soort := .overig
  bron := some "https://www.rivm.nl/hygienerichtlijnen/seksbedrijven-sekswerkers"

end Bronnen.HygienerichtlijnSeksbedrijven
