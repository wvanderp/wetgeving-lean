import Basis.Regeling
import Wetgeving.Rijk.Opiumwet.H01.Lijsten
import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Rijk.Opiumwet.H01.Sluiting

/-! # Opiumwet -/

namespace Wetgeving.Opiumwet

def regeling : Regelingsgegevens where
  naam := "Opiumwet"
  soort := .wet
  id := some "BWBR0001941"
  toestand := some "2023-09-12"
  bron := some "https://wetten.overheid.nl/BWBR0001941/2024-02-09"

end Wetgeving.Opiumwet
