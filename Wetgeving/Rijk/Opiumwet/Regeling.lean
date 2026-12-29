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
  toestand := some "2026-11-26"
  bron := some "https://wetten.overheid.nl/BWBR0001941/2026-11-26"
  staatsblad := [{ jaar := 1928, nummer := "167", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001200001:00236" }]

end Wetgeving.Opiumwet
