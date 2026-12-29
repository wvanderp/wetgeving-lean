import Basis.Regeling

/-! # Wet op de Sociaal-Economische Raad -/

namespace Wetgeving.WetOpDeSociaalEconomischeRaad

def regeling : Regelingsgegevens where
  naam := "Wet op de Sociaal-Economische Raad"
  soort := .wet
  id := some "BWBR0002058"
  toestand := some "2023-01-01"
  staatsblad := [{ jaar := 1950, nummer := "K 22", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001292002:00139" }]

end Wetgeving.WetOpDeSociaalEconomischeRaad
