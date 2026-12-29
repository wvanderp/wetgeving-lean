import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Departement van Maatschappelijk Werk

Bron: Stb. 1952, 460. <https://zoek.officielebekendmakingen.nl/stb-1952-460.html>
-/

namespace Bekendmakingen.InstellingMaatschappelijkWerk1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "in te stellen een Departement van Maatschappelijk Werk". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .maatschappelijkWerk,
   .taken [.maatschappelijkWerk] [.binnenlandseZaken, .socialeZakenVolksgezondheid, .uniezakenOverzeeseRijksdelen] (.bij .maatschappelijkWerk)]

/-- Het besluit: "de zaken van de Rijksdienst voor de uitvoering van werken (DUW)". -/
@[artikel "enig"]
def enig_werken : List Verandering :=
  [.taken [.uitvoeringVanWerken] [.wederopbouwVolkshuisvesting] (.bij .socialeZakenVolksgezondheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingMaatschappelijkWerk1952"
  vindplaats := "Stb. 1952, 460"
  url := "https://zoek.officielebekendmakingen.nl/stb-1952-460.html"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 9, 1⟩
  bekendgemaakt := ⟨1952, 9, 5⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling ++ enig_werken

end Bekendmakingen.InstellingMaatschappelijkWerk1952
