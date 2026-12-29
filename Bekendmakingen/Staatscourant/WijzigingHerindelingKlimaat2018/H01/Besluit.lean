import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging departementale herindeling klimaat

Bron: Stcrt. 2018, 18174. <https://zoek.officielebekendmakingen.nl/stcrt-2018-18174.html>
-/

namespace Bekendmakingen.WijzigingHerindelingKlimaat2018

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "‘klimaat, met inbegrip van klimaatverandering’ vervangen door: klimaatmitigatie". -/
@[artikel "I"]
def enig_correctie : List Verandering :=
  [.taken [.klimaatadaptatie] [.economischeZakenKlimaat] (.bij .infrastructuurWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "WijzigingHerindelingKlimaat2018"
  vindplaats := "Stcrt. 2018, 18174"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2018-18174.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2018, 3, 22⟩
  bekendgemaakt := ⟨2018, 4, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 1
  veranderingen := enig_correctie

end Bekendmakingen.WijzigingHerindelingKlimaat2018
