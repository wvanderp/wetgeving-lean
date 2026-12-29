import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling (klimaat)

Bron: Stcrt. 2017, 62730. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62730.html>
-/

namespace Bekendmakingen.HerindelingKlimaat2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op de terreinen van klimaat, met inbegrip van klimaatverandering, emissierechten, de Nederlandse emissieautoriteit en luchtemissies industrie". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.klimaatmitigatie, .klimaatadaptatie, .emissierechten, .emissieautoriteit] [.infrastructuurMilieu] (.bij .economischeZakenKlimaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingKlimaat2017"
  vindplaats := "Stcrt. 2017, 62730"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62730.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingKlimaat2017
