import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling versterking en perspectief Groningen

Bron: Stcrt. 2022, 1357. <https://zoek.officielebekendmakingen.nl/stcrt-2022-1357.html>
-/

namespace Bekendmakingen.HerindelingGroningen2022

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van versterking en perspectief Groningen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.versterkingGroningen] [.binnenlandseZakenKoninkrijksrelaties] (.bij .economischeZakenKlimaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingGroningen2022"
  vindplaats := "Stcrt. 2022, 1357"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2022-1357.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2022, 1, 10⟩
  bekendgemaakt := ⟨2022, 1, 17⟩
  ingang := .terugTot ⟨2022, 1, 10⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingGroningen2022
