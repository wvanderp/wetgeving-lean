import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling coördinatie erkenning van beroepskwalificaties

Bron: Stcrt. 2020, 50037. <https://zoek.officielebekendmakingen.nl/stcrt-2020-50037.html>
-/

namespace Bekendmakingen.HerindelingBeroepskwalificaties2021

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "betreffende de erkenning van beroepskwalificaties". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.beroepskwalificaties] [.onderwijsCultuurWetenschap] (.bij .economischeZakenKlimaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingBeroepskwalificaties2021"
  vindplaats := "Stcrt. 2020, 50037"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2020-50037.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2020, 9, 16⟩
  bekendgemaakt := ⟨2020, 9, 29⟩
  ingang := .op ⟨2021, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingBeroepskwalificaties2021
