import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak voorzieningen van gehandicapten

Bron: Stb. 2002, 416. <https://zoek.officielebekendmakingen.nl/stb-2002-416.html>
-/

namespace Bekendmakingen.HerindelingGehandicapten2002

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van de zorg voor voorzieningen van gehandicapten". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.gehandicaptenvoorzieningen] [.socialeZakenWerkgelegenheid] (.bij .volksgezondheidWelzijnSport)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingGehandicapten2002"
  vindplaats := "Stb. 2002, 416"
  url := "https://zoek.officielebekendmakingen.nl/stb-2002-416.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2002, 7, 22⟩
  bekendgemaakt := ⟨2002, 8, 8⟩
  ingang := .terugTot ⟨2002, 7, 22⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingGehandicapten2002
