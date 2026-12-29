import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling m.b.t. de Stichting Voorbereiding PALLAS-reactor

Bron: Stcrt. 2019, 1202. <https://zoek.officielebekendmakingen.nl/stcrt-2019-1202.html>
-/

namespace Bekendmakingen.HerindelingPallas2018

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "ten behoeve van de Stichting Voorbereiding PALLAS-reactor op het terrein van de productie van medische radio-isotopen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.pallasReactor] [.economischeZakenKlimaat] (.bij .volksgezondheidWelzijnSport)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingPallas2018"
  vindplaats := "Stcrt. 2019, 1202"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2019-1202.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2018, 12, 20⟩
  bekendgemaakt := ⟨2019, 1, 15⟩
  ingang := .terugTot ⟨2018, 4, 26⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingPallas2018
