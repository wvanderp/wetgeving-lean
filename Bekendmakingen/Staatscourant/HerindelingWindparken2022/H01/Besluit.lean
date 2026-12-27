import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling doorvaart en medegebruik van windparken op de Noordzee

Bron: Stcrt. 2021, 50583. <https://zoek.officielebekendmakingen.nl/stcrt-2021-50583.html>
-/

namespace Bekendmakingen.HerindelingWindparken2022

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "met betrekking tot de doorvaart en medegebruik van windparken op de Noordzee". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.windparkenNoordzee] [.binnenlandseZakenKoninkrijksrelaties] (.bij .infrastructuurWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingWindparken2022"
  vindplaats := "Stcrt. 2021, 50583"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2021-50583.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2021, 12, 16⟩
  bekendgemaakt := ⟨2021, 12, 27⟩
  ingang := .op ⟨2022, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingWindparken2022
