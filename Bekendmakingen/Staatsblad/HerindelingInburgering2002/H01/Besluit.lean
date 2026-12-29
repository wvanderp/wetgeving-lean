import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak inburgering van nieuwkomers en oudkomers

Bron: Stb. 2002, 548. <https://zoek.officielebekendmakingen.nl/stb-2002-548.html>
-/

namespace Bekendmakingen.HerindelingInburgering2002

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "voorzover deze taak voor 1 januari 2003 was opgedragen aan Onze Minister van Onderwijs, Cultuur en Wetenschappen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.inburgering] [.onderwijsCultuurWetenschappen, .volksgezondheidWelzijnSport, .binnenlandseZakenKoninkrijksrelaties] (.bij .justitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingInburgering2002"
  vindplaats := "Stb. 2002, 548"
  url := "https://zoek.officielebekendmakingen.nl/stb-2002-548.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2002, 10, 28⟩
  bekendgemaakt := ⟨2002, 11, 14⟩
  ingang := .op ⟨2003, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingInburgering2002
