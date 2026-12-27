import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling ministerie van Economische Zaken, Landbouw en Innovatie

Bron: Stcrt. 2010, 16584. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16584.html>
-/

namespace Bekendmakingen.InstellingEconomieLandbouw2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 2: "Er is een ministerie van Economische Zaken, Landbouw en Innovatie". -/
@[artikel "2"]
def art2_instelling : List Verandering :=
  [.instelling .economischeZakenLandbouwInnovatie]

/-- Art. 3: "alle aangelegenheden die voor 14 oktober 2010 waren opgedragen aan Onze Minister van Economische Zaken en Onze Minister van Landbouw, Natuur en Voedselkwaliteit". -/
@[artikel "3"]
def art3_alles : List Verandering :=
  [.alles [.economischeZaken, .landbouwNatuurVoedselkwaliteit] .economischeZakenLandbouwInnovatie]

/-- Art. 1: "Het ministerie van Economische Zaken en het ministerie van Landbouw, Natuur en Voedselkwaliteit worden opgeheven". -/
@[artikel "1"]
def art1_opheffing : List Verandering :=
  [.opheffing .economischeZaken,
   .opheffing .landbouwNatuurVoedselkwaliteit]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingEconomieLandbouw2010"
  vindplaats := "Stcrt. 2010, 16584"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16584.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art2_instelling ++ art3_alles ++ art1_opheffing

end Bekendmakingen.InstellingEconomieLandbouw2010
