import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak telecommunicatie, post en kabel

Bron: Stb. 2002, 419. <https://zoek.officielebekendmakingen.nl/stb-2002-419.html>
-/

namespace Bekendmakingen.HerindelingTelecommunicatie2002

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van het telecommunicatie- en postbeleid". -/
@[artikel "1"]
def art1_telecommunicatie : List Verandering :=
  [.taken [.telecommunicatieEnPost] [.verkeerWaterstaat] (.bij .economischeZaken)]

/-- Art. 2: "voor het gebruik van de infrastructuur in de kabelsector". -/
@[artikel "2"]
def art2_kabel : List Verandering :=
  [.taken [.kabelEnEther] [.onderwijsCultuurWetenschappen] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingTelecommunicatie2002"
  vindplaats := "Stb. 2002, 419"
  url := "https://zoek.officielebekendmakingen.nl/stb-2002-419.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2002, 7, 22⟩
  bekendgemaakt := ⟨2002, 8, 8⟩
  ingang := .terugTot ⟨2002, 7, 22⟩ 1
  veranderingen := art1_telecommunicatie ++ art2_kabel

end Bekendmakingen.HerindelingTelecommunicatie2002
