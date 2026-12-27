import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging monsteringswerkzaamheden naar Verkeer en Waterstaat

Bron: Stb. 1977, 510. <https://wetten.overheid.nl/BWBR0003123/1978-01-01>
-/

namespace Bekendmakingen.OvergangMonstering1977

open Wetgeving Wetgeving.Ministeries

/-- Art. 2: "Aan de taak van Onze Minister van Verkeer en Waterstaat wordt toegevoegd de zorg voor de werkzaamheden als bedoeld in". -/
@[artikel "2"]
def art2_overgang : List Verandering :=
  [.taken [.monstering] [.justitie] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangMonstering1977"
  vindplaats := "Stb. 1977, 510"
  url := "https://wetten.overheid.nl/BWBR0003123/1978-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1977, 8, 23⟩
  bekendgemaakt := ⟨1977, 9, 15⟩
  ingang := .op ⟨1978, 1, 1⟩
  veranderingen := art2_overgang

end Bekendmakingen.OvergangMonstering1977
