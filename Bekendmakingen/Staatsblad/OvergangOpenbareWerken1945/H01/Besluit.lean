import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit taken van het Ministerie van Openbare Werken en Wederopbouw

Bron: Stb. 1945, F 167. <https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00159>
-/

namespace Bekendmakingen.OvergangOpenbareWerken1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Aan het Hoofd van het Departement van Openbare Werken en Wederopbouw wordt overgedragen". -/
@[artikel "enig"]
def enig_overdracht : List Verandering :=
  [.taken [.volkshuisvesting, .nationalePlan] [.binnenlandseZaken] (.bij .openbareWerkenWederopbouw),
   .taken [.rijksgebouwen, .oorlogsschade] [.financien] (.bij .openbareWerkenWederopbouw),
   .taken [.wederopbouwBoerderijen] [.landbouwVisserijVoedselvoorziening] (.bij .openbareWerkenWederopbouw),
   .taken [.werkloosheidswerken, .afvalwater] [.socialeZaken] (.bij .openbareWerkenWederopbouw)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangOpenbareWerken1945"
  vindplaats := "Stb. 1945, F 167"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00159"
  grondslag := .grondwet 79
  ondertekend := ⟨1945, 9, 6⟩
  bekendgemaakt := ⟨1945, 9, 18⟩
  ingang := .op ⟨1945, 9, 19⟩
  veranderingen := enig_overdracht

end Bekendmakingen.OvergangOpenbareWerken1945
