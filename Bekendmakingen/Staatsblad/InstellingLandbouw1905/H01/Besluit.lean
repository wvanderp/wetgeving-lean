import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Landbouw, Nijverheid en Handel

Bron: Stb. 1905, 264. <https://resolver.kb.nl/resolve?urn=MMKB08:000176386:mpeg21:a0002>
-/

namespace Bekendmakingen.InstellingLandbouw1905

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "met ingang van heden in te stellen een Departement van algemeen bestuur, dat den naam zal dragen van Ministerie van Landbouw , Nijverheid en Handel". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .landbouwNijverheidHandel,
   .taken [.landbouw, .handelEnNijverheid] [.waterstaatHandelNijverheid] (.bij .landbouwNijverheidHandel),
   .taken [.arbeidsbescherming] [.binnenlandseZaken] (.bij .landbouwNijverheidHandel)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingLandbouw1905"
  vindplaats := "Stb. 1905, 264"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000176386:mpeg21:a0002"
  grondslag := .grondwet 77
  ondertekend := ⟨1905, 9, 7⟩
  bekendgemaakt := ⟨1905, 9, 9⟩
  ingang := .op ⟨1905, 9, 7⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingLandbouw1905
