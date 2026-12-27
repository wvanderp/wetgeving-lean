import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit over de posterijen van 1948

Bron: Stb. I 76, zoals vermeld in de Nederlandsche Staatscourant van 12 maart 1948. <https://resolver.kb.nl/resolve?urn=MMKB08:000167386:mpeg21:a0001>
-/

namespace Bekendmakingen.VermeldingPosterijen1948

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "houdende regeling van de overdracht van de zorg voor de zaken van het Staatsbedrijf der Posterijen, Telegrafie en Telefonie van het Departement van Wederopbouw en Volkshuisvesting aan het Departement van Verkeer en Waterstaat". -/
@[artikel "enig"]
def enig_posterijen : List Verandering :=
  [.taken [.telecommunicatieEnPost] [.wederopbouwVolkshuisvesting] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingPosterijen1948"
  vindplaats := "Stb. I 76"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000167386:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1948, 2, 27⟩
  bekendgemaakt := ⟨1948, 3, 12⟩
  ingang := .nietBepaald
  veranderingen := enig_posterijen

end Bekendmakingen.VermeldingPosterijen1948
