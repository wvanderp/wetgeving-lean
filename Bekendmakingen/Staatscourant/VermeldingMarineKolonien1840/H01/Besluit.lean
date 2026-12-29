import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de vereniging van Marine en Koloniën in 1840

Bron: Stcrt. 23 juli 1840. <https://resolver.kb.nl/resolve?urn=ddd:010066478:mpeg21:a0001>
-/

namespace Bekendmakingen.VermeldingMarineKolonien1840

open Wetgeving Wetgeving.Ministeries

/-- De Staatscourant: "te rekenen van den 10den Augustus aanstaande, het bestuur over de zaken van Marine en Koloniën onder één hoofd zal worden vereenigd". -/
@[artikel "enig"]
def enig_vereniging : List Verandering :=
  [.instelling .marineKolonien,
   .alles [.marine, .kolonien] .marineKolonien,
   .opheffing .marine,
   .opheffing .kolonien]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingMarineKolonien1840"
  vindplaats := "Stcrt. 23 juli 1840"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010066478:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1840, 7, 21⟩
  bekendgemaakt := ⟨1840, 7, 23⟩
  ingang := .op ⟨1840, 8, 10⟩
  veranderingen := enig_vereniging

end Bekendmakingen.VermeldingMarineKolonien1840
