import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Sociale Zaken

Bron: Stb. 1933, 311. <https://resolver.kb.nl/resolve?urn=MMKB10:001233002:00424>
-/

namespace Bekendmakingen.InstellingSocialeZaken1933

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "dat den naam zal dragen van „Ministerie van Sociale Zaken". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .socialeZaken,
   .taken [.arbeidsbescherming, .werkloosheidsverzekering, .arbeidsbemiddeling, .werkverschaffing, .afvalwater, .volksgezondheid, .volkshuisvesting]
     [.binnenlandseZaken, .economischeZakenArbeid] (.bij .socialeZaken)]

/-- Het besluit: "het Staatsbedrijf der Posterijen, Telegrafie en Telefonie" en "gaan over op Onzen Minister van Binnenlandsche Zaken". -/
@[artikel "enig"]
def enig_binnenlandseZaken : List Verandering :=
  [.taken [.telecommunicatieEnPost, .ambtenaren] [.waterstaat, .justitie, .financien] (.bij .binnenlandseZaken)]

/-- Het besluit: "Den naam van het Ministerie van Economische Zaken en Arbeid te wijzigen in dien van Ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZakenArbeid .economischeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingSocialeZaken1933"
  vindplaats := "Stb. 1933, 311"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001233002:00424"
  grondslag := .grondwet 77
  ondertekend := ⟨1933, 6, 8⟩
  bekendgemaakt := ⟨1933, 6, 9⟩
  ingang := .op ⟨1933, 6, 12⟩
  veranderingen := enig_instelling ++ enig_binnenlandseZaken ++ enig_naam

end Bekendmakingen.InstellingSocialeZaken1933
