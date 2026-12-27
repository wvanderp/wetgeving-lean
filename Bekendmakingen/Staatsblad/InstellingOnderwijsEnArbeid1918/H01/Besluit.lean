import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling departementen van onderwijs, kunsten en wetenschappen en van arbeid

Bron: Stb. 1918, 551. <https://wetten.overheid.nl/BWBR0001894/1918-09-27>
-/

namespace Bekendmakingen.InstellingOnderwijsEnArbeid1918

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "in te stellen een Departement van Algemeen Bestuur, dat den naam zal dragen van "Ministerie van Onderwijs, Kunsten en Wetenschappen"". -/
@[artikel "enig"]
def enig_onderwijs : List Verandering :=
  [.instelling .onderwijsKunstenWetenschappen,
   .taken [.onderwijs, .kunstEnWetenschap] [] (.bij .onderwijsKunstenWetenschappen),
   .taken [.cultuurgebouwen] [.binnenlandseZaken] (.bij .onderwijsKunstenWetenschappen)]

/-- Het besluit: "in te stellen een Departement van Algemeen Bestuur dat den naam zal dragen van "Ministerie van Arbeid"". -/
@[artikel "enig"]
def enig_arbeid : List Verandering :=
  [.instelling .arbeid,
   .taken [.arbeidsbescherming, .volksgezondheid, .volkshuisvesting] [] (.bij .arbeid),
   .taken [.huurprijzen] [.binnenlandseZaken] (.bij .arbeid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingOnderwijsEnArbeid1918"
  vindplaats := "Stb. 1918, 551"
  url := "https://wetten.overheid.nl/BWBR0001894/1918-09-27"
  grondslag := .grondwet 77
  ondertekend := ⟨1918, 9, 25⟩
  bekendgemaakt := ⟨1918, 9, 27⟩
  ingang := .op ⟨1918, 9, 25⟩
  veranderingen := enig_onderwijs ++ enig_arbeid

end Bekendmakingen.InstellingOnderwijsEnArbeid1918
