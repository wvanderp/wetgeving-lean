import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling ministerie van Infrastructuur en Milieu

Bron: Stcrt. 2010, 16525. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16525.html>
-/

namespace Bekendmakingen.InstellingInfrastructuurMilieu2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 2: "op het terrein van wonen, wijken, integratie en de Rijksgebouwendienst". -/
@[artikel "2"]
def art2_wonen : List Verandering :=
  [.taken [.wonenEnWijken, .integratie, .rijksgebouwendienst] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Art. 3: "op het terrein van energie, met inbegrip van de Nederlandse emissie-autoriteit". -/
@[artikel "3"]
def art3_energie : List Verandering :=
  [.taken [.energie, .emissieautoriteit] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .economischeZakenLandbouwInnovatie)]

/-- Art. 4: "de coördinatie en bevordering van het Europese en internationale milieubeleid". -/
@[artikel "4"]
def art4_milieubeleid : List Verandering :=
  [.taken [.internationaalMilieubeleid] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .buitenlandseZaken)]

/-- Art. 5: "Er is een ministerie van Infrastructuur en Milieu". -/
@[artikel "5"]
def art5_instelling : List Verandering :=
  [.instelling .infrastructuurMilieu]

/-- Art. 6: "met uitzondering van de aangelegenheden zoals bedoeld in de artikelen 2, 3 en 4". -/
@[artikel "6"]
def art6_alles : List Verandering :=
  [.alles [.verkeerWaterstaat, .volkshuisvestingRuimtelijkeOrdeningMilieubeheer] .infrastructuurMilieu]

/-- Art. 1: "Het ministerie van Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer en het ministerie van Verkeer en Waterstaat worden opgeheven". -/
@[artikel "1"]
def art1_opheffing : List Verandering :=
  [.opheffing .volkshuisvestingRuimtelijkeOrdeningMilieubeheer,
   .opheffing .verkeerWaterstaat]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingInfrastructuurMilieu2010"
  vindplaats := "Stcrt. 2010, 16525"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16525.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art2_wonen ++ art3_energie ++ art4_milieubeleid ++ art5_instelling ++ art6_alles ++ art1_opheffing

end Bekendmakingen.InstellingInfrastructuurMilieu2010
