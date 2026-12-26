import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bekendmaking
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bestuur
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Financien
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Inhoud
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering

/-!
# Scenario: het recreatieschap Voorne-Putten

De gemeenten Nissewaard en Voorne aan Zee beheren samen de recreatiegebieden op Voorne-Putten. In juni 2024 stelden hun raden en colleges de regeling opnieuw vast, omdat de wet op 1 juli 2022 was veranderd. Past de
regeling bij de wet, en was zij op tijd?

De tekst is die van de Gemeenschappelijke regeling recreatiegebied Voorne-Putten 2024, geldend vanaf 22 juni 2024. <https://lokaleregelgeving.overheid.nl/CVDR721265>
Alleen de artikelen die hier zijn genoemd, zijn met de wet vergeleken. Het scenario loopt door art. 1, 9, 10, 11a, 13, 14, 16, 17, 22, 26, 34 en 35.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen.Scenarios.RecreatieschapVoornePutten

/-- Art. 2 lid 1 van de regeling: de raden en colleges van twee gemeenten. -/
def partijen : Partijen := fun o => if o == .gemeente then ⟨true, true, false⟩ else {}

/-- Art. 2 lid 1: een openbaar lichaam, getroffen door raden en colleges. Art. 4 draagt bevoegdheden over. Art. 7 lid 1: elke gemeente wijst leden aan. -/
def feiten : Inhoudsfeiten := ⟨.openbaarLichaam, .medeRaden, true, false⟩

/-- Wat de regeling regelt, met haar eigen artikelen: 40 (wijziging), 41 (opheffing en liquidatie), 38 (toetreding), 42–49 (uittreding), 2 lid 3 (belang), 4 (overdracht), 7, 14 en 22 (bestuur), 2 lid 1
(vestiging), 26 (zienswijzen), 21 (participatie), 3 (evaluatie), 7 lid 1 (aantal leden), 7 lid 4 (ontslag), 13 lid 1 (inlichtingen op verzoek) en 20 (uit eigen beweging). -/
def geregeld : List Onderdeel :=
  [.wijziging, .opheffing, .toetreding, .voorwaardenUittreding, .gevolgenUittreding, .vereffening, .belang, .overdracht, .samenstelling, .vestiging, .zienswijzen, .participatie, .evaluatie, .aantalLeden,
    .ontslagLid, .gevraagdeInlichtingen, .actieveInlichtingen]

/-- Art. 7 lid 1 en 11 lid 8: drie leden per gemeente, elk met twee stemmen. -/
def zetels : Zetelverdeling := ⟨.medeRaden, [(3, 2), (3, 2)]⟩

/-- Art. 14 lid 1: "de voorzitter en één lid per deelnemende gemeente", dus drie bestuurders. Gemeente 1 is Nissewaard. -/
def dagelijksBestuur : DagelijksBestuur := ⟨⟨1, true⟩, [⟨1, true⟩, ⟨2, true⟩], zetels.leden, false, none⟩

/-- De begroting voor 2027 met de uiterste datums van art. 33 en 34 van de regeling. -/
def begroting : Begrotingsgang where
  jaar := 2027
  kaders := some ⟨2026, 4, 15⟩
  ontwerp := ⟨2026, 4, 15⟩
  aangeboden := ⟨2026, 7, 8⟩
  antwoord := some ⟨2026, 7, 1⟩
  vastgesteld := ⟨2026, 7, 8⟩
  ingezonden := ⟨2026, 7, 22⟩

/-- **Het bestuur past precies in de wet, maar strikt gelezen staan drie verplichte dingen niet in de regeling.**

* Zes leden in het algemeen bestuur is het minimum bij drie bestuurders. Zou een gemeente één lid minder aanwijzen, dan was het dagelijks bestuur te groot.
* De regeling zegt niet zelf hoe een lid zijn eigen raad inlicht en verantwoording aflegt: volgens art. 13 lid 2 laten de raden dat aan het algemeen bestuur weten. Ook de verhouding tussen de overgedragen bevoegdheden en die van de gemeenten ontbreekt;
  art. 4 draagt "alle bevoegdheden" over "binnen de grenzen van de wet".
* Zij kwam acht dagen voor het einde van de overgangstijd. Zij geldt vanaf 22 juni 2024, volgens art. 50 de dag na de bekendmaking door Nissewaard.
* De raden troffen de regeling zelf mee; daarom hoefde het ontwerp niet apart naar hen.
* Blijven de stemmen staken, dan vraagt art. 11 lid 10 een deskundige om advies; bij drie tegen drie is niets aangenomen. -/
theorem uitkomst :
    ({ gemeenten := 2 } : Deelnemers).hoofdstuk = some .gemeenten ∧ ontwerpToezenden .gemeenten partijen .treffen = false ∧ zetels.toegestaan = true ∧ zetels.leden = 6 ∧
    dagelijksBestuur.inOrde = true ∧ { dagelijksBestuur with algemeenBestuur := 5 }.inOrde = false ∧
    ontbreekt feiten geregeld = [.verantwoordingLid, .inlichtingenLid, .verhouding] ∧
    inwerkingtreding .gemeenten (some ⟨.gemeenteblad, Datum.nr ⟨2024, 6, 21⟩⟩) (some (Datum.nr ⟨2024, 6, 22⟩)) = some (Datum.nr ⟨2024, 6, 22⟩) ∧ aanpassenVoor.nr = Datum.nr ⟨2024, 6, 22⟩ + 9 ∧
    begroting.inOrde .gemeenten = true ∧ (Stemming.mk ⟨6, 6, 0, 3, 3, 0⟩ 6 6 none).aangenomen = false ∧ (Stemming.mk ⟨6, 6, 0, 4, 2, 0⟩ 8 4 none).aangenomen = true := by decide +kernel

end Wetgeving.WetGemeenschappelijkeRegelingen.Scenarios.RecreatieschapVoornePutten
