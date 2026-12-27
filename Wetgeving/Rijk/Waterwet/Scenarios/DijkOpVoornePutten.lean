import Wetgeving.Rijk.Waterwet.H07.Dijkversterking

/-!
# Scenario: een dijk op Voorne-Putten moet sterker

Dijktraject 20-3 ligt bij Voorne-Putten. Waterschap Hollandse Delta vraagt in 2027 subsidie: de dijk haalt de normen van 2017 niet, de signaleringswaarde is overschreden en de versterking staat in het programma van de minister. Een sober ontwerp kost veertig miljoen euro; de uitvoering valt vijf
miljoen duurder uit. Wat betaalt het Rijk, wat het waterschap, en welke cijfers moet het waterschap begin 2027 inleveren?

De toestand van de dijk en alle bedragen, inwoners en waarden zijn verzonnen; de normen komen uit bijlage II en III. Het scenario loopt door art. 7.23 tot en met 7.26.
-/

namespace Wetgeving.Waterwet.Scenarios.DijkOpVoornePutten

def aanvraag : Dijksubsidieaanvraag := ⟨true, some .overgang2017, true, some true⟩

/-- Dezelfde dijk, als de signaleringswaarde nog niet is overschreden. -/
def teVroeg : Dijksubsidieaanvraag := { aanvraag with parameterOverschreden := some false }

/-- De raming van een sober ontwerp, en wat het werk echt kost. -/
def raming : Nat := 40000000
def uitvoering : Nat := 45000000

/-- Een waterschap met een twintigste van alle inwoners en van alle waarde. -/
def gegevens : Waterschapsgegevens := ⟨900000, 150000000000⟩

/-- Wat het Rijk in 2027 voor subsidies stort: tien miljoen voor aangewezen maatregelen en tweehonderd miljoen voor andere. -/
def storting : Rijksstorting := ⟨10000000, 200000000⟩

/-- **Het waterschap krijgt 36 miljoen en betaalt 9 miljoen zelf: tien procent van de raming en de hele tegenvaller.** Daarnaast betaalt het in 2027 8,5 miljoen mee aan alle dijken in het land. Zijn cijfers van 1 januari 2026 moeten er uiterlijk op 28 februari 2027 zijn, en gelden tot en met 2030. De
norm voor de dijk is een overstromingskans van hoogstens 1:10.000; bij 1:30.000 moest al worden gemeld. Zonder overschrijding had het waterschap geen recht op subsidie gehad. -/
theorem uitkomst : aanvraag.recht = true ∧ teVroeg.recht = false ∧ Maatregelsoort.gewoon.subsidie raming uitvoering = 36000000 ∧ uitvoering - Maatregelsoort.gewoon.subsidie raming uitvoering = 9000000 ∧
    storting.bijdrage gegevens 18000000 3000000000000 = 8500000 ∧ storting.binnenMaximum 2027 1300 = true ∧ bijdragePeildatum 2027 = ⟨2026, 1, 1⟩ ∧ bijdragePeildatum 2030 = ⟨2026, 1, 1⟩ ∧ gegevensUiterlijk 2027 = Datum.nr ⟨2027, 2, 28⟩ ∧
    (dijktraject "20-3").map (fun t => (t.soort, t.signalering, t.ondergrens)) = some (.overstroming, some 30000, 10000) := by decide +kernel

end Wetgeving.Waterwet.Scenarios.DijkOpVoornePutten
