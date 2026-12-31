import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.Samenhang.TijdelijkeWet

/-!
# Scenario: werkloos in de sporthal

Olena vluchtte op 10 maart 2022 uit Oekraïne. Sinds april 2022 woont zij in Nederland in een gemeentelijke opvang waar zij zelf kookt. Zij werkte
in een kas, maar haar contract liep af. In januari 2027 krijgt zij € 1.100 aan WW-uitkering en geen loon.

**Vraag:** moet de gemeente haar opvangen, verliest zij haar leefgeld, en mag de gemeente € 244,22 per maand vragen?

Artikelen: art. 1, 2 lid 1 en 3 lid 2 van de Tijdelijke wet opvang ontheemden Oekraïne; art. 2b, 7 lid 2, 8 en 10 van de Regeling opvang ontheemden
Oekraïne.
-/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine.Scenarios.WerkloosInDeSporthal

open UitvoeringsbesluitTijdelijkeBescherming (Lidstaatkeuze)

def olena : TijdelijkeWetOpvangOntheemdenOekraine.Vreemdeling := TijdelijkeWetOpvangOntheemdenOekraine.oekraienser

def dag : Dag := Datum.nr ⟨2027, 1, 15⟩

def inkomsten : Inkomsten := { uitkering := 110000 }

def leefgeld : Nat := art10_toelage ⟨1, 0⟩

/-- De gemeente moet Olena opvangen. Volgens de regeling verliest zij haar leefgeld en betaalt zij € 244,22, maar de wet staat die bijdrage niet toe, hoeveel de
opvang ook waard is: zij heeft geen inkomsten uit arbeid. -/
theorem uitkomst (k : Lidstaatkeuze) (waarde : Nat) :
    TijdelijkeWetOpvangOntheemdenOekraine.art2_lid1_collegeVangtOp k olena none dag = true ∧
    art7_lid2_trektIn inkomsten leefgeld false = true ∧ art8_bijdrage inkomsten 1 0 leefgeld false = 24422 ∧
    TijdelijkeWetOpvangOntheemdenOekraine.art3_lid2_bijdrageToegestaan false waarde (art8_bijdrage inkomsten 1 0 leefgeld false) = false := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · obtain ⟨a, b⟩ := k; cases a <;> cases b <;> decide +kernel
  · exact bijdrageZonderArbeid_inStrijd inkomsten 1 0 leefgeld waarde false rfl (by decide)

end Wetgeving.RegelingOpvangOntheemdenOekraine.Scenarios.WerkloosInDeSporthal
