import Basis.Verwijzing
import Basis.Kalender

/-!
# Verordening opvang en beschermde woonvormen Zuid-Hollandse Eilanden 2027: de voorzieningen en wie erbij kan

Bron: CVDR772586, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR772586/1>

Uitgewerkt zijn art. 1.4, 1.6, 2.2.1 lid 3, 3.1.6 en 4.2.
-/

namespace Wetgeving.VerordeningOpvangZHE

/-- Art. 1.6 lid 1 en 3: de beschermde woonvormen. -/
@[artikel "1.6" 1, artikel "1.6" 3]
inductive Woonvorm where
  | semimuraal | regulier | intensief | timeOut | specialistisch
  | begeleidingPlus | begeleidWonenAlleen | begeleidWonenGezin | safehouse | uitstroombegeleiding
  deriving DecidableEq, Repr

/-- Art. 1.6 lid 1: intramuraal; de andere vormen zijn extramuraal (lid 3). -/
@[artikel "1.6" 1]
def Woonvorm.intramuraal : Woonvorm → Bool
  | .semimuraal | .regulier | .intensief | .timeOut | .specialistisch => true
  | _ => false

/-- Art. 2.2.1 lid 3: is de voorziening landelijk toegankelijk? Zo niet, dan alleen voor wie uit een van de vier lokale gemeenten komt. -/
@[artikel "2.2.1" 3]
def Woonvorm.landelijk : Woonvorm → Bool
  | .begeleidWonenAlleen | .begeleidWonenGezin | .timeOut | .begeleidingPlus | .uitstroombegeleiding => false
  | _ => true

@[artikel "2.2.1" 3]
def art2_2_1_magMelden (w : Woonvorm) (herkomstInRegio : Bool) : Bool := w.landelijk || herkomstInRegio

/-- **Van buiten de regio is er vooral intramurale zorg.** Twee uitzonderingen: een time-out is intramuraal maar alleen voor de eigen regio,
een safehouse is extramuraal en staat voor heel Nederland open. -/
theorem landelijk_uitzonderingen (w : Woonvorm) : w.landelijk ≠ w.intramuraal ↔ w = .timeOut ∨ w = .safehouse := by cases w <;> decide

/-- Art. 3.1.6: gaat een melding voor? Altijd bij een safehouse, en anders bij een schrijnende situatie met risico op escalatie. -/
@[artikel "3.1.6" 1, artikel "3.1.6" 2]
def art3_1_6_voorrang (w : Woonvorm) (schrijnend : Bool) : Bool := w == .safehouse || schrijnend

/-- Alleen bij een safehouse maakt het niet uit hoe schrijnend de situatie is. -/
theorem art3_1_6_safehouse (w : Woonvorm) : art3_1_6_voorrang w false = true ↔ w = .safehouse := by cases w <;> decide

/-- Art. 1.4 lid 1: maatschappelijke opvang is voor dak- en thuislozen van achttien jaar en ouder, zonder kinderen erbij. -/
@[artikel "1.4" 1]
def art1_4_lid1_doelgroep (leeftijd : Nat) (dakloos metKinderen : Bool) : Bool := dakloos && decide (18 ≤ leeftijd) && !metKinderen

/-- Art. 4.2 lid 1: winteropvang van 1 november tot en met 31 maart, in een nacht met een gevoelstemperatuur onder 2 graden. -/
@[artikel "4.2" 1]
def art4_2_lid1_open (d : Datum) (gevoelstemperatuur : Int) : Bool :=
  (decide (11 ≤ d.maand) || decide (d.maand ≤ 3)) && decide (gevoelstemperatuur < 2)

/-- **In een koude nacht in april is er geen winteropvang**, en bij precies 2 graden ook in januari niet. -/
theorem art4_2_grenzen :
    art4_2_lid1_open ⟨2027, 4, 1⟩ (-5) = false ∧ art4_2_lid1_open ⟨2027, 3, 31⟩ 1 = true ∧
      art4_2_lid1_open ⟨2027, 1, 15⟩ 2 = false ∧ art4_2_lid1_open ⟨2026, 10, 31⟩ (-1) = false := by decide

/-- Een dakloos gezin valt buiten de maatschappelijke opvang van art. 1.4, hoe oud de ouder ook is. -/
theorem art1_4_gezin (n : Nat) : art1_4_lid1_doelgroep n true true = false := by simp [art1_4_lid1_doelgroep]

end Wetgeving.VerordeningOpvangZHE
