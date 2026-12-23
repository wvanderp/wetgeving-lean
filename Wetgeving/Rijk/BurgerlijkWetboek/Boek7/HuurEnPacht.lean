import Basis.Verwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken

/-!
# Burgerlijk Wetboek Boek 7 en 7A: huur, pacht en bruikleen

Bronnen, geldend op 9 februari 2024: Boek 7 (BWBR0005290, toestand 1 januari 2024,
`BWBR0005290_2024-01-01_1.xml`), art. 7:201, 7:311 en 7:312; Boek 7A (BWBR0006000, toestand
1 januari 2019), art. 7A:1777.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De feiten over een overeenkomst tot gebruik van een zaak. -/
structure Gebruiksovereenkomst where
  object : Object
  /-- De ene partij verbindt zich de zaak (of een gedeelte) in gebruik te verstrekken. -/
  verbintenisTotGebruik : Bool
  /-- De andere partij verbindt zich tot een tegenprestatie. -/
  tegenprestatie : Bool
  /-- Ter uitoefening van de landbouw, bedrijfsmatig (7:311 met 7:312). -/
  voorBedrijfsmatigeLandbouw : Bool := false
  /-- Verplichting de zaak na gebruik of na een bepaalde tijd terug te geven. -/
  teruggaveverplichting : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:312: takken van landbouw; steeds voor zover bedrijfsmatig uitgeoefend. -/
@[artikel "7:312"]
inductive Art7_312_Tak where
  | akkerbouw | weidebouw | veehouderij | pluimveehouderij | tuinbouw | griendhoutEnRiet
  | andereBodemcultuur
  /-- Uitdrukkelijk uitgezonderd. -/
  | bosbouw
  deriving DecidableEq, Repr

@[artikel "7:312"]
def art7_312_landbouw (tak : Art7_312_Tak) (bedrijfsmatig : Bool) : Bool :=
  bedrijfsmatig && tak != .bosbouw

/-- Art. 7:311: pacht. -/
@[artikel "7:311"]
def art7_311_pacht (g : Gebruiksovereenkomst) : Bool :=
  art3_3_onroerend g.object && g.verbintenisTotGebruik && g.voorBedrijfsmatigeLandbouw &&
    g.tegenprestatie

/-- Art. 7:201 lid 1 en 3: huur van een zaak; "de pachtovereenkomst wordt niet als huur
aangemerkt". Huur van vermogensrechten (lid 2) valt buiten dit model. -/
@[artikel "7:201"]
def art7_201_huur (g : Gebruiksovereenkomst) : Bool :=
  art3_2a_zaakbepalingenGelden g.object && g.verbintenisTotGebruik && g.tegenprestatie &&
    !art7_311_pacht g

/-- Art. 7A:1777: bruikleen is gebruik "om niet" met verplichting tot teruggave. De
overeenkomst komt tot stand door het geven van de zaak; dat zit in `verbintenisTotGebruik`. -/
@[artikel "7A:1777"]
def art7A_1777_bruikleen (g : Gebruiksovereenkomst) : Bool :=
  art3_2a_zaakbepalingenGelden g.object && g.verbintenisTotGebruik && !g.tegenprestatie &&
    g.teruggaveverplichting

/-- De drie overeenkomsten sluiten elkaar uit. -/
theorem huur_pacht_bruikleen_disjunct (g : Gebruiksovereenkomst) :
    ¬ (art7_201_huur g = true ∧ art7_311_pacht g = true) ∧
    ¬ (art7_201_huur g = true ∧ art7A_1777_bruikleen g = true) ∧
    ¬ (art7_311_pacht g = true ∧ art7A_1777_bruikleen g = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;>
    simp_all [art7_201_huur, art7_311_pacht, art7A_1777_bruikleen]

/-- Een akker tegen betaling voor de landbouw is pacht; dezelfde akker als parkeerterrein huur. -/
example : art7_311_pacht ⟨voorbeeldPerceel, true, true, true, true⟩ = true ∧
    art7_201_huur ⟨voorbeeldPerceel, true, true, false, true⟩ = true := by decide

end Wetgeving.BurgerlijkWetboek
