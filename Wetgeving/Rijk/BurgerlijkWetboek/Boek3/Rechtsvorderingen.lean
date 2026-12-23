import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 3, art. 3:296: veroordeling tot nakoming van een verplichting

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De feiten van art. 3:296 lid 1. -/
@[artikel "3:296" 1]
structure Nakomingsvordering where
  /-- "hij die jegens een ander verplicht is iets te geven, te doen of na te laten" -/
  verplicht : Bool
  /-- "op vordering van de gerechtigde" -/
  gevorderdDoorGerechtigde : Bool
  /-- "Tenzij uit de wet, uit de aard der verplichting of uit een rechtshandeling anders volgt" -/
  andersVolgt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:296 lid 1: de rechter veroordeelt tot nakoming. De wet zegt "wordt … veroordeeld": is aan de
eisen voldaan, dan heeft de rechter hier geen keuze. -/
@[artikel "3:296" 1]
def art3_296_lid1_veroordeling (v : Nakomingsvordering) : Bool :=
  v.verplicht && v.gevorderdDoorGerechtigde && !v.andersVolgt

/-- Zonder verplichting geen veroordeling, hoe groot het belang van de eiser ook is. -/
theorem art3_296_geenVerplichting (v : Nakomingsvordering) (h : v.verplicht = false) :
    art3_296_lid1_veroordeling v = false := by
  simp [art3_296_lid1_veroordeling, h]

end Wetgeving.BurgerlijkWetboek
