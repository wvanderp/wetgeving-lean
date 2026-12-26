import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenwet 2000, art. 42 en 43 (oud): de beslistermijn voor asielaanvragen van vóór 12 juni 2026

Bron: BWBR0011823, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0011823/2024-01-01>

Op 12 juni 2026 is art. 42 vervallen en art. 43 vervangen (Stb. 2026, 127). Voor een aanvraag van vóór die dag blijft de oude termijn gelden:
zie `Overgangsrecht2026.lean`. De nieuwe termijn staat in `Beslistermijn.lean`.

Lid 1, 4 en 6 van art. 42 en heel art. 43 luidden van 2024 tot 12 juni 2026 hetzelfde. Lid 5 is op 28 maart 2025 anders gaan luiden
(Stb. 2025, 79).
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Met hoeveel maanden de minister de beslistermijn heeft verlengd. -/
@[artikel "42" 4, artikel "42" 5]
structure Beslisverlenging where
  /-- Lid 4: complexe kwesties, een groot aantal aanvragen tegelijk, of vertraging door de vreemdeling. -/
  lid4 : Nat := 0
  /-- Lid 5: noodzakelijk voor een behoorlijke en volledige behandeling. -/
  lid5 : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 42 lid 4 en 5: ten hoogste negen en drie maanden. Lid 5 kan alleen "na de verlenging, bedoeld in het vierde lid".
Sinds 28 maart 2025 kan lid 5 ook zonder die eerste verlenging (`sindsMaart2025`). -/
@[artikel "42" 4, artikel "42" 5]
def Beslisverlenging.toegestaan (v : Beslisverlenging) (sindsMaart2025 : Bool := false) : Bool :=
  decide (v.lid4 ≤ 9) && decide (v.lid5 ≤ 3) && (sindsMaart2025 || v.lid5 == 0 || v.lid4 != 0)

/-- Art. 42 lid 1: "binnen zes maanden na ontvangst van de aanvraag" wordt een beschikking gegeven. De Algemene
termijnenwet geldt hier niet, want de termijn is langer dan drie maanden (art. 4 onder a van die wet). -/
@[artikel "42" 1]
def art42_lid1_uitersteBeslisdatum (ontvangen : Datum) (v : Beslisverlenging := {}) : Datum :=
  ontvangen.plusMaanden (6 + v.lid4 + v.lid5)

/-- Art. 42 lid 6: bij een onderzoek volgens de Dublinverordening begint de termijn pas als vaststaat dat Nederland
verantwoordelijk is. -/
@[artikel "42" 6]
def art42_lid6_begin (ontvangen : Datum) (nederlandVerantwoordelijkVastgesteld : Option Datum) : Datum :=
  nederlandVerantwoordelijkVastgesteld.getD ontvangen

/-- Art. 43 lid 1: bij onzekerheid over het land van herkomst kan de minister voor een categorie vreemdelingen de termijn
verlengen "tot ten hoogste eenentwintig maanden" (een besluitmoratorium). Dit is de uiterste dag naar de letter. -/
@[artikel "43" 1]
def art43_lid1_uiterste (ontvangen : Datum) : Datum := ontvangen.plusMaanden 21

-- Een aanvraag van de peildatum: zes maanden, of met een moratorium naar de letter hooguit 21.
example : art42_lid1_uitersteBeslisdatum ⟨2024, 2, 9⟩ = ⟨2024, 8, 9⟩ ∧ art43_lid1_uiterste ⟨2024, 2, 9⟩ = ⟨2025, 11, 9⟩ := by
  decide

end Wetgeving.Vreemdelingenwet2000
