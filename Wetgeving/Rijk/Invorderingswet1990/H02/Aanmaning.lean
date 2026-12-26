import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Invorderingswet1990.H02.Naheffing2026

/-!
# Invorderingswet 1990, art. 9 en 11: wanneer betaald moet zijn en de aanmaning

Bron: BWBR0004770, toestand 2026-10-01. Art. 9 lid 1, 2, 4, 5, 7, 8 en 10 en art. 11.
<https://wetten.overheid.nl/BWBR0004770/2026-10-01>
-/

namespace Wetgeving.Invorderingswet1990

open Kalender

/-- Art. 9 lid 1 en 10: een belastingaanslag is invorderbaar zes weken na de dagtekening van het aanslagbiljet. De
Algemene termijnenwet geldt niet. De afwijkende termijnen staan in `Aanslag.invorderbaar`. -/
@[artikel "9" 1, artikel "9" 10]
def art9_lid1_invorderbaar (dagtekening : Dag) : Dag := dagtekening + weken 6

/-- De soorten aanslag waarvoor art. 9 een eigen termijn heeft. -/
@[artikel "9" 2, artikel "9" 4]
inductive Aanslag where
  /-- Lid 1. -/
  | gewoon
  /-- Lid 2: een (conserverende) navorderingsaanslag. -/
  | navordering
  /-- Lid 2 en 8. -/
  | naheffing (n : Naheffing)
  /-- Lid 4: een uitnodiging tot betaling (douane) en de daar genoemde beschikkingen. Lid 9 staat hier niet in. -/
  | uitnodigingTotBetaling
  deriving DecidableEq, Repr

/-- Art. 9 lid 1, 2, 4 en 8: de dag waarop de aanslag invorderbaar is. -/
@[artikel "9" 1, artikel "9" 2, artikel "9" 4, artikel "9" 8]
def Aanslag.invorderbaar (dagtekening : Dag) : Aanslag → Dag
  | .gewoon => art9_lid1_invorderbaar dagtekening
  | .navordering => maandenLater dagtekening 1
  | .naheffing n => if n.terstond then dagtekening else dagtekening + 14
  | .uitnodigingTotBetaling => dagtekening + 10

/-- Bij een naheffing is er nooit meer tijd dan veertien dagen, en dus altijd minder dan bij een gewone aanslag. -/
theorem naheffing_korter (d : Dag) (n : Naheffing) :
    (Aanslag.naheffing n).invorderbaar d ≤ d + 14 ∧ (Aanslag.naheffing n).invorderbaar d < Aanslag.gewoon.invorderbaar d := by
  cases h : n.terstond <;> simp [Aanslag.invorderbaar, art9_lid1_invorderbaar, weken, h]

/-- Art. 9 lid 5: de termijnen van een voorlopige aanslag inkomsten- of vennootschapsbelasting met een dagtekening in het jaar zelf: zoveel
als er na die maand nog maanden zijn, elk een maand na de vorige. Blijft er niet meer dan één over, dan geldt lid 1. -/
@[artikel "9" 5]
def art9_lid5_termijnen (dagtekening : Datum) : List Dag :=
  let n := 12 - dagtekening.maand
  if n ≤ 1 then [art9_lid1_invorderbaar dagtekening.nr]
  else (List.range n).map fun i => (dagtekening.plusMaanden (i + 1)).nr

/-- Art. 9 lid 7: bij een dagtekening vóór het belastingjaar twaalf termijnen, steeds aan het eind van de maand. -/
@[artikel "9" 7]
def art9_lid7_termijnen (jaar : Nat) : List Dag :=
  (List.range 12).map fun i => (Datum.mk jaar (i + 1) (maandLengte jaar (i + 1))).nr

/-- Een voorlopige aanslag van 31 januari 2026 loopt in elf termijnen, van 28 februari tot en met 31 december. Een van november of december
kent maar één termijn, en die ligt na de jaarwisseling. -/
theorem art9_lid5_randen :
    (art9_lid5_termijnen ⟨2026, 1, 31⟩).length = 11 ∧
    (art9_lid5_termijnen ⟨2026, 1, 31⟩).head? = some (Datum.nr ⟨2026, 2, 28⟩) ∧
    (art9_lid5_termijnen ⟨2026, 1, 31⟩).getLast? = some (Datum.nr ⟨2026, 12, 31⟩) ∧
    art9_lid5_termijnen ⟨2026, 11, 30⟩ = [Datum.nr ⟨2027, 1, 11⟩] := by decide

/-- Wie de voorlopige aanslag al vóór het jaar krijgt, betaalt in twaalf termijnen, een meer dan bij een aanslag in januari. -/
theorem art9_lid7_twaalf :
    (art9_lid7_termijnen 2026).length = (art9_lid5_termijnen ⟨2026, 1, 1⟩).length + 1 ∧
    (art9_lid7_termijnen 2026).getLast? = some (Datum.nr ⟨2026, 12, 31⟩) := by decide

/-- Art. 11: is niet binnen de termijn betaald, dan maant de ontvanger schriftelijk aan. -/
@[artikel "11"]
def art11_aanmaning (betaaltermijnVerstreken betaald : Bool) : Bool :=
  betaaltermijnVerstreken && !betaald

/-- Art. 11: alsnog betalen kan "binnen twee weken na de dagtekening van de aanmaning". -/
@[artikel "11"]
def art11_uitersteBetaling (dagtekening : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag dagtekening (.weken 2)

/-- Na een aanmaning is er altijd ten minste twee weken om alsnog te betalen. -/
theorem art11_minstensTweeWeken (d einde : Dag) (h : art11_uitersteBetaling d = some einde) : d + weken 2 ≤ einde :=
  AlgemeneTermijnenwet.einddag_nietVroeger d 2 einde h

set_option maxRecDepth 8000 in
/-- **De ene termijn schuift op, de andere niet.** Een aanslag van zaterdag 7 februari 2026 is op zaterdag 21 maart invorderbaar, want
art. 9 lid 10 zet de Algemene termijnenwet uit. Eindigen de twee weken van een aanmaning op zaterdag, dan mag het tot en met maandag. -/
theorem art9_art11_zaterdag :
    art9_lid1_invorderbaar (Datum.nr ⟨2026, 2, 7⟩) = Datum.nr ⟨2026, 3, 21⟩ ∧
    art11_uitersteBetaling (Datum.nr ⟨2026, 2, 7⟩) = some (Datum.nr ⟨2026, 2, 23⟩) := by decide

end Wetgeving.Invorderingswet1990
