import Basis.Kalender
import Basis.Verwijzing

/-!
# Invorderingswet 1990, art. 9 lid 8: welke naheffing terstond invorderbaar is, voor en na 1 juli 2026

Bron: BWBR0004770, toestand 2026-10-01 en, voor onderdeel b, toestand 2024-01-01.
<https://wetten.overheid.nl/BWBR0004770/2026-10-01>

Op 1 juli 2026 verviel de Wet belasting zware motorrijtuigen, en daarmee art. 9 lid 8 onder b. Voor belastbare feiten van vóór die dag
blijft het oude onderdeel gelden: art. 35 Wet vrachtwagenheffing (Stb. 2022, 330; in werking door Stb. 2026, 119).
-/

namespace Wetgeving.Invorderingswet1990

/-- De belasting waarover wordt nageheven, voor zover art. 9 lid 8 onderscheid maakt. -/
@[artikel "9" 8]
inductive Naheffing where
  /-- Belasting van personenauto's en motorrijwielen; `vergunninghouder`: opgelegd aan een vergunninghouder (art. 8 Wet bpm). -/
  | bpm (vergunninghouder : Bool)
  /-- Belasting zware motorrijtuigen, met de dag van het belastbare feit; `art6a`: opgelegd aan de houder van een motorrijtuig als bedoeld
  in art. 6 onder a van die wet. -/
  | zwareMotorrijtuigen (belastbaarFeit : Datum) (art6a : Bool)
  | overig
  deriving DecidableEq, Repr

/-- De dag waarop de Wet belasting zware motorrijtuigen verviel (Stb. 2026, 119). -/
def vervalZwareMotorrijtuigen : Datum := ⟨2026, 7, 1⟩

/-- Art. 9 lid 8: de naheffing is terstond invorderbaar. -/
@[artikel "9" 8]
def Naheffing.terstond : Naheffing → Bool
  | .bpm vergunninghouder => !vergunninghouder
  | .zwareMotorrijtuigen feit art6a => decide (feit.nr < vervalZwareMotorrijtuigen.nr) && !art6a
  | .overig => false

/-- **Het belastbare feit telt, niet de dag van de aanslag.** Over een rit op 30 juni 2026 is ook daarna nog terstond invorderbaar; vanaf
1 juli 2026 is er voor deze belasting geen uitzondering meer. -/
theorem zwareMotorrijtuigen_overgang :
    (Naheffing.zwareMotorrijtuigen ⟨2026, 6, 30⟩ false).terstond = true ∧
    ∀ (feit : Datum) (art6a : Bool), vervalZwareMotorrijtuigen.nr ≤ feit.nr →
      (Naheffing.zwareMotorrijtuigen feit art6a).terstond = false := by
  refine ⟨by decide, fun feit art6a h => ?_⟩
  simp [Naheffing.terstond, Nat.not_lt.2 h]

end Wetgeving.Invorderingswet1990
