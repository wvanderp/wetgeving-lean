import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning
import Wetgeving.Rijk.KostenwetInvorderingRijksbelastingen.H01.Kosten

/-!
# De Kostenwet en de Invorderingswet 1990: wanneer een aanmaning geld kost

De Kostenwet zegt wat een aanmaning kost (art. 2), de Invorderingswet 1990 wanneer zij mag worden verstuurd (art. 9 en 11).
-/

namespace Wetgeving.KostenwetInvorderingRijksbelastingen

open Invorderingswet1990 Kalender

/-- De kosten in euro van een aanmaning op dag `op`: alleen als de betaaltermijn van art. 9 Invorderingswet 1990 voorbij is en er niet is
betaald. Het tarief is dat van het jaar van de aanmaning. -/
def kostenOpDag (a : Aanslag) (dagtekening op : Dag) (betaald : Bool) (gevorderdCent : Nat) : Option Nat :=
  if art11_aanmaning (decide (a.invorderbaar dagtekening < op)) betaald then
    (aanmaningstarief (jaarVan op)).map (art2_aanmaningskosten · gevorderdCent)
  else some 0

/-- Wie betaalt of nog tijd heeft, is geen kosten verschuldigd. -/
theorem kostenOpDag_nul (a : Aanslag) (d op : Dag) (betaald : Bool) (som : Nat)
    (h : betaald = true ∨ op ≤ a.invorderbaar d) : kostenOpDag a d op betaald som = some 0 := by
  rcases h with h | h
  · simp [kostenOpDag, art11_aanmaning, h]
  · simp [kostenOpDag, art11_aanmaning, Nat.not_lt.2 h]

set_option maxRecDepth 8000 in
/-- **Het jaar van de aanmaning telt, niet dat van de aanslag.** Een aanslag van € 300 van 20 november 2025 is op 1 januari 2026
invorderbaar. Een aanmaning op 2 januari kost € 10, niet de € 9 van 2025. -/
theorem kosten_rondJaarwisseling :
    kostenOpDag .gewoon (Datum.nr ⟨2025, 11, 20⟩) (Datum.nr ⟨2026, 1, 1⟩) false 30000 = some 0 ∧
    kostenOpDag .gewoon (Datum.nr ⟨2025, 11, 20⟩) (Datum.nr ⟨2026, 1, 2⟩) false 30000 = some 10 ∧
    kostenOpDag .gewoon (Datum.nr ⟨2025, 11, 1⟩) (Datum.nr ⟨2025, 12, 31⟩) false 30000 = some 9 := by decide

end Wetgeving.KostenwetInvorderingRijksbelastingen
