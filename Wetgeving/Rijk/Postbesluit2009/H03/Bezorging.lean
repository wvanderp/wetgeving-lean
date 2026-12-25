import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Postwet2009.H04.UniverselePostdienst

/-!
# Postbesluit 2009, art. 4a: hoe snel een brief binnen Nederland er moet zijn

Bron: BWBR0025577, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025577/2026-07-01>

Sinds 1 juli 2026 hoeft een gewone brief niet meer de volgende dag te worden bezorgd.
-/

namespace Wetgeving.Postbesluit2009

open Postwet2009 (Briefsoort)
open Kalender (weekdag)

/-- Art. 4a: op welke weekdagen telt de termijn? Voor gewone brieven niet op zondag en maandag, voor rouwbrieven en medische brieven
alleen niet op zondag. -/
@[artikel "4a"]
def art4a_telt : Briefsoort → Weekdag → Bool
  | .gewoon, w => w != .zondag && w != .maandag
  | .rouwOfMedisch, w => w != .zondag

/-- Art. 4a: een dag waarop de termijn telt, dus ook geen "officiële feestdag". Het besluit zegt niet welke dagen dat zijn; we nemen de
algemeen erkende feestdagen van art. 3 lid 1 van de Algemene termijnenwet. -/
@[artikel "4a"]
def art4a_bezorgdag (b : Briefsoort) (d : Dag) : Bool := art4a_telt b (weekdag d) && !AlgemeneTermijnenwet.isFeestdag d

/-- De `n`-de bezorgdag na dag `d`. -/
def bezorgdagNa (b : Briefsoort) : Nat → Dag → Dag
  | 0, d => d
  | n + 1, d => bezorgdagNa b n (AlgemeneTermijnenwet.eersteVanaf (art4a_bezorgdag b) AlgemeneTermijnenwet.zoekruimte (d + 1))

/-- Een bezorgnorm: gemiddeld ten minste zoveel procent van de brieven binnen zoveel bezorgdagen. -/
@[artikel "4a"]
structure Bezorgnorm where
  procent : Nat
  bezorgdagen : Nat
  deriving DecidableEq, Repr

/-- Art. 4a lid 1–3: de norm voor een brief die op dag `d` wordt aangeboden. Lid 1 geldt "van 1 juli 2026 tot en met 30 juni 2027", lid 2
vanaf 1 juli 2027. Voor een gewone brief van vóór 1 juli 2026 geeft dit artikel geen norm. Het gaat om een gemiddelde: één brief die
later komt, is nog geen overtreding. -/
@[artikel "4a" 1, artikel "4a" 2, artikel "4a" 3]
def art4a_norm (b : Briefsoort) (d : Dag) : Option Bezorgnorm :=
  match b with
  | .rouwOfMedisch => some ⟨95, 1⟩
  | .gewoon =>
    if d < Datum.nr ⟨2026, 7, 1⟩ then none
    else if d ≤ Datum.nr ⟨2027, 6, 30⟩ then some ⟨90, 2⟩
    else some ⟨92, 3⟩

/-- Art. 4a: de dag waarop de brief er volgens de norm uiterlijk moet zijn. -/
@[artikel "4a"]
def art4a_uiterlijk (b : Briefsoort) (d : Dag) : Option Dag := (art4a_norm b d).map (bezorgdagNa b ·.bezorgdagen d)

/-- **Het besluit telt evenveel dagen als de wet eist.** Art. 16 lid 5 van de Postwet vraagt vijf bezorgdagen per week, en zes voor
rouwbrieven en medische brieven. Zoveel weekdagen tellen er in art. 4a. -/
theorem art4a_postwet16 (b : Briefsoort) :
    ([Weekdag.maandag, .dinsdag, .woensdag, .donderdag, .vrijdag, .zaterdag, .zondag].filter (art4a_telt b)).length =
      Postwet2009.art16_lid5_dagenPerWeek b := by
  cases b <;> decide

/-- De norm verandert op 1 juli 2026 en op 1 juli 2027: meer dagen, maar ook een hoger percentage. Voor rouwpost blijft zij gelijk. -/
theorem art4a_normen :
    art4a_norm .gewoon (Datum.nr ⟨2026, 6, 30⟩) = none ∧ art4a_norm .gewoon (Datum.nr ⟨2026, 7, 1⟩) = some ⟨90, 2⟩ ∧
    art4a_norm .gewoon (Datum.nr ⟨2027, 6, 30⟩) = some ⟨90, 2⟩ ∧ art4a_norm .gewoon (Datum.nr ⟨2027, 7, 1⟩) = some ⟨92, 3⟩ ∧
    ∀ d, art4a_norm .rouwOfMedisch d = some ⟨95, 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩

set_option maxRecDepth 8000 in
/-- **Vanaf 1 juli 2027 mag het langer duren.** Een brief van woensdag 30 juni 2027 moet er vrijdag zijn, een brief van een dag later pas
dinsdag. Een rouwkaart van diezelfde donderdag moet er vrijdag zijn. -/
theorem art4a_langerVanaf2027 :
    art4a_uiterlijk .gewoon (Datum.nr ⟨2027, 6, 30⟩) = some (Datum.nr ⟨2027, 7, 2⟩) ∧
    art4a_uiterlijk .gewoon (Datum.nr ⟨2027, 7, 1⟩) = some (Datum.nr ⟨2027, 7, 6⟩) ∧
    art4a_uiterlijk .rouwOfMedisch (Datum.nr ⟨2027, 7, 1⟩) = some (Datum.nr ⟨2027, 7, 2⟩) := by decide

end Wetgeving.Postbesluit2009
