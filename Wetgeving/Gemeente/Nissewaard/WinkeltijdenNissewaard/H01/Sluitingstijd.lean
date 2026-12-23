import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Ontheffing
import Wetgeving.Rijk.VrijstellingenbesluitWinkeltijdenwet.H01.Vrijstellingen
import Wetgeving.Rijk.Winkeltijdenwet.H01.Winkel
import Wetgeving.Rijk.Winkeltijdenwet.H01.Kalender

/-!
# Sluitingstijden van een winkel in Nissewaard

Brengt samen: Winkeltijdenwet art. 2, 6 en 8, het Vrijstellingenbesluit en de Verordening
Winkeltijden Nissewaard 2021 art. 2 en 3. APV 2:29 lid 7 geeft een openbare inrichting in een winkel
"dezelfde sluitingstijden als voor de winkel". Dat lezen we als de tijden waarop de winkel op grond
van deze regels dicht moet zijn, niet als de tijden die de winkelier zelf kiest.
-/

namespace Wetgeving.WinkeltijdenNissewaard

open Wetgeving.Winkeltijdenwet (Tijdstip)

/-- De feiten over de winkel. -/
structure Winkel (Waar : Type) where
  /-- Kenmerken voor het Vrijstellingenbesluit. -/
  feiten : VrijstellingenbesluitWinkeltijdenwet.Winkelfeiten := {}
  /-- Wtw art. 6: de weekdag waarop de winkel krachtens een rustdagontheffing dicht moet. -/
  rustdagontheffing : Option Weekdag := none
  /-- Verordening art. 3. -/
  ontheffing : Option (Art3_Ontheffing Waar) := none
  verkocht : List Waar := []

/-- **Koppelpunt APV 2:29 lid 7** (`winkelGesloten`): de winkel moet op kalenderdag `d`, `minuut`
minuten na middernacht, gesloten zijn. -/
def winkelGesloten {Waar : Type} (w : Winkel Waar) (d : Dag) (minuut : Nat) : Bool :=
  art3_overtreding w.ontheffing w.verkocht
      (fun v t => VrijstellingenbesluitWinkeltijdenwet.art2_9_vrijstelling w.feiten v t ||
        Winkeltijdenwet.art6_ontheffing w.rustdagontheffing.isSome v t)
      (Tijdstip.op d minuut) ||
    Winkeltijdenwet.art6_lid2_gesloten w.rustdagontheffing.isSome
      (w.rustdagontheffing == some (Kalender.weekdag d))

/-- Een gewone winkel. -/
def gewoneWinkel : Winkel Unit := {}

/-- Vrijdag 9 februari 2024: om 21.30 uur nog open, om 22.00 uur dicht. -/
example : winkelGesloten gewoneWinkel (Datum.nr ⟨2024, 2, 9⟩) (21 * 60 + 30) = false ∧
    winkelGesloten gewoneWinkel (Datum.nr ⟨2024, 2, 9⟩) (22 * 60) = true := by decide +kernel

/-- Zondag 11 februari 2024: open van 9.00 tot 20.00 uur. -/
example : winkelGesloten gewoneWinkel (Datum.nr ⟨2024, 2, 11⟩) (9 * 60) = false ∧
    winkelGesloten gewoneWinkel (Datum.nr ⟨2024, 2, 11⟩) (20 * 60) = true := by decide +kernel

/-- Een inrichting in een gewone winkel moet eerder dicht dan een zelfstandige inrichting (APV 2:29
lid 1: 01.00 uur), een inrichting in een benzinestation of apotheek nooit. -/
theorem vrijgesteldeWinkel_nooitGesloten {Waar : Type} (w : Winkel Waar)
    (h : VrijstellingenbesluitWinkeltijdenwet.art2_9_winkelVrijgesteld w.feiten = true)
    (hr : w.rustdagontheffing = none) (d : Dag) (m : Nat) : winkelGesloten w d m = false := by
  simp [winkelGesloten, art3_overtreding, Winkeltijdenwet.art2_lid1_overtreding,
    Winkeltijdenwet.art2_lid1_verboden, VrijstellingenbesluitWinkeltijdenwet.art2_9_vrijstelling, h, hr,
    Winkeltijdenwet.art6_lid2_gesloten]

end Wetgeving.WinkeltijdenNissewaard
