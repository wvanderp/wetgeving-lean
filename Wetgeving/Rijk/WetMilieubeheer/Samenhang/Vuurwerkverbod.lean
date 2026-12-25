import Wetgeving.Rijk.WetMilieubeheer.H09.Vuurwerkverbod
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten

/-!
# Samenhang: het vuurwerkverbod en de Wet op de economische delicten

Art. 9.2.2.1a Wet milieubeheer noemt zelf geen straf. Art. 1a onder 1° van de Wet op de economische delicten noemt het
artikel, zodat een overtreding een economisch delict is.
-/

namespace Wetgeving.WetMilieubeheer

open Wetgeving.WetEconomischeDelicten
open Wetgeving.WetboekVanStrafrecht (Feitsoort)

/-- Het verbod van art. 9.2.2.1a lid 1 als voorschrift voor de Wet op de economische delicten. -/
def vuurwerkvoorschrift : Voorschrift := { wet := .wetMilieubeheer, artikel := nr!"9.2.2.1a", lid := some 1 }

/-- Bezit of gebruik van vuurwerk: het strafbare feit volgens de Wet op de economische delicten, of `none` als het verbod
van art. 9.2.2.1a lid 1 niet geldt. -/
@[artikel "9.2.2.1a" 1]
def art9_2_2_1a_lid1_feit (c : Vuurwerkbesluit.Categorie) (aangewezen gespecialiseerd ontheffing opzettelijk : Bool) :
    Option Feitsoort :=
  if art9_2_2_1a_lid1_verboden c aangewezen gespecialiseerd ontheffing then vuurwerkvoorschrift.feitsoort opzettelijk
  else none

/-- Elke overtreding van het vuurwerkverbod is strafbaar: met opzet een misdrijf, anders een overtreding. Is het verbod niet
overtreden, dan is er geen feit. -/
theorem art9_2_2_1a_strafbaar (c : Vuurwerkbesluit.Categorie) (aangewezen gespecialiseerd ontheffing opzettelijk : Bool) :
    art9_2_2_1a_lid1_feit c aangewezen gespecialiseerd ontheffing opzettelijk =
      if art9_2_2_1a_lid1_verboden c aangewezen gespecialiseerd ontheffing then
        some (if opzettelijk then .misdrijf else .overtreding)
      else none := by
  have h : ∀ o, vuurwerkvoorschrift.feitsoort o = some (if o then .misdrijf else .overtreding) := by decide +kernel
  simp [art9_2_2_1a_lid1_feit, h]

end Wetgeving.WetMilieubeheer
