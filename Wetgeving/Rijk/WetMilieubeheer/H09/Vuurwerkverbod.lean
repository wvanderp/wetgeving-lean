import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Categorie

/-!
# Wet milieubeheer, art. 9.2.2.1a: het vuurwerkverbod

Bron: BWBR0003245, toestand 10 november 2026. <https://wetten.overheid.nl/BWBR0003245/2026-11-10>
Het artikel geldt sinds 1 augustus 2026 en komt uit de Wet veilige jaarwisseling.

Het verbod gaat over de categorieën F2 en F3 (art. 1.1: die van de EU-richtlijn pyrotechnische artikelen). F1 en F4
noemt het artikel niet. Voor F4 staat het verbod in art. 1.2.2 van het Vuurwerkbesluit.

Lid 3, 5 en 7 dragen de regering op regels te stellen. Die staan in het Vuurwerkbesluit: art. 1.1.2a, 2.3.2–2.3.2b en 2.3.3.
-/

namespace Wetgeving.WetMilieubeheer

open Wetgeving.Vuurwerkbesluit (Categorie)

/-- Art. 9.2.2.1a lid 1 en 2: "vuurwerk van de categorieën F2 en F3". -/
@[artikel "9.2.2.1a" 1, artikel "9.2.2.1a" 2]
def art9_2_2_1a_verbodenCategorie : Categorie → Bool
  | .f2 | .f3 => true
  | _ => false

/-- Art. 9.2.2.1a lid 4: de burgemeester kan ontheffing verlenen voor "vuurwerk van categorie F2 dat bij of krachtens
algemene maatregel van bestuur is aangewezen". -/
@[artikel "9.2.2.1a" 4]
def art9_2_2_1a_lid4_ontheffingMogelijk (c : Categorie) (aangewezen : Bool) : Bool :=
  c == .f2 && aangewezen

/-- **Art. 9.2.2.1a lid 1**: bezit en gebruik zijn verboden "voor anderen dan personen met gespecialiseerde kennis".
Een ontheffing (lid 4) helpt alleen voor vuurwerk waarvoor zij kan worden verleend. -/
@[artikel "9.2.2.1a" 1]
def art9_2_2_1a_lid1_verboden (c : Categorie) (aangewezen gespecialiseerd ontheffing : Bool) : Bool :=
  art9_2_2_1a_verbodenCategorie c && !gespecialiseerd &&
    !(ontheffing && art9_2_2_1a_lid4_ontheffingMogelijk c aangewezen)

/-- Art. 9.2.2.1a lid 6: 29, 30 en 31 december. -/
@[artikel "9.2.2.1a" 6]
def art9_2_2_1a_lid6_dag (maand dag : Nat) : Bool :=
  maand == 12 && [29, 30, 31].contains dag

/-- **Art. 9.2.2.1a lid 2 en 6**: verkoop aan anderen dan personen met gespecialiseerde kennis is verboden, behalve op de
dagen van lid 6 aan een koper met een ontheffing. Lid 6 noemt geen categorie. -/
@[artikel "9.2.2.1a" 2]
def art9_2_2_1a_lid2_verboden (c : Categorie) (koperGespecialiseerd koperOntheffing : Bool) (maand dag : Nat) : Bool :=
  art9_2_2_1a_verbodenCategorie c && !koperGespecialiseerd &&
    !(koperOntheffing && art9_2_2_1a_lid6_dag maand dag)

/-- Een gewone burger mag precies F2 en F3 niet bezitten, gebruiken of kopen, op geen enkele dag. F1 valt buiten het
verbod. -/
theorem art9_2_2_1a_burger (c : Categorie) (aangewezen : Bool) (maand dag : Nat) :
    art9_2_2_1a_lid1_verboden c aangewezen false false = (c == .f2 || c == .f3) ∧
    art9_2_2_1a_lid2_verboden c false false maand dag = (c == .f2 || c == .f3) := by
  cases c <;> simp [art9_2_2_1a_lid1_verboden, art9_2_2_1a_lid2_verboden, art9_2_2_1a_verbodenCategorie]

/-- Met een ontheffing mag alleen aangewezen vuurwerk van F2; F3 blijft altijd verboden. -/
theorem art9_2_2_1a_ontheffing (aangewezen : Bool) :
    art9_2_2_1a_lid1_verboden .f2 aangewezen false true = !aangewezen ∧
    art9_2_2_1a_lid1_verboden .f3 aangewezen false true = true := by
  cases aangewezen <;> decide

/-- **Bevinding.** Lid 6 noemt geen categorie. Op 29 december verbiedt deze wet dus niet om F3 te verkopen aan iemand met
een ontheffing, hoewel hij het niet mag bezitten (lid 1). -/
theorem art9_2_2_1a_lid6_ookF3 (aangewezen : Bool) :
    art9_2_2_1a_lid2_verboden .f3 false true 12 29 = false ∧
    art9_2_2_1a_lid1_verboden .f3 aangewezen false true = true := by
  cases aangewezen <;> decide

end Wetgeving.WetMilieubeheer
