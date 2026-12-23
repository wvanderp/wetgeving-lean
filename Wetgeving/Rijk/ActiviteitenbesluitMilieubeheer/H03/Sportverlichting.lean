import Basis.Verwijzing
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H02.Geluid

/-!
# Activiteitenbesluit milieubeheer, art. 3, 3.147 en 3.148: verlichting bij sport in de buitenlucht

Bron: BWBR0022762, toestand 1 juli 2023 (`BWBR0022762_2023-07-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0022762/2023-12-31>

APV 4:2 lid 2 en 4:3 lid 2 stellen vrij van art. 3.148 lid 1.
-/

namespace Wetgeving.ActiviteitenbesluitMilieubeheer

/-- Art. 3.148 lid 2: dagen of dagdelen waarop lid 1 niet geldt. -/
@[artikel "3.148" 2]
inductive Sportvrijstelling where
  /-- a: bij of krachtens verordening aangewezen festiviteit (APV 4:2 lid 2). -/
  | aangewezenFestiviteit
  /-- b: andere festiviteit in de inrichting (APV 4:3 lid 2). `maximum` komt uit de verordening. -/
  | festiviteitInInrichting (volgnummer maximum : Nat)
  /-- c: door het bevoegd gezag aangewezen activiteit; `totaal`: aantal dagen op grond van dit artikel
  samen, deze meegerekend. -/
  | aangewezenActiviteit (totaal : Nat)
  deriving DecidableEq, Repr

/-- Art. 3.148 lid 2, met het maximum van twaalf per kalenderjaar onder b en c. -/
@[artikel "3.148" 2]
def art3_148_lid2_vrijgesteld : Sportvrijstelling → Bool
  | .aangewezenFestiviteit => true
  | .festiviteitInInrichting n maximum => decide (maximum ≤ 12 ∧ n ≤ maximum)
  | .aangewezenActiviteit totaal => decide (totaal ≤ 12)

/-- Feiten over de verlichting op een moment. -/
structure Sportverlichting where
  type : Option Inrichtingtype
  /-- Art. 3.147: gelegenheid voor sport in de buitenlucht met terreinverlichting. -/
  buitenlucht : Bool := true
  aan : Bool
  minuut : Nat
  sportOfOnderhoud : Bool
  vrijstelling : Option Sportvrijstelling := none
  deriving DecidableEq, Repr

/-- Art. 3.148 lid 1: de verlichting moet uit zijn tussen 23.00 en 07.00 uur, en als er geen sport
wordt beoefend en geen onderhoud plaatsvindt. -/
@[artikel "3.148" 1]
def art3_148_lid1_moetUit (minuut : Nat) (sportOfOnderhoud : Bool) : Bool :=
  decide (1380 ≤ minuut ∨ minuut < 420) || !sportOfOnderhoud

/-- Koppelpunt APV 4:2 lid 2 en 4:3 lid 2: overtreding van art. 3.148. Hoofdstuk 3 geldt voor de typen
A, B en C (art. 3). -/
@[artikel "3.148"]
def art3_148_overtreding (s : Sportverlichting) : Bool :=
  s.type.isSome && s.buitenlucht && s.aan && art3_148_lid1_moetUit s.minuut s.sportOfOnderhoud &&
    !s.vrijstelling.any art3_148_lid2_vrijgesteld

/-! ## Gevolgen -/

/-- Een training tot 22.45 uur mag met licht aan, tot 23.15 uur niet, tenzij een festiviteit is
aangewezen of gemeld. -/
example :
    let training : Sportverlichting :=
      { type := some .B, aan := true, minuut := 1365, sportOfOnderhoud := true }
    let later := { training with minuut := 1395 }
    art3_148_overtreding training = false ∧ art3_148_overtreding later = true ∧
      art3_148_overtreding { later with vrijstelling := some (.festiviteitInInrichting 3 10) } =
        false := by decide

/-- De vrijstelling van lid 2 geldt voor heel lid 1: op zo'n dag mag de verlichting ook branden zonder
dat er sport wordt beoefend. -/
theorem festiviteit_ook_zonderSport (s : Sportverlichting)
    (h : s.vrijstelling = some .aangewezenFestiviteit) : art3_148_overtreding s = false := by
  simp [art3_148_overtreding, h, art3_148_lid2_vrijgesteld]

/-- **Bevinding:** art. 3.148 geldt ook voor type C, de geluidafdeling niet. APV 4:2 en 4:3 gelden alleen
voor type A en B (APV 4:1), zodat een sportcomplex type C geen vrijstelling voor de verlichting krijgt. -/
theorem typeC_verlichting :
    art3_148_overtreding { type := some .C, aan := true, minuut := 1395, sportOfOnderhoud := true } =
      true := by decide

end Wetgeving.ActiviteitenbesluitMilieubeheer
