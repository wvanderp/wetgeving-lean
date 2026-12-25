import Wetgeving.Rijk.Scheepvaartverkeerswet.H01.Begrippen

/-!
# Scheepvaartverkeerswet, art. 27: varen na het drinken

Bron: BWBR0004364, toestand 4 juni 2026. <https://wetten.overheid.nl/BWBR0004364/2026-06-04>

Uitgewerkt voor wie vaart of stuurt. De loods en lid 3 (een ander laten sturen) ontbreken. De straf staat in art. 31 lid 2.
-/

namespace Wetgeving.Scheepvaartverkeerswet

/-- Hoe een schip vooruitkomt. -/
@[artikel "27" 6]
inductive Voortbeweging where
  /-- Uitsluitend door spierkracht: roeien, peddelen. -/
  | spierkracht
  /-- Uitsluitend door zeilen. -/
  | zeilen
  /-- Met een motor; de hoogste snelheid in kilometer per uur. -/
  | motor (maxKmh : Nat)
  deriving DecidableEq, Repr

/-- Iemand die een schip voert of stuurt. -/
@[artikel "27"]
structure Art27_Vaart where
  water : Water
  /-- Lid 5: niet voor anker of gemeerd. -/
  varend : Bool := true
  lengteCm : Nat
  voortbeweging : Voortbeweging
  /-- Microgram alcohol per liter uitgeademde lucht. -/
  adem : Option Nat := none
  /-- Honderdsten milligram alcohol per milliliter bloed. -/
  bloed : Option Nat := none
  /-- Lid 1 (open norm): niet in staat naar behoren te varen. -/
  nietInStaat : Bool := false
  /-- Lid 4: belemmert het verkeer of dreigt dat te doen. -/
  belemmertVerkeer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 27 lid 6: een klein schip. -/
@[artikel "27" 6]
def art27_lid6_klein (v : Art27_Vaart) : Bool :=
  match v.voortbeweging with
  | .spierkracht => decide (v.lengteCm < 2000)
  | .zeilen => decide (v.lengteCm < 500)
  | .motor kmh => decide (v.lengteCm < 500) && decide (kmh ≤ 6)

/-- Art. 27 lid 1 en 2: te veel gedronken om te varen. -/
@[artikel "27" 1, artikel "27" 2]
def art27_onderInvloed (v : Art27_Vaart) : Bool :=
  v.nietInStaat || v.adem.any (fun a => decide (220 < a)) || v.bloed.any fun a => decide (50 < a)

/-- Hoe lid 4 zich tot lid 1 en 2 verhoudt. -/
@[artikel "27" 4]
inductive Art27_Lezing where
  /-- Lid 4 is de bijzondere regel voor een klein schip: alleen verboden als het verkeer last heeft. Dit volgen wij, want anders voegt lid 4
  niets toe. -/
  | bijzonder
  /-- Lid 1 en 2 noemen elk "varend schip" en gelden dus ook voor een klein schip. -/
  | letterlijk
  deriving DecidableEq, Repr

/-- Art. 27 lid 1, 2, 4 en 5. -/
@[artikel "27" 1, artikel "27" 2, artikel "27" 4, artikel "27" 5]
def art27_verboden (v : Art27_Vaart) (l : Art27_Lezing := .bijzonder) : Bool :=
  art1_lid1_d_scheepvaartweg v.water && v.varend && art27_onderInvloed v &&
    (l == .letterlijk || !art27_lid6_klein v || v.belemmertVerkeer)

/-- **Lid 4 werkt alleen als bijzondere regel.** Letterlijk gelezen maakt het voor geen enkel schip uit of het verkeer wordt belemmerd. -/
theorem art27_lid4_zinloos (v : Art27_Vaart) (b : Bool) :
    art27_verboden { v with belemmertVerkeer := b } .letterlijk = art27_verboden v .letterlijk := by
  simp [art27_verboden, art27_onderInvloed]

/-- Drinken aan boord van een aangemeerde boot verbiedt art. 27 niet. -/
theorem art27_aangemeerd (v : Art27_Vaart) (l : Art27_Lezing) (h : v.varend = false) : art27_verboden v l = false := by
  simp [art27_verboden, h]

/-- Een sloep van zes meter met een motor is geen klein schip: vanaf 221 microgram mag je er niet mee varen. In een kano geldt dat
alleen als je anderen hindert. -/
theorem art27_sloepEnKano (a : Nat) (w : Water) (h : art1_lid1_d_scheepvaartweg w = true) (hinder : Bool) :
    art27_verboden { water := w, lengteCm := 600, voortbeweging := .motor 10, adem := some a, belemmertVerkeer := hinder } =
      decide (220 < a) ∧
    art27_verboden { water := w, lengteCm := 450, voortbeweging := .spierkracht, adem := some a, belemmertVerkeer := hinder } =
      (decide (220 < a) && hinder) := by
  simp [art27_verboden, h, art27_onderInvloed, art27_lid6_klein, show (Art27_Lezing.bijzonder == .letterlijk) = false by decide]

end Wetgeving.Scheepvaartverkeerswet
