import Wetgeving.Rijk.BesluitVergoedingIncassokosten.Samenhang.BurgerlijkWetboek
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Samenhang: het besluit en het verzuim van art. 6:81–6:87 BW

Art. 6:96 lid 6 BW eist een aanmaning "na het intreden van het verzuim, bedoeld in artikel 81". Art. 1 van het besluit noemt de verbintenis die volgens art. 6:87 BW is omgezet.
-/

namespace Wetgeving.BesluitVergoedingIncassokosten

open BurgerlijkWetboek

/-- Een veertiendagenbrief; of hij na het intreden van het verzuim komt, volgt uit art. 6:81. -/
def veertiendagenbrief (t : Tekortkoming) (op : Dag) (termijn : Nat := 14) : Aanmaning := ⟨op, t.inVerzuim op, true, termijn⟩

/-- **Een veertiendagenbrief vóór of op de vervaldag kost de consument niets**, ook niet als hij daarna nooit betaalt. De schuldeiser moet na de vervaldag opnieuw schrijven. -/
theorem brief_teVroeg (t : Tekortkoming) (op d : Dag) (h r : Bool) (b : Option Nat) (s n : Nat) (hv : t.inVerzuim op = false) :
    incassokosten true h (t.inVerzuim d) r (some (veertiendagenbrief t op n)) t.nagekomen b s d = 0 := by
  simp [incassokosten, art6_96_kostenVerschuldigd, Aanmaning.voldoet, veertiendagenbrief, hv]

/-- **Van factuur tot incassokosten.** Vervaldag 1 oktober 2026, brief op 2 oktober, € 50. Tot en met 16 oktober betaalt de consument geen kosten, op 17 oktober € 40. Dezelfde brief op de vervaldag zelf levert nooit iets op. -/
theorem factuur_tijdlijn : let v := Datum.nr ⟨2026, 10, 1⟩
    let t : Tekortkoming := { opeisbaar := v, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn v] }
    let kosten (op d : Dag) := incassokosten true false (t.inVerzuim d) true (some (veertiendagenbrief t op)) none none 5000 d
    kosten (v + 1) (Datum.nr ⟨2026, 10, 16⟩) = 0 ∧ kosten (v + 1) (Datum.nr ⟨2026, 10, 17⟩) = 4000 ∧ kosten v (Datum.nr ⟨2026, 12, 29⟩) = 0 := by decide +kernel

/-- Art. 1: waarvoor de vordering dient nadat de schuldeiser een mededeling van art. 6:87 BW deed. -/
@[artikel "1"]
def verbintenisNaMededeling (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (ondergeschikt : Bool) (d : Dag) : Verbintenis :=
  if t.omgezet v b ondergeschikt d then .vervangendeSchade else .overeenkomst

/-- **Omzetten in schadevergoeding verandert niets aan het tarief**: het besluit blijft gelden. Gewone schadevergoeding, zonder omzetting of vaststelling, valt er wel buiten. -/
theorem omzetting_blijftGelden (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (o : Bool) (d : Dag) :
    art1_vanToepassing (verbintenisNaMededeling t v b o d) = true ∧ art1_vanToepassing .schade = false := by
  refine ⟨?_, rfl⟩
  unfold verbintenisNaMededeling
  split <;> rfl

end Wetgeving.BesluitVergoedingIncassokosten
