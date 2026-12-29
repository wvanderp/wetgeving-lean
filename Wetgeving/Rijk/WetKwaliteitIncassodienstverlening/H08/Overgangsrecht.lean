import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Schuldenaar

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 8: overgangsrecht en evaluatie (art. 28–30)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>
De wet trad op 1 april 2024 in werking, behalve art. 21 (1 oktober 2024) en art. 18 (1 oktober 2026); zie Stb. 2024, 44.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-- Art. 30: de dag van inwerkingtreding van de wet, behalve art. 18 en 21. -/
@[artikel "30"]
def art30_inwerking : Dag := Datum.nr ⟨2024, 4, 1⟩

/-- Een bureau dat zich op het overgangsrecht beroept. -/
@[artikel "28" 1]
structure BestaandBureau where
  /-- Het deed dit werk al voor de wet en is er niet mee gestopt. -/
  alActiefEnOnafgebroken : Bool
  aanvraag : Option Dag := none
  /-- De dag waarop op de aanvraag is beslist. -/
  beslist : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 28 lid 1: gelden art. 4, 11 lid 1 onder a, 11 lid 2 onder a en 12 lid 2 op dag `d` nog niet? Een jaar lang, en bij een aanvraag binnen dat jaar tot de
beslissing. -/
@[artikel "28" 1]
def art28_lid1_vrijgesteld (b : BestaandBureau) (d : Dag) : Bool :=
  let eindeJaar := Kalender.jarenLater art30_inwerking 1
  b.alActiefEnOnafgebroken && (decide (d < eindeJaar) || (b.aanvraag.any (· < eindeJaar) && b.beslist.all (d < ·)))

/-- Art. 28 lid 2: kan de minister in dat jaar niet binnen dertien weken beslissen, dan noemt hij een nieuwe termijn van ten hoogste dertien weken. De uiterste dag. -/
@[artikel "28" 2]
def art28_lid2_uiterlijk (ontvangen : Dag) : Option Dag := (art5_lid3_uiterlijk ontvangen).map (· + weken 13)

/-- **De minister kon er in het overgangsjaar een half jaar over doen**: twee keer dertien weken. -/
theorem art28_lid2_halfJaar (o e : Nat) (h : art28_lid2_uiterlijk o = some e) : o + 182 ≤ e := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := art5_lid3_minstens o d hd
  have h2 : weken 13 = 91 := rfl
  show o + 182 ≤ d + weken 13
  rw [h2]
  exact Nat.add_le_add_right h1 91

/-- **Wie op tijd een aanvraag deed, mocht doorwerken tot er was beslist**, hoe lang dat ook duurde. Wie een dag te laat was, moest op 1 april 2025 stoppen. -/
theorem art28_lid1_opTijd : let b (aanvraag : Datum) : BestaandBureau := ⟨true, some aanvraag.nr, none⟩
    art28_lid1_vrijgesteld (b ⟨2025, 3, 31⟩) (Datum.nr ⟨2026, 9, 30⟩) = true ∧ art28_lid1_vrijgesteld (b ⟨2025, 4, 1⟩) (Datum.nr ⟨2025, 4, 1⟩) = false ∧
    art28_lid1_vrijgesteld (b ⟨2025, 4, 1⟩) (Datum.nr ⟨2025, 3, 31⟩) = true := by decide +kernel

/-- **Waarom art. 18 zo laat kwam**: het geldt pas "achttien maanden nadat het overgangsrecht bedoeld in artikel 28, eerste lid, van de wet is uitgewerkt" (nota van
toelichting bij Stb. 2024, 44). Dat is een jaar en achttien maanden na de rest van de wet. -/
theorem art18_achttienMaandenNaOvergang : art18_inwerking = Kalender.maandenLater (Kalender.jarenLater art30_inwerking 1) 18 := by decide +kernel

/-- **Toen art. 18 ging gelden, was het overgangsjaar al anderhalf jaar voorbij.** Alleen een bureau waarvan de aanvraag dan nog liep, kon nog zonder registratie
werken. -/
theorem art28_voorArt18 (b : BestaandBureau) (d : Nat) (hd : art18_inwerking ≤ d) (h : art28_lid1_vrijgesteld b d = true) :
    b.aanvraag.isSome = true ∧ b.beslist.all (d < ·) = true := by
  have he : ¬ d < Kalender.jarenLater art30_inwerking 1 := by
    have : Kalender.jarenLater art30_inwerking 1 ≤ art18_inwerking := by decide +kernel
    exact Nat.not_lt.mpr (Nat.le_trans this hd)
  simp only [art28_lid1_vrijgesteld, he, decide_false, Bool.false_or, Bool.and_eq_true] at h
  refine ⟨?_, h.2.2⟩
  cases ha : b.aanvraag with
  | none => simp [ha] at h
  | some a => rfl

/-- **Bevinding: art. 18 kent het overgangsrecht niet.** Art. 28 noemt art. 18 niet. Een bestaand bureau dat op zijn beslissing wacht, mag doorwerken, maar is "niet
geregistreerd", zodat de schuldenaar het niet hoeft te betalen. -/
theorem art28_nietVoorArt18 : let d := Datum.nr ⟨2026, 10, 1⟩
    art28_lid1_vrijgesteld ⟨true, some (Datum.nr ⟨2025, 3, 1⟩), none⟩ d = true ∧ art18_lid1_moetAanHemBetalen { verrichter := {}, begin := d } = false := by
  decide +kernel

/-- Art. 29: uiterlijk vijf jaar na de inwerkingtreding krijgt het parlement een verslag. -/
@[artikel "29"]
def art29_verslagUiterlijk : Dag := Kalender.jarenLater art30_inwerking 5

/-- **De evaluatie heeft voor art. 18 maar tweeënhalf jaar praktijk.** Het verslag moet er uiterlijk op 1 april 2029 zijn. -/
theorem art29_art18 : art29_verslagUiterlijk = Datum.nr ⟨2029, 4, 1⟩ ∧ art29_verslagUiterlijk = Kalender.maandenLater art18_inwerking 30 := by decide +kernel

end Wetgeving.WetKwaliteitIncassodienstverlening
