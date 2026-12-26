import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet inkomstenbelasting 2001, art. 2.13, 5.2, 5.3, 5.5 en 5.25: box 3

Bron: BWBR0011353, toestand 21 februari 2026 (`BWBR0011353_2026-02-21_0.xml`).
<https://wetten.overheid.nl/BWBR0011353/2026-02-21>

Voor iemand zonder fiscale partner, die het hele jaar in Nederland woont en geen persoonsgebonden aftrek heeft. De vrijstellingen van
afdeling 5.2 en verder staan er niet in. Bedragen zijn in eurocent en gelden voor 2026; de wet past ze elk jaar aan. De wet zegt hier niet
hoe je afrondt; alleen de uitkomst gaat naar beneden op hele centen.
-/

namespace Wetgeving.WetInkomstenbelasting2001

/-- Bezittingen en schulden op één dag. Belastingschulden tellen niet mee (art. 5.3 lid 3 onder c), behalve erfbelasting. -/
structure Vermogen where
  /-- Art. 5.2 lid 3: spaargeld en contant geld. -/
  banktegoeden : Nat
  overigeBezittingen : Nat := 0
  schulden : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5.3 lid 3 onder f: schulden tellen alleen boven € 3.800. -/
@[artikel "5.3" 3]
def art5_3_lid3_schulden (v : Vermogen) : Nat := v.schulden - 380000

/-- Art. 5.3 lid 1: de rendementsgrondslag, bezittingen min schulden. -/
@[artikel "5.3" 1]
def art5_3_rendementsgrondslag (v : Vermogen) : Nat := v.banktegoeden + v.overigeBezittingen - art5_3_lid3_schulden v

/-- Art. 5.5: het heffingvrije vermogen is € 59.357. -/
@[artikel "5.5"]
def art5_5_heffingvrij : Nat := 5935700

/-- Art. 5.2 lid 1: de peildatum is het begin van het kalenderjaar. -/
@[artikel "5.2" 1]
def art5_2_peildatum (jaar : Nat) : Datum := ⟨jaar, 1, 1⟩

/-- Art. 5.2 lid 1: de grondslag sparen en beleggen, het deel boven het heffingvrije vermogen. -/
@[artikel "5.2" 1]
def art5_2_grondslag (v : Vermogen) : Nat := art5_3_rendementsgrondslag v - art5_5_heffingvrij

/-- Art. 5.2 lid 2: het rendement, in tienduizendsten van een cent: 1,37% van banktegoeden en 6% van andere bezittingen, min 2,70% van
schulden, en nooit onder nul. -/
@[artikel "5.2" 2]
def art5_2_lid2_rendement (v : Vermogen) : Nat :=
  137 * v.banktegoeden + 600 * v.overigeBezittingen - 270 * art5_3_lid3_schulden v

/-- Art. 5.2 en 2.13: 36% van het voordeel. Het voordeel is het rendement maal grondslag gedeeld door rendementsgrondslag. -/
@[artikel "2.13", artikel "5.2" 1]
def art2_13_belastingForfait (v : Vermogen) : Nat :=
  art5_2_lid2_rendement v * art5_2_grondslag v * 36 / (art5_3_rendementsgrondslag v * 10000 * 100)

/-- Art. 5.25 leden 1 en 2: is het werkelijke rendement lager en maakt de belastingplichtige dat aannemelijk, dan geldt dat. -/
@[artikel "5.25" 1, artikel "5.25" 2]
def art5_25_belasting (v : Vermogen) (werkelijkRendement : Option Nat) : Nat := match werkelijkRendement with
  | none => art2_13_belastingForfait v
  | some r => min (art2_13_belastingForfait v) (r * 36 / 100)

/-- De belasting in box 3 over een jaar, voor een vermogen dat door de tijd verandert. Alleen de peildatum telt. -/
@[artikel "5.2" 1]
def box3 (vermogen : Datum → Vermogen) (jaar : Nat) (werkelijkRendement : Option Nat := none) : Nat :=
  art5_25_belasting (vermogen (art5_2_peildatum jaar)) werkelijkRendement

/-- Tot en met het heffingvrije vermogen is er geen belasting. -/
theorem box3_onderVrijstelling (v : Vermogen) (r : Option Nat) (h : art5_3_rendementsgrondslag v ≤ 5935700) :
    art5_25_belasting v r = 0 := by
  have hg : art5_2_grondslag v = 0 := by simp only [art5_2_grondslag, art5_5_heffingvrij]; omega
  cases r <;> simp [art5_25_belasting, art2_13_belastingForfait, hg]

/-- Met € 100.000 op de bank, € 50.000 aan beleggingen en € 23.800 schuld is de belasting € 749,25. Van de schuld telt € 20.000 mee. -/
theorem box3_metSchulden : art2_13_belastingForfait ⟨10000000, 5000000, 2380000⟩ = 74925 := by decide

/-- Het tegenbewijs kan de belasting alleen verlagen; bij een werkelijk rendement van nul is zij nul. -/
theorem art5_25_alleenLager (v : Vermogen) (r : Nat) :
    art5_25_belasting v (some r) ≤ art5_25_belasting v none ∧ art5_25_belasting v (some 0) = 0 := by
  simp [art5_25_belasting, Nat.min_le_left]

/-- Het vermogen nadat er op dag `op` geld is bijgekomen. -/
def metBijschrijving (vermogen : Datum → Vermogen) (bedrag : Nat) (op : Datum) (d : Datum) : Vermogen :=
  if op.nr ≤ d.nr then { vermogen d with banktegoeden := (vermogen d).banktegoeden + bedrag } else vermogen d

/-- **Geld dat na 1 januari binnenkomt, telt dat jaar niet mee in box 3.** Pas de volgende peildatum neemt het mee. -/
theorem box3_naPeildatum (vermogen : Datum → Vermogen) (bedrag : Nat) (op : Datum) (jaar : Nat) (r : Option Nat)
    (h : (art5_2_peildatum jaar).nr < op.nr) : box3 (metBijschrijving vermogen bedrag op) jaar r = box3 vermogen jaar r := by
  have : ¬ op.nr ≤ (art5_2_peildatum jaar).nr := Nat.not_le.2 h
  simp [box3, metBijschrijving, this]

end Wetgeving.WetInkomstenbelasting2001
