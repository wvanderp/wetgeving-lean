import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.Grondwet.H03.Werkwijze

/-!
# Grondwet, art. 24–31: de troonopvolging

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Een persoon heeft een **pad** vanaf de stamvader: `[1, 2]` is het tweede kind van het eerste kind. De stamvader is Koning
Willem I (art. 24) of een benoemde Koning (art. 31). Het pad bepaalt alles waar art. 25 om vraagt:

* wie van wie afstamt (een pad dat met een ander pad begint);
* de voorrang van "het oudste kind [...], met plaatsvervulling volgens dezelfde regel": de volgorde van een woordenboek
  (`voor`);
* de graad van bloedverwantschap (`graad`): het aantal stappen omhoog en omlaag langs de gemeenschappelijke voorouder.

`opvolgingslijst` geeft alle personen die kunnen opvolgen, in volgorde. `familie2024` is de koninklijke familie op de
peildatum.
-/

namespace Wetgeving.Grondwet

/-! ## Verwantschap -/

/-- De plaats in de stamboom: per generatie het volgnummer van het kind, oudste eerst. -/
abbrev Pad := List Nat

/-- Stamt `p` af van `v`? Niemand stamt van zichzelf af. -/
def stamtAf : (v p : Pad) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: v, y :: p => x == y && stamtAf v p

/-- Zit `v` zelf of een afstammeling van `v` op pad `p`? -/
def inTak (v p : Pad) : Bool := v == p || stamtAf v p

/-- Lengte van het gemeenschappelijke begin van twee paden: de generatie van de laatste gemeenschappelijke voorouder. -/
def gemeen : Pad → Pad → Nat
  | x :: a, y :: b => if x = y then gemeen a b + 1 else 0
  | _, _ => 0

/-- De graad van bloedverwantschap. -/
def graad (a b : Pad) : Nat := a.length + b.length - 2 * gemeen a b

theorem gemeen_le (a b : Pad) : gemeen a b ≤ a.length ∧ gemeen a b ≤ b.length := by
  induction a generalizing b with
  | nil => simp [gemeen]
  | cons x a ih =>
    cases b with
    | nil => simp [gemeen]
    | cons y b => simp only [gemeen, List.length_cons]; have := ih b; split <;> omega

/-- De verwantschap van art. 1:3 van het Burgerlijk Wetboek: van `a` omhoog naar de laatste gemeenschappelijke voorouder en omlaag naar `b`. -/
def verwantschap (a b : Pad) : BurgerlijkWetboek.Verwantschap := ⟨a.length - gemeen a b, b.length - gemeen a b⟩

/-- **De graad van art. 25 is die van het Burgerlijk Wetboek.** De Grondwet legt "graad" zelf niet uit. -/
theorem graad_alsBW (a b : Pad) : graad a b = (verwantschap a b).graad := by
  have := gemeen_le a b
  simp only [graad, verwantschap, BurgerlijkWetboek.Verwantschap.graad]; omega

theorem gemeen_append (v a b : Pad) : gemeen (v ++ a) (v ++ b) = v.length + gemeen a b := by
  induction v with
  | nil => simp
  | cons x v ih => simp [gemeen, ih]; omega

/-- De graad hangt alleen af van wat na de gemeenschappelijke voorouder komt. -/
theorem graad_append (v a b : Pad) : graad (v ++ a) (v ++ b) = graad a b := by
  simp only [graad, gemeen_append, List.length_append]; omega

theorem stamtAf_append (v a b : Pad) : stamtAf (v ++ a) (v ++ b) = stamtAf a b := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [stamtAf, ih]

/-! ## Voorrang: het oudste kind, met plaatsvervulling -/

/-- Gaat pad `a` voor pad `b` (of zijn zij gelijk)? Een ouder gaat voor zijn kinderen, en de hele tak van een ouder kind gaat
voor de tak van een jonger kind. -/
@[artikel "25"]
def voor : Pad → Pad → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: a, y :: b => decide (x < y) || (x == y && voor a b)

theorem voor_refl (a : Pad) : voor a a = true := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [voor, ih]

theorem voor_totaal (a b : Pad) : voor a b = true ∨ voor b a = true := by
  induction a generalizing b with
  | nil => exact .inl rfl
  | cons x a ih =>
    cases b with
    | nil => exact .inr rfl
    | cons y b =>
      simp only [voor, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rcases Nat.lt_trichotomy x y with h | h | h
      · exact .inl (.inl h)
      · rcases ih b with hb | hb
        · exact .inl (.inr ⟨h, hb⟩)
        · exact .inr (.inr ⟨h.symm, hb⟩)
      · exact .inr (.inl h)

theorem voor_trans (a b c : Pad) (hab : voor a b = true) (hbc : voor b c = true) : voor a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => cases hab
    | cons y b =>
      cases c with
      | nil => cases hbc
      | cons z c =>
        simp only [voor, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
        rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inr ⟨by omega, ih b c h1' h2'⟩

/-- Plaatsvervulling (art. 25): elke afstammeling van een ouder kind, hoe ver ook, gaat voor elk jonger kind en diens
afstammelingen. -/
@[artikel "25"]
theorem art25_plaatsvervulling (ouder : Pad) (oudste jongere : Nat) (h : oudste < jongere) (r s : Pad) :
    voor (ouder ++ oudste :: r) (ouder ++ jongere :: s) = true := by
  induction ouder with
  | nil => simp [voor, h]
  | cons x o ih => simp [voor, ih]

/-! ## De personen -/

/-- Hoe het met iemand staat op het moment dat het koningschap overgaat. -/
@[artikel "26"]
inductive Levensstatus where
  | leeft
  | overleden
  /-- Een kind waarvan een vrouw dan zwanger is. -/
  | ongeboren
  /-- Dat kind is dood ter wereld gekomen. -/
  | doodGeboren
  deriving DecidableEq, Repr

/-- Art. 26: het ongeboren kind "wordt voor de erfopvolging als reeds geboren aangemerkt. Komt het dood ter wereld, dan wordt
het geacht nooit te hebben bestaan." -/
@[artikel "26"]
def art26_teltMee : Levensstatus → Bool
  | .leeft | .ongeboren => true
  | .overleden | .doodGeboren => false

/-- Een lid van de familie. -/
@[artikel "25", artikel "27", artikel "28", artikel "29"]
structure Telg where
  naam : String
  pad : Pad
  status : Levensstatus := .leeft
  /-- Een wettige nakomeling van zijn ouder. -/
  wettig : Bool := true
  /-- Heeft als Koning afstand gedaan (art. 27 en 28 lid 1). -/
  afstandGedaan : Bool := false
  /-- Uit een ouder geboren na diens afstand (art. 27, tweede zin). -/
  geborenNaAfstand : Bool := false
  /-- Trouwde als mogelijke opvolger zonder toestemming bij de wet (art. 28 lid 2). -/
  huwelijkZonderToestemming : Bool := false
  /-- Geboren uit een huwelijk als bedoeld in art. 28 lid 2. -/
  uitZodanigHuwelijk : Bool := false
  /-- Bij een wet van de erfopvolging uitgesloten (art. 29). -/
  uitgeslotenBijWet : Bool := false
  deriving DecidableEq, Repr

/-- Sluit de hele tak af: de persoon en al zijn nakomelingen. Art. 25 noemt alleen wettige nakomelingen, art. 27 sluit na de
afstand geboren kinderen "en hun nakomelingen" uit en art. 28 lid 2 de uit het huwelijk geboren kinderen "en hun
nakomelingen". -/
@[artikel "25", artikel "27", artikel "28" 2]
def Telg.takUitgesloten (t : Telg) : Bool := !t.wettig || t.geborenNaAfstand || t.uitZodanigHuwelijk

/-- Sluit alleen de persoon zelf uit. Bij art. 28 lid 2 blijven kinderen uit een eerder huwelijk dus opvolger.

Interpretatiekeuzes:
* **Art. 29** sluit "een of meer personen" uit, en noemt hun nakomelingen niet, anders dan art. 27 en 28. Hier werkt de wet
  dus alleen tegen de genoemde persoon. De andere lezing: wie is uitgesloten, kan ook niet worden vervangen.
* **Afstand.** Geen bepaling zegt met zoveel woorden dat wie afstand deed, niet kan terugkeren; zie
  `art25_terugkeerNaAfstand`. Hier is dat wel aangenomen. -/
@[artikel "27", artikel "28" 2, artikel "29" 1]
def Telg.zelfUitgesloten (t : Telg) : Bool := t.afstandGedaan || t.huwelijkZonderToestemming || t.uitgeslotenBijWet

/-- Zit geen voorouder in de familie, en ook de persoon zelf niet, in een afgesloten tak? -/
def takVrij (familie : List Telg) (p : Pad) : Bool := familie.all fun a => !(a.takUitgesloten && inTak a.pad p)

/-- Kan deze persoon opvolgen, afgezien van zijn verwantschap met de Koning? -/
def kanOpvolgen (familie : List Telg) (t : Telg) : Bool :=
  art26_teltMee t.status && !t.zelfUitgesloten && takVrij familie t.pad

/-! ## Art. 25: de drie lijnen en de derde graad -/

/-- Art. 25: eerst de eigen nakomelingen, dan die van de ouder, dan die van de grootouder. -/
@[artikel "25"]
inductive Lijn where
  | eigen | vanOuder | vanGrootouder
  deriving DecidableEq, Repr

/-- Art. 25: in welke lijn staat `p` ten opzichte van de Koning op pad `k`? "in de lijn van erfopvolging" is het pad vanaf de
stamvader; diens eigen ouders horen er niet bij. De grens "niet verder bestaand dan in de derde graad" staat in de zin over
ouder en grootouder en geldt niet voor eigen nakomelingen. -/
@[artikel "25"]
def art25_lijn (k p : Pad) : Option Lijn :=
  if stamtAf k p then some .eigen
  else if p = k then none
  else if k ≠ [] ∧ stamtAf k.dropLast p ∧ graad k p ≤ 3 then some .vanOuder
  else if 2 ≤ k.length ∧ stamtAf k.dropLast.dropLast p ∧ graad k p ≤ 3 then some .vanGrootouder
  else none

/-- Broers en zusters van de Koning zijn van de tweede graad, hun kinderen van de derde. Hun kleinkinderen vallen af. -/
theorem art25_lijn_vanOuder (ouder r : Pad) (koning ander : Nat) (h : koning ≠ ander) :
    art25_lijn (ouder ++ [koning]) (ouder ++ ander :: r) = some .vanOuder ↔ r.length ≤ 1 := by
  have h1 : stamtAf (ouder ++ [koning]) (ouder ++ ander :: r) = false := by
    rw [stamtAf_append]; simp [stamtAf, h]
  have h2 : ouder ++ ander :: r ≠ ouder ++ [koning] := by
    intro he
    have := List.append_cancel_left he
    simp at this; exact h this.1.symm
  have h3 : stamtAf ouder (ouder ++ ander :: r) = true := by
    have := stamtAf_append ouder [] (ander :: r)
    simpa [stamtAf] using this
  have h4 : graad (ouder ++ [koning]) (ouder ++ ander :: r) = r.length + 2 := by
    rw [graad_append]; simp [graad, gemeen, h]; omega
  simp only [art25_lijn, h1, h2, List.dropLast_concat, h3, h4]
  by_cases hr : r.length ≤ 1
  · simp [hr]
  · have : ¬ r.length + 2 ≤ 3 := by omega
    simp only [this, hr, iff_false]
    simp

/-- Een oom of tante van de Koning is van de derde graad. Neven en nichten langs die kant vallen af. -/
theorem art25_lijn_vanGrootouder (grootouder r : Pad) (ouder koning ander : Nat) (h : ouder ≠ ander) :
    art25_lijn (grootouder ++ [ouder, koning]) (grootouder ++ ander :: r) = some .vanGrootouder ↔ r = [] := by
  have e : grootouder ++ [ouder, koning] = (grootouder ++ [ouder]) ++ [koning] := by simp
  have h1 : stamtAf (grootouder ++ [ouder, koning]) (grootouder ++ ander :: r) = false := by
    rw [stamtAf_append]; simp [stamtAf, h]
  have h2 : grootouder ++ ander :: r ≠ grootouder ++ [ouder, koning] := by
    intro he
    have := List.append_cancel_left he
    simp at this; exact h this.1.symm
  have h3 : stamtAf (grootouder ++ [ouder]) (grootouder ++ ander :: r) = false := by
    rw [stamtAf_append]; simp [stamtAf, h]
  have h4 : stamtAf grootouder (grootouder ++ ander :: r) = true := by
    have := stamtAf_append grootouder [] (ander :: r)
    simpa [stamtAf] using this
  have h5 : graad (grootouder ++ [ouder, koning]) (grootouder ++ ander :: r) = r.length + 3 := by
    rw [graad_append]; simp [graad, gemeen, h]; omega
  have d1 : (grootouder ++ [ouder, koning]).dropLast = grootouder ++ [ouder] := by rw [e, List.dropLast_concat]
  have h6 : 2 ≤ (grootouder ++ [ouder, koning]).length := by simp
  simp only [art25_lijn, h1, h2, d1, h3, List.dropLast_concat, h4, h5, h6]
  cases r <;> simp

/-! ## De volgorde van opvolging -/

/-- Voeg een persoon in op zijn plaats. -/
def invoegen (t : Telg) : List Telg → List Telg
  | [] => [t]
  | u :: us => if voor t.pad u.pad then t :: u :: us else u :: invoegen t us

/-- Zet personen op volgorde van voorrang. -/
def opVoorrang : List Telg → List Telg
  | [] => []
  | t :: ts => invoegen t (opVoorrang ts)

theorem mem_invoegen (t u : Telg) (l : List Telg) : u ∈ invoegen t l ↔ u = t ∨ u ∈ l := by
  induction l with
  | nil => simp [invoegen]
  | cons v l ih =>
    unfold invoegen
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

theorem mem_opVoorrang (u : Telg) (l : List Telg) : u ∈ opVoorrang l ↔ u ∈ l := by
  induction l with
  | nil => simp [opVoorrang]
  | cons t l ih => simp [opVoorrang, mem_invoegen, ih]

theorem invoegen_geordend (t : Telg) (l : List Telg) (h : l.Pairwise fun a b => voor a.pad b.pad = true) :
    (invoegen t l).Pairwise fun a b => voor a.pad b.pad = true := by
  induction l with
  | nil => simp [invoegen]
  | cons v l ih =>
    rw [List.pairwise_cons] at h
    unfold invoegen
    split
    · rename_i hv
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hv
      · exact voor_trans _ _ _ hv (h.1 a ha)
    · rename_i hv
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, ih h.2⟩
      rcases (mem_invoegen t a l).1 ha with rfl | ha
      · exact (voor_totaal v.pad a.pad).resolve_right hv
      · exact h.1 a ha

theorem opVoorrang_geordend (l : List Telg) : (opVoorrang l).Pairwise fun a b => voor a.pad b.pad = true := by
  induction l with
  | nil => simp [opVoorrang]
  | cons t l ih => exact invoegen_geordend t _ ih

/-- De mogelijke opvolgers in één lijn, op volgorde. -/
def opvolgersInLijn (familie : List Telg) (k : Pad) (l : Lijn) : List Telg :=
  opVoorrang (familie.filter fun t => kanOpvolgen familie t && decide (art25_lijn k t.pad = some l))

/-- Art. 25: allen die de Koning op pad `k` kunnen opvolgen, in volgorde. Art. 27: na afstand geldt dezelfde volgorde. -/
@[artikel "25", artikel "27"]
def opvolgingslijst (familie : List Telg) (k : Pad) : List Telg :=
  opvolgersInLijn familie k .eigen ++ (opvolgersInLijn familie k .vanOuder ++ opvolgersInLijn familie k .vanGrootouder)

/-- Art. 25: wie het koningschap krijgt; `none` als een opvolger ontbreekt. -/
@[artikel "24", artikel "25"]
def opvolger (familie : List Telg) (k : Pad) : Option Telg := (opvolgingslijst familie k).head?

theorem mem_opvolgingslijst (f : List Telg) (k : Pad) (t : Telg) :
    t ∈ opvolgingslijst f k ↔ t ∈ f ∧ kanOpvolgen f t = true ∧ (art25_lijn k t.pad).isSome = true := by
  simp only [opvolgingslijst, opvolgersInLijn, List.mem_append, mem_opVoorrang, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, h2, by simp [h3]⟩
  · rintro ⟨h1, h2, h3⟩
    cases hl : art25_lijn k t.pad with
    | none => simp [hl] at h3
    | some l => cases l <;> simp [h1, h2]

/-- Art. 25: is er een nakomeling van de Koning die kan opvolgen, dan volgt een nakomeling hem op, en wel degene die voor alle
andere nakomelingen gaat. Broers, zusters en verdere familie komen dan niet in beeld. -/
theorem art25_eigenNakomelingEerst (f : List Telg) (k : Pad) (t : Telg) (ht : t ∈ f) (hk : kanOpvolgen f t = true)
    (hs : stamtAf k t.pad = true) :
    ∃ u, opvolger f k = some u ∧ stamtAf k u.pad = true ∧
      ∀ w ∈ f, kanOpvolgen f w = true → stamtAf k w.pad = true → voor u.pad w.pad = true := by
  have lijn : ∀ p, stamtAf k p = true → art25_lijn k p = some .eigen := fun p h => by simp [art25_lijn, h]
  have terug : ∀ p, art25_lijn k p = some .eigen → stamtAf k p = true := by
    intro p h
    unfold art25_lijn at h
    split at h
    · assumption
    · repeat' split at h
      all_goals cases h
  have mem : ∀ w, w ∈ opvolgersInLijn f k .eigen ↔ w ∈ f ∧ kanOpvolgen f w = true ∧ stamtAf k w.pad = true := by
    intro w
    simp only [opvolgersInLijn, mem_opVoorrang, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, terug _ c⟩, fun ⟨a, b, c⟩ => ⟨a, b, lijn _ c⟩⟩
  have geordend := opVoorrang_geordend (f.filter fun t => kanOpvolgen f t && decide (art25_lijn k t.pad = some .eigen))
  have hm := (mem t).2 ⟨ht, hk, hs⟩
  cases hl : opvolgersInLijn f k .eigen with
  | nil => simp [hl] at hm
  | cons u us =>
    refine ⟨u, by simp [opvolger, opvolgingslijst, hl], ((mem u).1 (by simp [hl])).2.2, fun w h1 h2 h3 => ?_⟩
    have hw := (mem w).2 ⟨h1, h2, h3⟩
    rw [hl] at hw
    change (opvolgersInLijn f k .eigen).Pairwise _ at geordend
    rw [hl, List.pairwise_cons] at geordend
    rcases List.mem_cons.1 hw with rfl | hw
    · exact voor_refl _
    · exact geordend.1 w hw

/-- Art. 26: een dood geboren kind wordt "geacht nooit te hebben bestaan": met en zonder dat kind is de volgorde gelijk. -/
theorem art26_doodGeboren (f g : List Telg) (t : Telg) (k : Pad) (h : t.status = .doodGeboren)
    (hw : t.takUitgesloten = false) : opvolgingslijst (f ++ t :: g) k = opvolgingslijst (f ++ g) k := by
  have hv : ∀ p, takVrij (f ++ t :: g) p = takVrij (f ++ g) p := by
    intro p; simp [takVrij, List.all_append, hw]
  have ht : kanOpvolgen (f ++ t :: g) t = false := by simp [kanOpvolgen, h, art26_teltMee]
  have hl : ∀ l, opvolgersInLijn (f ++ t :: g) k l = opvolgersInLijn (f ++ g) k l := by
    intro l
    unfold opvolgersInLijn
    rw [List.filter_append, List.filter_cons]
    simp only [ht, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [← List.filter_append]
    simp only [kanOpvolgen, hv]
  simp only [opvolgingslijst, hl]

/-! ## Art. 28: huwelijk zonder toestemming -/

/-- Art. 28 lid 1 en 2: een huwelijk "buiten bij de wet verleende toestemming". De Koning doet daardoor afstand; een mogelijke
opvolger is van de erfopvolging uitgesloten. -/
@[artikel "28" 1, artikel "28" 2]
def art28_huwelijk (isKoning toestemmingBijWet : Bool) (t : Telg) : Telg :=
  if toestemmingBijWet then t
  else if isKoning then { t with afstandGedaan := true }
  else { t with huwelijkZonderToestemming := true }

/-- Wie zonder toestemming trouwt, staat in geen enkele opvolgingslijst meer. -/
theorem art28_uitgesloten (f : List Telg) (k : Pad) (isKoning : Bool) (t : Telg) :
    art28_huwelijk isKoning false t ∉ opvolgingslijst f k := by
  rw [mem_opvolgingslijst]
  rintro ⟨_, h, _⟩
  cases isKoning <;> simp [art28_huwelijk, kanOpvolgen, Telg.zelfUitgesloten] at h

/-- Art. 28 lid 3: over een voorstel tot toestemming beslist de verenigde vergadering, met gewone meerderheid. -/
@[artikel "28" 3]
def art28_lid3_toestemming (tweedeKamer eersteKamer : Stemming) : Bool :=
  art67_lid2_aangenomen (verenigd tweedeKamer eersteKamer)

/-! ## Art. 29 en 30: uitsluiting en benoeming bij wet -/

/-- Een wetsvoorstel dat alleen "door of vanwege de Koning" kan worden ingediend en waarover de verenigde vergadering beslist
met twee derden. -/
@[artikel "29", artikel "30"]
structure Troonvoorstel where
  doorOfVanwegeKoning : Bool
  tweedeKamer : Stemming
  eersteKamer : Stemming
  deriving DecidableEq, Repr

/-- De gedeelde eisen van art. 29 lid 2 en art. 30 lid 1 en 2. -/
def Troonvoorstel.tweederdeVerenigd (v : Troonvoorstel) : Bool := tweederde (verenigd v.tweedeKamer v.eersteKamer)

/-- Art. 29: uitsluiting "wanneer uitzonderlijke omstandigheden daartoe nopen" (open norm). -/
@[artikel "29" 1, artikel "29" 2]
def art29_uitsluiting (uitzonderlijkeOmstandigheden : Bool) (v : Troonvoorstel) : Bool :=
  uitzonderlijkeOmstandigheden && v.doorOfVanwegeKoning && v.tweederdeVerenigd

/-- Art. 30 lid 1: benoeming van een opvolger bij een wet, als te voorzien is dat een opvolger zal ontbreken. Na de indiening
worden de kamers ontbonden en beslissen de nieuwe kamers. -/
@[artikel "30" 1]
def art30_lid1_benoeming (vooruitzichtDatOpvolgerOntbreekt nieuweKamers : Bool) (v : Troonvoorstel) : Bool :=
  vooruitzichtDatOpvolgerOntbreekt && v.doorOfVanwegeKoning && nieuweKamers && v.tweederdeVerenigd

/-- Art. 30 lid 2: ontbreekt bij overlijden of afstand een opvolger, dan komen de nieuwe kamers "binnen vier maanden" bijeen en
benoemen zij een Koning. Hier is geen voorstel van de Koning nodig: er is geen Koning. -/
@[artikel "30" 2]
def art30_lid2_benoeming (familie : List Telg) (k : Pad) (overlijdenOfAfstand samenkomst : Dag)
    (tweedeKamer eersteKamer : Stemming) : Bool :=
  (opvolger familie k).isNone && decide (samenkomst ≤ Kalender.maandenLater overlijdenOfAfstand 4) &&
    tweederde (verenigd tweedeKamer eersteKamer)

/-- Zolang iemand volgens art. 25 kan opvolgen, kunnen de Staten-Generaal geen andere Koning benoemen. -/
theorem art30_lid2_alleenZonderOpvolger (f : List Telg) (k : Pad) (d s : Dag) (a b : Stemming) (t : Telg)
    (h : t ∈ opvolgingslijst f k) : art30_lid2_benoeming f k d s a b = false := by
  have : (opvolger f k).isNone = false := by
    cases hl : opvolgingslijst f k with
    | nil => simp [hl] at h
    | cons u us => simp [opvolger, hl]
  simp [art30_lid2_benoeming, this]

/-! ## Art. 31: opvolging van een benoemde Koning -/

/-- Art. 31 lid 1: "Een benoemde Koning kan krachtens erfopvolging alleen worden opgevolgd door zijn wettige nakomelingen."
Hij is de nieuwe stamvader: zijn pad is leeg. Dan bestaan er geen lijnen van ouder en grootouder. -/
@[artikel "31" 1]
theorem art31_lid1_alleenNakomelingen (f : List Telg) (t : Telg) (h : t ∈ opvolgingslijst f []) :
    stamtAf [] t.pad = true := by
  obtain ⟨_, _, h⟩ := (mem_opvolgingslijst f [] t).1 h
  unfold art25_lijn at h
  split at h
  · assumption
  · simp at h

/-- Art. 31 lid 2: hetzelfde geldt voor een benoemde opvolger "zolang deze nog geen Koning is". Sterft hij vóór de troonswisseling,
dan volgt een van zijn nakomelingen, gerekend vanaf hem als stamvader. -/
@[artikel "31" 2]
def art31_lid2_opvolger (benoemde : Telg) (nakomelingen : List Telg) : Option Telg :=
  if art26_teltMee benoemde.status && !benoemde.zelfUitgesloten then some benoemde else opvolger nakomelingen []

/-! ## De koninklijke familie op de peildatum

De feiten (verwantschap, huwelijken zonder toestemming, overlijden) zijn algemeen bekend; de volgorde is vergeleken met
<https://en.wikipedia.org/wiki/Succession_to_the_Dutch_throne>. -/

/-- Van Willem I (art. 24) via Willem II, Willem III en Wilhelmina naar Koningin Juliana. Wilhelmina was het vierde kind van
Willem III. -/
def padJuliana : Pad := [1, 1, 4, 1]

/-- De familie voor zover die voor de opvolging van de huidige Koning van belang is. -/
def familie2024 : List Telg :=
  let beatrix := padJuliana ++ [1]
  let wa := beatrix ++ [1]
  [ { naam := "Beatrix", pad := beatrix, afstandGedaan := true },
    { naam := "Willem-Alexander", pad := wa },
    { naam := "Amalia", pad := wa ++ [1] },
    { naam := "Alexia", pad := wa ++ [2] },
    { naam := "Ariane", pad := wa ++ [3] },
    { naam := "Friso", pad := beatrix ++ [2], status := .overleden, huwelijkZonderToestemming := true },
    { naam := "Luana", pad := beatrix ++ [2, 1], uitZodanigHuwelijk := true },
    { naam := "Zaria", pad := beatrix ++ [2, 2], uitZodanigHuwelijk := true },
    { naam := "Constantijn", pad := beatrix ++ [3] },
    { naam := "Eloise", pad := beatrix ++ [3, 1] },
    { naam := "Claus-Casimir", pad := beatrix ++ [3, 2] },
    { naam := "Leonore", pad := beatrix ++ [3, 3] },
    { naam := "Irene", pad := padJuliana ++ [2], huwelijkZonderToestemming := true },
    { naam := "Margriet", pad := padJuliana ++ [3] },
    { naam := "Maurits", pad := padJuliana ++ [3, 1] },
    { naam := "Christina", pad := padJuliana ++ [4], status := .overleden, huwelijkZonderToestemming := true } ]

/-- De opvolgers van Koning Willem-Alexander: acht personen. Maurits is van de vierde graad en valt af. -/
theorem opvolgers_WillemAlexander :
    (opvolgingslijst familie2024 (padJuliana ++ [1, 1])).map (·.naam) =
      ["Amalia", "Alexia", "Ariane", "Constantijn", "Eloise", "Claus-Casimir", "Leonore", "Margriet"] := by decide

/-- Wordt Amalia Koningin na het overlijden van haar vader, dan verschuift de derde graad: Constantijn blijft als oom, zijn kinderen en Margriet vallen af. -/
theorem opvolgers_Amalia :
    (opvolgingslijst
        (familie2024.map fun t => if t.naam = "Willem-Alexander" then { t with status := .overleden } else t)
        (padJuliana ++ [1, 1, 1])).map (·.naam) = ["Alexia", "Ariane", "Constantijn"] := by
  decide

/-- Zolang Beatrix Koningin was, was haar neef Maurits van de derde graad en dus mogelijk opvolger. -/
example : art25_lijn (padJuliana ++ [1]) (padJuliana ++ [3, 1]) = some .vanOuder ∧
    art25_lijn (padJuliana ++ [1, 1]) (padJuliana ++ [3, 1]) = none := by decide

/-- De open plek bij afstand. Beatrix is als dochter van Juliana ook "wettige nakomeling" van de grootouder van de Koning, in
de eerste graad. Leest men art. 27 letterlijk, dan sluit alleen de tweede zin mensen uit, en die gaat over na de afstand
geboren kinderen. Zonder de aangenomen uitsluiting stond zij in de lijst, en wel vóór Margriet. -/
theorem art25_terugkeerNaAfstand :
    (opvolgingslijst (familie2024.map fun t => { t with afstandGedaan := false }) (padJuliana ++ [1, 1])).map (·.naam) =
      ["Amalia", "Alexia", "Ariane", "Constantijn", "Eloise", "Claus-Casimir", "Leonore", "Beatrix", "Margriet"] := by
  decide

/-- Een kind dat bij het overlijden nog niet geboren is, telt mee op zijn plaats. Sterft een Koning zonder kinderen terwijl zijn
weduwe zwanger is, dan gaat het ongeboren kind voor zijn broer; komt het dood ter wereld, dan volgt de broer hem op. -/
example :
    let familie := fun s => [ { naam := "kind", pad := [1, 1], status := s }, { naam := "broer", pad := [2] : Telg } ]
    (opvolger (familie .ongeboren) [1]).map (·.naam) = some "kind" ∧
      (opvolger (familie .doodGeboren) [1]).map (·.naam) = some "broer" := by decide

end Wetgeving.Grondwet
