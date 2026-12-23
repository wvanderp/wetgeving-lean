import wetgeving.Basis.Tijd

/-!
# Basis: kalender

De burgerlijke (Gregoriaanse) kalender als gedeeld begrip voor alle regelingen: datums,
schrikkeljaren, weekdagen, termijnen in maanden en jaren, leeftijd en Pasen.

* Een `Dag` is een dagnummer. Dag 0 is **maandag 1 januari van het jaar 1** (proleptisch
  Gregoriaans). Geboortedata en historische besluiten passen er dus ook in, en `n % 7 = 0`
  is een maandag.
* `Datum.nr` en `Kalender.datumVan` rekenen heen en terug (`datumVan_nr`).
* Alles is `Nat`-rekenkunde, zodat `decide` concrete gevallen toetst.
* Feestdagen en werkdagen staan bij de regeling die ze bepaalt:
  `wetgeving.AlgemeneTermijnenwet.H01.Kalender`.
-/

namespace Wetgeving

inductive Weekdag where
  | maandag | dinsdag | woensdag | donderdag | vrijdag | zaterdag | zondag
  deriving DecidableEq, Repr

/-- Zaterdag of zondag. -/
def Weekdag.isWeekend : Weekdag → Bool
  | .zaterdag | .zondag => true
  | _ => false

/-- Een kalenderdatum (maand 1–12, dag 1–31). -/
structure Datum where
  jaar : Nat
  maand : Nat
  dag : Nat
  deriving DecidableEq, Repr

namespace Kalender

/-- Schrikkeljaar volgens de Gregoriaanse kalender. -/
def schrikkel (j : Nat) : Bool :=
  j % 4 == 0 && (j % 100 != 0 || j % 400 == 0)

/-- Aantal dagen in een jaar. -/
def jaarLengte (j : Nat) : Nat := if schrikkel j then 366 else 365

/-- Aantal dagen in een maand. -/
def maandLengte (j m : Nat) : Nat :=
  match m with
  | 2 => if schrikkel j then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Aantal dagen in het jaar vóór de eerste van maand `m`. -/
def dagenVoorMaand (j m : Nat) : Nat :=
  let s := if schrikkel j then 1 else 0
  match m with
  | 0 | 1 => 0 | 2 => 31 | 3 => 59 + s | 4 => 90 + s | 5 => 120 + s | 6 => 151 + s
  | 7 => 181 + s | 8 => 212 + s | 9 => 243 + s | 10 => 273 + s | 11 => 304 + s
  | _ => 334 + s

/-- Dagnummer van 1 januari van jaar `j` (`j ≥ 1`). -/
def beginJaar (j : Nat) : Nat :=
  let n := j - 1
  365 * n + n / 4 - n / 100 + n / 400

end Kalender

namespace Datum

/-- Een bestaande datum vanaf het jaar 1. -/
def geldig (d : Datum) : Bool :=
  decide (1 ≤ d.jaar) && decide (1 ≤ d.maand) && decide (d.maand ≤ 12) && decide (1 ≤ d.dag) &&
    decide (d.dag ≤ Kalender.maandLengte d.jaar d.maand)

/-- Het dagnummer van een datum. -/
def nr (d : Datum) : Dag :=
  Kalender.beginJaar d.jaar + Kalender.dagenVoorMaand d.jaar d.maand + (d.dag - 1)

/-- Datum `n` maanden later. Bestaat het dagnummer in die maand niet, dan is het de laatste
dag van de maand (31 januari + 1 maand = 28 of 29 februari). -/
def plusMaanden (d : Datum) (n : Nat) : Datum :=
  let m := d.maand - 1 + n
  let j := d.jaar + m / 12
  let m' := m % 12 + 1
  ⟨j, m', min d.dag (Kalender.maandLengte j m')⟩

/-- Datum `n` jaren later; 29 februari wordt zo nodig 28 februari. -/
def plusJaren (d : Datum) (n : Nat) : Datum := d.plusMaanden (12 * n)

/-- Komt de maand en dag van `a` in het jaar niet later dan die van `b`? -/
def verjaardagBereikt (geboren op : Datum) : Bool :=
  decide (geboren.maand < op.maand) || (decide (geboren.maand = op.maand) && decide (geboren.dag ≤ op.dag))

/-- Aantal volle jaren tussen twee datums, zoals een leeftijd. Interpretatiekeuze: wie op
29 februari is geboren, bereikt de leeftijd in een gewoon jaar op 1 maart. -/
def volleJaren (geboren op : Datum) : Nat :=
  op.jaar - geboren.jaar - (if verjaardagBereikt geboren op then 0 else 1)

/-- Heeft iemand op datum `op` de leeftijd van `jaren` jaar bereikt? -/
def leeftijdBereikt (geboren op : Datum) (jaren : Nat) : Bool :=
  decide (geboren.nr ≤ op.nr) && decide (jaren ≤ volleJaren geboren op)

end Datum

namespace Kalender

/-- Het kalenderjaar waarin dagnummer `n` valt. De schatting met de gemiddelde jaarlengte
(146097 dagen per 400 jaar) wijkt hooguit één jaar af; daarna volgt een correctie. -/
def jaarVan (n : Dag) : Nat :=
  let j := 1 + n * 400 / 146097
  if beginJaar (j + 1) ≤ n then j + 1
  else if n < beginJaar j then j - 1
  else j

/-- De maand waarin dag `r` (vanaf 0) van jaar `j` valt. -/
def maandVan (j r : Nat) : Nat :=
  if r < dagenVoorMaand j 2 then 1 else if r < dagenVoorMaand j 3 then 2
  else if r < dagenVoorMaand j 4 then 3 else if r < dagenVoorMaand j 5 then 4
  else if r < dagenVoorMaand j 6 then 5 else if r < dagenVoorMaand j 7 then 6
  else if r < dagenVoorMaand j 8 then 7 else if r < dagenVoorMaand j 9 then 8
  else if r < dagenVoorMaand j 10 then 9 else if r < dagenVoorMaand j 11 then 10
  else if r < dagenVoorMaand j 12 then 11 else 12

/-- De datum van een dagnummer. -/
def datumVan (n : Dag) : Datum :=
  let j := jaarVan n
  let r := n - beginJaar j
  let m := maandVan j r
  ⟨j, m, r - dagenVoorMaand j m + 1⟩

/-- Weekdag van een dagnummer. Dag 0 is een maandag. -/
def weekdag (n : Dag) : Weekdag :=
  match n % 7 with
  | 0 => .maandag | 1 => .dinsdag | 2 => .woensdag | 3 => .donderdag
  | 4 => .vrijdag | 5 => .zaterdag | _ => .zondag

/-- Dagnummer `n` maanden na een dagnummer. -/
def maandenLater (d : Dag) (n : Nat) : Dag := ((datumVan d).plusMaanden n).nr

/-- Dagnummer `n` jaren na een dagnummer. -/
def jarenLater (d : Dag) (n : Nat) : Dag := ((datumVan d).plusJaren n).nr

/-- Eerste Paasdag in jaar `j` (Gregoriaans algoritme van Meeus/Jones/Butcher). -/
def pasen (j : Nat) : Datum :=
  let a := j % 19
  let b := j / 100
  let c := j % 100
  let d := b / 4
  let e := b % 4
  let f := (b + 8) / 25
  let g := (b - f + 1) / 3
  let h := (19 * a + b + 15 - d - g) % 30
  let i := c / 4
  let k := c % 4
  let l := (32 + 2 * e + 2 * i - h - k) % 7
  let m := (a + 11 * h + 22 * l) / 451
  let x := h + l + 114 - 7 * m
  ⟨j, x / 31, x % 31 + 1⟩

/-! ## De kalender klopt -/

/-- Elk jaar begint precies een jaarlengte na het vorige. -/
theorem beginJaar_succ (j : Nat) (h : 1 ≤ j) :
    beginJaar (j + 1) = beginJaar j + jaarLengte j := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  unfold beginJaar jaarLengte schrikkel
  simp only [Nat.add_sub_cancel]
  have d4 : (p + 1) / 4 = p / 4 + if (p + 1) % 4 = 0 then 1 else 0 := by split <;> omega
  have d100 : (p + 1) / 100 = p / 100 + if (p + 1) % 100 = 0 then 1 else 0 := by split <;> omega
  have d400 : (p + 1) / 400 = p / 400 + if (p + 1) % 400 = 0 then 1 else 0 := by split <;> omega
  have h1 : (p + 1) % 100 = 0 → (p + 1) % 4 = 0 := by omega
  have h2 : (p + 1) % 400 = 0 → (p + 1) % 100 = 0 := by omega
  have h3 : p / 100 ≤ p / 4 := by omega
  rw [d4, d100, d400]
  generalize (p + 1) % 4 = r4, (p + 1) % 100 = r100, (p + 1) % 400 = r400 at *
  clear d4 d100 d400
  by_cases h4 : r4 = 0 <;> by_cases h100 : r100 = 0 <;> by_cases h400 : r400 = 0 <;>
    simp_all <;> omega

/-- De schatting in `jaarVan` wijkt hooguit één jaar af. -/
theorem schatting_grens {n p : Nat} (hb : beginJaar (p + 1) ≤ n) (he : n < beginJaar (p + 2)) :
    p ≤ n * 400 / 146097 + 1 ∧ n * 400 / 146097 ≤ p + 1 := by
  have e : p + 2 - 1 = p + 1 := by omega
  unfold beginJaar at hb he
  simp only [Nat.add_sub_cancel, e] at hb he
  have h1 : 146097 * p ≤ 400 * n + 699 := by omega
  have h2 : 400 * n ≤ 146097 * (p + 1) + 396 := by omega
  clear hb he
  omega

/-- `jaarVan` geeft het jaar `j` als `n` in dat jaar ligt. -/
theorem jaarVan_eq {n j : Nat} (h : 1 ≤ j) (hb : beginJaar j ≤ n) (he : n < beginJaar (j + 1)) :
    jaarVan n = j := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  have hs := beginJaar_succ (p + 2) (by omega)
  have hg := schatting_grens hb he
  unfold jaarVan
  generalize n * 400 / 146097 = q at hg ⊢
  have hq : p = q + 1 ∨ q = p ∨ q = p + 1 := by omega
  rcases hq with rfl | rfl | rfl
  · rw [show 1 + q = q + 1 by omega]; simp only [ite_eq_left hb]
  · rw [show 1 + q = q + 1 by omega]
    simp only [ite_eq_right (Nat.not_le.2 he), ite_eq_right (Nat.not_lt.2 hb)]
  · rw [show 1 + (p + 1) = p + 2 by omega]
    have h3 : ¬ beginJaar (p + 2 + 1) ≤ n := by
      rw [hs]; have he' : n < beginJaar (p + 2) := he; omega
    have he' : n < beginJaar (p + 2) := he
    simp only [ite_eq_right h3, ite_eq_left he']; omega

theorem dag_in_jaar (d : Datum) (h : d.geldig = true) :
    dagenVoorMaand d.jaar d.maand + (d.dag - 1) < jaarLengte d.jaar ∧
    maandVan d.jaar (dagenVoorMaand d.jaar d.maand + (d.dag - 1)) = d.maand := by
  obtain ⟨j, m, g⟩ := d
  simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
      m = 11 ∨ m = 12 := by omega
  unfold maandVan
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hs : schrikkel j <;>
    simp only [maandLengte, dagenVoorMaand, jaarLengte, hs, ite_true, ite_false,
      Bool.false_eq_true] at h4 ⊢ <;>
    clear hs <;>
    refine ⟨by omega, ?_⟩ <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right]

/-- Heen en terug: een bestaande datum komt ongewijzigd terug uit haar dagnummer. -/
theorem datumVan_nr (d : Datum) (h : d.geldig = true) : datumVan d.nr = d := by
  have hj : 1 ≤ d.jaar := by
    simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  have hd : 1 ≤ d.dag := by
    simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  obtain ⟨hl, hm⟩ := dag_in_jaar d h
  have hs := beginJaar_succ d.jaar hj
  generalize hB : beginJaar (d.jaar + 1) = B at hs
  have hjaar : jaarVan d.nr = d.jaar :=
    jaarVan_eq hj (by unfold Datum.nr; omega) (by rw [hB]; unfold Datum.nr; omega)
  have hr : d.nr - beginJaar d.jaar = dagenVoorMaand d.jaar d.maand + (d.dag - 1) := by
    unfold Datum.nr; rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  unfold datumVan
  simp only [hjaar, hr, hm]
  obtain ⟨j, m, g⟩ := d
  simp only [Datum.mk.injEq, true_and]
  simp only at hd
  omega

/-- Verschillende bestaande datums hebben verschillende dagnummers. -/
theorem nr_injectief (a b : Datum) (ha : a.geldig = true) (hb : b.geldig = true)
    (h : a.nr = b.nr) : a = b := by
  rw [← datumVan_nr a ha, ← datumVan_nr b hb, h]

example : weekdag (Datum.nr ⟨2000, 1, 1⟩) = .zaterdag := by decide
example : weekdag (Datum.nr ⟨2024, 2, 9⟩) = .vrijdag := by decide
example : pasen 2024 = ⟨2024, 3, 31⟩ ∧ pasen 2025 = ⟨2025, 4, 20⟩ ∧ pasen 2026 = ⟨2026, 4, 5⟩ := by
  decide
example : (Datum.plusMaanden ⟨2024, 1, 31⟩ 1) = ⟨2024, 2, 29⟩ := by decide
example : (Datum.plusJaren ⟨2024, 2, 29⟩ 1) = ⟨2025, 2, 28⟩ := by decide
example : Datum.leeftijdBereikt ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ 18 = false ∧
    Datum.leeftijdBereikt ⟨2006, 2, 9⟩ ⟨2024, 2, 9⟩ 18 = true := by decide

end Kalender

end Wetgeving
