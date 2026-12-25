import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Voorbereiding

/-!
# Wet algemene regels herindeling, art. 8 lid 3 en 4: eerst de inwoners, dan de raad

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

Het bewijs rekent per dag alleen na hoe ver een termijn door weekenden en feestdagen opschuift; de rest is optellen.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open AlgemeneTermijnenwet (einddag eersteVanaf teltMee zoekruimte art1_2_einddag)
open Wetgeving.Kalender

/-- 1 januari 2025. -/
def eersteDag : Nat := 739251

theorem eersteDag_juist : Datum.nr ⟨2025, 1, 1⟩ = eersteDag := by decide +kernel

/-- Vanaf 2025 schuift een termijn hooguit vijf dagen op, ruim vier jaar lang nagerekend. -/
theorem schuiftHooguitVijf : (List.range 1540).all (fun i =>
    (List.range 6).any fun k => teltMee (eersteDag + i + k)) = true := by decide +kernel

/-- Drie maanden zijn altijd ten minste 89 dagen. -/
theorem drieMaanden_89 : (List.range 1461).all (fun i =>
    decide (eersteDag + i + 89 ≤ maandenLater (eersteDag + i) 3)) = true := by decide +kernel

theorem eersteVanaf_hooguit (x : Nat) (h1 : eersteDag ≤ x) (h2 : x < eersteDag + 1540) : eersteVanaf teltMee zoekruimte x ≤ x + 5 := by
  have h := List.all_eq_true.1 schuiftHooguitVijf (x - eersteDag) (List.mem_range.2 (by omega))
  obtain ⟨k, hk, ht⟩ := List.any_eq_true.1 h
  have hk := List.mem_range.1 hk
  rw [show eersteDag + (x - eersteDag) = x by omega] at ht
  have g := (AlgemeneTermijnenwet.eersteVanaf_grens teltMee zoekruimte x).2 (x + k) (Nat.le_add_right ..)
  have g2 : ¬ x + k < eersteVanaf teltMee zoekruimte x := fun hl => by simp [g hl] at ht
  exact Nat.le_trans (Nat.not_lt.1 g2) (by omega)

/-- Een termijn van twee tot en met twaalf weken loopt hooguit vijf dagen uit. -/
theorem weken_hooguit (d w e : Nat) (hw : 2 ≤ w) (hw' : w ≤ 12) (h1 : eersteDag ≤ d) (h2 : d + 7 * w < eersteDag + 1540)
    (h : einddag d (.weken w) = some e) : e ≤ d + 7 * w + 5 := by
  have hu : AlgemeneTermijnenwet.art4_uitgesloten (.weken w) .overig = false := by
    simp [AlgemeneTermijnenwet.art4_uitgesloten, AlgemeneTermijnenwet.art4_a_uitgeslotenDuur, hw']
  simp only [einddag, AlgemeneTermijnenwet.nominaleEinddag, Option.map_some, hu, Bool.false_eq_true, ite_false, Option.some.injEq] at h
  subst h
  have a := eersteVanaf_hooguit (d + 1) (by omega) (by omega)
  have a' := (AlgemeneTermijnenwet.eersteVanaf_grens teltMee zoekruimte (d + 1)).1
  unfold art1_2_einddag
  simp only
  generalize eersteVanaf teltMee zoekruimte (d + 1) = een at *
  have k : ∀ d een w s : Nat, 2 ≤ w → s ≤ d → d + 7 * w < s + 1540 → een ≤ d + 1 + 5 → d + 1 ≤ een →
      s ≤ een + 1 ∧ een + 1 < s + 1540 ∧ een + 1 + 5 ≤ d + 7 * w := by omega
  obtain ⟨k1, k2, k3⟩ := k _ _ _ _ hw h1 h2 a a'
  have b := eersteVanaf_hooguit (een + 1) k1 k2
  have m : max (d + 7 * w) (eersteVanaf teltMee zoekruimte (een + 1)) = d + 7 * w := Nat.max_eq_left (Nat.le_trans b k3)
  have c := eersteVanaf_hooguit (d + 7 * w) (Nat.le_trans h1 (Nat.le_add_right ..)) h2
  split
  · rw [m]; exact c
  · exact c

/-- **De raad kan altijd nog reageren op wat inwoners inbrengen.** Ook als burgemeester en wethouders het ontwerp op de laatste dag ter inzage leggen,
sluiten de acht weken vóór de drie maanden van de raad om zijn. Bewezen voor elke dag van ontvangst van 2025 tot en met 2028, een volle ronde van
gewone en schrikkeljaren. -/
theorem art8_raadNaInwoners (d s t r : Nat) (h1 : Datum.nr ⟨2025, 1, 1⟩ ≤ d) (h2 : d < Datum.nr ⟨2025, 1, 1⟩ + 1461)
    (hs : art8_lid3_terInzageVanaf d = some s) (ht : terInzageTot s = some t) (hr : art8_lid4_zienswijzeTot d = some r) : t < r := by
  rw [eersteDag_juist] at h1 h2
  have h1 : eersteDag ≤ d := h1
  have a := weken_hooguit d 2 s (by omega) (by omega) h1 (by omega) hs
  have a' := AlgemeneTermijnenwet.einddag_nietVroeger d 2 s hs
  have b := weken_hooguit s 8 t (by omega) (by omega) (by omega) (by omega) ht
  have c := of_decide_eq_true (List.all_eq_true.1 drieMaanden_89 (d - eersteDag) (List.mem_range.2 (by omega)))
  rw [show eersteDag + (d - eersteDag) = d by omega] at c
  have e : maandenLater d 3 ≤ r := by
    simp only [art8_lid4_zienswijzeTot, einddag, AlgemeneTermijnenwet.nominaleEinddag, Option.map_some, Option.some.injEq] at hr
    subst hr
    split
    · exact Nat.le_refl _
    · unfold art1_2_einddag
      simp only
      split
      · exact Nat.le_trans (Nat.le_max_left ..) (AlgemeneTermijnenwet.eersteVanaf_grens teltMee zoekruimte _).1
      · exact (AlgemeneTermijnenwet.eersteVanaf_grens teltMee zoekruimte _).1
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans c e)

end Wetgeving.WetAlgemeneRegelsHerindeling
