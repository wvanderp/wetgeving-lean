import Basis.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen
import Wetgeving.Rijk.Grondwet.H03.Samenstelling

/-!
# Comptabiliteitswet 2016: de voorhangprocedure (art. 2.20 lid 3–4, 4.7 lid 1–2 en 4.10 lid 4–7)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>

Drie keer schrijft de wet dezelfde procedure voor: eerst het voornemen melden, dan dertig dagen wachten, en langer als een vijfde van de Kamer vragen stelt.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Waarvoor een voornemen aan de Kamer wordt voorgelegd. -/
@[artikel "2.20" 3, artikel "4.7" 1, artikel "4.10" 4]
inductive Voorhangsoort where
  /-- Art. 2.20 lid 3: een dienst als agentschap aanwijzen. -/
  | agentschap
  /-- Art. 4.7 lid 1: de Staat richt een rechtspersoon op of neemt risico in een bedrijf. -/
  | privaatrechtelijk
  /-- Art. 4.10 lid 4, 6 en 7: een subsidieregeling. -/
  | subsidieregeling
  deriving DecidableEq, Repr

/-- Aan welke Kamers het voornemen gaat, en wie dus vragen kan stellen: bij art. 4.7 "de Kamers der Staten-Generaal", anders alleen de Tweede Kamer. -/
@[artikel "2.20" 3, artikel "2.20" 4, artikel "4.7" 1, artikel "4.7" 2, artikel "4.10" 4, artikel "4.10" 5]
def Voorhangsoort.kamers : Voorhangsoort → List Grondwet.Kamer
  | .privaatrechtelijk => [.tweede, .eerste]
  | .agentschap | .subsidieregeling => [.tweede]

/-- Kamerleden vragen nadere inlichtingen. -/
@[artikel "2.20" 4, artikel "4.7" 2, artikel "4.10" 5]
structure Inlichtingenverzoek where
  kamer : Grondwet.Kamer
  /-- Hoeveel leden erom vragen. -/
  leden : Nat
  op : Dag
  /-- De dag waarop de inlichtingen zijn verstrekt. -/
  verstrekt : Option Dag
  deriving DecidableEq, Repr

/-- Een voorgelegd voornemen. -/
@[artikel "2.20" 3, artikel "4.7" 1, artikel "4.10" 4]
structure Voorhang where
  soort : Voorhangsoort
  /-- De dag waarop het voornemen schriftelijk ter kennis is gebracht. -/
  kennisgeving : Dag
  verzoeken : List Inlichtingenverzoek
  deriving DecidableEq, Repr

/-- Art. 2.20 lid 4, 4.7 lid 2 en 4.10 lid 5: telt het verzoek? "ten minste een vijfde van het grondwettelijk aantal leden", binnen dertig dagen. Lege zetels tellen dus mee. -/
@[artikel "2.20" 4, artikel "4.7" 2, artikel "4.10" 5]
def Voorhang.telt (v : Voorhang) (q : Inlichtingenverzoek) : Bool := v.soort.kamers.contains q.kamer && decide (Grondwet.art51_leden q.kamer ≤ 5 * q.leden) && decide (q.op ≤ v.kennisgeving + 30)

/-- De eerste dag na één verzoek: veertien dagen nadat de inlichtingen zijn verstrekt. Zonder antwoord is er geen eerste dag. -/
@[artikel "2.20" 4, artikel "4.7" 2, artikel "4.10" 5]
def naInlichtingen (eerder : Option Dag) (q : Inlichtingenverzoek) : Option Dag :=
  match eerder, q.verstrekt with
  | some e, some d => some (max e (d + 14))
  | _, _ => none

/-- Art. 2.20 lid 3 en 4, 4.7 lid 1 en 2 en 4.10 lid 4 en 5: de eerste dag waarop het besluit of de rechtshandeling mag. `none`: nog niet bekend, want een verzoek dat telt is niet beantwoord. -/
@[artikel "2.20" 3, artikel "2.20" 4, artikel "4.7" 1, artikel "4.7" 2, artikel "4.10" 4, artikel "4.10" 5]
def Voorhang.eersteDag (v : Voorhang) : Option Dag := (v.verzoeken.filter v.telt).foldl naInlichtingen (some (v.kennisgeving + 30))

/-- Mag het op deze dag? -/
@[artikel "2.20" 3, artikel "2.20" 4, artikel "4.7" 1, artikel "4.7" 2, artikel "4.10" 4, artikel "4.10" 5]
def Voorhang.magOp (v : Voorhang) (dag : Dag) : Bool := v.eersteDag.any fun d => decide (d ≤ dag)

/-- **Dertig Tweede Kamerleden, of vijftien senatoren, kunnen de Staat laten wachten.** De senatoren alleen als het om een privaatrechtelijke rechtshandeling gaat. -/
theorem voorhang_drempel (k n : Nat) (s : Voorhangsoort) (a : Option Dag) : ((Voorhang.mk s k []).telt ⟨.tweede, n, k, a⟩ = true ↔ 30 ≤ n) ∧ ((Voorhang.mk s k []).telt ⟨.eerste, n, k, a⟩ = true ↔ s = .privaatrechtelijk ∧ 15 ≤ n) := by
  have hk : (k : Nat) ≤ k + 30 := Nat.le_add_right ..
  have h1 : 150 ≤ 5 * n ↔ 30 ≤ n := by omega
  have h2 : 75 ≤ 5 * n ↔ 15 ≤ n := by omega
  cases s <;> simp [Voorhang.telt, Voorhangsoort.kamers, Grondwet.art51_leden, hk, h1, h2]

theorem naInlichtingen_nietEerder (l : List Inlichtingenverzoek) : ∀ (e : Option Dag) (d : Dag), l.foldl naInlichtingen e = some d → ∃ x, e = some x ∧ x ≤ d := by
  induction l with
  | nil => intro e d h; exact ⟨d, h, Nat.le_refl d⟩
  | cons q l ih =>
    intro e d h
    obtain ⟨x, hx, hd⟩ := ih _ _ h
    unfold naInlichtingen at hx
    split at hx
    · rename_i a b _
      cases hx
      exact ⟨a, rfl, Nat.le_trans (Nat.le_max_left _ _) hd⟩
    · cases hx

/-- **Vragen stellen kan de zaak alleen vertragen, nooit versnellen**: vóór dag dertig mag het in geen geval. -/
theorem voorhang_minstensDertig (v : Voorhang) (dag : Dag) (h : v.magOp dag = true) : v.kennisgeving + 30 ≤ dag := by
  unfold Voorhang.magOp at h
  cases he : v.eersteDag with
  | none => simp [he] at h
  | some d =>
    obtain ⟨x, hx, hd⟩ := naInlichtingen_nietEerder _ _ _ he
    cases hx
    simp [he] at h
    exact Nat.le_trans hd h

/-- **Zolang de minister niet antwoordt, mag hij niet door.** Na het antwoord zijn het veertien dagen, maar nooit minder dan de oorspronkelijke dertig. Vragen op dag 31 komen te laat. -/
theorem voorhang_antwoord (s : Voorhangsoort) (k dag : Nat) : (Voorhang.mk s k [⟨.tweede, 30, k + 30, none⟩]).magOp dag = false ∧ (Voorhang.mk s k [⟨.tweede, 30, k + 30, some (k + 40)⟩]).eersteDag = some (k + 54) ∧ (Voorhang.mk s k [⟨.tweede, 30, k + 1, some (k + 5)⟩]).eersteDag = some (k + 30) ∧
    (Voorhang.mk s k [⟨.tweede, 30, k + 31, none⟩]).eersteDag = some (k + 30) := by
  have h : ∀ (q : List Inlichtingenverzoek) (o : Nat) (a : Option Dag), o ≤ k + 30 → (Voorhang.mk s k q).telt ⟨.tweede, 30, o, a⟩ = true := by
    intro q o a ho; cases s <;> simp [Voorhang.telt, Voorhangsoort.kamers, Grondwet.art51_leden] <;> exact ho
  have h' : ∀ q, (Voorhang.mk s k q).telt ⟨.tweede, 30, k + 31, none⟩ = false := by
    intro q
    have : ¬ (k + 31 : Nat) ≤ k + 30 := by omega
    simp only [Voorhang.telt, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inr this
  have m1 : max (k + 30) (k + 40 + 14) = k + 54 := by omega
  have m2 : max (k + 30) (k + 5 + 14) = k + 30 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Voorhang.magOp, Voorhang.eersteDag, List.filter, h _ _ _ (Nat.le_refl _)]; rfl
  · simp only [Voorhang.eersteDag, List.filter, h _ _ _ (Nat.le_refl _)]; exact congrArg some m1
  · simp only [Voorhang.eersteDag, List.filter, h _ (k + 1) _ (by omega)]; exact congrArg some m2
  · simp only [Voorhang.eersteDag, List.filter, h']; rfl

end Wetgeving.Comptabiliteitswet2016
