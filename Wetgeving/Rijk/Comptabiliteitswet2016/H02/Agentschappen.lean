import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Stelsel
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Voorhang

/-!
# Comptabiliteitswet 2016: agentschappen en begrotingsreserves (art. 2.6, 2.20, 2.21 en 2.33)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Art. 1.1 en 2.20 lid 1: de twee soorten agentschappen. -/
@[artikel "1.1", artikel "2.20" 1]
inductive Agentschapsoort where
  | batenLasten | verplichtingenKas
  deriving DecidableEq, Repr

/-- Art. 2.20 lid 6 en 7: het stelsel. -/
@[artikel "2.20" 6, artikel "2.20" 7]
def Agentschapsoort.stelsel : Agentschapsoort → Stelsel
  | .batenLasten => .batenLasten
  | .verplichtingenKas => .verplichtingenKas

/-- Een besluit over een agentschap (art. 2.20 lid 1–5). -/
@[artikel "2.20" 1, artikel "2.20" 2, artikel "2.20" 3, artikel "2.20" 5]
structure Agentschapsbesluit where
  /-- Lid 5: het trekt een eerdere aanwijzing in. -/
  intrekking : Bool
  /-- Lid 1: volgens de regels van art. 4.20 lid 2 onder g. -/
  volgensRegels : Bool
  /-- Lid 2 onder a: het bevordert een doelmatige taakuitvoering, vindt de minister. -/
  doelmatig : Bool
  /-- Lid 2 onder b: de minister van Financiën stemt in. -/
  financienStemtIn : Bool
  /-- Lid 3 en 4. -/
  voorhang : Option Voorhang
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 2.20 lid 1–5: mag het besluit? Intrekken kan zonder de Kamer, maar niet zonder Financiën. -/
@[artikel "2.20" 1, artikel "2.20" 2, artikel "2.20" 3, artikel "2.20" 4, artikel "2.20" 5]
def Agentschapsbesluit.geldig (b : Agentschapsbesluit) : Bool :=
  b.volgensRegels && b.doelmatig && b.financienStemtIn && (b.intrekking || b.voorhang.any fun v => v.soort == .agentschap && v.magOp b.op)

/-- **Een dienst verzelfstandigen moet langs de Tweede Kamer, het terugdraaien niet.** Voor beide is Financiën nodig. -/
theorem agentschap_heenEnTerug (r d f : Bool) (v : Option Voorhang) (op : Dag) : (Agentschapsbesluit.mk false r d f none op).geldig = false ∧ (Agentschapsbesluit.mk true r d f v op).geldig = (r && d && f) ∧ (Agentschapsbesluit.mk true r d false v op).geldig = false := by
  simp [Agentschapsbesluit.geldig]

/-- Sneller dan dertig dagen na de melding kan een aanwijzing niet. -/
theorem agentschap_dertigDagen (b : Agentschapsbesluit) (v : Voorhang) (hv : b.voorhang = some v) (hi : b.intrekking = false) (h : b.geldig = true) : v.kennisgeving + 30 ≤ b.op := by
  simp [Agentschapsbesluit.geldig, hv, hi] at h
  exact voorhang_minstensDertig v b.op h.2.2

/-! ## De financiële staat (art. 2.6 en 2.33) -/

/-- De kolommen van de financiële staat van een agentschap. -/
@[artikel "2.6" 2]
inductive Kolom where
  | verplichtingen | kasuitgaven | kasontvangsten | lasten | baten
  deriving DecidableEq, Repr

/-- Art. 2.6 lid 2 en 2.33 lid 2: welke totalen erin staan, naar het stelsel. -/
@[artikel "2.6" 2, artikel "2.33" 2]
def Agentschapsoort.kolommen : Agentschapsoort → List Kolom
  | .batenLasten => [.lasten, .baten]
  | .verplichtingenKas => [.verplichtingen, .kasuitgaven, .kasontvangsten]

/-- De financiële staat van een agentschap in het jaarverslag: per kolom het vastgestelde en het gerealiseerde bedrag. -/
@[artikel "2.6" 1, artikel "2.33" 1, artikel "2.33" 3]
structure Agentschapsstaat where
  soort : Agentschapsoort
  /-- Zij staat bij de staat van het ministerie waaronder het agentschap valt. -/
  bijMinisterie : Bool
  regels : List (Kolom × Int × Int)
  deriving DecidableEq, Repr

/-- Art. 2.6 en 2.33: heeft zij de goede kolommen op de goede plaats? -/
@[artikel "2.6" 1, artikel "2.6" 2, artikel "2.33" 1, artikel "2.33" 2, artikel "2.33" 3]
def Agentschapsstaat.inOrde (a : Agentschapsstaat) : Bool := a.bijMinisterie && a.regels.map (·.1) == a.soort.kolommen

/-- **Een baten-lastenagentschap laat zijn kasgeld niet zien.** De twee soorten hebben geen kolom gemeen, dus hun staten zijn niet op te tellen. Hun stelsels zijn begrotingsstelsels, en alleen het ene schrijft een aankoop over de jaren af. -/
theorem agentschappen_nietOptelbaar (r : List (Kolom × Int × Int)) (a b : Bool) : ¬((Agentschapsstaat.mk .batenLasten a r).inOrde = true ∧ (Agentschapsstaat.mk .verplichtingenKas b r).inOrde = true) ∧ Agentschapsoort.batenLasten.stelsel.uitgavejaar ⟨2026, 2026, 2026, 2029⟩ = 2029 ∧
    Agentschapsoort.verplichtingenKas.stelsel.uitgavejaar ⟨2026, 2026, 2026, 2029⟩ = 2026 ∧ (Agentschapsstaat.mk .batenLasten true [(.lasten, 100, 90), (.baten, 100, 95)]).inOrde = true ∧ (Agentschapsstaat.mk .batenLasten false [(.lasten, 100, 90), (.baten, 100, 95)]).inOrde = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro ⟨h1, h2⟩
  simp only [Agentschapsstaat.inOrde, Bool.and_eq_true, beq_iff_eq] at h1 h2
  have := h1.2.symm.trans h2.2
  simp [Agentschapsoort.kolommen] at this

/-! ## Sparen over de jaargrens (art. 2.20 lid 8 en 2.21) -/

/-- Een potje dat het jaar overleeft. -/
@[artikel "1.1", artikel "2.20" 8, artikel "2.21" 1]
inductive Reserve where
  /-- Art. 1.1: niet geoormerkt. -/
  | kasreserve
  /-- Art. 1.1: geoormerkt. -/
  | begrotingsreserve
  deriving DecidableEq, Repr

/-- Art. 2.20 lid 8 en 2.21 lid 1: mag deze dienst zo'n reserve aanhouden? `soort` is `none` als de dienst geen agentschap is. -/
@[artikel "2.20" 8, artikel "2.21" 1]
def Reserve.mag (soort : Option Agentschapsoort) (financienAkkoord : Bool) : Reserve → Bool
  | .kasreserve => soort == some .verplichtingenKas
  | .begrotingsreserve => soort.isNone && financienAkkoord

/-- Art. 2.21 lid 2: de toelichting bij een begrotingsreserve: motief, verwachte stand op 1 januari, en als het kan de verwachte mutaties. -/
@[artikel "2.21" 2]
def reserveToegelicht (motief stand mutaties mutatiesMogelijk : Bool) : Bool := motief && stand && (mutaties || !mutatiesMogelijk)

/-- **Geen dienst kan allebei, en een baten-lastenagentschap geen van beide.** Alleen de geoormerkte reserve van een gewone dienst heeft toestemming van Financiën nodig. -/
theorem reserve_wieMag (s : Option Agentschapsoort) (f : Bool) : ¬(Reserve.kasreserve.mag s f = true ∧ Reserve.begrotingsreserve.mag s f = true) ∧ ((∀ r : Reserve, r.mag s true = false) ↔ s = some .batenLasten) ∧ Reserve.kasreserve.mag (some .verplichtingenKas) false = true ∧ Reserve.begrotingsreserve.mag none false = false ∧
    reserveToegelicht true true false false = true ∧ reserveToegelicht true true false true = false ∧ reserveToegelicht false true true f = false ∧ reserveToegelicht true false true f = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by cases f <;> decide, by cases f <;> decide⟩
  · rcases s with _ | _ | _ <;> cases f <;> decide
  · constructor
    · intro h
      have h1 := h .kasreserve; have h2 := h .begrotingsreserve
      rcases s with _ | _ | _ <;> revert h1 h2 <;> decide
    · rintro rfl r; cases r <;> decide

end Wetgeving.Comptabiliteitswet2016
