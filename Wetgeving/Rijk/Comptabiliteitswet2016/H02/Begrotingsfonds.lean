import Basis.Verwijzing

/-!
# Comptabiliteitswet 2016, art. 2.11: begrotingsfondsen

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Een begrotingsfonds en de wet die het instelt (art. 2.11 lid 1–3). -/
@[artikel "2.11" 1, artikel "2.11" 2, artikel "2.11" 3]
structure Begrotingsfonds where
  /-- Lid 1: voor ontvangsten en uitgaven van het Rijk met een specifiek doel. -/
  specifiekDoel : Bool
  /-- Lid 2: ingesteld bij wet. -/
  bijWet : Bool
  /-- Lid 2: mede ondertekend door de minister van Financiën. -/
  medeondertekendFinancien : Bool
  /-- Lid 3 onder a: de wet bepaalt de aard van de uitgaven en die van de ontvangsten. -/
  uitgavenBepaald : Bool
  ontvangstenBepaald : Bool
  /-- Lid 3 onder b: de wet zegt welke minister het fonds beheert. -/
  beheerderBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 2.11 lid 1–3: is het fonds goed ingesteld? -/
@[artikel "2.11" 1, artikel "2.11" 2, artikel "2.11" 3]
def Begrotingsfonds.voldoet (f : Begrotingsfonds) : Bool := f.specifiekDoel && f.bijWet && f.medeondertekendFinancien && f.uitgavenBepaald && f.ontvangstenBepaald && f.beheerderBepaald

/-- Art. 2.11 lid 4: waarmee de begroting van het volgende jaar begint: het saldo, voordelig of nadelig, gaat mee. In euro. -/
@[artikel "2.11" 4]
def art2_11_lid4_beginstand (ontvangsten uitgaven : Int) : Int := ontvangsten - uitgaven

/-- Elke eis telt, en geld dat overblijft vloeit niet terug naar de schatkist maar blijft in het fonds. Een tekort drukt op het volgende jaar. -/
theorem begrotingsfonds_eisen (a b c d e f : Bool) (o u : Int) : ((Begrotingsfonds.mk a b c d e f).voldoet = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true) ∧ (0 < art2_11_lid4_beginstand o u ↔ u < o) ∧ art2_11_lid4_beginstand 90 100 = -10 := by
  refine ⟨by simp [Begrotingsfonds.voldoet, and_assoc], ?_, by decide⟩
  unfold art2_11_lid4_beginstand; omega

end Wetgeving.Comptabiliteitswet2016
