import ApvNissewaard.Basis.Besluit

/-!
# Hoofdstuk 1 — Algemene bepalingen

Brontekst: `bron/tekst/H1.md`.
-/

namespace Apv.H1

open Apv

/-! ## APV 1:2 Beslistermijn -/

/-- APV 1:2 lid 3: het artikel geldt niet voor een aanvraag om een omgevingsvergunning. -/
def art1_2_vanToepassing (a : Aanvraag) : Bool :=
  a.soort != .omgevingsvergunning

/-- Verdaging van de beslistermijn (APV 1:2 lid 2): ten hoogste acht weken. -/
structure Verdaging where
  dagen : Nat
  maximaal : dagen ≤ weken 8

def geenVerdaging : Verdaging := ⟨0, by decide⟩

/-- APV 1:2 lid 1 + 2: de uiterste beslisdatum, of `none` als het artikel niet geldt (lid 3).
De termijn is acht weken na ontvangst, plus een eventuele verdaging. -/
def art1_2_uitersteBeslisdatum (a : Aanvraag) (v : Verdaging := geenVerdaging) : Option Dag :=
  if art1_2_vanToepassing a then some (a.ontvangen + weken 8 + v.dagen) else none

/-- Gevolg van APV 1:2: er wordt nooit later dan 16 weken na ontvangst beslist. -/
theorem art1_2_hoogstens_zestien_weken (a : Aanvraag) (v : Verdaging) (d : Dag)
    (h : art1_2_uitersteBeslisdatum a v = some d) : d ≤ a.ontvangen + weken 16 := by
  unfold art1_2_uitersteBeslisdatum at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have := v.maximaal
    simp only [weken] at *
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by omega) _
  · cases h

/-- Gevolg van APV 1:2 lid 3: voor een omgevingsvergunning geeft het artikel geen termijn. -/
theorem art1_2_niet_voor_omgevingsvergunning (a : Aanvraag) (v : Verdaging)
    (h : a.soort = .omgevingsvergunning) : art1_2_uitersteBeslisdatum a v = none := by
  simp [art1_2_uitersteBeslisdatum, art1_2_vanToepassing, h]

/-! ## APV 1:8 Weigeringsgronden -/

/-- APV 1:8 lid 1: de belangen waarin "in ieder geval" geweigerd kan worden. -/
inductive Belang where
  | openbareOrde
  | openbareVeiligheid
  | volksgezondheid
  | milieu
  deriving DecidableEq, Repr

/-- Feiten die de APV niet zelf bepaalt (open normen). Het bestuursorgaan stelt ze vast,
en uiteindelijk de rechter. In Lean zijn het parameters, geen definities. -/
structure Art1_8_Oordeel where
  /-- Weigeren dient het genoemde belang (lid 1). -/
  weigeringDient : Belang → Prop
  /-- Een behoorlijke behandeling van de aanvraag is nog mogelijk (lid 2). -/
  behoorlijkeBehandelingMogelijk : Prop

/-- Waarom een vergunning of ontheffing op grond van APV 1:8 geweigerd mag worden. -/
inductive Art1_8_Grond (a : Aanvraag) (o : Art1_8_Oordeel) : Prop where
  /-- Lid 1: weigeren in het belang van een van de genoemde belangen. -/
  | belang (b : Belang) (h : o.weigeringDient b) : Art1_8_Grond a o
  /-- Lid 2: ingediend minder dan drie weken vóór de beoogde datum **en** daardoor is
  behoorlijke behandeling niet mogelijk. Beide voorwaarden zijn nodig. -/
  | teLaat (d : Dag) (hd : a.beoogdeDatum = some d) (hlaat : a.ontvangen + weken 3 > d)
      (h : ¬ o.behoorlijkeBehandelingMogelijk) : Art1_8_Grond a o

/-- Te laat indienen alleen is geen weigeringsgrond: als behoorlijke behandeling mogelijk is
en weigeren geen enkel belang dient, geeft 1:8 geen grond. -/
theorem art1_8_te_laat_alleen_onvoldoende (a : Aanvraag) (o : Art1_8_Oordeel)
    (hBeh : o.behoorlijkeBehandelingMogelijk) (hGeen : ∀ b, ¬ o.weigeringDient b) :
    ¬ Art1_8_Grond a o := by
  intro g
  cases g with
  | belang b h => exact hGeen b h
  | teLaat _ _ _ h => exact h hBeh

/-
Let op: "in ieder geval" in lid 1 betekent dat de lijst niet uitputtend is. Bijzondere
artikelen (zoals 2:28b) voegen eigen gronden toe. `Art1_8_Grond` geeft daarom de
gronden van 1:8 zelf, niet alle gronden van de APV.
-/

end Apv.H1
