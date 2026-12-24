import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, Boek 4, titel IID: gedragsaanwijzing ter beëindiging van ernstige overlast (art. 509hh)

Los van de andere modules, zodat ook het Wetboek van Strafrecht (art. 184a) en de Gemeentewet hem kunnen gebruiken.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De gevallen van art. 509hh lid 1. -/
@[artikel "509hh" 1]
inductive Overlastgrond where
  /-- a: de openbare orde is ernstig verstoord en er is grote vrees voor herhaling. -/
  | openbareOrde (ernstigVerstoord groteVreesHerhaling : Bool)
  /-- b: vrees voor ernstig belastend gedrag jegens personen. -/
  | belastendGedrag
  /-- c: herhaald gevaar voor goederen. -/
  | goederen
  /-- d: herhaald gevaar voor dieren. -/
  | dieren
  deriving DecidableEq, Repr

@[artikel "509hh" 1]
def Overlastgrond.voldoet : Overlastgrond → Bool
  | .openbareOrde verstoord vrees => verstoord && vrees
  | .belastendGedrag | .goederen | .dieren => true

/-- Wat de aanwijzing kan inhouden (art. 509hh lid 2). -/
@[artikel "509hh" 2]
inductive Overlastbevel where
  /-- a -/ | gebiedsverbod
  /-- b -/ | contactverbod
  /-- c -/ | meldplicht
  /-- d -/ | hulpverlening
  /-- e -/ | dierenbeperking
  /-- Een ander bevel, bijvoorbeeld huisarrest. -/ | anders
  deriving DecidableEq, Repr

@[artikel "509hh" 2]
def Overlastbevel.toegestaan (b : Overlastbevel) : Bool := b != .anders

/-- Een gedragsaanwijzing van de officier van justitie. -/
@[artikel "509hh" 1, artikel "509hh" 2, artikel "509hh" 3, artikel "509hh" 4]
structure Overlastaanwijzing where
  ernstigeBezwaren : Bool
  grond : Overlastgrond
  bevelen : List Overlastbevel
  /-- Lid 3: schriftelijk, met ingang, periode en redenen. -/
  schriftelijkMetRedenen : Bool
  /-- De eerste periode in dagen. -/
  duur : Nat
  /-- De verlengingen in dagen. -/
  verlengingen : List Nat := []
  /-- Lid 4: er is vervolging ingesteld. -/
  vervolgd : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 509hh lid 1–4: is de aanwijzing rechtmatig?** Hoogstens negentig dagen, en hoogstens drie verlengingen van negentig dagen, maar alleen als
de verdachte wordt vervolgd. -/
@[artikel "509hh" 1, artikel "509hh" 2, artikel "509hh" 3, artikel "509hh" 4]
def Overlastaanwijzing.rechtmatig (a : Overlastaanwijzing) : Bool :=
  a.ernstigeBezwaren && a.grond.voldoet && a.bevelen.all (·.toegestaan) && a.schriftelijkMetRedenen && decide (a.duur ≤ 90) &&
    decide (a.verlengingen.length ≤ 3) && a.verlengingen.all (fun d => decide (d ≤ 90)) && (a.verlengingen.isEmpty || a.vervolgd)

/-- Art. 509hh lid 4: is zij op deze dag nog van kracht? Zij vervalt ook als het vonnis onherroepelijk is. -/
@[artikel "509hh" 4]
def Overlastaanwijzing.geldt (a : Overlastaanwijzing) (dagenSindsIngang : Nat) (vonnisOnherroepelijk : Bool) : Bool :=
  !vonnisOnherroepelijk && decide (dagenSindsIngang < a.duur + a.verlengingen.sum)

/-- **Zonder veroordeling kan een verdachte 360 dagen een gebieds- of contactverbod krijgen**, op bevel van de officier. -/
theorem art509hh_maximum (a : Overlastaanwijzing) (h : a.rechtmatig = true) : a.duur + a.verlengingen.sum ≤ 360 := by
  simp only [Overlastaanwijzing.rechtmatig, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, _⟩ := h
  have key : ∀ l : List Nat, l.all (fun d => decide (d ≤ 90)) = true → l.sum ≤ 90 * l.length := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl _
    | cons x xs ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih h.2
      simp only [List.sum_cons, List.length_cons]
      omega
  have := key _ h3
  omega

/-- Zonder vervolging houdt het na negentig dagen op. -/
theorem art509hh_zonderVervolging (a : Overlastaanwijzing) (h : a.rechtmatig = true) (v : a.vervolgd = false) : a.verlengingen = [] := by
  simp only [Overlastaanwijzing.rechtmatig, v, Bool.or_false, Bool.and_eq_true] at h
  exact List.isEmpty_iff.mp h.2

/-- Art. 509hh lid 4–6: de verdachte kan bij de rechtbank in beroep, met een raadsman; de zittingsrechter kan wijzigen of opheffen, en de officier past
aan bij nieuwe feiten. De wet noemt geen beroepstermijn. -/
@[artikel "509hh" 4, artikel "509hh" 5, artikel "509hh" 6]
def art509hh_opheffen (voorwaardenVervuld : Bool) : Bool := !voorwaardenVervuld

end Wetgeving.WetboekVanStrafvordering
