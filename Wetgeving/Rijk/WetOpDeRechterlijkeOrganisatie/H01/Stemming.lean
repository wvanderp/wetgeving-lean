/-!
# Stemmen in een college

Het gerechtsbestuur (art. 17), de Raad voor de rechtspraak (art. 87) en het College van procureurs-generaal (art. 131) beslissen op
dezelfde manier: een quorum, een meerderheid van stemmen en bij staking de stem van de voorzitter. Het quorum verschilt.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Een stemming over een voorstel. Ieder die aanwezig is, stemt voor of tegen. -/
structure Stemming where
  voor : Nat
  tegen : Nat
  /-- De stem van de voorzitter (president); `none` als hij er niet is. Zijn stem telt mee in `voor` of `tegen`. -/
  voorzitter : Option Bool
  deriving DecidableEq, Repr

/-- De stem van de voorzitter zit in de telling. -/
def Stemming.klopt (s : Stemming) : Bool :=
  match s.voorzitter with
  | some true => decide (1 ≤ s.voor)
  | some false => decide (1 ≤ s.tegen)
  | none => true

def Stemming.aanwezig (s : Stemming) : Nat := s.voor + s.tegen

/-- Meerderheid van stemmen; staken de stemmen, dan geeft die van de voorzitter de doorslag. `none`: geen beslissing, omdat de
stemmen staken en de voorzitter er niet is. -/
def Stemming.uitslag (s : Stemming) : Option Bool :=
  if s.tegen < s.voor then some true else if s.voor < s.tegen then some false else s.voorzitter

/-- Een meerderheid waar de voorzitter bij hoort (art. 31 lid 2 en 35 lid 6). -/
def Stemming.meerderheidMetVoorzitter (s : Stemming) : Bool := decide (s.tegen < s.voor) && s.voorzitter == some true

/-- Bij een oneven aantal stemmers staken de stemmen nooit. -/
theorem Stemming.oneven_beslist (s : Stemming) (h : s.aanwezig % 2 = 1) : s.uitslag.isSome = true := by
  unfold Stemming.aanwezig at h
  unfold Stemming.uitslag
  split
  · rfl
  · split
    · rfl
    · omega

/-- Met twee aanwezigen, onder wie de voorzitter, beslist de voorzitter altijd. -/
theorem Stemming.tweeAanwezig (s : Stemming) (h : s.aanwezig = 2) (b : Bool) (hv : s.voorzitter = some b) (k : s.klopt = true) :
    s.uitslag = some b := by
  obtain ⟨v, t, z⟩ := s
  simp only [Stemming.aanwezig] at h
  simp only at hv
  subst hv
  cases b <;> simp only [Stemming.klopt, decide_eq_true_eq] at k <;> simp only [Stemming.uitslag]
  · split
    · omega
    · split <;> rfl
  · split
    · rfl
    · split
      · omega
      · rfl

end Wetgeving.WetOpDeRechterlijkeOrganisatie
