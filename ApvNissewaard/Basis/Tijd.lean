/-!
# Basis: tijd

Gedeelde begrippen voor tijd die in veel APV-artikelen terugkomen.

* `Weekdag`: maandag t/m zondag.
* `Moment`: een weekdag plus een kloktijd in minuten sinds middernacht (`0 ≤ minuut < 1440`).
* `Dag`: een kalenderdag als natuurlijk getal (dagnummer). We gebruiken dit voor termijnen.
  Een echte kalender met de jaarwisseling, zomertijd enzovoort komt later.
* `tussen van tot t`: de vaste lezing van "tussen X uur en Y uur" (zie `Interpretatie`).
-/

namespace Apv

inductive Weekdag where
  | maandag | dinsdag | woensdag | donderdag | vrijdag | zaterdag | zondag
  deriving DecidableEq, Repr

namespace Weekdag

def isWeekend : Weekdag → Bool
  | zaterdag | zondag => true
  | _ => false

def alle : List Weekdag := [maandag, dinsdag, woensdag, donderdag, vrijdag, zaterdag, zondag]

end Weekdag

/-- Kloktijd `h:m` als minuten sinds middernacht. -/
def hm (h m : Nat) : Nat := h * 60 + m

/-- Een moment in de week: weekdag en minuut van de dag. -/
structure Moment where
  dag : Weekdag
  minuut : Nat
  geldig : minuut < 1440

/-- Een kalenderdag als dagnummer. Termijnen worden in dagen geteld. -/
abbrev Dag := Nat

/-- Een termijn in weken, omgerekend naar dagen. -/
def weken (n : Nat) : Nat := 7 * n

/-!
## Interpretatie van "tussen X en Y uur"

De APV zegt niet of de grenzen meetellen. We kiezen hier het **halfopen** interval `[X, Y)`:
om precies 01.00 uur geldt de sluiting, om precies 06.00 uur niet meer. Een andere lezing
vervang je door alleen deze definitie aan te passen.
-/

/-- `t` ligt in het halfopen interval `[van, tot)`. -/
def tussen (van tot t : Nat) : Prop := van ≤ t ∧ t < tot

instance (van tot t : Nat) : Decidable (tussen van tot t) := by
  unfold tussen; infer_instance

end Apv
