import Basis.Looptijd

/-!
# Basis: tijd

Gedeelde begrippen voor tijd die in veel APV-artikelen terugkomen. Datums, weekdagen en
dagnummers zijn die van `Basis/Kalender`, zodat de APV en de wetten waarnaar zij
verwijst met dezelfde dag rekenen.

* `Dag`: een kalenderdag als dagnummer (dag 0 = maandag 1 januari van het jaar 1).
* `Moment`: een kalenderdag plus een kloktijd in minuten sinds middernacht (`0 ≤ minuut < 1440`).
  De weekdag is `t.weekdag`, de datum `t.datum`.
* `Tijdstip` (minuten sinds dag 0): voor termijnen in uren, zie `Moment.tijdstip`.
* `tussen van tot t`: de vaste lezing van "tussen X uur en Y uur" (zie `Interpretatie`).

Wettelijke tijd: de overgang naar zomer- en wintertijd is niet gemodelleerd; elke dag telt 1440
minuten.
-/

namespace Wetgeving.APVNissewaard2020

export Wetgeving (Dag weken Datum Weekdag peildatum voorbeelddag)

/-- Kloktijd `h:m` als minuten sinds middernacht. -/
def hm (h m : Nat) : Nat := h * 60 + m

/-- Een moment: kalenderdag en minuut van de dag. -/
structure Moment where
  dag : Dag
  minuut : Nat
  geldig : minuut < 1440

namespace Moment

/-- De weekdag van het moment. -/
def weekdag (t : Moment) : Weekdag := Wetgeving.Kalender.weekdag t.dag

/-- De datum van het moment. -/
def datum (t : Moment) : Datum := Wetgeving.Kalender.datumVan t.dag

/-- Het moment op datum `d` om `uur:minuut`. -/
def op (d : Datum) (uur minuut : Nat) (h : hm uur minuut < 1440 := by decide) : Moment :=
  ⟨d.nr, hm uur minuut, h⟩

/-- Voor voorbeelden: de dag `w` in de week van de voorbeelddag, maandag 5 tot en met zondag
11 februari 2024. Een week zonder feestdagen. -/
def inPeilweek (w : Weekdag) (uur minuut : Nat) (h : hm uur minuut < 1440 := by decide) : Moment :=
  op ⟨2024, 2, match w with
    | .maandag => 5 | .dinsdag => 6 | .woensdag => 7 | .donderdag => 8
    | .vrijdag => 9 | .zaterdag => 10 | .zondag => 11⟩ uur minuut h

theorem inPeilweek_weekdag (w : Weekdag) (uur minuut : Nat) (h : hm uur minuut < 1440) :
    (inPeilweek w uur minuut h).weekdag = w := by
  cases w <;> simp only [inPeilweek, op, weekdag] <;> decide

/-- Minuten sinds het begin van dag 0. -/
def tijdstip (t : Moment) : Nat := t.dag * 1440 + t.minuut

/-- Het moment van een aantal minuten sinds het begin van dag 0. -/
def vanTijdstip (n : Nat) : Moment := ⟨n / 1440, n % 1440, Nat.mod_lt _ (by decide)⟩

theorem tijdstip_vanTijdstip (n : Nat) : (vanTijdstip n).tijdstip = n := by
  simp only [vanTijdstip, tijdstip]; omega

theorem vanTijdstip_tijdstip (t : Moment) : vanTijdstip t.tijdstip = t := by
  obtain ⟨d, m, h⟩ := t
  have key : ∀ a b : Nat, b < 1440 → (a * 1440 + b) / 1440 = a ∧ (a * 1440 + b) % 1440 = b := by
    omega
  obtain ⟨h1, h2⟩ := key d m h
  simp only [vanTijdstip, tijdstip, h1, h2]

end Moment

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

end Wetgeving.APVNissewaard2020
