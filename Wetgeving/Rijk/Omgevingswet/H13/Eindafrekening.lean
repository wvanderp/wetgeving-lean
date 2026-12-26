import Basis.Verwijzing

/-!
# Omgevingswet, art. 13.14 en 13.20: regels over de kosten en de eindafrekening

Bron: BWBR0037885, toestand van 1 juli 2026. Bedragen in centen.
-/

namespace Wetgeving.Omgevingswet

/-- Waar de regels over kostenverhaal met een tijdvak staan (art. 13.14 lid 1 en 3). -/
@[artikel "13.14" 1, artikel "13.14" 3]
inductive Kostenverhaalsregel where
  /-- Lid 1. -/
  | inOmgevingsplan
  /-- Lid 3 onder a: bij een omgevingsvergunning voor een buitenplanse omgevingsplanactiviteit. -/
  | bijOmgevingsvergunning
  /-- Lid 3 onder b. -/
  | inProjectbesluit
  deriving DecidableEq, Repr

/-- Art. 13.20 lid 1 en 2: na de eindafrekening hoeft niemand bij te betalen. Is de opnieuw berekende geldsom "meer dan vijf procent lager" dan de
betaalde, dan volgt terugbetaling van het verschil boven vijf procent. Zonder rente; afgerond naar beneden op een cent. -/
@[artikel "13.20" 1, artikel "13.20" 2]
def art13_20_lid2_terugbetaling (betaald opnieuwBerekend : Nat) : Nat :=
  if 100 * opnieuwBerekend < 95 * betaald then (95 * betaald - 100 * opnieuwBerekend) / 100 else 0

/-- Precies vijf procent lager geeft niets terug; elk procent daaronder wel. Er komt nooit meer terug dan het verschil. -/
theorem art13_20_grens (b n : Nat) :
    art13_20_lid2_terugbetaling 10000 9500 = 0 ∧ art13_20_lid2_terugbetaling 10000 9400 = 100 ∧
      art13_20_lid2_terugbetaling b n ≤ b - n := by
  refine ⟨rfl, rfl, ?_⟩
  unfold art13_20_lid2_terugbetaling
  split <;> omega

end Wetgeving.Omgevingswet
