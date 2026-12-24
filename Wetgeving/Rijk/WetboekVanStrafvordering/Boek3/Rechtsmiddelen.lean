import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wetboek van Strafvordering, Boek 3: rechtsmiddelen en onherroepelijkheid

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 408 leden 1–2 (hoger beroep) en 432
leden 1–2 (cassatie). Beide artikelen hebben dezelfde opbouw. Of tegen een uitspraak een gewoon
rechtsmiddel openstaat, staat in `Boek3.HogerBeroep` (art. 404) en `Boek3.Cassatie` (art. 427); hier is het een feit.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Wat er na een uitspraak met het gewone rechtsmiddel is gebeurd. -/
inductive Rechtsmiddel where
  /-- Er staat geen gewoon rechtsmiddel (meer) open, zoals na een arrest van de Hoge Raad. -/
  | staatNietOpen
  | nietIngesteld
  | aanhangig
  | ingetrokken (dag : Dag)
  /-- Er is op beslist; de nieuwe uitspraak heeft haar eigen termijn. -/
  | beslist
  deriving DecidableEq, Repr

/-- Een rechterlijke einduitspraak in een strafzaak. -/
structure Einduitspraak where
  datum : Dag
  /-- Lid 1 onder a–d: in persoon opgeroepen, verschenen, anderszins vooraf bekend met de
  zitting, of het bijzondere geval onder d. -/
  termijnVanafUitspraak : Bool
  /-- Lid 2: de dag waarop blijkt dat de verdachte de uitspraak kent. -/
  bekendGebleken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 408 leden 1–2 en 432 leden 1–2: de laatste dag van de termijn van veertien dagen, met de
correctie van de Algemene termijnenwet. `none`: de termijn loopt nog niet. -/
@[artikel "408" 1, artikel "408" 2, artikel "432" 1, artikel "432" 2]
def art408_432_laatsteDag (u : Einduitspraak) : Option Dag :=
  (if u.termijnVanafUitspraak then some u.datum else u.bekendGebleken).map
    (fun d => AlgemeneTermijnenwet.verschuif (d + 14))

/-- De dag met ingang waarvan de uitspraak onherroepelijk is. De wet definieert het begrip niet;
art. 6:1:16 lid 1 noemt de maatstaf: geen gewoon rechtsmiddel staat nog open of loopt nog. -/
def Einduitspraak.onherroepelijkVanaf (u : Einduitspraak) : Rechtsmiddel → Option Dag
  | .staatNietOpen => some u.datum
  | .nietIngesteld => (art408_432_laatsteDag u).map (· + 1)
  | .ingetrokken d => some d
  | .aanhangig | .beslist => none

def Einduitspraak.onherroepelijkOp (u : Einduitspraak) (r : Rechtsmiddel) (nu : Dag) : Bool :=
  (u.onherroepelijkVanaf r).any (fun d => decide (d ≤ nu))

/-- Een verstekvonnis waarvan niet blijkt dat de verdachte het kent, wordt niet onherroepelijk
door tijdsverloop alleen. -/
theorem onherroepelijk_verstekOnbekend (d nu : Dag) :
    Einduitspraak.onherroepelijkOp ⟨d, false, none⟩ .nietIngesteld nu = false := rfl

set_option maxRecDepth 8000 in
/-- Uitspraak op 26 april 2024: de veertiende dag is vrijdag 10 mei, gelijkgesteld met een
feestdag. De termijn loopt door tot en met maandag 13 mei. -/
example : (art408_432_laatsteDag ⟨(Datum.nr ⟨2024, 4, 26⟩), true, none⟩) =
    some (Datum.nr ⟨2024, 5, 13⟩) := by decide

end Wetgeving.WetboekVanStrafvordering
