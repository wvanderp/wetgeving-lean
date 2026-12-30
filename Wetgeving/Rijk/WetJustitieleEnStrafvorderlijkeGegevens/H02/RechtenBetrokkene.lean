import Basis.Verwijzing
import Basis.Tijd

/-!
# Wet justitiële en strafvorderlijke gegevens: inzage en rectificatie

Bron: BWBR0014194, toestand 2026-09-01_0. Art. 18, 21 en 22. <https://wetten.overheid.nl/BWBR0014194/2026-09-01>
-/

namespace Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens

/-- Wat iemand over zijn eigen justitiële gegevens kan vragen (art. 18 en 22 lid 1 en 2). -/
@[artikel "18", artikel "22" 1, artikel "22" 2]
inductive Verzoek where
  | overzicht
  | rectificatie
  | vernietiging
  deriving DecidableEq, Repr

/-- Art. 18 en 22 lid 4: binnen hoeveel weken er antwoord is. -/
@[artikel "18", artikel "22" 4]
def Verzoek.weken : Verzoek → Nat
  | .overzicht => 6
  | .rectificatie | .vernietiging => 4

/-- Art. 21 lid 2: waarom een verzoek kan worden afgewezen. -/
@[artikel "21" 2]
inductive Afwijzingsgrond where
  /-- a -/ | gerechtelijkeProcedure
  /-- b -/ | opsporingEnVervolging
  /-- c -/ | openbareVeiligheid
  /-- d -/ | rechtenVanDerden
  /-- e -/ | nationaleVeiligheid
  /-- f: kennelijk ongegrond of buitensporig (art. 25 lid 2). -/ | ongegrondOfBuitensporig
  deriving DecidableEq, Repr

/-- Art. 21 lid 2 en 3: mag het verzoek worden afgewezen? Er is een grond, de afwijzing is daarvoor noodzakelijk en evenredig, en zij
staat met redenen op papier. -/
@[artikel "21" 2, artikel "21" 3]
def afwijzingMag (gronden : List Afwijzingsgrond) (noodzakelijkEnEvenredig schriftelijkMetRedenen : Bool) : Bool :=
  !gronden.isEmpty && noodzakelijkEnEvenredig && schriftelijkMetRedenen

/-- Art. 22 lid 3: afschermen in plaats van vernietigen, als de juistheid wordt betwist en niet is na te gaan, of als de gegevens als bewijs
moeten blijven. -/
@[artikel "22" 3]
def art22_lid3_afschermen (betwist nietTeVerifieren bewijsmateriaal : Bool) : Bool := (betwist && nietTeVerifieren) || bewijsmateriaal

/-- **Zonder grond geen afwijzing, en een grond alleen is niet genoeg.** Wie de juistheid betwist, krijgt pas afscherming als niemand kan nagaan wie
gelijk heeft. -/
theorem afwijzing_grenzen (n s : Bool) (g : Afwijzingsgrond) : afwijzingMag [] n s = false ∧ afwijzingMag [g] n s = (n && s) ∧
    art22_lid3_afschermen true false false = false ∧ art22_lid3_afschermen true true false = true ∧
    art22_lid3_afschermen false true false = false ∧ art22_lid3_afschermen false false true = true := by
  cases n <;> cases s <;> cases g <;> decide

end Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens
