import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek 2:10 en 3:15i: administratie en bewaartermijn

Bronnen, geldend op 9 februari 2024: Boek 2 (BWBR0003045, toestand 1 januari 2024) art. 2:10
lid 1 en 3; Boek 3 (BWBR0005291, toestand 25 juni 2023) art. 3:15i.

APV 3:17 lid 2 onder c: de bedrijfsadministratie wordt "met inachtneming van de wettelijke
termijnen" bewaard. De plicht van 2:10 rust op het bestuur van een rechtspersoon, die van 3:15i op
ieder die een bedrijf of zelfstandig een beroep uitoefent; de termijn is gelijk.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie de administratie voert. -/
inductive Administratieplichtige where
  /-- 2:10: het bestuur van een rechtspersoon. -/
  | bestuurRechtspersoon
  /-- 3:15i: wie een bedrijf of zelfstandig een beroep uitoefent. -/
  | bedrijfOfBeroep
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:10 lid 3 ("gedurende zeven jaren") en 3:15i lid 2: de bewaartermijn in jaren. -/
@[artikel "2:10" 3]
def art2_10_bewaarjaren : Administratieplichtige → Option Nat
  | .geen => none
  | _ => some 7

/-- **Koppelpunt APV 3:17 lid 2 onder c**: een stuk dat tot de administratie van 2:10 lid 1 of
3:15i lid 1 behoort, mag op dag `t` niet ontbreken. `eindeTermijn` is de dag waarop de zeven
jaren zijn verstreken (reken met `Wetgeving.Kalender`); wanneer zij beginnen, zegt art. 2:10 niet. -/
@[artikel "2:10"]
def art2_10_bewaringNageleefd (wie : Administratieplichtige) (behoortTotAdministratie bewaard : Bool)
    (eindeTermijn t : Dag) : Bool :=
  !((art2_10_bewaarjaren wie).isSome && behoortTotAdministratie && decide (t < eindeTermijn)) ||
    bewaard

/-- Een exploitant heeft een bewaarplicht, ook als natuurlijk persoon. -/
theorem art3_15i_zelfdeTermijn :
    art2_10_bewaarjaren .bedrijfOfBeroep = art2_10_bewaarjaren .bestuurRechtspersoon := rfl

end Wetgeving.BurgerlijkWetboek
