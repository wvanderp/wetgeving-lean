import Basis.Verwijzing
import Basis.Kalender

/-!
# Burgerlijk Wetboek 2:10 en 3:15i: administratie en bewaartermijn

Bronnen, geldend op 25 december 2026: Boek 2 (BWBR0003045, toestand 1 juli 2026) art. 2:10
en 2:10a; Boek 3 (BWBR0005291, toestand 1 juli 2025) art. 3:15i.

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

/-- Art. 2:10 lid 1: aan de eisen van de werkzaamheden aangepaste administratie
die op ieder moment de rechten en verplichtingen kenbaar maakt. -/
@[artikel "2:10" 1]
def art2_10_administratieNageleefd (naarEisenVanWerkzaamheden rechtenEnPlichtenSteedsKenbaar : Bool) : Bool :=
  naarEisenVanWerkzaamheden && rechtenEnPlichtenSteedsKenbaar

/-- Art. 2:10a: het boekjaar is het kalenderjaar tenzij de statuten anders bepalen.
De statutaire einddatum wordt meegegeven als die voor dit boekjaar afwijkt. -/
@[artikel "2:10a"]
def art2_10a_eindeBoekjaar (jaar : Nat) (statutairEinde : Option Dag) : Dag :=
  statutairEinde.getD (Datum.nr ⟨jaar, 12, 31⟩)

/-- Art. 2:10 lid 2: onder voorbehoud van bijzondere regels moet het bestuur de
balans en staat van baten en lasten binnen zes maanden na het boekjaar op papier stellen. -/
@[artikel "2:10" 2]
def art2_10_lid2_opTijd (eindeBoekjaar : Dag) (balansEnStaatOpPapier : Option Dag) : Bool :=
  balansEnStaatOpPapier.any (· ≤ Kalender.maandenLater eindeBoekjaar 6)

/-- Art. 2:10 lid 4: overbrengen naar een andere gegevensdrager kan bij juiste en
volledige weergave, voortdurende beschikbaarheid gedurende de bewaartermijn en
leesbaarheid binnen redelijke tijd. De papieren balans en staat zijn uitgezonderd. -/
@[artikel "2:10" 4]
def art2_10_lid4_magOverbrengen (papierenBalansOfStaat juistVolledig volledigBeschikbaar leesbaar : Bool) : Bool :=
  !papierenBalansOfStaat && juistVolledig && volledigBeschikbaar && leesbaar

/-- Een afwijkend boekjaar verschuift de termijn voor de papieren stukken.
De papieren balans mag ook bij volledig leesbare omzetting niet worden vervangen. -/
theorem art2_10_boekjaarEnOverbrenging :
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 none) (some (Datum.nr ⟨2026, 6, 30⟩)) = true ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 none) (some (Datum.nr ⟨2026, 7, 1⟩)) = false ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 (some (Datum.nr ⟨2025, 6, 30⟩)))
      (some (Datum.nr ⟨2026, 6, 30⟩)) = false ∧
    art2_10_lid4_magOverbrengen true true true true = false ∧
    art2_10_lid4_magOverbrengen false true true true = true ∧
    art2_10_administratieNageleefd true false = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
