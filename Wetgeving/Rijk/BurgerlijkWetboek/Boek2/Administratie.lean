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

/-- De laatste dag van een termijn van `n` maanden "na afloop van" een boekjaar of een andere termijn. De termijn begint op de dag
na `laatsteDag`, en eindigt dus op de dag vóór dezelfde datum, `n` maanden later. Bestaat die datum in de eindmaand niet, dan
eindigt zij op de laatste dag van die maand. -/
def maandenNaAfloop (laatsteDag : Dag) (n : Nat) : Dag :=
  let eersteDag := Kalender.datumVan (laatsteDag + 1)
  let zelfdeDatum := eersteDag.plusMaanden n
  if zelfdeDatum.dag = eersteDag.dag then zelfdeDatum.nr - 1 else zelfdeDatum.nr

/-- **Een termijn na een maandeinde eindigt ook op een maandeinde.** Loopt het boekjaar tot en met 30 juni, dan eindigen zes maanden
op 31 december en niet op de 30e; na 28 februari op 31 augustus. Twaalf maanden kunnen op 29 februari eindigen. Na een boekjaar
tot en met 30 december begint de termijn op de 31e; juni heeft geen 31e, dus zij eindigt op 30 juni. -/
theorem maandenNaAfloop_maandeinde :
    maandenNaAfloop (Datum.nr ⟨2025, 6, 30⟩) 6 = Datum.nr ⟨2025, 12, 31⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2025, 2, 28⟩) 6 = Datum.nr ⟨2025, 8, 31⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2025, 12, 31⟩) 6 = Datum.nr ⟨2026, 6, 30⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2023, 2, 28⟩) 12 = Datum.nr ⟨2024, 2, 29⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2025, 12, 30⟩) 6 = Datum.nr ⟨2026, 6, 30⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2026, 8, 30⟩) 6 = Datum.nr ⟨2027, 2, 28⟩ ∧
    maandenNaAfloop (Datum.nr ⟨2026, 1, 14⟩) 1 = Datum.nr ⟨2026, 2, 14⟩ := by decide +kernel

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

/-- Een stuk van het bestuur, voor de bewaarplicht van art. 2:10 lid 3. -/
@[artikel "2:10" 3]
inductive Administratiestuk where
  /-- Lid 1: de boeken, bescheiden en andere gegevensdragers van de administratie. -/
  | administratie
  /-- Lid 2: de op papier gestelde balans en staat van baten en lasten. -/
  | balansOfStaat
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:10 lid 3: de bewaarplicht geldt voor "de in de leden 1 en 2 bedoelde" stukken. -/
@[artikel "2:10" 3]
def Administratiestuk.bewaarplichtig (s : Administratiestuk) : Bool := s != .ander

/-- **Koppelpunt APV 3:17 lid 2 onder c**: een stuk dat bewaard moet worden (`behoortTotAdministratie`: een stuk van 2:10 lid 1
of 2, zie `Administratiestuk.bewaarplichtig`, of van 3:15i), mag op dag `t` niet ontbreken. `eindeTermijn` is de dag waarop de zeven
jaren zijn verstreken (reken met `Wetgeving.Kalender`); wanneer zij beginnen, zegt art. 2:10 niet. -/
@[artikel "2:10"]
def art2_10_bewaringNageleefd (wie : Administratieplichtige) (behoortTotAdministratie bewaard : Bool)
    (eindeTermijn t : Dag) : Bool :=
  !((art2_10_bewaarjaren wie).isSome && behoortTotAdministratie && decide (t < eindeTermijn)) ||
    bewaard

/-- Een exploitant heeft een bewaarplicht van zeven jaar, ook als natuurlijk persoon: even lang als een rechtspersoon. -/
theorem art3_15i_zelfdeTermijn : art2_10_bewaarjaren .bedrijfOfBeroep = some 7 ∧
    art2_10_bewaarjaren .bedrijfOfBeroep = art2_10_bewaarjaren .bestuurRechtspersoon := ⟨rfl, rfl⟩

/-- **Ook de balans blijft zeven jaar liggen**, niet alleen de boekhouding zelf. -/
theorem art2_10_lid3_balans (e : Dag) (h : 0 < e) :
    art2_10_bewaringNageleefd .bestuurRechtspersoon Administratiestuk.balansOfStaat.bewaarplichtig false e 0 = false ∧
    art2_10_bewaringNageleefd .bestuurRechtspersoon Administratiestuk.administratie.bewaarplichtig false e 0 = false ∧
    art2_10_bewaringNageleefd .bestuurRechtspersoon Administratiestuk.balansOfStaat.bewaarplichtig false e e = true ∧
    art2_10_bewaringNageleefd .bestuurRechtspersoon Administratiestuk.ander.bewaarplichtig false e 0 = true := by
  simp [art2_10_bewaringNageleefd, art2_10_bewaarjaren, Administratiestuk.bewaarplichtig, h]

/-- Art. 2:10 lid 1: de administratie wordt gevoerd naar de eisen van de werkzaamheden, en zij wordt zo gevoerd én zo bewaard
dat "te allen tijde de rechten en verplichtingen van de rechtspersoon kunnen worden gekend". -/
@[artikel "2:10" 1]
def art2_10_administratieNageleefd (naarEisenVanWerkzaamheden kenbaarUitAdministratie kenbaarUitBewaardeStukken : Bool) : Bool :=
  naarEisenVanWerkzaamheden && kenbaarUitAdministratie && kenbaarUitBewaardeStukken

/-- Art. 2:10a: het boekjaar is het kalenderjaar tenzij de statuten anders bepalen.
De statutaire einddatum wordt meegegeven als die voor dit boekjaar afwijkt. -/
@[artikel "2:10a"]
def art2_10a_eindeBoekjaar (jaar : Nat) (statutairEinde : Option Dag) : Dag :=
  statutairEinde.getD (Datum.nr ⟨jaar, 12, 31⟩)

/-- Art. 2:10 lid 2: onder voorbehoud van bijzondere regels moet het bestuur de
balans en staat van baten en lasten binnen zes maanden "na afloop van het boekjaar" op papier stellen; vóór die afloop kan het niet. -/
@[artikel "2:10" 2]
def art2_10_lid2_opTijd (eindeBoekjaar : Dag) (balansEnStaatOpPapier : Option Dag) : Bool :=
  balansEnStaatOpPapier.any fun d => decide (eindeBoekjaar < d ∧ d ≤ maandenNaAfloop eindeBoekjaar 6)

/-- Art. 2:10 lid 4: overbrengen naar een andere gegevensdrager kan bij juiste en
volledige weergave, voortdurende beschikbaarheid gedurende de bewaartermijn en
leesbaarheid binnen redelijke tijd. De papieren balans en staat zijn uitgezonderd. -/
@[artikel "2:10" 4]
def art2_10_lid4_magOverbrengen (papierenBalansOfStaat juistVolledig volledigBeschikbaar leesbaar : Bool) : Bool :=
  !papierenBalansOfStaat && juistVolledig && volledigBeschikbaar && leesbaar

/-- Een afwijkend boekjaar verschuift de termijn voor de papieren stukken.
De papieren balans mag ook bij volledig leesbare omzetting niet worden vervangen.
Een goed gevoerde administratie die slecht is bewaard, voldoet niet. -/
theorem art2_10_boekjaarEnOverbrenging :
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 none) (some (Datum.nr ⟨2026, 6, 30⟩)) = true ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 none) (some (Datum.nr ⟨2026, 7, 1⟩)) = false ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 (some (Datum.nr ⟨2025, 6, 30⟩)))
      (some (Datum.nr ⟨2026, 6, 30⟩)) = false ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 (some (Datum.nr ⟨2025, 6, 30⟩)))
      (some (Datum.nr ⟨2025, 12, 31⟩)) = true ∧
    art2_10_lid2_opTijd (art2_10a_eindeBoekjaar 2025 none) (some (Datum.nr ⟨2025, 12, 31⟩)) = false ∧
    art2_10_lid4_magOverbrengen true true true true = false ∧
    art2_10_lid4_magOverbrengen false true true true = true ∧
    art2_10_administratieNageleefd true false true = false ∧ art2_10_administratieNageleefd true true false = false ∧
    art2_10_administratieNageleefd false true true = false ∧ art2_10_administratieNageleefd true true true = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
