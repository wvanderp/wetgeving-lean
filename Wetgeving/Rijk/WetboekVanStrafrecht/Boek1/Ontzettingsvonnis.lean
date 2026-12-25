import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.BijkomendeStraffen

/-!
# Wetboek van Strafrecht, Boek 1: een uitgesproken ontzetting in de tijd (art. 28 en 31)

Bron: BWBR0001854, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

`Ontzetting` zegt of de rechter een ontzetting kan uitspreken. Hier staat wat daarna geldt: van wanneer tot wanneer is
iemand zijn recht kwijt? De Kieswet, de Gemeentewet en de Grondwet bouwen daarop voort.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een vonnis of arrest waarin de rechter een ontzetting uitsprak naast een gevangenisstraf. -/
@[artikel "31"]
structure Ontzettingsvonnis where
  ontzetting : Ontzetting
  /-- De dag waarop de veroordeling onherroepelijk werd; `none`: dat is zij nog niet. -/
  onherroepelijkOp : Option Dag := none
  /-- De dag waarop de uitspraak ten uitvoer kan worden gelegd, als dat een andere dag is. -/
  uitvoerbaarOp : Option Dag := none
  /-- De duur die de rechter bepaalde, in dagen; `none`: voor het leven. -/
  duur : Option Nat
  deriving DecidableEq, Repr

/-- Art. 31 lid 2: de dag van ingang. Zolang de veroordeling niet onherroepelijk is, gaat de ontzetting hier niet in; voor andere
rechten dan het kiesrecht kan dat eerder zijn als de uitspraak al uitvoerbaar is. -/
@[artikel "31" 2]
def Ontzettingsvonnis.ingang (v : Ontzettingsvonnis) : Option Dag :=
  if v.ontzetting.recht == .kiesrecht then v.onherroepelijkOp.map fun o => art31_lid2_ingang .kiesrecht o (v.uitvoerbaarOp.getD o)
  else v.uitvoerbaarOp.orElse fun _ => v.onherroepelijkOp

/-- Art. 31: geldt de ontzetting op deze dag? -/
@[artikel "31" 1, artikel "31" 2]
def Ontzettingsvonnis.geldtOp (v : Ontzettingsvonnis) (dag : Dag) : Bool :=
  v.ingang.any fun i => decide (i ≤ dag) && v.duur.all fun n => decide (dag < i + n)

/-- Art. 28, 29 en 31 lid 1: mocht de rechter deze ontzetting voor deze duur uitspreken? -/
@[artikel "28", artikel "29", artikel "31" 1]
def Ontzettingsvonnis.volgensDeWet (v : Ontzettingsvonnis) : Bool :=
  v.ontzetting.mogelijk &&
    match art31_lid1_duur (some (v.ontzetting.gevangenisstraf.elim .levenslang .gevangenisstraf)), v.duur with
    | some .levenslang, none => true
    | some (.tussen kortst langst), some n => decide (kortst ≤ n) && decide (n ≤ langst)
    | _, _ => false

/-- Ontzetting van het kiesrecht vraagt een jaar gevangenisstraf en duurt twee jaar langer dan die straf. Wie zijn kiesrecht verliest,
is het dus ten minste drie jaar kwijt, te rekenen vanaf de dag dat de veroordeling onherroepelijk is. -/
theorem Ontzettingsvonnis.kiesrecht_drieJaar (v : Ontzettingsvonnis) (hr : v.ontzetting.recht = .kiesrecht)
    (hw : v.volgensDeWet = true) (o dag : Dag) (ho : v.onherroepelijkOp = some o) (h1 : o ≤ dag) (h2 : dag < o + jaar 3) :
    v.geldtOp dag = true := by
  obtain ⟨⟨r, bij, amb, straf, ben, bijz⟩, onh, uitv, duur⟩ := v
  simp only at hr ho
  subst hr ho
  simp only [volgensDeWet, Ontzetting.mogelijk, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨_, hs⟩, _⟩, hd⟩ := hw
  simp only [geldtOp, ingang, art31_lid2_ingang]
  cases straf with
  | none => cases duur <;> simp_all [art31_lid1_duur]
  | some d =>
    cases duur with
    | none => simp [art31_lid1_duur] at hd
    | some n =>
      simp [art31_lid1_duur, jaar, maand] at hd hs h2 ⊢
      exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (by omega) o)⟩

end Wetgeving.WetboekVanStrafrecht
