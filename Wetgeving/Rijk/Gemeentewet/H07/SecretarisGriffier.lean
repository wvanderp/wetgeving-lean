import Wetgeving.Rijk.Gemeentewet.H05.Commissies

/-!
# Gemeentewet, hoofdstuk VII: de secretaris en de griffier (art. 100–107e)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De verboden handelingen (art. 101) staan in `H02/Samenstelling.lean`.
-/

namespace Wetgeving.Gemeentewet

/-- Art. 100 lid 1: elke gemeente heeft een secretaris en een griffier. -/
@[artikel "100" 1]
inductive Ondersteuner where
  | secretaris | griffier
  deriving DecidableEq, Repr

/-- Art. 100, 106 lid 2 en 107d lid 2: secretaris en griffier zijn er allebei en zijn niet dezelfde persoon. Dat geldt ook voor hun
vervangers. -/
@[artikel "100" 1, artikel "100" 2, artikel "106" 2, artikel "107d" 2]
def art100_voldaan {P : Type} [DecidableEq P] (secretaris griffier : Option P) : Bool :=
  secretaris.isSome && griffier.isSome && secretaris != griffier

/-- Zelfs in de kleinste gemeente kan één persoon niet beide functies vervullen, ook niet als vervanger. -/
theorem art100_tweePersonen {P : Type} [DecidableEq P] (p : P) : art100_voldaan (some p) (some p) = false := by
  simp [art100_voldaan]

/-- Art. 102, 106 lid 1, 107 lid 1 en 107d lid 1: wie de functionaris aanwijst en zijn vervanging regelt. -/
@[artikel "102", artikel "106" 1, artikel "107" 1, artikel "107d" 1]
def Ondersteuner.aanwijzer : Ondersteuner → Orgaan
  | .secretaris => .college
  | .griffier => .raad

/-- Art. 102 en 107 lid 1: de aanwijzing eindigt van rechtswege op de dag waarop de functie geen deel meer is van zijn werk. -/
@[artikel "102", artikel "107" 1]
def aanwijzingGeldt (aangewezen : Dag) (functieGeenDeelVanWerkVanaf : Option Dag) (dag : Dag) : Bool :=
  decide (aangewezen ≤ dag) && functieGeenDeelVanWerkVanaf.all (fun d => decide (dag < d))

/-- Art. 103 lid 1 en 107a lid 1: wie de functionaris bijstaat. -/
@[artikel "103" 1, artikel "107a" 1]
def Ondersteuner.staatBij (f : Ondersteuner) (o : Orgaan) : Bool :=
  match f with
  | .secretaris => o != .raad
  | .griffier => o == .raad

/-- Elk orgaan heeft precies één ondersteuner. Een commissie volgt het orgaan dat haar instelde. -/
theorem Ondersteuner.precies (o : Orgaan) :
    Ondersteuner.secretaris.staatBij o = !Ondersteuner.griffier.staatBij o := by cases o <;> decide

/-- Art. 103 lid 1 en 107a lid 1: bij een commissie. -/
@[artikel "103" 1, artikel "107a" 1]
def Ondersteuner.staatCommissieBij (f : Ondersteuner) (c : Commissie) : Bool := f.staatBij c.insteller

/-- Art. 103 lid 2 en 107a lid 2: de instructie komt van het orgaan dat aanwijst. -/
@[artikel "103" 2, artikel "107a" 2]
def Ondersteuner.instructieDoor (f : Ondersteuner) : Orgaan := f.aanwijzer

/-- Art. 104 en 107b: bij welke vergadering de functionaris aanwezig is. -/
@[artikel "104", artikel "107b"]
def Ondersteuner.aanwezigBij : Ondersteuner → Orgaan
  | .secretaris => .college
  | .griffier => .raad

/-- Wie een arbeidsovereenkomst laat aangaan, wijzigen of beëindigen (art. 107 lid 2 en 107e lid 2). -/
@[artikel "107" 2, artikel "107e" 2]
inductive Personeel where
  | griffier | griffiemedewerker
  /-- Ander personeel: het college (art. 160 lid 1 onder d). -/
  | overig
  deriving DecidableEq, Repr

@[inherit_doc Personeel, artikel "107" 2, artikel "107e" 1, artikel "107e" 2]
def Personeel.werkgeversbesluit : Personeel → Orgaan
  | .griffier | .griffiemedewerker => .raad
  | .overig => .college

end Wetgeving.Gemeentewet
