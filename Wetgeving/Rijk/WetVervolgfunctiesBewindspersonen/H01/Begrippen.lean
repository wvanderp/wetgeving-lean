import Basis.Verwijzing
import Wetgeving.Rijk.Grondwet.H02.Ministers

/-!
# Wet regels integriteit en vervolgfuncties bewindspersonen, art. 1, 1a, 8 en 10

Bron: BWBR0051611, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0051611/2026-02-20>
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

open Kalender (jarenLater)

/-- Art. 10: de citeertitel. -/
@[artikel "10"]
def art10_citeertitel : String := "Wet regels integriteit en vervolgfuncties bewindspersonen"

/-- Werk voor een ministerie, met de laatste dag daarvan. -/
@[artikel "1"]
structure Ambtsperiode where
  ministerie : Nat
  laatsteDag : Dag
  deriving DecidableEq, Repr

/-- Art. 1: een gewezen bewindspersoon, "aan wie door Ons ontslag is verleend". Na meer ambten telt het laatste ontslag; zie de README. -/
@[artikel "1"]
structure Gewezen where
  ontslag : Dag
  werk : List Ambtsperiode
  /-- Art. 3 lid 1: andere ministeries, bij welker beleidsterreinen de persoon "intensief en meer dan incidenteel" betrokken was. Een oordeel. -/
  betrokkenBij : List Nat := []
  /-- Art. 4 lid 1: beleidsterreinen (ministerie, terrein) waarover de persoon "intensief en meer dan incidenteel" contact had. Een oordeel. -/
  contactOver : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Art. 1: een voormalig ministerie, waarvoor "binnen de periode van twee jaar voor zijn ontslag" is gewerkt. -/
@[artikel "1"]
def Gewezen.voormalig (g : Gewezen) (ministerie : Nat) : Bool :=
  g.werk.any fun w => w.ministerie == ministerie && decide (g.ontslag ≤ jarenLater w.laatsteDag 2)

/-- De twee jaar na het ontslag, in art. 2 lid 1 en 10, 3 lid 1 en 4 lid 1. De dag precies twee jaar later telt nog mee. -/
@[artikel "2" 1, artikel "2" 10, artikel "3" 1, artikel "4" 1]
def binnenTweeJaar (ontslag op : Dag) : Bool := decide (ontslag ≤ op) && decide (op ≤ jarenLater ontslag 2)

/-- Art. 1: een dienstverband is elke titel "op grond waarvan tegen betaling opgedragen taken worden verricht", dus ook een losse opdracht. -/
@[artikel "1"]
def art1_dienstverband (tegenBetaling opgedragenTaken : Bool) : Bool := tegenBetaling && opgedragenTaken

/-! ## Art. 1a: de gedragscode -/

/-- Art. 1a: voor wie de gedragscode geldt. Art. 1: een bewindspersoon is een minister of staatssecretaris. -/
@[artikel "1", artikel "1a"]
def art1a_geldtVoor (p : Grondwet.Persoon) : Bool := p.isBewindspersoon

/-- Art. 1a: de Minister-President stelt haar vast, "in overeenstemming met het gevoelen van de ministerraad". -/
@[artikel "1a"]
def art1a_vastgesteld (door : Grondwet.Persoon) (ministerraadStemtIn : Bool) : Bool :=
  door == Grondwet.art45_lid2_voorzitter && ministerraadStemtIn

/-- **Staatssecretarissen zijn aan de gedragscode gebonden, maar zitten niet in de ministerraad die ermee instemt.** Voor ministers vallen die
twee samen. De Minister-President kan haar niet alleen vaststellen, en een andere minister helemaal niet. -/
theorem art1a_gebondenZonderStem (p : Grondwet.Persoon) :
    ((art1a_geldtVoor p = true ∧ Grondwet.art45_lid1_inMinisterraad p = false) ↔ ∃ n, p = .staatssecretaris n) ∧
      art1a_vastgesteld .ministerPresident false = false ∧ ∀ n b, art1a_vastgesteld (.minister n) b = false := by
  refine ⟨?_, rfl, fun _ _ => rfl⟩
  cases p <;> simp [art1a_geldtVoor, Grondwet.Persoon.isBewindspersoon, Grondwet.art45_lid1_inMinisterraad, Grondwet.Persoon.isMinister]

/-! ## Art. 8: evaluatie -/

/-- De dag waarop de wet in werking trad. -/
@[artikel "9"]
def art9_inwerking : Datum := ⟨2026, 2, 20⟩

/-- Art. 8: het verslag aan de Staten-Generaal is er "binnen drie jaar na de inwerkingtreding". -/
@[artikel "8"]
def art8_verslagUiterlijk : Dag := jarenLater art9_inwerking.nr 3

/-- Het verslag moet er uiterlijk op 20 februari 2029 zijn. De eersten die na de inwerkingtreding ontslag kregen, zijn dan een jaar vrij van de regels. -/
theorem art8_datum : art8_verslagUiterlijk = Datum.nr ⟨2029, 2, 20⟩ ∧
    binnenTweeJaar art9_inwerking.nr (Datum.nr ⟨2028, 2, 20⟩) = true ∧
    binnenTweeJaar art9_inwerking.nr (Datum.nr ⟨2028, 2, 21⟩) = false := by decide +kernel

end Wetgeving.WetVervolgfunctiesBewindspersonen
