import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit categorieën vechtsportwedstrijden en vechtsportgala's

Besluit van de burgemeester van Nissewaard van 22 februari 2023 op grond van APV 2:24 lid 2 onder f.
Bron: Gemeenteblad 2023, 83132 (24 februari 2023).
-/

namespace Wetgeving.VechtsportNissewaard

/-- De vechtsporten die art. 1 noemt, en andere. -/
inductive Vechtsport where
  /-- Mixed Martial Arts (gemengde vechtkunst). -/
  | mixedMartialArts
  | freeFight
  | valeTudo
  /-- Kooigevecht. -/
  | cageFight
  /-- Kickboksen, in elke variant. -/
  | kickboksen
  /-- Muay Thai (thaiboksen), in elke variant. -/
  | muayThai
  /-- Een andere vechtsport, zoals boksen of judo. -/
  | andere (naam : String)
  deriving DecidableEq, Repr

/-- Art. 1, eerste categorie: Mixed Martial Arts, waaronder in ieder geval Free Fight, Vale Tudo en
Cage Fight. -/
@[artikel "1"]
def art1_mixedMartialArts : Vechtsport → Bool
  | .mixedMartialArts | .freeFight | .valeTudo | .cageFight => true
  | _ => false

/-- Art. 1, tweede categorie: kickboksen en Muay Thai in al hun varianten. -/
@[artikel "1"]
def art1_kickboksenOfMuayThai : Vechtsport → Bool
  | .kickboksen | .muayThai => true
  | _ => false

/-- Art. 2: in werking op de dag na de bekendmaking van 24 februari 2023. -/
@[artikel "2"]
def art2_looptijd : Looptijd := ⟨⟨2023, 2, 25⟩, none⟩

/-- Koppelpunt voor APV 2:24 lid 2 f: de vechtsport valt op datum `op` in een aangewezen categorie. -/
@[artikel "1"]
def art1_aangewezen (v : Vechtsport) (op : Datum) : Bool :=
  art2_looptijd.geldtOp op && (art1_mixedMartialArts v || art1_kickboksenOfMuayThai v)

/-- Op de peildatum zijn precies de genoemde sporten aangewezen; boksen en judo niet. -/
theorem art1_peildatum (v : Vechtsport) :
    art1_aangewezen v peildatum = true ↔ ∀ n, v ≠ .andere n := by
  cases v <;> simp [art1_aangewezen, art1_mixedMartialArts, art1_kickboksenOfMuayThai] <;> decide

/-- Voor 25 februari 2023 was er geen aanwijzing. -/
example : art1_aangewezen .kickboksen ⟨2023, 2, 24⟩ = false ∧
    art1_aangewezen .kickboksen ⟨2023, 2, 25⟩ = true := by decide

end Wetgeving.VechtsportNissewaard
