import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Categorie

/-!
# Vuurwerkbesluit, art. 1A.2E.1: het registratienummer

Bron: BWBR0013360, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0013360/2026-08-01>

Op elk artikel staat een nummer «XXXX-YY-ZZZZ...»: de instantie die het heeft beoordeeld, de categorie en een volgnummer.
De categorie is zo van het etiket te lezen.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- Art. 1A.2E.1 lid 1 en 2: de drie delen van het registratienummer. -/
@[artikel "1A.2E.1"]
structure Registratienummer where
  /-- a: het viercijferige nummer van de aangemelde instantie. -/
  instantie : Nat
  /-- b: de categorie. -/
  categorie : Categorie
  /-- c: het verwerkingsnummer van de instantie. -/
  volgnummer : Nat
  deriving DecidableEq, Repr

/-- Art. 1A.2E.1 lid 1: vier cijfers, en een categorie die lid 1 onder b noemt (F1–F4, T1 of T2). -/
@[artikel "1A.2E.1" 1]
def Registratienummer.geldig (r : Registratienummer) : Bool :=
  decide (r.instantie < 10000) &&
    (art1A_1_3_lid3_a_vuurwerk r.categorie || art1A_1_3_lid3_b_theatergebruik r.categorie)

/-- Illegaal vuurwerk zonder categorie kan geen geldig registratienummer hebben. Ook P1 en P2 passen niet in dit artikel. -/
theorem Registratienummer.geldig_categorie (r : Registratienummer) (h : r.geldig = true) :
    r.categorie ≠ .nietIngedeeld ∧ r.categorie ≠ .p1 ∧ r.categorie ≠ .p2 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hc <;>
    simp [Registratienummer.geldig, art1A_1_3_lid3_a_vuurwerk, art1A_1_3_lid3_b_theatergebruik, hc] at h

end Wetgeving.Vuurwerkbesluit
