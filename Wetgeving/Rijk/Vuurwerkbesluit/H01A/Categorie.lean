import Basis.Verwijzing
/-!
# Vuurwerkbesluit, art. 1A.1.3: de categorieën

Bron: BWBR0013360, toestand 1 januari 2024 (`BWBR0013360_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0013360/2024-02-09>

De indeling zelf (naar toepassing, doel en gevaar) doet de fabrikant; een aangemelde instantie
bevestigt haar (lid 1 en 2). Zij is daarom een feit over het artikel, geen berekening.
Deze module staat apart, omdat de Regeling aanwijzing consumentenvuurwerk de categorieën
gebruikt en hoofdstuk 1 van het besluit op zijn beurt die regeling.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- Art. 1A.1.3 lid 3 met art. 1.1.1 lid 1 (P1 en P2) en art. 1.2.2 lid 8 onder b (niet
ingedeeld): de categorie van een pyrotechnisch artikel. -/
@[artikel "1A.1.3" 3]
inductive Categorie where
  /-- Vuurwerk, zeer weinig gevaar. -/
  | f1
  /-- Vuurwerk, weinig gevaar, buitenshuis in een afgebakende plaats. -/
  | f2
  /-- Vuurwerk, middelmatig gevaar, buitenshuis in een grote open ruimte. -/
  | f3
  /-- Vuurwerk, veel gevaar, alleen voor personen met gespecialiseerde kennis. -/
  | f4
  /-- Theatergebruik, gering gevaar. -/
  | t1
  /-- Theatergebruik, alleen voor personen met gespecialiseerde kennis. -/
  | t2
  /-- Andere pyrotechnische artikelen, weinig gevaar. -/
  | p1
  /-- Andere pyrotechnische artikelen, alleen voor personen met gespecialiseerde kennis. -/
  | p2
  | nietIngedeeld
  deriving DecidableEq, Repr

/-- Art. 1A.1.3 lid 3 onder a: de categorieën vuurwerk. -/
@[artikel "1A.1.3" 3]
def art1A_1_3_lid3_a_vuurwerk : Categorie → Bool
  | .f1 | .f2 | .f3 | .f4 => true
  | _ => false

/-- Art. 1A.1.3 lid 3 onder b: de categorieën voor theatergebruik. -/
@[artikel "1A.1.3" 3]
def art1A_1_3_lid3_b_theatergebruik : Categorie → Bool
  | .t1 | .t2 => true
  | _ => false

end Wetgeving.Vuurwerkbesluit
