import Basis.Verwijzing
/-!
# Gemeentewet, Titel II hoofdstuk I: algemene bepaling (art. 6)

Bron: BWBR0005416, toestand 31 januari 2024 (`BWBR0005416_2024-01-31_1.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 6: "In elke gemeente is een raad, een college en een burgemeester." -/
@[artikel "6"]
inductive Orgaan where
  | raad
  | college
  | burgemeester
  deriving DecidableEq, Repr

/-- Art. 6: de drie organen van het gemeentebestuur, in de volgorde van de wet. -/
@[artikel "6"]
def art6_organen : List Orgaan := [.raad, .college, .burgemeester]

/-- Art. 6 noemt elk orgaan precies één keer. -/
theorem art6_volledig (o : Orgaan) : art6_organen.count o = 1 := by
  cases o <;> decide

end Wetgeving.Gemeentewet
