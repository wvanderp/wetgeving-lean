import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur

/-!
# Gemeentewet, Titel II hoofdstuk III: het college van burgemeester en wethouders (art. 34)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

APV 1:1 omschrijft ‘college’ als het college van burgemeester en wethouders; dat college is
het orgaan van art. 34. De samenstelling (wie wethouder is) is invoer.
-/

namespace Wetgeving.Gemeentewet

/-- Art. 34 lid 1: het college bestaat uit de burgemeester en de wethouders. `P` is het type
van de personen. -/
@[artikel "34" 1]
structure Art34_College (P : Type) where
  burgemeester : P
  wethouders : List P

/-- Art. 34 lid 1: de leden van het college, de burgemeester voorop. -/
@[artikel "34" 1]
def Art34_College.leden {P : Type} (c : Art34_College P) : List P :=
  c.burgemeester :: c.wethouders

/-- Art. 34 lid 2: de burgemeester is voorzitter van het college. -/
@[artikel "34" 2]
def Art34_College.voorzitter {P : Type} (c : Art34_College P) : P := c.burgemeester

/-- De voorzitter is altijd lid van het college. -/
theorem art34_voorzitterIsLid {P : Type} (c : Art34_College P) : c.voorzitter ∈ c.leden :=
  List.mem_cons_self ..

/-- Een wethouder is lid van het college. -/
theorem art34_wethouderIsLid {P : Type} (c : Art34_College P) (w : P) (h : w ∈ c.wethouders) :
    w ∈ c.leden :=
  List.mem_cons_of_mem _ h

/-- Art. 34 lid 1 met art. 6: het college van burgemeester en wethouders is het orgaan
`Orgaan.college`. -/
@[artikel "34" 1]
def art34_orgaan : Orgaan := .college

end Wetgeving.Gemeentewet
