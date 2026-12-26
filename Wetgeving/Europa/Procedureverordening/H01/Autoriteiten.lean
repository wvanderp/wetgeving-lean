import Basis.Verwijzing

/-!
# Procedureverordening, art. 4: welke autoriteiten een verzoek moeten kunnen ontvangen

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).
-/

namespace Wetgeving.Procedureverordening

/-- De soorten autoriteiten van art. 4 lid 2. -/
@[artikel "4" 2]
inductive Ontvanger where
  | politie
  | immigratiedienst
  | grenswachter
  | detentiecentrum
  | opvangfaciliteit
  deriving DecidableEq, Repr

/-- Art. 4 lid 2: "ten minste politie, immigratiediensten, grenswachters en de autoriteiten die verantwoordelijk zijn voor detentiecentra of
opvangfaciliteiten". Interpretatiekeuze: "of" is gelezen als allebei, de strengste lezing voor de lidstaat. -/
@[artikel "4" 2]
def art4_lid2_tenMinste : List Ontvanger := [.politie, .immigratiedienst, .grenswachter, .detentiecentrum, .opvangfaciliteit]

end Wetgeving.Procedureverordening
