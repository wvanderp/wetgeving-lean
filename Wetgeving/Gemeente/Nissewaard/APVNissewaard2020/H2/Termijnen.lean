import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Termijnen "binnen …" in hoofdstuk 2 (2:28g, 2:28i, 2:36, 2:37d)

Art. 145 Gemeentewet verklaart art. 1–4 van de Algemene termijnenwet van toepassing op termijnen in
een verordening. De APV bepaalt niets anders. De dag van de gebeurtenis telt niet mee.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving

/-- De laatste dag van een termijn van `duur` na de gebeurtenis op dag `d`. Eindigt zij in een
weekend of op een feestdag, dan loopt zij door (Algemene termijnenwet art. 1), behalve als zij langer
duurt dan drie maanden (art. 4). -/
def laatsteDag (d : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) : Option Dag :=
  AlgemeneTermijnenwet.einddag d duur

/-- De handeling is na de gebeurtenis en binnen de termijn gedaan. -/
def binnenTermijn (gebeurtenis handeling : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) : Bool :=
  decide (gebeurtenis ≤ handeling) && (laatsteDag gebeurtenis duur).any fun e => decide (handeling ≤ e)

/-- Drie dagen na vrijdag 9 februari 2024 is maandag 12 februari; art. 2 van de Algemene termijnenwet
(ten minste twee werkdagen) maakt daar dinsdag 13 februari van. -/
example : laatsteDag (⟨2024, 2, 9⟩ : Datum).nr (.dagen 3) = some (⟨2024, 2, 13⟩ : Datum).nr := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H2
