import Basis.Verwijzing
import Basis.Kalender

/-!
# Procedureverordening, art. 79: vanaf wanneer zij geldt

Bron: Verordening (EU) 2024/1348, CELEX 32024R1348. Vastgesteld na de peildatum van dit project; zij staat hier omdat zij
bepaalt welk recht geldt in uitspraken uit 2026.
-/

namespace Wetgeving.Procedureverordening

/-- Art. 79 lid 2: "Deze verordening is van toepassing met ingang van 12 juni 2026." -/
@[artikel "79" 2]
def art79_lid2_vanaf : Datum := ⟨2026, 6, 12⟩

/-- Welke Europese procedureregels gelden. -/
inductive Procedurerecht where
  | richtlijn2013_32
  | verordening
  deriving DecidableEq, Repr

/-- Art. 79 lid 3: de verordening geldt voor "verzoeken die worden ingediend vanaf 12 juni 2026. Vóór die datum ingediende
verzoeken om internationale bescherming vallen onder Richtlijn 2013/32/EU." -/
@[artikel "79" 3]
def art79_lid3_procedurerecht (indiening : Dag) : Procedurerecht :=
  if indiening < art79_lid2_vanaf.nr then .richtlijn2013_32 else .verordening

end Wetgeving.Procedureverordening
