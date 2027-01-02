import Basis.Verwijzing

/-!
# Algemene wet inzake rijksbelastingen, art. 1: begrippen

Bron: BWBR0002320, toestand van 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0002320/2026-10-01>
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

/-- Art. 1 lid 2: het moet gaan om een belasting die van rijkswege door de rijksbelastingdienst wordt geheven. -/
@[artikel "1" 2]
def art1_lid2_rijksbelasting (belasting vanRijkswege doorRijksbelastingdienst : Bool) : Bool :=
  belasting && vanRijkswege && doorRijksbelastingdienst

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
