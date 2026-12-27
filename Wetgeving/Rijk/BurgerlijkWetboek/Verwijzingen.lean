import Basis.VerkeerdeVerwijzing

/-!
# Burgerlijk Wetboek: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen BurgerlijkWetboek`.
-/

namespace Wetgeving.BurgerlijkWetboek

verkeerdeVerwijzing in "10:17" lid 1, staat Vreemdelingenwet2000 "33", bedoeld onbekend,
  omdat "art. 33 is op 12 juni 2026 vervallen; alleen voor oudere vergunningen houdt de verwijzing betekenis"
verkeerdeVerwijzing in "1:262" lid 1, staat "1:255" lid 5, bedoeld "1:255" lid 4,
  omdat "de concrete bedreigingen in de ontwikkeling van het kind staan in lid 4"
verkeerdeVerwijzing in "1:49a" lid 3, staat "1:27b", bedoeld onbekend,
  omdat "art. 27b gaat over het toezenden van een beschikking, niet over gegevens voor een huwelijk"

end Wetgeving.BurgerlijkWetboek
