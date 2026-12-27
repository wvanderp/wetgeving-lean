import Basis.VerkeerdeVerwijzing

/-!
# Regeling voertuigen: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen RegelingVoertuigen`.
-/

namespace Wetgeving.RegelingVoertuigen

verkeerdeVerwijzing in "1.1b", staat Wegenverkeerswet1994 "94" lid 1, bedoeld geen,
  omdat "art. 94 is op 1 januari 2026 vervallen"
verkeerdeVerwijzing in "5.6a.1" lid 7, staat Wegenverkeerswet1994 "20b", bedoeld onbekend,
  omdat "art. 20b is op 1 januari 2026 vervallen"
verkeerdeVerwijzing in "5.6a.1" lid 4, staat "5.6a.1" lid 2, bedoeld "5.6a.1" lid 3,
  omdat "de constructieplaat staat in lid 3; lid 2 gaat over het voertuigidentificatienummer"

end Wetgeving.RegelingVoertuigen
