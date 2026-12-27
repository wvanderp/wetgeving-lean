import Basis.VerkeerdeVerwijzing

/-!
# Wetboek van Strafrecht: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen WetboekVanStrafrecht`.
-/

namespace Wetgeving.WetboekVanStrafrecht

verkeerdeVerwijzing in "34" lid 3, staat "25", bedoeld onbekend,
  omdat "art. 25 bestaat niet"
verkeerdeVerwijzing in "77a", staat "24b", bedoeld geen,
  omdat "art. 24b is vervallen"
verkeerdeVerwijzing in "77c" lid 1, staat "77hh", bedoeld "77gg",
  omdat "art. 77hh is vervallen; de reeks loopt nu tot en met art. 77gg"
verkeerdeVerwijzing in "471" lid 1 onder "2°", staat WetboekVanStrafvordering "539u", bedoeld WetboekVanStrafvordering "539v",
  omdat "het register van strafbare feiten staat in art. 539v"

end Wetgeving.WetboekVanStrafrecht
