import Basis.VerkeerdeVerwijzing

/-!
# Gemeentewet: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen Gemeentewet`.
-/

namespace Wetgeving.Gemeentewet

verkeerdeVerwijzing in "155g" lid 7, staat "86" lid 1, bedoeld "87" en "89",
  omdat "art. 86 is vervallen; art. 155a lid 4 is wel aangepast"
verkeerdeVerwijzing in "176a" lid 3, staat "154a" lid 14, bedoeld "154a" lid 13,
  omdat "art. 154a heeft dertien leden"
verkeerdeVerwijzing in "98", staat "97", bedoeld "95" en "96",
  omdat "art. 97 is vervallen"
verkeerdeVerwijzing in "203" lid 2 onder "b", staat "200" lid 1, bedoeld "200",
  omdat "art. 200 heeft geen leden"

end Wetgeving.Gemeentewet
