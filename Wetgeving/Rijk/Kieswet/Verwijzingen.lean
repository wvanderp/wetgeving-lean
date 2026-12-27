import Basis.VerkeerdeVerwijzing

/-!
# Kieswet: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen Kieswet`.
-/

namespace Wetgeving.Kieswet

verkeerdeVerwijzing in "Ea 8" lid 3 onder "a", staat "Ea 6" lid 1 onder "a", bedoeld "Ea 6" lid 1,
  omdat "lid 1 heeft geen onderdelen"
verkeerdeVerwijzing in "Ea 9" lid 3, staat "Ea 12" lid 2 onder "b", bedoeld onbekend,
  omdat "dat onderdeel bestaat niet"
verkeerdeVerwijzing in "J 25" lid 5, staat "J 7a", bedoeld "J 7a" lid 1,
  omdat "de tweede volzin is die van lid 1"
verkeerdeVerwijzing in "N 19" lid 3, staat "N 18" lid 2, bedoeld "N 18" lid 3,
  omdat "een lid te laag"
verkeerdeVerwijzing in "N 22" lid 1 onder "b", staat "N 18" lid 2, bedoeld "N 18" lid 3,
  omdat "een lid te laag"
verkeerdeVerwijzing in "P 20a" lid 1, staat "P 20" lid 1 en "P 20" lid 2 en "P 20" lid 3, bedoeld "P 20" lid 1,
  omdat "alleen lid 1 noemt aantallen; lid 2 en 3 gaan over de zitting"
verkeerdeVerwijzing in "Ya 3b" lid 1, staat "Na 26a" en "P 20a", bedoeld "Na 26" en "P 20",
  omdat "die artikelen gaan over de invoer; de vaststelling staat in Na 26 en P 20"
verkeerdeVerwijzing in "P 1i" lid 3 onder "c", staat "O 4" en "O 5", bedoeld "O 8" en "O 9",
  omdat "art. P 1g noemt O 8 en O 9"
verkeerdeVerwijzing in "P 1i" lid 3 onder "d", staat "O 5", bedoeld "O 9",
  omdat "art. P 1g noemt O 8 en O 9"
verkeerdeVerwijzing in "P 1j" lid 2, staat "P 1i" lid 4, bedoeld onbekend,
  omdat "art. P 1i heeft drie leden"
verkeerdeVerwijzing in "P 21" lid 5, staat "P 1i" lid 4, bedoeld onbekend,
  omdat "art. P 1i heeft drie leden"
verkeerdeVerwijzing in "Pa 5" lid 1, staat "E 6" lid 1, bedoeld "E 7" lid 1,
  omdat "het gemeentelijk stembureau staat in art. E 7"
verkeerdeVerwijzing in "Pa 5" lid 3, staat "E 5a", bedoeld "E 6" lid 1,
  omdat "art. E 5a bestaat niet"
verkeerdeVerwijzing in "Pa 17", staat "Pa 11", bedoeld "Pa 12",
  omdat "de verklaring over vestiging buiten Nederland staat in art. Pa 12"
verkeerdeVerwijzing in "Z 11", staat "Z 7", bedoeld geen,
  omdat "art. Z 7 is vervallen sinds 2010"
verkeerdeVerwijzing in "Y 22b" lid 2, staat "O 38" lid 1, bedoeld onbekend,
  omdat "art. O 38 bestaat niet"
verkeerdeVerwijzing in "Ya 46" lid 3, staat "G 5" lid 1 onder "b" en "G 5" lid 1 onder "c", bedoeld "G 5" lid 1 onder "a" en "G 5" lid 1 onder "b",
  omdat "onderdeel c bestaat niet"

end Wetgeving.Kieswet
