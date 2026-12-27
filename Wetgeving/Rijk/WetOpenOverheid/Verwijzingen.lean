import Basis.VerkeerdeVerwijzing

/-!
# Wet open overheid: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen WetOpenOverheid`.
-/

namespace Wetgeving.WetOpenOverheid

verkeerdeVerwijzing in "bijlage", staat Kieswet "P 25", bedoeld onbekend,
  omdat "art. P 25 is sinds 1 januari 2023 vervallen"
verkeerdeVerwijzing in "bijlage", staat Waterschapswet "35" lid 4, bedoeld Waterschapswet "35" lid 5 vanaf "2027-01-01",
  omdat "de Wet digitaal vergaderen decentrale overheden vernummert art. 35"

end Wetgeving.WetOpenOverheid
