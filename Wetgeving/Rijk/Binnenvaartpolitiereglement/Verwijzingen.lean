import Basis.VerkeerdeVerwijzing

/-!
# Binnenvaartpolitiereglement: verwijzingen die niet kloppen

Alleen de verwijzingen waarover geen stelling gaat; de andere staan als attribuut bij hun stelling. Alles bij elkaar:
`lake exe wetgeving verwijzingen Binnenvaartpolitiereglement`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

verkeerdeVerwijzing in "12.02" lid 1, staat "3.09" lid 1 onder "c", bedoeld "3.09" lid 1 onder "a",
  omdat "het gele licht staat onder a, 3°; het lid heeft alleen a en b"
verkeerdeVerwijzing in "12.07" lid 1, staat "6.32" lid 4, bedoeld "6.32" lid 5,
  omdat "de lange stoot staat in lid 5 onder a; lid 4 gaat over het antwoord op een marifoonoproep"
verkeerdeVerwijzing in "bijlage 7", staat "7.05" lid 4, bedoeld "7.05" lid 5,
  omdat "bij teken E.5.3: het aantal schepen langszij staat in lid 5"
verkeerdeVerwijzing in "bijlage 6", staat "3.46" lid 3, bedoeld "3.30" lid 3,
  omdat "bij het verzoek om medische hulp: art. 3.46 bestaat niet"
verkeerdeVerwijzing in "bijlage 6", staat "6.26" lid 7, bedoeld "6.26" lid 6,
  omdat "bij het verzoek om een brug te bedienen: vernummerd"
verkeerdeVerwijzing in "bijlage 6", staat "6.33" lid 4, bedoeld onbekend,
  omdat "bij de varende veerpont zonder radar: art. 6.33 heeft drie leden"

end Wetgeving.Binnenvaartpolitiereglement
