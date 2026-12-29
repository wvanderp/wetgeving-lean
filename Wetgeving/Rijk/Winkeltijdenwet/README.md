# Winkeltijdenwet

BWBR0007952, toestand van 2022-01-01, [brontekst](https://wetten.overheid.nl/BWBR0007952/2024-02-09).

## Uitgewerkt

- Art. 1–3 en 9 zijn nodig voor de [Verordening Winkeltijden Nissewaard 2021](../../Gemeente/Nissewaard/WinkeltijdenNissewaard/README.md).
- Art. 1 (winkel, goederen, particulier), art. 2 (verboden), art. 3 (vrijstelling door de raad, ontheffing door het college) en art. 9 (grens voor verordeningen) in `H01/Verboden.lean`, bron toestand 1 januari 2022 (`BWBR0007952_2022-01-01_0.xml`), geldend op 9 februari 2024. `art2_lid2_zelfdeTijden`: lid 2 geldt op precies de momenten van lid 1. `art2_lid2_verboden` rekent met de begrippen goederen en particulier van art. 1.
- Art. 6 (ontheffing wegens een andere rustdag) en de koppelpunten voor het winkelbegrip in `H01/Winkel.lean`. Art. 8 staat in het [Vrijstellingenbesluit](../VrijstellingenbesluitWinkeltijdenwet/README.md).
- `Samenhang/Gemeentewet.lean`: de vrijstelling van art. 3 lid 1 komt van het orgaan van art. 147 lid 1 [Gemeentewet](../Gemeentewet/README.md).
- `H01/Kalender.lean`: `Tijdstip.op` leidt zondag en feestdagen af uit de kalenderdag.

## Niet uitgewerkt

- Art. 10 (nietigheid van eenzijdige wijziging van openingstijden) is niet uitgewerkt.
