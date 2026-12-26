# Zuid-Hollandse Omgevingsverordening

CVDR730926, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR730926/5).

## Uitgewerkt

- `H02/Locaties.lean`, `H03/` (stiltegebieden, grondwater, vaarwegen, wegen) en `H15/Overgang.lean`, naar versie 5, die sinds 1 september 2026 geldt.

## Nieuw nummer, geen nieuwe verordening

Het register noemt CVDR703362 vervallen sinds 1 januari 2025. De verordening zelf is toen gewijzigd en opnieuw geplaatst onder nummer CVDR730926; dat staat in
een noot bij het oude nummer (Provinciaal blad 2024, 19597). Naam en artikelnummers zijn gebleven. De APV Nissewaard 2020 en de Verordening nautisch beheer
Zuid-Holland 2022 noemen de verordening bij haar naam en verwijzen dus nog goed.

Gewijzigd sinds de eerste versie, voor zover wij er regels over hebben (nagekeken op 26 december 2026; er is geen overgangsrecht voor):

- Art. 3.16 en 3.17, sinds 1 januari 2025: een fietspad telt in een stiltegebied weer als weg, en de grens van 9 km per uur geldt voor elk watervoertuig.
- Art. 3.44–3.46, sinds 18 februari 2025: nieuwe regels voor meststoffen. Wij hebben alleen de opslag uitgewerkt.
- Art. 3.169 lid 2, sinds 1 september 2026: kort verblijf mag aan elke particuliere oever. Onder kort verblijf valt nu ook een boot uit het water halen.

## Interpretatiekeuzes

- "waarvoor regels zijn gesteld" omvat de specifieke zorgplicht (art. 3.160 en 3.173), die voor elke beperkingengebiedactiviteit geldt. Het Bal is hier op dezelfde manier gelezen. De engere lezing staat in `art3_177_inhoudelijkeRegels`; het verschil speelt bij rijden over de berm (`art3_173_berm_rijden`).

## Niet uitgewerkt

- De inhoud van de oude Omgevingsverordening Zuid-Holland is niet geformaliseerd; voor data vóór 2024 is zij invoer (`oudVoorziet`).
- Van art. 3.44 zijn het maken, behandelen en uitrijden van mest niet uitgewerkt.
- De geometrische begrenzing (bijlage II) is alleen als geografisch informatieobject beschikbaar. De ligging in een stiltegebied, grondwaterbeschermingsgebied of beperkingengebied is dus een feit.
- Of een stof schadelijk is (bijlage III, onder A1) is invoer; de lijst is niet overgenomen.
