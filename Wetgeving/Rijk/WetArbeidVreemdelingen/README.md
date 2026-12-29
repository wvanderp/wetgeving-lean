# Wet arbeid vreemdelingen

BWBR0007149, toestand van 2026-06-12, [brontekst](https://wetten.overheid.nl/BWBR0007149/2026-06-12).

## Uitgewerkt

- Art. 1–4 en 18 in [H01/Verbod.lean](H01/Verbod.lean): wanneer een werkgever een vergunning nodig heeft (de wet heeft geen hoofdstukken). De uitzonderingen staan in het
  [Besluit uitvoering Wav 2022](../BesluitUitvoeringWav2022/README.md).
- Art. 6, 8 lid 1 en 2 en 12 in [H01/Weigeringsgronden.lean](H01/Weigeringsgronden.lean): de vergunning aanvragen, weigeren en intrekken. Van art. 8 is onderdeel e 3° uitgewerkt.
- [Samenhang/Grondwet.lean](Samenhang/Grondwet.lean): het werkverbod raakt nooit iemand die art. 19 lid 3 Grondwet beschermt.

## Asielzoekers sinds 12 juni 2026

Het Asiel- en migratiepact (Stb. 2026, 127, art. IV) veranderde deze wet op drie punten.

- Voor een asielzoeker die op overdracht aan een andere lidstaat wacht, of wiens aanvraag versneld wordt behandeld op grond van art. 42 lid 1 onder a–f van de
  [Procedureverordening](../../Europa/Procedureverordening/README.md), wordt een vergunning geweigerd (art. 8) en een verleende ingetrokken (art. 12).
- De werkgever mag het burgerservicenummer gebruiken in gevallen die een AMvB aanwijst (art. 6 lid 2)..
- Overgangsrecht voor deze wet ontbreekt. De versnelde procedure bestaat alleen voor aanvragen vanaf 12 juni 2026 (`art8_lid1_e3_oudeAanvraag`).

Een houder van een asielvergunning mag nog steeds zonder vergunning werken. Wie de oude vergunning voor onbepaalde tijd (art. 33 Vreemdelingenwet 2000) heeft, ontleent dat aan de aantekening op zijn
document (`asielOnbepaald_aantekening`).

## Niet uitgewerkt

- Invoer: verdragsvrijstelling (art. 3 lid 1 a), waaronder het vrije verkeer van werknemers. Het VWEU is niet uitgewerkt.
- De andere weigeringsgronden van art. 8 en art. 5, 5a, 7, 9–11 en 13–17b. Art. 10 lid 2 geldt nog niet.
