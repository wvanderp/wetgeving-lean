# Besluit vergoeding voor buitengerechtelijke incassokosten

BWBR0031432, toestand van 2024-10-01, [brontekst](https://wetten.overheid.nl/BWBR0031432/2024-10-01).

Het besluit zegt hoeveel incassokosten een schuldeiser mag rekenen. Of hij iets mag rekenen, staat in art. 6:96 [BW](../BurgerlijkWetboek/README.md).

## Uitgewerkt

- `H01/Vergoeding.lean`: toepassing (art. 1), het tarief met ondergrens en bovengrens en de btw (art. 2), termijnbetalingen (art. 2a) en overgangsrecht (art. 3).
- `Samenhang/BurgerlijkWetboek.lean`: samen met art. 6:96 BW. Een consument betaalt nooit meer dan het besluit, wat er ook is afgesproken.
- `Samenhang/Verzuim.lean`: samen met art. 6:81–6:87 BW. Een veertiendagenbrief vóór het verzuim levert geen kosten op, en omzetting in schadevergoeding verandert het tarief niet.

De [Wet kwaliteit incassodienstverlening](../WetKwaliteitIncassodienstverlening/README.md) zegt wanneer de kosten vervallen.

## Gekozen lezingen

- Bedragen worden naar beneden afgerond op hele centen. Het besluit zegt daar niets over.
- Het maximum van € 6.775 geldt voor de hele vergoeding, niet alleen voor de laatste schijf.
- De verhoging met btw komt boven op de vergoeding, ook als die al het minimum of maximum is.

## Wat ontbreekt

- Het btw-percentage (art. 9 Wet op de omzetbelasting 1968) is invoer.
- Art. 2a rekent met het aantal eerdere aanmaningen; welke daarvan binnen de zes maanden van art. 6:96 lid 8 BW vallen, is niet uitgewerkt.
- Art. 4 en 5 (inwerkingtreding en naam) hebben geen regel. De datum 1 juli 2012 komt uit het Basiswettenbestand.
- De nota van toelichting en rechtspraak zijn niet geraadpleegd.
