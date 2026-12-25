# 0019. De gemeten kwaliteit mag niet achteruitgaan

- **Status:** geldt
- **Datum:** 25 december 2026
- **Wie:** plan van een agent, akkoord van de beheerder

## Context

De opdrachten aan agents vroegen om een regel bij elk artikel, en de controle keek niet of die regels meededen. Zo groeide het
aantal losse regels: bij de eerste meting 3.433 van de 10.516. Alles in één keer herstellen was te veel werk.

## Besluit

`lake exe wetgeving kwaliteit` telt per regeling de losse regels en de koppelingen die al kunnen. De stand staat in
[kwaliteit.txt](../../kwaliteit.txt). `controleer` weigert een slechtere stand. Van nieuwe regels mag hooguit een vijfde los staan.

Wie de stand verbetert, legt haar vast met `kwaliteit --bijwerk`. Wie haar slechter moet maken, wijzigt het bestand met de hand en zegt
in de commit waarom.

## Gevolgen

- Oud werk hoeft niet meteen beter, maar elke verbetering blijft.
- Het getal meet of een regel meedoet, niet of zij klopt. Met een betekenisloze stelling kun je het halen. Daarom is er ook de beurt
  "breken" ([0020](0020-vier-soorten-beurten.md)).

## Afgewezen alternatieven

- **Alleen de dekking meten**, dus hoeveel artikelen een regel hebben. Dat deed het project al, en zo ontstonden de losse regels.
- **De stand laten bijwerken door `sync`.** Dit stond in het plan; het werd een aparte opdracht. De reden is niet opgeschreven.
