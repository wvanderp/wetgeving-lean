# Wet openbare manifestaties

BWBR0004318, toestand van 2010-10-10, [brontekst](https://wetten.overheid.nl/BWBR0004318/2024-02-09).

## Uitgewerkt

- Art. 1 levert de definitie van openbare plaats.
- Art. 1 lid 2 gebruikt [art. 6 lid 2 Grondwet](../Grondwet/README.md) (`Grondwet.art6_lid2_gebouwOfBeslotenPlaats`). Of een plaats een gebouw of besloten plaats is, blijft invoer.
- Art. 2 is gekoppeld aan de doelen van art. 6 lid 2 en 9 lid 2 Grondwet (`art2_conform_grondwet`); `Manifestatie.grondrecht` geeft het grondrecht per categorie.
- Importeer `Wetgeving.Rijk.WetOpenbareManifestaties` voor de artikelen 1–11, verdeeld over `H01` tot en met `H05` volgens de paragrafen van de wet. De regeling voor Bonaire, Sint Eustatius en Saba en het overgangsrecht vallen buiten deze uitwerking voor Nissewaard.
- Art. 5 lid 1: de burgemeester geeft ook een verbod "naar aanleiding van een kennisgeving". Wij lezen dat letterlijk: is er geen kennisgeving, dan is er geen verbod en blijft beëindigen over (`art5_art7_zonderKennisgeving`). De andere lezing is dat hij een niet-gemelde manifestatie ook vooraf kan verbieden.
- Art. 5 lid 4 gebruikt [art. 3:41 Awb](../AlgemeneWetBestuursrecht/README.md): alleen plaatsen is niet genoeg (`art5_lid4_nietAlleenPlaatsen`).
- Art. 7 en 8 verschillen alleen in het verkeersbelang (`art7_art8_alleenVerkeerVerschilt`); art. 9 geeft meer ruimte dan art. 6 (`art9_lid2_ruimerDanArt6`).
- Art. 11 lid 1 is een `Strafbedreiging` uit het Wetboek van Strafrecht (`art11_straf`), in `Samenhang/Gemeentewet.lean` vergeleken met art. 154 Gemeentewet.

## Niet uitgewerkt

- Of APV 2:3 alles regelt wat art. 3 lid 3 en art. 4 lid 2 vragen, is niet bewezen; `art3_kennisgevingsregelsVoldoen` staat nog los.
