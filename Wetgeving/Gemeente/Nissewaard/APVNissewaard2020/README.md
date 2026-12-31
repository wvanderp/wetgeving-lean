# Algemene plaatselijke verordening Nissewaard 2020

CVDR639813, versie 9, geldend vanaf 19 december 2026:
[brontekst](https://lokaleregelgeving.overheid.nl/CVDR639813/9). De officiële XML staat in [bron](bron/), met
per hoofdstuk een leesbare tekst in [bron/tekst](bron/tekst/).

## Uitgewerkt

Alle geldende artikelen hebben regels in Lean.

| Hoofdstuk | Onderwerp | Bevindingen |
|---|---|---|
| [H1](H1/) | Algemene bepalingen | [bevindingen](H1/BEVINDINGEN.md) |
| [H2](H2/) | Openbare orde, veiligheid en volksgezondheid | [bevindingen](H2/BEVINDINGEN.md) |
| [H3](H3/) | Seksinrichtingen, sekswinkels, straatprostitutie e.d. | [bevindingen](H3/BEVINDINGEN.md) |
| [H4](H4/) | Bescherming van het milieu en het natuurschoon en zorg voor het uiterlijk aanzien van de gemeente | [bevindingen](H4/BEVINDINGEN.md) |
| [H5](H5/) | Andere onderwerpen betreffende de huishouding van de gemeente | [bevindingen](H5/BEVINDINGEN.md) |
| [H6](H6/) | Straf-, overgangs- en slotbepalingen | [bevindingen](H6/BEVINDINGEN.md) |

- `Bijlage1/`: de bebouwde kommen.
- `Samenloop/`: wat andere wetten voor een APV-artikel betekenen, bijvoorbeeld wanneer de Omgevingswet al in een
  situatie voorziet. Zie ook [Bevindingen bij de samenloop](BEVINDINGEN_SAMENLOOP.md).
- `Onderzoek/`: welke lokale besluiten bij hoofdstuk 3, 4 en 5 zijn gezocht en gevonden.
- [Verwijzingen](VERWIJZINGEN.md): welke regelingen de APV gebruikt, per artikel, met de gemaakte keuzes.
- `H6/Gedragsnormen.lean` verzamelt alle verboden en plichten, zodat art. 6:1 rekent met de overtreding die elk
  artikel zelf bepaalt.

Versie 9 volgt uit de zesde wijziging van de APV ([Gemeenteblad 2026, 584217](https://zoek.officielebekendmakingen.nl/gmb-2026-584217.html)).
Zij verbiedt vechten (2:1), slapen in een voertuig of tent (2:47), bedelen in aangewezen gebieden (2:65) en
weesvoertuigen (5:5a), en schrapt de regels over consumentenvuurwerk (2:71 tot en met 2:73). Voorbeelden en gezochte
besluiten kunnen nog over 9 februari 2024 gaan; dan staat die datum erbij.

## Waar mag je drinken?

`Samenloop/Drankgebruik.lean` legt APV 2:48 naast art. 45 Alcoholwet en art. 430b Wetboek van Strafrecht. Bewezen is:

- in een aangewezen gebied mag niemand op straat drinken, van welke leeftijd ook (`gebied_geldtVoorIedereen`);
- daarbuiten mag een volwassene dat wel (`buitenGebied_volwassen`);
- op een plek die niet voor publiek openstaat, geldt geen van de drie regels (`prive_mag`);
- een dichte fles mag een volwassene overal bij zich hebben, een minderjarige nergens in het openbaar (`dichteFles`).

| Scenario | Vraag |
|---|---|
| [BierInHetCentrum](Scenarios/BierInHetCentrum.lean) | een blikje bier op straat in Spijkenisse Centrum |
| [FeestjeInDeTuin](Scenarios/FeestjeInDeTuin.lean) | drinken in huis en tuin, midden in een drankverbod |
| [ZeventienInHetPark](Scenarios/ZeventienInHetPark.lean) | zeventien jaar, met bier van een vriend |
| [VanTerrasNaarStraat](Scenarios/VanTerrasNaarStraat.lean) | met een glas het terras af |
| [WijnBijDeSpeeltuin](Scenarios/WijnBijDeSpeeltuin.lean) | een glas wijn bij een speeltuin |
| [BuurtfeestInDeAkkers](Scenarios/BuurtfeestInDeAkkers.lean) | een buurtfeest met ontheffing |
| [BlikjeInDeMetro](Scenarios/BlikjeInDeMetro.lean) | bier bij en in de metro |
| [DronkenNaarHuis](Scenarios/DronkenNaarHuis.lean) | lopen, fietsen of rijden na het drinken |
| [BorrelOpDeBernisse](Scenarios/BorrelOpDeBernisse.lean) | een borrel langs en op het water |
| [WijnBijDeKapper](Scenarios/WijnBijDeKapper.lean) | gratis prosecco in een zaak |

Niet meegenomen: tijdelijke noodbevelen en noodverordeningen, huisregels van gebouwen en verhuurders, en de voorwaarden bij een evenement.

## De jaarwisseling

| Scenario | Vraag |
|---|---|
| [OudEnNieuwInHetCafe](Scenarios/OudEnNieuwInHetCafe.lean) | hoe laat een café dicht moet en hoe hard de muziek mag |

## Besluiten die niet zijn gevonden

De APV verwijst naar besluiten die niet in CVDR of het Gemeenteblad zijn gevonden. De regel neemt ze dan als invoer.

- Hoofdstuk 2: 2:6; 2:9; 2:10 lid 4 onder g en lid 5; 2:24 lid 4 (evenementenbeleid); 2:38a lid 2; 2:48a lid 2; 2:52;
  2:65; 2:74b; 2:74c.
- Hoofdstuk 3: 3:2a; 3:3 lid 2; 3:4; 3:5 (maxima); 3:17 lid 2 onder d.
- Hoofdstuk 4: 4:2 lid 2; 4:3 (formulier); 4:7; 4:10 lid 3; 4:11 lid 4; 4:13. Voor 4:19 is er sinds
  19 december 2025 het [besluit camperplaatsen](../CamperplaatsenNissewaard/README.md).
- Hoofdstuk 5: 5:3; 5:6 lid 1 onder b; 5:8 lid 1; 5:10; 5:18 (formulier); 5:25; 5:32; 5:33; 5:36 lid 2. Voor 5:12 is er sinds
  6 november 2025 het [besluit voor het station](../FietsenstallingStationNissewaard/README.md).

## Nagekeken

Op 31 december 2026 zijn 34 getrokken artikelen (`shuf`) lid voor lid naast de tekst van versie 9 gelegd: 1:2, 2:9, 2:15, 2:16, 2:23, 2:28c, 2:28i,
2:30, 2:31, 2:36, 2:37d, 2:42, 2:48, 2:53, 2:64, 2:67, 2:68, 2:74, 2:75, 2:77, 3:7, 3:8, 4:1, 4:3, 4:6, 4:6c, 4:9b, 4:18, 5:7, 5:13, 5:15, 5:24, 5:28 en 5:32.
Twee fouten, allebei een weggelaten voorwaarde en allebei hersteld:

- 2:9 lid 1: alleen wie "ten behoeve van publiek" optreedt, valt onder het verbod (`art2_9_nietVoorPubliek`);
- 2:28i lid 1: de melding is schriftelijk en gaat naar de burgemeester, of naar het college als 2:33 dat aanwijst (`art2_28i_lid1_melding`).

De nummers en leden van alle 212 artikelen (`H6.artikelen`) en de onderdelen van hoofdstuk 3 (`H3.opbouw`) zijn met een script vergeleken met de tekst: geen
verschillen. Van het collecterooster bij 5:13 was alleen 2024 uitgewerkt; 2025 tot en met 2027 zijn toegevoegd.

Breekproef op dezelfde dag (zaad 20261231):

| Hoofdstuk | Mogelijk | Getrokken | Eerst gemist | Nu nog gemist |
|---|---:|---:|---:|---:|
| 1, 2 en 5 | 1922 | 120 | 27 | 5 |
| 3, 4 en 6 | 2589 | 100 | 40 | 2 |

Wat overblijft, verandert de betekenis niet: vijf keer een waarde in een voorbeeld, een termijn van 2:68 die altijd een einddag heeft, en bij 6:1 lid 3
een kenmerk dat er in de overgangsfase van de Omgevingswet niet toe doet (`art2_1a_wijziging_irrelevant`). De andere veranderingen zijn niet geprobeerd.

## Een nieuwe versie

Zet de nieuwe XML in `bron/` en draai `python3 -I tools/bron_cvdr.py <pad naar de XML>`. Pas dan de regels aan. Bewijzen
die breken, wijzen de verschoven verwijzingen aan.
