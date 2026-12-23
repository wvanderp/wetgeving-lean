# Zuid-Hollandse Omgevingsverordening

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[CVDR703362 versie 1, geldend op de peildatum](https://lokaleregelgeving.overheid.nl/CVDR703362/1)

Versie 1 geldt van 1 januari 2024 (art. 15.4) en was op de peildatum van kracht.

**Koppelpunten** (de bijbehorende APV-invoer kan erdoor worden vervangen):

| APV | declaratie | module |
| --- | --- | --- |
| 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 2:64 lid 4, 5:6 lid 3, 5:20 lid 1 | `art3_170_regelsGesteld` (gebied: `art2_9_gebied`) | `H03/Wegen.lean` |
| 5:24 lid 4, 5:25 lid 3, 5:28 lid 2, 5:30 lid 2, en 2:10–2:12, 2:46 en 5:20 bij een waterstaatswerk | `art3_157_regelsGesteld` | `H03/Vaarwegen.lean` |
| 4:6 lid 3 | `art3_14_voorzietGeluid` | `H03/Stiltegebieden.lean` |
| 5:33 lid 4 b | `art1_1_toestel` (`art1_1_motorrijtuig_geen_toestel`) | `H03/Stiltegebieden.lean` |
| 4:13 lid 3, 5:34 lid 5 | `art3_37_art3_50_aangewezen` | `H03/Grondwaterbescherming.lean` |
| 2:23 lid 2 | `art15_1_voorzietIjs` | `H15/Overgang.lean` |

- [x] APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → afdeling 3.8 (wegen: `art3_178_vergunningplicht`, `art3_179_meldingsplicht`) en 3.7 (vaarwegen: `art3_166_vergunningplicht`).
- [ ] Interpretatiekeuze: "waarvoor regels zijn gesteld" omvat de specifieke zorgplicht (art. 3.160 en 3.173), die voor elke beperkingengebiedactiviteit geldt. Het Bal is hier op dezelfde manier gelezen. De engere lezing staat in `art3_177_inhoudelijkeRegels`; het verschil speelt bij rijden over de berm (`art3_173_berm_rijden`).
- [x] 2:23 lid 2 noemt de "Omgevingsverordening Zuid-Holland". Die is ingetrokken (art. 15.1 lid 1). Bevinding: letterlijk gelezen is de verwijzing op de peildatum leeg (`art15_1_letterlijk_leeg`). De opvolger bevat geen ijsregels en geldt alleen op provinciale vaarwegen.
- [ ] De inhoud van de oude Omgevingsverordening Zuid-Holland is niet geformaliseerd; voor data vóór 2024 is zij invoer (`oudVoorziet`).
- [ ] De geometrische begrenzing (bijlage II) is alleen als geografisch informatieobject beschikbaar. De ligging in een stiltegebied, grondwaterbeschermingsgebied of beperkingengebied is dus een feit.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:6 lid 3 → afdeling 3.2: stiltegebiedactiviteiten (`art3_16_vergunningplicht`), vrijstellingen (`art3_17_vrijgesteld`) en zorgplicht. Buiten stiltegebieden voorziet de verordening niet in geluid (`art3_14_buiten_stiltegebied`).
- [ ] Interpretatiekeuze bij 4:6: een activiteit die art. 3.17 vrijstelt, is ook "voorzien". Anders zou de APV verbieden wat de provincie uitdrukkelijk toelaat.
- [x] APV 4:13 lid 3 → in grondwaterbeschermingsgebieden: opslag van schadelijke stoffen, mest en afval (art. 3.37, 3.44 en 3.50). Voor opslag in het beperkingengebied van een provinciale weg of vaarweg gelden de koppelpunten hierboven.
- [ ] Of een stof schadelijk is (bijlage III, onder A1) is invoer; de lijst is niet overgenomen.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:6 lid 3 en 5:20 lid 1 → afdeling 3.8. Een standplaats voor handel staat in art. 3.177 lid 1 onder e en heeft een provinciale vergunning nodig.
- [x] 5:24 lid 4, 5:25 lid 3, 5:28 lid 2 en 5:30 lid 2 → afdeling 3.7, met de ligplaatsregels van art. 3.169. Gekoppeld in `Apv.H5` (`Water.lean`).
- [ ] Bevinding: afdeling 3.7 geldt alleen op de provinciale vaarwegen A-1 tot en met A-11 van bijlage VII. De vaarwegen van waterschap Hollandse Delta (B-7 Voedingskanaal en B-8 Brielse Maas/Brielse Meer) horen daar niet bij (`art3_157_niet_op_b`). Voor zover in Nissewaard geen vaarweg van lijst A.1 ligt, hebben de verwijzingen in 5:24, 5:25, 5:28 en 5:30 dus geen gevolg.
- [x] 5:33 lid 4 b → bevinding: het begrip toestel (bijlage I) sluit motorrijtuigen uit. "Motorrijtuigen die zijn aangewezen als toestel" bestaan niet, dus `motorrijtuigAangewezenAlsToestel` is altijd onwaar. Rijden met een motorrijtuig buiten de weg is in een stiltegebied wel apart vergunningplichtig (art. 3.16 lid 1 b, `art3_16_crossmotor`).
- [x] 5:34 lid 5 → bevinding: over vuur regelt de verordening alleen het verbranden van *afvalstoffen* in een waterwingebied of grondwaterbeschermingszone (art. 3.50 en 3.51). Overig stoken is niet geregeld. Gekoppeld in `Apv.H5.art5_34_lid5_voorzien`.
- [ ] 5:8: de historische provinciale bescherming van landschapsschoon staat alleen in de toelichting en is geen afhankelijkheid van de norm; niet uitgewerkt.
