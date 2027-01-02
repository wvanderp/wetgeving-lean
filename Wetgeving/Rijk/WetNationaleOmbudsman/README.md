# Wet Nationale ombudsman

BWBR0003372, toestand van 1 juli 2022, [brontekst](https://wetten.overheid.nl/BWBR0003372/2022-07-01). Op 29 december 2026 is dat de geldende tekst.

De wet regelt over wie je bij de Nationale ombudsman, de Kinderombudsman en de Veteranenombudsman kunt klagen, en wie die ambten bekleden. Hoe een onderzoek gaat, staat in titel 9.2 van de
[Awb](../AlgemeneWetBestuursrecht/README.md). Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Toepassingsbereik.lean`](H01/Toepassingsbereik.lean) | 1, 1a | begrippen, en over welke bestuursorganen de ombudsman gaat |
| [`H01/EigenVoorziening.lean`](H01/EigenVoorziening.lean) | 1b–1d, 18–19a | register, vergoeding, wisseling van ombudsman, overgangsrecht |
| [`H02/Ambt.lean`](H02/Ambt.lean) | 2–6, 8 | benoeming, nevenfuncties, ontslag, non-activiteit, eed |
| [`H02/Substituut.lean`](H02/Substituut.lean) | 2 lid 5, 9–11, 17 | substituten, vervanging, bureau |
| [`H02a/Kinderombudsman.lean`](H02a/Kinderombudsman.lean) | 11a–11e | de Kinderombudsman |
| [`H02b/Veteranenombudsman.lean`](H02b/Veteranenombudsman.lean) | 11f–11i | de Veteranenombudsman |
| [`H03/Onderzoek.lean`](H03/Onderzoek.lean) | 12–16 | samenloop met de Kamer, ministers, voorleiden, verslag |
| [`H04/Slotbepalingen.lean`](H04/Slotbepalingen.lean) | 20 | naam |
| [`Samenhang/`](Samenhang) | | verhouding tot de Grondwet, Awb, het Burgerlijk Wetboek (ontslag), Woo, Wet RO, Gemeentewet, Provinciewet, Waterschapswet en Wgr |
| [`Scenarios/`](Scenarios) | | [een meisje belt over de leerplichtambtenaar](Scenarios/MeisjeBeltOverLeerplichtambtenaar.lean) |

Uitvoering: het [Besluit bestuursorganen WNo](../BesluitBestuursorganenWNo/README.md) (art. 1a lid 1 onder e) en het [Vergoedingenbesluit 2006](../VergoedingenbesluitWNo2006/README.md) (art. 1c lid 2).

## Gekozen lezingen

- **Duur van een substituut (art. 9 lid 2).** Het extra jaar komt na het einde van de termijn van de ombudsman (`eindeSubstituut`). De andere lezing, zeven jaar vanaf de eigen benoeming, staat in `eindeSubstituut_zevenJaar`.
- **Voorleiden van een minister (art. 13 en 15).** Kan niet, omdat de minister niet in persoon hoeft te komen. Art. 15 zegt dat niet uitdrukkelijk.
- **Vergoeding (art. 1c).** Een overheid met een eigen ombudsman betaalt niets, ook niet voor klachten over haar boa's die toch bij de Nationale ombudsman komen.
- **"De ombudsman" in art. 11b lid 2 onder d en 11g lid 1 onder c** is volgens art. 1 de Nationale ombudsman.
- **Jeugdige (art. 11a).** De leeftijd telt, dus wie eerder meerderjarig is verklaard, blijft jeugdige.
- **Een jaar (art. 19).** Op de dag precies een jaar na de inwerkingtreding kan men niet meer klagen.

## Wat ontbreekt

- Art. 11 verwijst naar art. 7:677 BW; `Samenhang/Ontslag.lean` rekent daarmee. Art. 1 onder d verwijst naar art. 3 van de Ambtenarenwet 2017. Dat staat nog niet in Lean (`vereist`), net als art. 107 van de Wet openbare lichamen BES, art. 12 van het Kinderrechtenverdrag, de pensioenwet
  voor politieke ambtsdragers en de Wet College voor de rechten van de mens.
- Hoofdstuk 9 Awb geldt volgens art. 3 lid 3 van de Invoeringswet BES ook voor organen op de eilanden van art. 1a lid 1 onder d en e. Hoe het zit met onderdeel b, is niet nagegaan.
- De kamerstukken en de praktijk van de ombudsman zijn niet geraadpleegd. Of de wetgever een bevinding heeft voorzien, is dus niet bekend.

## Nagekeken

Op 2 januari 2027 zijn met shuf twintig artikelen uit de al gemodelleerde artikelen getrokken.
In trekkingvolgorde zijn dat 11c, 11i, 15, 1c, 1, 13, 1b, 12, 16, 11h, 8, 11e, 19, 11a,
10, 11b, 17, 11, 14 en 1d. De leden zijn naast de geldende tekst van 1 juli 2022 gelegd.

Negen fouten in het model zijn hersteld: de volgorde van het openbare register (art. 1b), de
uitzondering daarop voor de bijzondere ombudsmannen (art. 1d), de volgorde van eed en aanvaarding
op dezelfde dag (art. 8), drie regels over invallers (art. 10 leden 2, 6 en 7), de toerekening
van gedragingen van medewerkers in functie (art. 11c en 11h lid 3) en de vertrouwelijkheid
van een bijlage bij het jaarverslag (art. 11e en 16).

De voorschriften voor een spoedige vervanging of waarneming en de algemene voordrachtsregel
van art. 17 zijn niet afzonderlijk getoetst in Lean. De voordracht is uitgewerkt voor
personeelsbesluiten van het bureau.
