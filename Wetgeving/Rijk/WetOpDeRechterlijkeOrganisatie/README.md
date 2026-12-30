# Wet op de rechterlijke organisatie

BWBR0001830, toestand van 2025-07-01, [brontekst](https://wetten.overheid.nl/BWBR0001830/2025-07-01).

Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

Op 26 december 2026 is de tekst vergeleken met die van 1 juli 2023. Alleen art. 66 en 67 waren anders: deskundige leden gaan sinds 1 juli 2025 weg met
zeventig jaar of op eigen verzoek (Stb. 2025, 124). Het overgangsrecht staat bij `benoemingEindigt`.

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Begrippen.lean`](H01/Begrippen.lean) | 1, 2, 40, 58 | gerechten en de 36 rechterlijke ambten |
| [`H01/Stemming.lean`](H01/Stemming.lean) | – | stemmen in een college, met de stem van de voorzitter |
| [`H02/Algemeen.lean`](H02/Algemeen.lean) | 3–10, 12, 13, 144 | openbaarheid, motivering, nietigheid, geheimhouding, griffie |
| [`H02/Klachten.lean`](H02/Klachten.lean) | 13a–13g, 26, 75 lid 6, 96a, 120 lid 3–4 | klachten over rechters |
| [`H02/Bestuur.lean`](H02/Bestuur.lean) | 14–25, 27, 28 | het gerechtsbestuur, reglementen, gerechtsvergadering |
| [`H02/Zittingsplaatsen.lean`](H02/Zittingsplaatsen.lean) | 21b, 21c, 139b | waar een zaak dient |
| [`H02/Onafhankelijkheid.lean`](H02/Onafhankelijkheid.lean) | 23, 24, 96, 109 | wie zich niet met zaken mag bemoeien |
| [`H02/Instemming.lean`](H02/Instemming.lean) | 21a, 26, 32, 34, 35, 37, 106 | instemming vooraf en vernietiging achteraf |
| [`H02/Bekostiging.lean`](H02/Bekostiging.lean) | 29–35a, 97–104a | budget, begroting, jaarplan en verslag |
| [`H02/Kamers.lean`](H02/Kamers.lean) | 6, 47–56, 63–71 | alle kamers met hun samenstelling |
| [`H02/DeskundigeLeden.lean`](H02/DeskundigeLeden.lean) | 48a, 48b, 66, 67, 69a, bijlage | leden die geen rechter zijn |
| [`H02/Bevoegdheid.lean`](H02/Bevoegdheid.lean) | 42–46b, 60–62b | bevoegdheid in eerste aanleg en hoger beroep |
| [`H02/Jurisdictiegeschil.lean`](H02/Jurisdictiegeschil.lean) | 61, 77 | gerechten die het oneens zijn over hun bevoegdheid |
| [`H02/HogeRaad.lean`](H02/HogeRaad.lean) | 72–83, 113 | de Hoge Raad en cassatie |
| [`H02/RaadVoorDeRechtspraak.lean`](H02/RaadVoorDeRechtspraak.lean) | 36, 38, 39, 84–96, 105, 107, 108 | de Raad voor de rechtspraak, ontslag van bestuurders |
| [`H03/ProcureurGeneraal.lean`](H03/ProcureurGeneraal.lean) | 111–123, 143 | de procureur-generaal bij de Hoge Raad |
| [`H04/Taken.lean`](H04/Taken.lean) | 124–129 | bevoegdheden, opdracht en aanwijzingen bij het openbaar ministerie |
| [`H04/Inrichting.lean`](H04/Inrichting.lean) | 130–139a, 142 | het College, de parketten en de leiding |
| [`H04a/Eom.lean`](H04a/Eom.lean) | 144a–144e | het Europees Openbaar Ministerie |
| [`H05/OpleidingEnSlot.lean`](H05/OpleidingEnSlot.lean) | 145, 146 | opleiding en citeertitel |
| [`Samenhang/Delegatie.lean`](Samenhang/Delegatie.lean) | 11 en andere | wat de wet aan een algemene maatregel van bestuur overlaat |
| [`Samenhang/Ambtsmisdrijf.lean`](Samenhang/Ambtsmisdrijf.lean) | 76 | ambtsmisdrijven naast art. 44 Wetboek van Strafrecht |
| [`Samenhang/Bestuursrechter.lean`](Samenhang/Bestuursrechter.lean) | 5 | motivering naast art. 8:77 Awb |
| [`Samenhang/Ondernemingsraden.lean`](Samenhang/Ondernemingsraden.lean) | 15 lid 5, 66 | kamers en zienswijze naast de Wet op de ondernemingsraden |
| [`Samenhang/Comptabiliteitswet.lean`](Samenhang/Comptabiliteitswet.lean) | 32, 35, 35a, 99, 104, 104a | begroting, contracten en spoeduitgaven naast de Comptabiliteitswet 2016 |
| [`Samenhang/Ondernemingskamer.lean`](Samenhang/Ondernemingskamer.lean) | 66 | uitkoop van aandeelhouders volgens art. 2:92a BW |

## Hoe de regels zijn vastgelegd

- **Kamers.** `Kamer` telt alle kamers van rechtbank en hof op. `Kamer.samenstelling` geeft het aantal rechters en andere leden, en
  `Kamer.beroepskamer` naar welke kamer van het hof een zaak gaat.
- **Cassatie.** `cassatieOpen` zegt wie in cassatie kan, `Cassatieklacht.grond` op welke grond en `HRZaak.leden` met hoeveel raadsheren wordt beslist.
- **Colleges.** Het gerechtsbestuur, de Raad en het College van procureurs-generaal delen `Stemming`; alleen het quorum verschilt.
- **Oordelen.** Open normen zoals "gewichtige redenen", "klaarblijkelijk onvoldoende belang" en "ongeschiktheid" zijn invoer, net als de feiten.

## Gekozen lezingen

- **Drie raadsheren (art. 80a lid 3 en 81 lid 2).** Alleen als de Hoge Raad dat artikel toepast. Naar de letter geldt het voor elk cassatieberoep.
- **Bemoeienis van de minister (art. 109).** Het verbod geldt voor de rechtspraak, niet voor aanwijzingen aan het openbaar ministerie (art. 127). Naar de letter wel.
- **Bevoegdheidsgeschil tussen rechtbanken (art. 61 en 77).** Gaat het over een bestuurszaak, dan beslist alleen de rechter van art. 8:9 Awb.
- **Jaarplan (art. 31 lid 2).** Bij staking is het niet vastgesteld, en vaststellen kan niet aan één bestuurslid worden overgelaten. De andere lezing geeft de
  president bij staking ook hier de doorslag (art. 17 lid 3).
- **Redenen in het proces-verbaal (art. 4 lid 2).** Niet nodig als de wet zelf de deuren sluit.
- **Kamers inlichten (art. 128 lid 6).** Bij een staatsbelang blijven de stukken weg, niet de melding zelf.
- **Begroting (art. 32 lid 1 en 102 lid 3).** "In overeenstemming met het budget" betekent: de lasten zijn niet hoger.
- **Acht weken (art. 32 lid 4 en 34 lid 3).** De Algemene termijnenwet verschuift de laatste dag.
- **Tuchtregels voor deskundige leden (art. 48b, 66 en 67).** Art. 44 en 44a "van deze wet" zijn die van de Wet rechtspositie rechterlijke ambtenaren.

## Koppelingen

- De [Grondwet](../Grondwet/README.md) toetst deze wet: geen kamer zonder rechter (`art116_lid3_alleKamers`), toezicht op rechters door rechters
  (`art116_lid4_klachten`), cassatie alleen over het recht (`art118_cassatiegronden`), ambtsmisdrijven (`art119_wetRuimer`) en openbaarheid (`art121_volgtUitWet`).
- De [Awb](../AlgemeneWetBestuursrecht/README.md) gebruikt de gerechten (art. 1:4). Deze wet gebruikt de Awb voor klachten, mandaat, goedkeuring en vernietiging.
- Het [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) gebruikt de gerechten en het aantal raadsheren (art. 21), het
  [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md) de kamer voor medische gegevens (art. 37a) en de
  [Wet op de economische delicten](../WetEconomischeDelicten/README.md) de economische kamers (art. 39 en 52).
- Art. 42 en 60 lid 1 dragen de uitspraken over [consulaire bijstand in Gaza](../../../Rechtspraak/GerechtshofDenHaag/ConsulaireBijstandGazaHof2026/README.md).
- `H01`, `H02/Kamers.lean`, `H02/Algemeen.lean` en `H02/HogeRaad.lean` importeren geen andere wet dan de Wet op de rechterlijke indeling, zodat andere wetten ze
  kunnen gebruiken zonder kring.

## Wat zonder regel bleef

- **Art. 14a–14e** zijn vervallen. Zij staan nog in `bron/artikelen.txt`, omdat de officiële tekst ze met hun oude inhoud onder "Vervallen" toont. Het was de
  klachtregeling die nu in art. 13a–13g staat.
- Andere vervallen artikelen staan niet in `bron/artikelen.txt`.
- De inhoud van algemene maatregelen van bestuur en reglementen, zoals de aangewezen zittingsplaatsen. `lake exe wetgeving nodig WetOpDeRechterlijkeOrganisatie`
  toont welke bepalingen uit andere wetten nog ontbreken.
