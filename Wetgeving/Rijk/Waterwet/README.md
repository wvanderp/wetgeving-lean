# Waterwet

BWBR0025458, toestand van 1 januari 2026, [brontekst](https://wetten.overheid.nl/BWBR0025458/2026-01-01). Op 27 december 2026 is dat de geldende tekst.

Het grootste deel van deze wet is op 1 januari 2024 opgegaan in de [Omgevingswet](../Omgevingswet/README.md): vergunningen, waterplannen, gedoogplichten en handhaving staan er niet meer in. Over zijn dertig artikelen. Elk artikel met een norm heeft een regel, en elke regel doet mee in een andere
regel of een stelling. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Begrippen.lean`](H01/Begrippen.lean) | 1.1 | begrippen, en verwijzingen naar vervallen artikelen |
| [`H03/Deltacommissaris.lean`](H03/Deltacommissaris.lean) | 3.6a–3.6e | aanwijzing, taken, overleg, nevenfuncties |
| [`H04/Deltaprogramma.lean`](H04/Deltaprogramma.lean) | 4.9, 4.10 | inhoud van het programma, aanbieding op Prinsjesdag |
| [`H07/Verontreinigingsheffing.lean`](H07/Verontreinigingsheffing.lean) | 7.1–7.5 | wie betaalt, en over hoeveel eenheden |
| [`H07/Tarief.lean`](H07/Tarief.lean) | 7.6, 7.8 | tarief en vrijstellingen |
| [`H07/HeffingDoorHetRijk.lean`](H07/HeffingDoorHetRijk.lean) | 7.10–7.13 | aanslag, controle en betaling bij lozing op rijkswater |
| [`H07/Deltafonds.lean`](H07/Deltafonds.lean) | 7.22a–7.22d | doel, ontvangsten en uitgaven van het fonds |
| [`H07/Dijkversterking.lean`](H07/Dijkversterking.lean) | 7.23–7.26 | subsidie voor dijken en de bijdrage van de waterschappen |
| [`Bijlagen/Dijktrajecten.lean`](Bijlagen/Dijktrajecten.lean) | bijlage II en III | de normen van 238 dijktrajecten |
| [`H10/Slotbepalingen.lean`](H10/Slotbepalingen.lean) | 10.3, 10.4 | geo-engineering op zee, verslagen |
| [`Samenhang/Waterschapswet.lean`](Samenhang/Waterschapswet.lean) | | riool of sloot, en de deltacommissaris in een waterschapsbestuur |
| [`Scenarios/`](Scenarios) | | [een fabriek loost op de Oude Maas](Scenarios/FabriekLoostOpDeOudeMaas.lean), [een dijk op Voorne-Putten moet sterker](Scenarios/DijkOpVoornePutten.lean) |

Zonder regel: art. 10.5 (inwerkingtreding bij koninklijk besluit) en 10.6 (citeertitel).

## Koppelingen

- [Waterschapswet](../Waterschapswet/README.md): het aantal vervuilingseenheden wordt met haar regels uitgerekend (art. 122g–122k en 166).
- [Grondwet](../Grondwet/README.md) art. 65 en 105, [Awb](../AlgemeneWetBestuursrecht/README.md) (subsidie, begrotingsvoorbehoud, rente, dwangbevel, verrekening), [Invorderingswet 1990](../Invorderingswet1990/README.md) art. 9 en [Omgevingswet](../Omgevingswet/README.md) art. 2.13 en 2.15.
- [Kaderwet subsidies I en M](../KaderwetSubsidiesIenM/README.md) en [Comptabiliteitswet 2016](../Comptabiliteitswet2016/README.md) art. 2.11, voor deze wet uitgewerkt.

## Gekozen lezingen

- **"De beheerder" (art. 7.6 lid 4 en 7.8 lid 1).** Gelezen als de beheerder van de zuivering, zodat de vrijstelling voor hergebruik van gezuiverd rioolwater is. Zo legt het [Informatiepunt Leefomgeving](https://iplo.nl/thema/water/beheer-watersysteem/financien-schadevergoeding-waterbeheer/verontreinigingsheffing/belangrijkste-elementen-verontreinigingsheffing/)
  art. 7.8 uit. De andere lezing staat in `Lozing.vrijAndereLezing`.
- **Zes jaar vooruit (art. 4.9 lid 5)** begint met het begrotingsjaar waarvoor het programma wordt aangeboden.
- **Subsidie voor een dijk (art. 7.23 lid 1 onder c).** De eis dat de andere parameter is overschreden, geldt alleen als er voor dat traject een is aangewezen.
- **R1 en R2 (art. 7.24 lid 2)** zijn het geld van het Rijk, niet dat van de waterschappen. Dan komt de verdeling uit op 50% Rijk, 40% waterschappen samen en 10% het waterschap zelf (`rekening_vijftigVeertigTien`).
- **Afronden.** Eenheden gaan naar beneden op duizendsten, heffingen op centen, de dijkbijdrage op euro's; de wet zegt er niets over.

## Bijlagen

De tabel met normen is met een script uit de officiële XML gemaakt. Bijlage I bestaat uit kaarten en bijlage IA geeft coördinaten; die staan niet in Lean.

## Wat ontbreekt

- Het Besluit kwaliteit leefomgeving met de huidige normen voor dijken, de ministeriële regelingen over meten en over de kosten van dijken, en het Waterbesluit zijn niet opgezocht. Welke maatregelen voor honderd procent worden vergoed, is dus invoer.
- Het maximum van art. 7.24 lid 4 stijgt sinds 2016 met een index uit de Voorjaarsnota. De stand daarvan is invoer; het getal in het scenario is verzonnen.
- De tarieven van de zuiveringsheffing van bestaande waterschappen zijn niet opgezocht.
- Rechtbank Arnhem 19 april 2012 (ECLI:NL:RBARN:2012:BW3452) gaat over art. 7.6 lid 4. De tekst van de uitspraak was niet op te halen en is niet verwerkt.
