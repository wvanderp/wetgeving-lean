# APV Nissewaard, bijlage 1

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR639813/8)

## Hoofdstuk 1

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] APV 1:1 “bebouwde kom” → `H01/BebouwdeKommen.lean`. Zeven kaarten “Situatie komgrens” van 26 oktober 2015 (tek. 99-60-2033-A en -B), opgehaald als externe bijlage bij het Gemeenteblad (`https://repository.officiele-overheidspublicaties.nl/externebijlagen/exb-2016-6119/1/bijlage/exb-2016-6119.pdf` t/m `…6125`). `Kern` (acht kernen, ook gebruikt door de andere lokale besluiten), `Kom`, `bijlage1_kaarten`.
- [x] Koppelpunt: vervang `Apv.H1.Plaats.binnenKaartBijlage1 : Bool` door een `Ligging` (binnen welke komgrens de plaats ligt, een van de kaart afgelezen feit) en `art1_1_bebouwdeKom` door `art1_1_binnenBebouwdeKom`.
- [ ] Bevinding: de toelichting op 1:1 noemt zes kaarten en slaat exb-2016-6122 over. Dat is de kaart van Oudenhoorn; volgens de toelichting zou Oudenhoorn dus geen bebouwde kom hebben (`toelichting1_1_alleenOudenhoornOntbreekt`). Wij rekenen alle zeven kaarten tot bijlage 1.
- [ ] Bevinding: het terrein Beerenplaat heeft een eigen komgrens en hoort daardoor bij de bebouwde kom, hoewel het geen kern is.
- [ ] De kaarten hebben geen coördinaten; de komgrens zelf is niet als veelhoek uitgewerkt. De ligging van een plaats blijft invoer.
- [ ] In de bekendgemaakte tekst van CVDR639813 versie 8 staat zelf geen bijlage 1; alleen de toelichting wijst de kaarten aan.
