# Wet op de ondernemingsraden

BWBR0002747, toestand van 2023-02-18, [brontekst](https://wetten.overheid.nl/BWBR0002747/2023-02-18). Op 26 december 2026 is dat de geldende tekst.

Elk geldend artikel met een inhoudelijke norm heeft een regel. Alleen art. 54 (citeertitel en inwerkingtreding) en art. 53 lid 4 (wijzigt twee andere wetten) hebben er geen.
Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Begrippen.lean`](H01/Begrippen.lean) | 1, 6 lid 4 | wie er in de onderneming "werkzaam" is |
| [`H02/Instelling.lean`](H02/Instelling.lean) | 2–5a | wanneer er een ondernemingsraad komt, en wanneer hij ophoudt |
| [`H03/Samenstelling.lean`](H03/Samenstelling.lean) | 6, 9, 12, 13 | aantal leden, kiezen, zittingstijd, uitsluiting |
| [`H03/Werkwijze.lean`](H03/Werkwijze.lean) | 7, 8, 10, 11, 14–16, 48 | reglement, commissies, deskundigen |
| [`H03/Faciliteiten.lean`](H03/Faciliteiten.lean) | 17, 18, 20–22a | uren, scholing, geheimhouding, bescherming, kosten |
| [`H04/Overleg.lean`](H04/Overleg.lean) | 23–23b, 24 | de overlegvergadering |
| [`H04a/Advies.lean`](H04a/Advies.lean) | 25, 26, 30 | adviesrecht en beroep bij de ondernemingskamer |
| [`H04a/Instemming.lean`](H04a/Instemming.lean) | 27–29 | instemmingsrecht en taken |
| [`H04b/Gegevens.lean`](H04b/Gegevens.lean) | 31–31f | wat de raad moet weten |
| [`H04c/VerdereBevoegdheden.lean`](H04c/VerdereBevoegdheden.lean) | 32 | extra bevoegdheden uit cao of overeenkomst |
| [`H05/Schakels.lean`](H05/Schakels.lean) | 23c, 34 lid 6–7, 35 lid 1, 35c lid 3, 35d lid 2 | welke artikelen voor andere organen gelden |
| [`H05/CentraleRaden.lean`](H05/CentraleRaden.lean) | 33–35 | centrale raad en groepsraad |
| [`H05a/KleineOndernemingen.lean`](H05a/KleineOndernemingen.lean) | 35b–35d | personeelsvergadering en personeelsvertegenwoordiging |
| [`H06/Geschillen.lean`](H06/Geschillen.lean) | 36, 36a | naar de kantonrechter |
| [`H07/Bedrijfscommissies.lean`](H07/Bedrijfscommissies.lean) | 37–42, 46, 46a | bedrijfscommissies en taken van de Sociaal-Economische Raad |
| [`H07b/Overheid.lean`](H07b/Overheid.lean) | 46d, 46e | ondernemingsraden bij de overheid |
| [`H08/Toepasselijkheid.lean`](H08/Toepasselijkheid.lean) | 47, 49–53c | uitzonderingen en uitvoering |
| [`Samenhang/EconomischeDelicten.lean`](Samenhang/EconomischeDelicten.lean) | 26 lid 6, 36 lid 5 | de straf voor het negeren van een uitspraak |
| [`Samenhang/Vernietiging.lean`](Samenhang/Vernietiging.lean) | 27 lid 5 | nietigheid naast vernietiging in Boek 3 BW |
| [`Samenhang/BurgerlijkWetboek.lean`](Samenhang/BurgerlijkWetboek.lean) | 1 lid 3, 31a, 31e | jaarstukken, grootte en uitzendkrachten volgens Boek 2 en 7 BW |

## Koppelingen

- De [Wet op de rechterlijke organisatie](../WetOpDeRechterlijkeOrganisatie/README.md) heeft de kamers voor art. 26 en 46d onder i; zie `Samenhang/Ondernemingsraden.lean` daar.
- De [Arbeidsomstandighedenwet](../Arbeidsomstandighedenwet/README.md) gebruikt het begrip ondernemingsraad en een deel van art. 21 en 27. Ook art. 36 lid 4 is daar gekoppeld.
- Een vakbond (art. 9 en 36a) is een vereniging volgens Boek 2 van het [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md).
- De termijnen van twee weken en een maand eindigen volgens de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md).
- Nog niet uitgewerkte bepalingen in andere wetten staan als `vereist` bij de regel; `lake exe wetgeving nodig WetOpDeOndernemingsraden` toont ze.

## Gekozen lezingen

- **Uitzendkrachten (art. 6 lid 2).** Hun diensttijd als kiezer begint als zij na vijftien maanden gaan meetellen: zij kiezen na achttien maanden. Andere lezing: na vijftien.
- **Een maand (art. 25 lid 6 en 26 lid 2).** De Algemene termijnenwet geldt voor beide, zodat de wachttijd en de beroepstermijn op dezelfde dag eindigen.
- **Ontslag als lid (art. 12 lid 4)** werkt als voorzitter en ondernemer het weten. Andere lezing: meteen.
- **Commissielid (art. 18 lid 3 onder c)** is een lid van een vaste of onderdeelcommissie; de letterlijke lezing staat ernaast.
- **Bedrijfstakpensioenfonds (art. 27 lid 3)** haalt alleen het pensioen uit onderdeel a weg, niet de winstdeling.
- **Accountantsverklaring (art. 31a lid 8).** De verwijzing gaat voor het woord "negatief"; beide lezingen staan er.
- **Concern (art. 35 lid 2).** Raakt iets de meerderheid van het concern, dan behandelt de centrale raad het, ook als er een groepsraad is.
- **Twee derde van de deelnemers (art. 46e lid 3)** telt stemmen, zoals lid 2 die verdeelt.

## Nagekeken

Op 29 december 2026 zijn twintig met `shuf` getrokken artikelen naast de officiële tekst gelegd: art. 2, 5a, 11, 13, 14, 16, 21, 22a, 23, 23a, 23b, 23c, 27, 29, 30, 35c, 40, 46, 51 en 53.

- Eén fout: `art46_bevoegd` liet de Raad ook een bedrijfscommissie aanwijzen als er geen enkele bevoegd was. Hersteld, met `art46_alleenBijSamenloop`.
- Vier gaten, nu gevuld: wie bij het overleg over beloningen (art. 23 lid 7) en over een adviesaanvraag (art. 25 lid 4, via art. 30 lid 3) aanwezig moet zijn, de goedkeuring van het
  verslag (art. 23a lid 4) en wie de rechter om bescherming kan vragen (art. 21).
- Bewust zonder regel: de plicht van ondernemer en raad om elkaar over een verzoek om uitsluiting in te lichten (art. 13 lid 2, tweede volzin), en hun afspraken over de gang van zaken
  (art. 23a lid 5). Geen andere regel hangt daarvan af; nakoming loopt via art. 36 lid 2.

## Invoer

Open normen zijn invoer, zoals "bevorderlijk voor een goede toepassing van deze wet", "belangrijk", "redelijkerwijze nodig" en "niet in redelijkheid". Ook hoeveel mensen er "in de
regel" werken, is een feit dat je zelf invult. Welke vervangende gegevens een algemene maatregel van bestuur aanwijst (art. 31a lid 5), is niet opgezocht.
