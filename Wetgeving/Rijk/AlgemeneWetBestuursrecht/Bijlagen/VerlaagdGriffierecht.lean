import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.Vermelding

/-!
# Awb, bijlage 3: Regeling verlaagd griffierecht

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 1 noemt vier soorten besluiten en staat in `H08/Griffierecht.lean`. De teksten zijn letterlijk overgenomen uit het
BWB-bestand, met fouten en al; zie `BEVINDINGEN.md`.
-/

namespace Wetgeving.Awb

/-- Bijlage 3, art. 2: besluiten met het verlaagde tarief. -/
@[artikel "2"]
def bijlage3_art2 : List Bijlagevermelding := [
  { regeling := ""
    omschrijving := "De volgende besluiten"
    onderdelen := [
      "a. een besluit over een gehandicaptenparkeerkaart als bedoeld in hoofdstuk IV van het Besluit \
       administratieve bepalingen inzake het wegverkeer",
      "b. een op grond van een gemeentelijke verordening of gemeenschappelijke regeling genomen besluit over \
       een gehandicaptenparkeerkaart",
      "c. een besluit over een gehandicaptenparkeerplaats voor een bepaald voertuig"] },
  { regeling := "Algemene bijstandswet" },
  { regeling := "Algemene Kinderbijslagwet" },
  { regeling := "Algemene nabestaandenwet" },
  { regeling := "Algemene Ouderdomswet" },
  { regeling := "Algemene wet inkomensafhankelijke regelingen" },
  { regeling := "Algemene wet inzake rijksbelastingen"
    omschrijving := "tenzij het beroep of hoger beroep door een natuurlijke persoon is ingesteld tegen een \
                     uitspraak inzake een besluit met betrekking tot de toepassing van"
    onderdelen := [
      "a. de Wet op de dividendbelasting 1965",
      "b. de Wet op de omzetbelasting 1968",
      "c. de Wet op de belasting van personenauto’s en motorrijwielen 1992",
      "d. de Wet op de accijns",
      "e. de Wet op de verbruiksbelasting van alcoholvrije dranken",
      "f. de Wet belastingen op milieugrondslag"] },
  { regeling := "Besluit bovenwettelijke werkloosheidsregeling voor onderwijspersoneel primair onderwijs"
    omschrijving := "voor zover het betreft besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Besluit van 20 juni 1984, houdende vaststelling van een algemene maatregel van bestuur \
                 regelende de vergoeding van motorrijtuigenbelasting voor oorlogsgetroffenen (Stb. 1984, 364)" },
  { regeling := "Besluit Werkloosheid onderwijs- en onderzoekpersoneel"
    omschrijving := "voor zover het betreft besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Besluit ziekte en arbeidsongeschiktheid voor onderwijspersoneel primair onderwijs"
    omschrijving := "voor zover het betreft besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Garantiewet Burgerlijk Overheidspersoneel Indonesië"
    omschrijving := "met inbegrip van een besluit op grond van de Algemene oorlogsongevallenregeling" },
  { regeling := "Garantiewet Militairen K.N.I.L." },
  { regeling := "Garantiewet Surinaamse pensioenen" },
  { regeling := "Kaderwet SZW-subsidies"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur of een ministeriële regeling op \
                     grond van artikel 9" },
  { regeling := "Liquidatiewet Ongevallenwetten" },
  { regeling := "Mijnbouwwet", omschrijving := "de afdelingen 5.1.1, 5.1.2, 5.3, 5.4 en 5.5" },
  { regeling := "Participatiewet"
    omschrijving := "met uitzondering van de artikelen 52, 76, eerste en tweede lid, en 81 en paragraaf 6.5" },
  { regeling := "Reglement eenmalige uitkering silicose-vergoeding oud-mijnwerkers, vastgesteld bij besluit \
                 van het bestuur van de Stichting Silicose Oud-Mijnwerkers van 18 april 1994" },
  { regeling := "de reglementen van de Stichting Maror-gelden Overheid, de Stichting Joods Humanitair Fonds, \
                 de Stichting Rechtsherstel Sinti en Roma en de Stichting Het Gebaar" },
  { regeling := "Samenloopregeling Indonesische pensioenen 1960" },
  { regeling := "Tijdelijke vergoedingsregeling psychotherapie na-oorlogse generatie" },
  { regeling := "Tijdelijke wet beperking inkomensgevolgen arbeidsongeschiktheidscriteria" },
  { regeling := "Tijdelijke wet pilot loondispensatie" },
  { regeling := "Toeslagenwet" },
  { regeling := "Toeslagregeling pensioenen Suriname en Nederlandse Antillen" },
  { regeling := "Toeslagwet Indonesische pensioenen 1956" },
  { regeling := "Uitkeringswet tegemoetkoming twee tot vijfjarige diensttijd veteranen" },
  { regeling := "Werkloosheidswet" },
  { regeling := "Wet arbeid en zorg", omschrijving := "hoofdstuk 3, afdeling 2, en de artikelen 4:2b en 6:3" },
  { regeling := "Wet arbeidsongeschiktheidsvoorziening jonggehandicapten" },
  { regeling := "Wet arbeidsongeschiktheidsvoorziening militairen" },
  { regeling := "Wet arbeidsongeschiktheidsverzekering zelfstandigen" },
  { regeling := "Wet buitengewoon pensioen 1940–1945" },
  { regeling := "Wet buitengewoon pensioen Indisch verzet" },
  { regeling := "Wet buitengewoon pensioen zeelieden-oorlogsslachtoffers" },
  { regeling := "Wet educatie en beroepsonderwijs", omschrijving := "artikel 7.5.9, eerste lid" },
  { regeling := "Wet financiering sociale verzekeringen"
    omschrijving := "voor zover het betreft een besluit van de Sociale verzekeringsbank of het \
                     Uitvoeringsinstituut werknemersverzekeringen" },
  { regeling := "Wet gemeentelijke schuldhulpverlening" },
  { regeling := "Wet gevolgen brutering uitkeringsregelingen" },
  { regeling := "Wet hersteloperatie toeslagen"
    omschrijving := "Artikelen 3.6, 3.7, 3.8, 3.10 met uitzondering van kwijtschelding die ziet op vorderingen \
                     die verband houden met de inning van de eigen bijdrage als bedoeld in artikel 3.2.5 van \
                     de Wet langdurige zorg en artikel 3.12 voor zover kwijtschelding betrekking heeft op \
                     vorderingen die verband houden met de uitvoering van de Wet maatschappelijke \
                     ondersteuning 2015" },
  { regeling := "Wet inburgering 2021" },
  { regeling := "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte gewezen zelfstandigen" },
  { regeling := "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte werkloze werknemers" },
  { regeling := "Wet inkomensvoorziening oudere werklozen" },
  { regeling := "Wet Invoering en financiering Wet werk en inkomen naar arbeidsvermogen"
    omschrijving := "een besluit van het Uitvoeringsinstituut werknemersverzekeringen op grond van artikel 2.3" },
  { regeling := "Wet langdurige zorg"
    omschrijving := "met uitzondering van een besluit van Onze Minister van Volksgezondheid, Welzijn en Sport" },
  { regeling := "Wet maatschappelijke ondersteuning 2015" },
  { regeling := "Wet op de arbeidsongeschiktheidsverzekering" },
  { regeling := "Wet op de rechtsbijstand"
    omschrijving := "een besluit van de Raad voor rechtsbijstand, indien het beroep dan wel hoger beroep wordt \
                     ingesteld door een rechtzoekende als bedoeld in artikel 1, eerste lid" },
  { regeling := "Wet op het hoger onderwijs en wetenschappelijk onderzoek"
    omschrijving := "artikel 7.64, eerste lid" },
  { regeling := "Wet overheidspersoneel onder de werknemersverzekeringen" },
  { regeling := "Wet pensioenvoorzieningen K.N.I.L." },
  { regeling := "Wet sociale werkvoorziening" },
  { regeling := "Wet structuur uitvoeringsorganisatie werk en inkomen" },
  { regeling := "Wet studiefinanciering 2000" },
  { regeling := "Wet tegemoetkoming onderwijsbijdrage en schoolkosten" },
  { regeling := "Wet terugdringing beroep op de arbeidsongeschiktheidsregelingen" },
  { regeling := "Wet uitkeringen burger-oorlogsslachtoffers 1940–1945" },
  { regeling := "Wet uitkeringen vervolgingsslachtoffers 1940–1945" },
  { regeling := "Wet van 21 december 1951, houdende een onderstandsregeling ingevolge artikel 2 Garantiewet \
                 Burgerlijk Overheidspersoneel Indonesië (Stb. 1951, 592)" },
  { regeling := "Wet van 16 juli 2001 tot het stellen van nadere regels in verband met de introductie van een \
                 toeslagregeling ter compensatie van het gemis aan overhevelingstoeslag per 1 januari 2001 ten \
                 aanzien van de Toeslagwet Indonesische pensioenen 1956 en enkele andere overzeese \
                 pensioenwetten alsmede het actualiseren van die wetten in verband met de inwerkingtreding van \
                 de Algemene nabestaandenwet (Stb. 2001, 377)" },
  { regeling := "Wet werk en inkomen naar arbeidsvermogen" },
  { regeling := "Ziektewet" },
  { regeling := "Zorgverzekeringswet", omschrijving := "de artikelen 9b, 9c, 18f, 18g, 69, 70 en 118a" }]

end Wetgeving.Awb
