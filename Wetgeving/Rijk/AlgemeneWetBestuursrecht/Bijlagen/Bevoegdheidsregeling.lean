import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.Vermelding

/-!
# Awb, bijlage 2: Bevoegdheidsregeling bestuursrechtspraak

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 8 van deze bijlage kent rechtbanken toe op grond van woonplaats of zetel. Dat is geen lijst maar een
berekening; zij staat in `H08/Bevoegdheid.lean`. De teksten zijn letterlijk overgenomen uit het BWB-bestand, met fouten
en al; zie `BEVINDINGEN.md`.
-/

namespace Wetgeving.Awb

/-- Bijlage 2, art. 1: besluiten waartegen geen beroep openstaat (art. 8:5). -/
@[artikel "1"]
def bijlage2_art1 : List Bijlagevermelding := [
  { regeling := "Archiefwet 1995"
    onderdelen := [
      "a. artikel 38, indien overeenkomstige toepassing is gegeven aan artikel 124 van de Gemeentewet voor \
       zover het beroep niet wordt ingesteld door het dagelijks bestuur of het algemeen bestuur van een \
       waterschap, en indien overeenkomstige toepassing is gegeven aan artikel 124a van de Gemeentewet voor \
       zover het beroep niet wordt ingesteld door gedeputeerde staten",
      "b. artikel 38, indien overeenkomstige toepassing is gegeven aan hoofdstuk XVII van de Gemeentewet, voor \
       zover het betreft de weigering om een besluit tot vernietiging te nemen en het niet tijdig nemen van \
       een besluit tot vernietiging en voor zover het betreft de weigering om een voordracht tot vernietiging \
       te doen"] },
  { regeling := "Bekendmakingswet"
    omschrijving := "artikel 21, indien overeenkomstige toepassing is gegeven artikel 121 van de Provinciewet, \
                     voor zover het beroep niet wordt ingesteld door het dagelijks bestuur of het algemeen \
                     bestuur van een waterschap" },
  { regeling := "Burgerlijk Wetboek"
    onderdelen := [
      "a. Boek 1: 1. artikel 7, eerste en tweede lid 2. titel 14, afdeling 4",
      "b. Boek 2: de artikelen 63d, tweede lid, 156 en 266, voor zover de aanvraag is toegewezen",
      "c. Boek 7: artikel 671a."] },
  { regeling := "Elektriciteitswet 1998"
    omschrijving := "de artikelen 9b, derde lid, 9c, vierde lid, en 20a, vierde lid" },
  { regeling := "Faillissementswet", omschrijving := "artikel 285" },
  { regeling := "Financiële-verhoudingswet", omschrijving := "artikel 9" },
  { regeling := "Gaswet", omschrijving := "artikel 39b, derde lid" },
  { regeling := "Gemeentewet"
    onderdelen := [
      "a. artikel 49",
      "b. artikel 85, tweede lid, voor zover het betreft de weigering om een besluit tot vernietiging te nemen \
       en het niet tijdig nemen van een besluit tot vernietiging",
      "c. artikel 124, voor zover het beroep niet wordt ingesteld door de raad, het college van burgemeester \
       en wethouders, onderscheidenlijk de burgemeester",
      "d. artikel 124a, voor zover het beroep niet wordt ingesteld door gedeputeerde staten, onderscheidenlijk \
       de commissaris van de Koning",
      "e. de artikelen 169, derde lid, 180, derde lid, en 234, tweede lid, onderdeel a",
      "f. artikel 268, voor zover het betreft de weigering om een besluit tot vernietiging te nemen en het \
       niet tijdig nemen van een besluit tot vernietiging",
      "g. artikel 278, voor zover het betreft de weigering om een voordracht tot vernietiging te doen",
      "h. de artikelen 278a, vierde lid, en 281, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 124 van de Gemeentewet voor zover het beroep niet wordt ingesteld door de raad, het college van \
       burgemeester en wethouders, onderscheidenlijk de burgemeester, en indien overeenkomstige toepassing is \
       gegeven aan artikel 124a van de Gemeentewet voor zover het beroep niet wordt ingesteld door \
       gedeputeerde staten, onderscheidenlijk de commissaris van de Koning"] },
  { regeling := "Geneesmiddelenwet", omschrijving := "artikel 17, onderdeel a" },
  { regeling := "Gerechtsdeurwaarderswet", omschrijving := "artikel 3a, tweede lid" },
  { regeling := "Instellingswet Autoriteit Consument en Markt"
    omschrijving := "artikel 12h, eerste lid, voor zover de aanvraag is afgewezen" },
  { regeling := "Invoeringswet Omgevingswet", omschrijving := "artikel 4.45" },
  { regeling := "Invorderingswet 1990", omschrijving := "met uitzondering van de artikelen 30, 49 en 62a" },
  { regeling := "Jeugdwet"
    onderdelen := [
      "a. artikel 3.5, eerste lid",
      "b. de artikelen 6.1.5, 6.1.6, tweede en derde lid, 6.1.12, vijfde lid, 6.3.2.1 tot en met 6.3.2.7 en 6.4.1"] },
  { regeling := "Kaderwet zelfstandige bestuursorganen", omschrijving := "artikel 21a, eerste en tweede lid" },
  { regeling := "Kostenwet invordering rijksbelastingen", omschrijving := "met uitzondering van artikel 7" },
  { regeling := "Leegstandwet"
    onderdelen := [
      "a. artikel 15, eerste lid, voor zover het betreft een weigering van de vergunning",
      "b. artikel 15, zesde lid, voor zover het betreft een afwijzing van het verzoek tot verlenging",
      "c. artikel 16, tiende lid, eerste volzin, en elfde lid, eerste volzin"] },
  { regeling := "Omgevingswet"
    onderdelen := [
      "a. artikel 2.8",
      "b. artikel 2.13a, eerste lid, voor zover het betreft de eerste vaststelling en daarbij toepassing is \
       gegeven aan op grond van artikel 2.24 van de Omgevingswet gestelde regels over vaststelling van \
       geluidproductieplafonds op basis van de historische geluidproductie, vermeerderd met 1,5 dB",
      "c. artikel 2.21, eerste lid, in samenhang met artikel 2.21a, eerste lid, voor zover de geometrische \
       begrenzing van het beperkingengebied niet is beperkt of uitgebreid op grond van artikel 2.21, eerste \
       lid, ten opzichte van de afstand, bedoeld in artikel 2.21a, tweede lid",
      "d. artikel 2.36, tweede lid, betreffende de toepassing van artikel 121 van de Provinciewet, voor zover \
       het beroep niet wordt ingesteld door het dagelijks bestuur of het algemeen bestuur van een waterschap",
      "e. artikel 2.39",
      "f. artikel 3.1",
      "g. de artikelen 3.4, 3.6 tot en met 3.10, 3.14 en 3.15, voor zover het niet betreft een daarin \
       opgenomen beschrijving van een activiteit als gevolg waarvan de activiteit is toegestaan",
      "h. artikel 4.13a",
      "i. de artikelen 4.14 tot en met 4.16",
      "j. artikel 5.16, eerste lid",
      "k. artikel 5.44, tweede lid, derde zin",
      "l. artikel 5.44b, eerste lid",
      "m. een voorkeursbeslissing als bedoeld in artikel 5.47, eerste lid, onder b",
      "n. artikel 5.48, derde lid",
      "o. artikel 11.3",
      "p. artikel 15.8, derde lid",
      "q. artikel 16.77b, onder c",
      "r. artikel 22.18, voor zover het niet betreft een onderdeel van een programma dat voor een locatie de \
       maatregelkeuze bevat"] },
  { regeling := "Participatiewet", omschrijving := "de artikelen 52 en 81 en paragraaf 6.5" },
  { regeling := "Pensioenwet"
    omschrijving := "de artikelen 150m, tweede lid, 150oa, eerste lid, en 150q, tweede lid, voor zover het \
                     beroep niet wordt ingesteld door het pensioenfonds" },
  { regeling := "Politiewet 2012"
    omschrijving := "de artikelen 18, 20, 34, 35, 36, eerste lid, 37, eerste lid, 39, derde en vijfde lid, en 52" },
  { regeling := "Provinciewet"
    onderdelen := [
      "a. artikel 49",
      "b. artikel 83, tweede lid, voor zover het betreft de weigering om een besluit tot vernietiging te nemen \
       en het niet tijdig nemen van een besluit tot vernietiging",
      "c. artikel 121, voor zover het beroep niet wordt ingesteld door gedeputeerde staten, onderscheidenlijk \
       de commissaris van de Koning",
      "d. de artikelen 167, derde lid, en 179, derde lid",
      "e. artikel 261, voor zover het betreft de weigering om een besluit tot vernietiging te nemen en het \
       niet tijdig nemen van een besluit tot vernietiging",
      "f. artikel 271, voor zover het betreft de weigering om een voordracht tot vernietiging te doen",
      "g. de artikelen 271a, vierde lid, en 274, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 121 van de Provinciewet, voor zover het beroep niet wordt ingesteld door provinciale staten, \
       gedeputeerde staten, onderscheidenlijk de commissaris van de Koning"] },
  { regeling := "Richtlijn 2008/50/EG van het Europees Parlement en de Raad van 21 mei 2008 betreffende de \
                 luchtkwaliteit en schonere lucht voor Europa (PbEU 2008, L 152)"
    omschrijving := "een kennisgeving als bedoeld in artikel 22, vierde lid" },
  { regeling := "Rijkswet Onderzoeksraad voor veiligheid"
    omschrijving := "met uitzondering van beslissingen ten aanzien van de algemeen secretaris en de \
                     medewerkers van het bureau" },
  { regeling := "Telecommunicatiewet"
    omschrijving := "de artikelen 3.5, 3.5a, 3.5b, 3.22 en 18.9, eerste en tweede lid" },
  { regeling := "Tijdelijke experimentenwet nieuwe stembiljetten", omschrijving := "de artikelen 2 en 4" },
  { regeling := "Tijdelijke wet Groningen"
    onderdelen := [
      "a. artikel 13e, eerste lid",
      "b. artikel 13g, eerste lid"] },
  { regeling := "Uitleveringswet" },
  { regeling := "Uitvoeringswet huurprijzen woonruimte"
    omschrijving := "de artikelen 7, tweede, derde, vijfde, achtste en negende lid, en 7a, derde lid" },
  { regeling := "Verordening (EU) nr. 806/2014 van het Europees Parlement en de Raad van 15 juli 2014 tot \
                 vaststelling van eenvormige regels en een eenvormige procedure voor de afwikkeling van \
                 kredietinstellingen en bepaalde beleggingsondernemingen in het kader van een \
                 gemeenschappelijk afwikkelingsmechanisme en een gemeenschappelijk bankenafwikkelingsfonds en \
                 tot wijziging van Verordening (EU) nr. 1093/2010 van het Europees Parlement en de Raad (PbEU \
                 2014, L 225)"
    omschrijving := "de artikelen 16, 18 en 21, voor zover het betreft een weigering om een besluit te nemen \
                     of het niet tijdig nemen van een besluit;" },
  { regeling := "Verordening (EU) 2021/23 van het Europees Parlement en de Raad van 16 december 2020 \
                 betreffende een kader voor het herstel en de afwikkeling van centrale tegenpartijen en tot \
                 wijziging van de Verordeningen (EU) nr. 1095/2010, (EU) nr. 648/2012, (EU) nr. 600/2014, (EU) \
                 nr. 806/2014 en (EU) 2015/2365, en de Richtlijnen 2002/47/EG, 2004/25/EG, 2007/36/EG, \
                 2014/59/EU en (EU) 2017/1132 (PbEU 2021, L 22)"
    omschrijving := "de artikelen 21 tot en met 58, voor zover het betreft een weigering om een besluit te \
                     nemen of het niet tijdig nemen van een besluit" },
  { regeling := "Waterschapswet"
    omschrijving := "artikel 156, eerste lid, voor zover het betreft de weigering om een vernietiging te \
                     bevorderen en het niet tijdig nemen van een besluit tot vernietiging" },
  { regeling := "Wegenverkeerswet 1994", omschrijving := "de artikelen 132c, vijfde lid, en 132d, tweede lid" },
  { regeling := "Wet administratiefrechtelijke handhaving verkeersvoorschriften" },
  { regeling := "Wet bekostiging financieel toezicht 2019"
    omschrijving := "een besluit omtrent de goedkeuring als bedoeld in de artikelen 6 en 9" },
  { regeling := "Wet College voor de rechten van de mens"
    omschrijving := "met uitzondering van de artikelen 14 tot en met 18" },
  { regeling := "Wet gemeenschappelijke regelingen"
    onderdelen := [
      "a. de artikelen 32b en 45a gelezen in samenhang met artikel 32b, voor zover het beroep niet wordt \
       ingesteld door het bestuur van het openbaar lichaam, het bestuur van de bedrijfsvoeringsorganisatie of \
       het gemeenschappelijk orgaan",
      "b. artikel 32c, voor zover het beroep niet wordt ingesteld door gedeputeerde staten",
      "c. de artikelen 36, eerste lid, 49 gelezen in samenhang met artikel 36, eerste lid, en 50h, eerste lid, \
       voor zover het betreft de weigering om een besluit tot vernietiging te nemen en het niet tijdig nemen \
       van een besluit tot vernietiging",
      "d. de artikelen 39b en 49 gelezen in samenhang met artikel 39b, voor zover het betreft de weigering om \
       een voordracht tot vernietiging te doen",
      "e. de artikelen 39c, vierde lid en 39e, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 32b voor zover het beroep niet wordt ingesteld door het bestuur van het openbaar lichaam, het \
       bestuur van de bedrijfsvoeringsorganisatie of het gemeenschappelijk orgaan, en indien overeenkomstige \
       toepassing is gegeven aan artikel 32c, voor zover het beroep niet wordt ingesteld door gedeputeerde \
       staten, en artikel 49 gelezen in samenhang met dit onderdeel"] },
  { regeling := "Wet gewasbeschermingsmiddelen en biociden", omschrijving := "artikel 108" },
  { regeling := "Wet luchtvaart"
    onderdelen := [
      "a. de artikelen 8.15, eerste lid, en 8.25fa",
      "b. artikel 8.43, eerste lid, voor zover het betreft een besluit tot wijziging van een luchthavenbesluit \
       die alleen strekt tot aanpassing van dat besluit aan het bepaalde bij of krachtens de Omgevingswet",
      "c. de artikelen 8.70, eerste lid, en 10.15, eerste lid, voor zover het betreft de luchthavens Lelystad, \
       Rotterdam en Eindhoven of een besluit tot wijziging van een luchthavenbesluit die alleen strekt tot \
       aanpassing van dat besluit aan het bepaalde bij of krachtens de Omgevingswet",
      "d. artikel 10.27, eerste lid, voor zover het betreft een vergunning voor burgermedegebruik door \
       tussenkomst van een burgerexploitant voor de luchthaven Eindhoven"] },
  { regeling := "Wet melding collectief ontslag" },
  { regeling := "Wet milieubeheer"
    onderdelen := [
      "a. de artikelen 10.3, 11a.2, derde lid, onderdelen b en c, 11.5, en 15.51, derde lid",
      "b. artikel 16.24, eerste lid, met uitzondering van een besluit houdende toewijzing van \
       broeikasgasemissierechten voor een afzonderlijke broeikasgasinstallatie",
      "c. artikel 17.15, tweede lid, betreffende de toepassing van artikel 121 van de Provinciewet, voor zover \
       het beroep niet wordt ingesteld door het dagelijks bestuur of het algemeen bestuur van een waterschap."] },
  { regeling := "Wet Naleving Europese regelgeving publieke entiteiten"
    onderdelen := [
      "a. artikel 2, eerste lid, voor zover het betreft de weigering om een aanwijzing te geven",
      "b. artikel 3, voor zover het betreft de weigering om een aanwijzing te geven",
      "c. artikel 5, voor zover het betreft de weigering om een besluit te nemen"] },
  { regeling := "Wet op de expertisecentra"
    omschrijving := "artikel 123, vierde lid, zolang de gemeenteraad de aanvulling nog niet heeft bekrachtigd" },
  { regeling := "Wet op de rechterlijke organisatie"
    omschrijving := "de artikelen 46a, eerste lid, 62a, eerste lid, en 100" },
  { regeling := "Wet opheffing particuliere banken van leening", omschrijving := "artikel 2" },
  { regeling := "Wet op het financieel toezicht"
    onderdelen := [
      "a. een bindende aanbeveling van een toezichthouder aan de andere toezichthouder",
      "b. de artikelen 1:75, eerste en tweede lid, en 1:76, eerste en derde lid",
      "c. de afdelingen 3A.1.3, 3A.1.4, 3A.1.5, 3A.2.3 en 3A.2.4 voor zover het betreft een weigering om een \
       besluit te nemen of het niet tijdig nemen van een besluit",
      "d. artikel 3A:127",
      "e. de artikelen 6:1 en 6:2, voor zover het betreft een weigering om een besluit te nemen of het niet \
       tijdig nemen van een besluit"] },
  { regeling := "Wet op het hoger onderwijs en wetenschappelijk onderzoek", omschrijving := "artikel 7.61" },
  { regeling := "Wet op het primair onderwijs"
    omschrijving := "artikel 128, vierde lid, zolang de gemeenteraad de aanvulling nog niet heeft bekrachtigd" },
  { regeling := "Wet publieke gezondheid", omschrijving := "de artikelen 31 en 35" },
  { regeling := "Wet rechtspositie rechterlijke ambtenaren"
    onderdelen := [
      "a. een besluit tot benoeming, plaatsing of aanwijzing als bedoeld in hoofdstuk 2, tenzij het beroep \
       wordt ingesteld door een rechterlijk ambtenaar of rechterlijk ambtenaar in opleiding als zodanig, zijn \
       nagelaten betrekkingen of zijn rechtverkrijgenden",
      "b. een besluit van de Hoge Raad als bedoeld in hoofdstuk 6A",
      "c. een vordering als bedoeld in artikel 46o"] },
  { regeling := "Wet tijdelijke tolheffing Blankenburgverbinding en ViA15"
    omschrijving := "de artikelen 4, eerste lid, 8b, eerste lid, 9, eerste lid, en 16, eerste lid" },
  { regeling := "Wet toezicht financiële verslaggeving"
    omschrijving := "de artikelen 2, eerste lid, 3, eerste en tweede lid, 4, 9, 12 en 30" },
  { regeling := "Wet van 18 december 2008 tot wijziging van de Wet luchtvaart inzake vernieuwing van de \
                 regelgeving voor burgerluchthavens en militaire luchthavens en de decentralisatie van \
                 bevoegdheden voor burgerluchthavens naar het provinciaal bestuur (Regelgeving \
                 burgerluchthavens en militaire luchthavens) (Stb. 2008, 561)"
    omschrijving := "artikel X" },
  { regeling := "Wet vermindering afdracht loonbelasting en premie voor de volksverzekeringen"
    omschrijving := "artikel 30, tweede lid" },
  { regeling := "Wet verplichte beroepspensioenregeling"
    omschrijving := "de artikelen 145l, tweede lid, 145na, eerste lid, en 145p, tweede lid, voor zover het \
                     beroep niet wordt ingesteld door het beroepspensioenfonds" },
  { regeling := "Wet verplichte geestelijke gezondheidszorg"
    omschrijving := "met uitzondering van de artikelen 5:2 en 13:4" },
  { regeling := "Wet vervoer gevaarlijke stoffen"
    omschrijving := "de artikelen 13, eerste lid, en 14, eerste, tweede en vierde lid" },
  { regeling := "Wet voortgezet onderwijs 2020"
    omschrijving := "artikel 5.23, vierde lid, zolang de gemeenteraad de aanvulling nog niet heeft bekrachtigd" },
  { regeling := "Wet vrachtwagenheffing"
    omschrijving := "de artikelen 8, tweede lid, 9, tweede lid, en 12, eerste lid" },
  { regeling := "Wet windenergie op zee", omschrijving := "artikel 9, eerste lid" },
  { regeling := "Wet zorg en dwang psychogeriatrische en verstandelijk gehandicapte cliënten"
    omschrijving := "met uitzondering van artikel 61" },
  { regeling := "Zorgverzekeringswet"
    onderdelen := [
      "a. artikel 9a",
      "b. artikel 18f, eerste lid, in samenhang met artikel 18d of 18e, voor zover een besluit wordt genomen \
       over de verschuldigdheid van de bestuursrechtelijke premie of de hoogte daarvan"] }]

/-- Bijlage 2, art. 2: beroep bij de Afdeling bestuursrechtspraak van de Raad van State. -/
@[artikel "2"]
def bijlage2_art2 : List Bijlagevermelding := [
  { regeling := "Archiefwet 1995"
    omschrijving := "artikel 38, indien overeenkomstige toepassing is gegeven aan"
    onderdelen := [
      "a. artikel 124 van de Gemeentewet, voor zover het beroep wordt ingesteld door het dagelijks bestuur of \
       het algemeen bestuur van een waterschap;",
      "b. artikel 124a van de Gemeentewet, voor zover het beroep wordt ingesteld door gedeputeerde staten, en",
      "c. hoofdstuk XVII van de Gemeentewet"] },
  { regeling := "Bekendmakingswet"
    omschrijving := "artikel 21, indien overeenkomstige toepassing is gegeven artikel 121 van de Provinciewet, \
                     voor zover het beroep wordt ingesteld door het dagelijks bestuur of het algemeen bestuur \
                     van een waterschap" },
  { regeling := "Experimentenwet onderwijs" },
  { regeling := "Gedelegeerde Verordening (EU) 2019/331 van de Commissie van 19 december 2018 tot vaststelling \
                 van een voor de hele Unie geldende overgangsregeling voor de geharmoniseerde kosteloze \
                 toewijzing van emissierechten overeenkomstig artikel 10bis van Richtlijn 2003/87/EG van het \
                 Europees Parlement en de Raad (PbEU 2019, L 59)"
    omschrijving := "voor zover het besluiten betreft van de Nederlandse emissieautoriteit, genoemd in artikel \
                     2.1 van de Wet milieubeheer" },
  { regeling := "Gemeentewet"
    onderdelen := [
      "a. artikel 85, tweede lid",
      "b. artikel 124, voor zover het beroep wordt ingesteld door de raad, het college van burgemeester en \
       wethouders, onderscheidenlijk de burgemeester",
      "c. artikel 124a, voor zover het beroep wordt ingesteld door gedeputeerde staten, onderscheidenlijk de \
       commissaris van de Koning",
      "d. artikel 125, voor zover het besluit betrekking heeft op de handhaving van het bepaalde bij of \
       krachtens de in artikel 20.3, eerste lid, van de Wet milieubeheer, bedoelde wetten of wettelijke \
       bepalingen",
      "e. artikel 268, eerste lid",
      "f. de artikelen 278a, vierde lid, en 281, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 124 van de Gemeentewet voor zover het beroep wordt ingesteld door de raad, het college van \
       burgemeester en wethouders, onderscheidenlijk de burgemeester, en indien overeenkomstige toepassing is \
       gegeven aan artikel 124a van de Gemeentewet voor zover het beroep wordt ingesteld door gedeputeerde \
       staten, onderscheidenlijk de commissaris van de Koning"] },
  { regeling := "Kaderwet dienstplicht", omschrijving := "de artikelen 10, eerste lid, 11 en 13" },
  { regeling := "Kernenergiewet" },
  { regeling := "Kieswet"
    onderdelen := [
      "a. de artikelen D 7, G 1 tot en met G 4, I 4, K 8, L 11, M 4, Q 6, S 2, X 4, derde lid, X 4a, derde \
       lidX 5, derde lid, X 7, vierde lid, X 7a, vierde lid, en X 8, vierde lid",
      "b. artikel Y 2 in samenhang met artikel D 7, G 1, G 4, I 4, K 8, L 11 of M 4",
      "c. de artikelen Y 32 en Y 33"] },
  { regeling := "Mijnbouwwet"
    onderdelen := [
      "a. een besluit dat van toepassing is op het continentaal plat, met uitzondering van een besluit \
       krachtens de afdelingen 5.1.1, 5.1.2, 5.3, 5.4 of 5.5",
      "b. instemming met een winningsplan krachtens artikel 34, instemming met een winningsplan of een \
       opslagplan krachtens 39, eerste lid, en de vaststelling van een operationele strategie krachtens \
       artikel 52d"] },
  { regeling := "Omgevingswet"
    onderdelen := [
      "a. artikel 2.4",
      "b. artikel 2.12a, eerste lid",
      "c. artikel 2.13a, eerste lid",
      "d. artikel 2.15, tweede lid",
      "e. artikel 2.32, voor zover het betreft de weigering om een ontheffing te verlenen van een regel die is \
       gesteld over een besluit waartegen beroep kan worden ingesteld bij de Afdeling bestuursrechtspraak van \
       de Raad van State",
      "f. de artikelen 2.33 en 2.34, voor zover artikel 16.85 van de Omgevingswet niet van toepassing is",
      "g. afdeling 5.2",
      "h. een besluit ter uitvoering van een projectbesluit als bedoeld in afdeling 5.2",
      "i. een besluit ter uitvoering van een gemeentelijk project van publiek belang waarvoor toepassing is \
       gegeven aan artikel 5.55",
      "j. artikel 12.7",
      "k. artikel 12.18",
      "l. artikel 16.21",
      "m. artikel 16.72"] },
  { regeling := "Participatiewet", omschrijving := "artikel 76, eerste en tweede lid" },
  { regeling := "Provinciewet"
    onderdelen := [
      "a. artikel 83, tweede lid",
      "b. artikel 121, voor zover het beroep wordt ingesteld door gedeputeerde staten, onderscheidenlijk de \
       commissaris van de Koning",
      "c. artikel 122, voor zover het besluit betrekking heeft op de handhaving van het bepaalde bij of \
       krachtens de in artikel 20.3, eerste lid, van de Wet milieubeheer, bedoelde wetten of wettelijke \
       bepalingen",
      "d. artikel 261, eerste lid",
      "e. de artikelen 271a, vierde lid, en 274, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 121 van de Provinciewet, voor zover het beroep wordt ingesteld door provinciale staten, \
       gedeputeerde staten, onderscheidenlijk de commissaris van de Koning"] },
  { regeling := "Reconstructiewet concentratiegebieden"
    omschrijving := "voor zover het betreft een besluit tot vaststelling, wijziging of uitwerking van het \
                     reconstructieplan, alsmede een besluit dat is genomen met toepassing van de artikelen 40 \
                     tot en met 43" },
  { regeling := "Tijdelijke experimentenwet nieuwe stembiljetten", omschrijving := "de artikelen 5 tot en met 10" },
  { regeling := "Tijdelijke wet aanwijzing bèta-opleidingen", omschrijving := "artikel 2, eerste lid" },
  { regeling := "Tijdelijke wet Groningen"
    onderdelen := [
      "a. artikel 13i, tweede en zesde lid",
      "b. artikel 13j, eerste lid",
      "c. artikel 13k, eerste en derde lid"] },
  { regeling := "Uitvoeringsverordening (EU) 2018/2066 van de Commissie van 19 december 2018 inzake de \
                 monitoring en rapportage van de emissies van broeikasgassen overeenkomstig Richtlijn \
                 2003/87/EG van het Europees Parlement en de Raad (PbEU 2018, L 334)"
    omschrijving := "voor zover het besluiten betreft van de Nederlandse emissieautoriteit, genoemd in artikel \
                     2.1 van de Wet milieubeheer" },
  { regeling := "Uitvoeringsverordening (EU) 2018/2067 van de Commissie van 19 december 2018 inzake de \
                 verificatie van gegevens en de accreditatie van verificateurs krachtens Richtlijn 2003/87/EG \
                 van het Europees Parlement en de Raad (PbEU 2018, L 334)"
    omschrijving := "voor zover het besluiten betreft van de Nederlandse emissieautoriteit, genoemd in artikel \
                     2.1 van de Wet milieubeheer" },
  { regeling := "Uitvoeringsverordening (EU) 2019/1842 van de Commissie van 31 oktober 2019 tot vaststelling \
                 van bepalingen ter uitvoering van Richtlijn 2003/87/EG van het Europees Parlement en de Raad \
                 wat de verdere regelingen voor de aanpassingen van de kosteloze toewijzing van emissierechten \
                 als gevolg van veranderingen in het activiteitsniveau betreft (PbEU 2019, L 282)"
    omschrijving := "voor zover het besluiten betreft van de Nederlandse emissieautoriteit, genoemd in artikel \
                     2.1 van de Wet milieubeheer" },
  { regeling := "Verordening (EG) nr. 1013/2006 van het Europees Parlement en de Raad van 14 juni 2006 \
                 betreffende de overbrenging van afvalstoffen (PbEU 2006, L 190)" },
  { regeling := "Verordening (EU) nr. 601/2012 van de Commissie van 21 juni 2012 inzake de monitoring en \
                 rapportage van de emissies van broeikasgassen overeenkomstig Richtlijn 2003/87/EG van het \
                 Europees Parlement en de Raad (PbEU 2012, L181)"
    omschrijving := "voor zover het besluiten betreft van de Nederlandse emissieautoriteit, genoemd in artikel \
                     2.1 van de Wet milieubeheer" },
  { regeling := "Uitvoeringswet verordening Europees burgerinitiatief"
    omschrijving := "artikel 2, aanhef en onder c" },
  { regeling := "Vreemdelingenwet 2000", omschrijving := "de artikelen 43 en 45, vierde lid" },
  { regeling := "Waterschapswet"
    onderdelen := [
      "a. een besluit van Onze Minister van Infrastructuur en Milieu inzake de goedkeuring van een besluit als \
       bedoeld in artikel 5",
      "b. een besluit van het algemeen bestuur van een waterschap als bedoeld in artikel 31, derde lid",
      "c. een besluit van het algemeen bestuur van een waterschap als bedoeld in artikel 33, vierde lid",
      "d. artikel 21, eerste lid",
      "e. artikel 61, voor zover het besluit betrekking heeft op de handhaving van het bepaalde bij of \
       krachtens de in artikel 20.3, eerste lid, van de Wet milieubeheer, bedoelde wetten of wettelijke \
       bepalingen",
      "d. artikel 156, eerste lid"] },
  { regeling := "Wet aanvullende regels veiligheid wegtunnels"
    omschrijving := "artikel 8, eerste lid, voor zover het een vergunning betreft voor een tunnel die deel \
                     uitmaakt van een projectbesluit als bedoeld in afdeling 5.2 van de Omgevingswet" },
  { regeling := "Wet bescherming Antarctica" },
  { regeling := "Wet educatie en beroepsonderwijs"
    onderdelen := [
      "a. de artikelen 1.4.1, 1.4a.1, 1.6.1, 2.1.1, eerste lid, 2.1.2, eerste lid, onderdeel b, 2.1.3, tweede \
       lid, 2.2.3, eerste en derde lid, en 2.5.9",
      "b. de artikelen 6.1.3 tot en met 6.1.6, 6.2.1 tot en met 6.2.3, 6.2.3b, 6.3.1 tot en met 6.3.3, 6.4.4, \
       6a.1.2, 6a.1.3, 7.5.9, eerste lid, en 11.1"] },
  { regeling := "Wet financiering sociale verzekeringen", omschrijving := "artikel 91" },
  { regeling := "Wet gemeenschappelijke regelingen"
    onderdelen := [
      "a. artikel 25, achtste lid",
      "b. de artikelen 32b en 45a gelezen in samenhang met artikel 32b, voor zover het beroep wordt ingesteld \
       door het bestuur van het openbaar lichaam, het bestuur van de bedrijfsvoeringsorganisatie of het \
       gemeenschappelijk orgaan",
      "c. artikel 32c, voor zover het beroep wordt ingesteld door gedeputeerde staten",
      "d. de artikelen 36, eerste lid, 49 gelezen in samenhang met artikel 36, eerste lid, en 50h, eerste lid",
      "e. de artikelen 39c, vierde lid en 39e, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 32b voor zover het beroep wordt ingesteld door het bestuur van het openbaar lichaam, het \
       bestuur van de bedrijfsvoeringsorganisatie of het gemeenschappelijk orgaan, en indien overeenkomstige \
       toepassing is gegeven aan artikel 32c, voor zover het beroep wordt ingesteld door gedeputeerde staten, \
       en artikel 49 gelezen in samenhang met dit onderdeel",
      "f. de artikelen 99, eerste lid, 100, eerste lid, 103b, en 103c, eerste lid"] },
  { regeling := "Wet gewetensbezwaren militaire dienst"
    onderdelen := [
      "a. hoofdstuk II, met uitzondering van artikel 4, tweede lid",
      "b. de artikelen 15 en 16"] },
  { regeling := "Wet kwaliteit, klachten en geschillen zorg"
    omschrijving := "de artikelen 11c, eerste en derde lid, en 11d, eerste lid" },
  { regeling := "Wet langdurige zorg"
    omschrijving := "voor zover het betreft een besluit van Onze Minister van Volksgezondheid, Welzijn en \
                     Sport, met uitzondering van hoofdstuk 10, § 4" },
  { regeling := "Wet luchtvaart"
    omschrijving := "de artikelen 8.25, tweede lid, 8.25b, 8.25c, 8.43, eerste lid, 8.64, eerste lid, 8.70, \
                     eerste en zesde lid, 8.77, eerste lid, 8a.50a, 8a.54, 10.15, eerste lid, en 10.39, ook \
                     voor zover het besluit kan worden aangemerkt als algemeen verbindend voorschrift als \
                     bedoeld in artikel 8:3, eerste lid, van de Algemene wet bestuursrecht, maar met \
                     uitzondering van een besluit op grond van de artikelen 8.70, eerste lid, en 10.15, eerste \
                     lid, voor zover het betreft de luchthavens Lelystad, Rotterdam en Eindhoven." },
  { regeling := "Wet maatschappelijke ondersteuning 2015", omschrijving := "artikel 2.6.8" },
  { regeling := "Wet milieubeheer"
    omschrijving := "met inbegrip van een besluit dat betrekking heeft op handhaving, doch met uitzondering van"
    onderdelen := [
      "a. een besluit dat betrekking heeft op de handhaving van het bepaalde krachtens artikel 8.40",
      "b. artikel 15.50",
      "c. artikel 17.15, tweede lid, indien overeenkomstige toepassing is gegeven aan artikel 121 van de \
       Provinciewet, voor zover het beroep wordt ingesteld door het dagelijks bestuur of het algemeen bestuur \
       van een waterschap"] },
  { regeling := "Wet Naleving Europese regelgeving publieke entiteiten"
    omschrijving := "de artikelen 2, eerste lid, 3 en 5" },
  { regeling := "Wet op de expertisecentra"
    onderdelen := [
      "a. titel IV: de afdelingen 2 en 7, een goedkeuring van rechtswege daaronder begrepen",
      "b. de artikelen 118 en 168"] },
  { regeling := "Wet op het financieel toezicht", omschrijving := "de artikelen 6:1 en 6:2" },
  { regeling := "Wet op het hoger onderwijs en wetenschappelijk onderzoek"
    omschrijving := "de artikelen 2.9, derde lid, 5.8, eerste lid, 5.9, eerste en tweede lid, 5.16, eerste en \
                     derde lid, 5.17, 5.18, 5.19, eerste, tweede en derde lid, 5.20, eerste lid, 5.26, eerste \
                     lid, 5.27, eerste en tweede lid, 5.29, eerste lid, 6.5, 7.64, eerste lid, en 15.1, eerste \
                     lid" },
  { regeling := "Wet op het primair onderwijs"
    onderdelen := [
      "a. artikel 22, vijfde lid",
      "b. titel IV: de afdelingen 2 en 8, een goedkeuring van rechtswege daaronder begrepen",
      "c. de artikelen 120 en 189",
      "d. artikel 193, tweede lid, tweede volzin, voor zover het betreft een besluit op grond van bepalingen \
       die bij de algemene maatregel van bestuur ingevolge artikel 193, tweede lid, tweede volzin, van \
       overeenkomstige toepassing zijn verklaard, alsmede een besluit op grond van bepalingen van de algemene \
       maatregel van bestuur die daarmee overeenkomen"] },
  { regeling := "Wet structuur uitvoeringsorganisatie werk en inkomen", omschrijving := "artikel 9, vijfde lid" },
  { regeling := "Wet tijdelijke tolheffing Blankenburgverbinding en ViA15", omschrijving := "artikel 2, eerste lid" },
  { regeling := "Wet toelating zorginstellingen" },
  { regeling := "Wet voortgezet onderwijs 2020"
    onderdelen := [
      "a. de hoofdstukken 4 en 10",
      "b. de artikelen 2.95, 5.9 en 5.10"] },
  { regeling := "Wet windenergie op zee", omschrijving := "artikelen 3, eerste lid en 11, eerste lid" },
  { regeling := "Woningwet", omschrijving := "artikel 19, voor zover het betreft de intrekking van een toelating" },
  { regeling := "Zorgverzekeringswet"
    omschrijving := "voor zover het betreft een beschikking op grond van artikel 34a of een besluit van Onze \
                     Minister van Volksgezondheid, Welzijn en Sport of van het Zorginstituut Nederland met \
                     uitzondering van een beschikking jegens een persoon die behoort tot het personeel van het \
                     Zorginstituut Nederland" }]

/-- Bijlage 2, art. 3: beroep bij de Centrale Raad van Beroep. -/
@[artikel "3"]
def bijlage2_art3 : List Bijlagevermelding := [
  { regeling := ""
    omschrijving := "Een besluit waarbij de volgende ambtenaren, hun nagelaten betrekkingen of hun \
                     rechtverkrijgenden belanghebbende zijn"
    onderdelen := [
      "a. een rechterlijk ambtenaar als bedoeld in artikel 1, onderdeel b, van de Wet op de rechterlijke \
       organisatie als zodanig",
      "b. een lid van de Centrale Raad van Beroep of het College van Beroep voor het bedrijfsleven met \
       rechtspraak belast als zodanig",
      "c. een senior-gerechtsauditeur of gerechtsauditeur van de Centrale Raad van Beroep of het College van \
       Beroep voor het bedrijfsleven als zodanig",
      "d. een gewezen ambtenaar als bedoeld in onderdeel a, b of c als zodanig"] },
  { regeling := "Algemene pensioen- en uitkeringswet politieke ambtsdragers" },
  { regeling := "Garantiewet Burgerlijk Overheidspersoneel Indonesië"
    omschrijving := "voor zover het betreft een besluit op grond van de Algemene oorlogsongevallenregeling" },
  { regeling := "Liquidatiewet ongevallenwetten", omschrijving := "artikel 24, eerste lid" },
  { regeling := "Tijdelijke vergoedingsregeling psychotherapie na-oorlogse generatie" },
  { regeling := "Wet buitengewoon pensioen 1940–1945" },
  { regeling := "Wet buitengewoon pensioen Indisch verzet" },
  { regeling := "Wet buitengewoon pensioen zeelieden-oorlogsslachtoffers" },
  { regeling := "Wet uitkeringen burger-oorlogsslachtoffers 1940–1945" },
  { regeling := "Wet uitkeringen vervolgingsslachtoffers 1940–1945" }]

/-- Bijlage 2, art. 4: beroep bij het College van Beroep voor het bedrijfsleven. -/
@[artikel "4"]
def bijlage2_art4 : List Bijlagevermelding := [
  { regeling := ""
    omschrijving := "Een besluit van de Sociaal-Economische Raad of van de Kamer van Koophandel, genoemd in \
                     artikel 2 van de Wet op de Kamer van Koophandel, met uitzondering van"
    onderdelen := [
      "a. een besluit op grond van de Wet open overheid",
      "b. een besluit ten aanzien van een persoon met betrekking tot diens in artikel 3 van de Ambtenarenwet \
       2017 bedoelde hoedanigheid",
      "c. een besluit op grond van de Algemene verordening gegevensbescherming"] },
  { regeling := "Algemene douanewet", omschrijving := "een beschikking ter zake van landbouwrestituties" },
  { regeling := "Bankwet 1998"
    omschrijving := "artikel 12, vierde lid, voor zover het een schorsing of ontheffing van een directeur betreft" },
  { regeling := "Burgerlijk Wetboek, Boek 2"
    omschrijving := "voor zover het besluit is bekendgemaakt voor 1 juli 2011"
    onderdelen := [
      "a. artikel 64, derde lid, tweede volzin, voor zover het betreft een weigering om de in de eerste volzin \
       bedoelde termijn te verlengen",
      "b. de artikelen 68, tweede lid, en 125, tweede lid, voor zover het betreft een weigering van een \
       verklaring",
      "c. artikel 156, voor zover het betreft: 1. een weigering, wijziging of intrekking van een ontheffing 2. \
       een besluit tot verlening van de ontheffing voor zover daaraan voorschriften zijn verbonden dan wel \
       daarbij beperkingen zijn opgelegd",
      "d. artikel 175, derde lid, tweede volzin, voor zover het betreft een afwijzing van een verzoek",
      "e. de artikelen 179, tweede lid, en 235, tweede lid, voor zover het betreft een weigering van een \
       verklaring",
      "f. artikel 266, voor zover het betreft: 1. een besluit tot weigering, wijziging of intrekking van de \
       ontheffing 2. een besluit tot verlening van de ontheffing voor zover daaraan voorschriften zijn \
       verbonden dan wel daarbij beperkingen zijn opgelegd"] },
  { regeling := "Elektriciteitswet 1998"
    omschrijving := "met inbegrip van een besluit van de Autoriteit Consument en Markt, genomen op grond van \
                     de artikelen 36, 37, 41, 41c, 55, 56, tweede lid, en 57, derde en vierde lid, dat kan \
                     worden aangemerkt als algemeen verbindend voorschrift als bedoeld in artikel 8:3, eerste \
                     lid, van de Algemene wet bestuursrecht en met uitzondering van een besluit op grond van \
                     de artikelen 9b, vierde lid, 9c, derde lid, 9d, tweede en derde lid, 9e, vijfde lid, 9f, \
                     zesde lid, 20a, derde lid, 20b, derde lid, 20c, tweede en derde lid, 77h en 77i" },
  { regeling := "Gaswet"
    omschrijving := "met inbegrip van een besluit van de Autoriteit Consument en Markt, genomen op grond van \
                     de artikelen 12f, 12g, 23, 24, tweede lid, 25, derde en vierde lid, 81, 81c en 82, dat \
                     kan worden aangemerkt als algemeen verbindend voorschrift als bedoeld in artikel 8:3, \
                     eerste lid, van de Algemene wet bestuursrecht en met uitzondering van een besluit op \
                     grond van de artikelen 16, 39b, derde lid, 39c, derde lid, 39d, tweede en derde lid, 60ac \
                     en 60ad" },
  { regeling := "Gemeentewet"
    omschrijving := "artikel 125, voor zover het betreft een besluit dat betrekking heeft op de handhaving van \
                     het bepaalde bij of krachtens de Winkeltijdenwet" },
  { regeling := "Hamsterwet" },
  { regeling := "Implementatiewet registratie uiteindelijk belanghebbenden van trusts en soortgelijke \
                 juridische constructies"
    omschrijving := "met uitzondering van de artikelen 22 en 23" },
  { regeling := "Kaderwet EZK- en LNV-subsidies" },
  { regeling := "Landbouwkwaliteitswet" },
  { regeling := "Landbouwwet", omschrijving := "de artikelen 13, 15, 17 tot en met 22 en 26" },
  { regeling := "Loodsenwet", omschrijving := "de artikelen 21, derde lid, 27b, vierde lid, 27d, 27f, 27h en 27l" },
  { regeling := "Marktverordening voor het wegvervoer" },
  { regeling := "Meststoffenwet", omschrijving := "met uitzondering van artikel 51" },
  { regeling := "Metrologiewet" },
  { regeling := "Noodwet voedselvoorziening"
    omschrijving := "de artikelen 6 tot en met 10 en 29, behoudens in geval van toepassing van artikel 18" },
  { regeling := "Plantgezondheidswet", omschrijving := "met uitzondering van artikel 26" },
  { regeling := "Postwet 2009", omschrijving := "hoofdstuk 3A en artikel 58" },
  { regeling := "Prijzennoodwet" },
  { regeling := "Prijzenwet" },
  { regeling := "Scheepvaartverkeerswet"
    omschrijving := "de artikelen 14a, tweede lid, eerste volzin, en 15ba, eerste lid" },
  { regeling := "Spoorwegwet"
    omschrijving := "artikel 63, tweede lid, hoofdstuk 5, paragraaf 2, en artikel 71, tweede lid" },
  { regeling := "Telecommunicatiewet"
    omschrijving := "voor zover het betreft een besluit van de Autoriteit Consument en Markt, genomen op grond \
                     van"
    onderdelen := [
      "a. hoofdstuk 6, tenzij beroep kon worden ingesteld voor de inwerkingtreding van de Wet implementatie \
       Europees regelgevingskader voor de elektronische communicatiesector 2002",
      "b. de hoofdstukken 5a, 5c, 6a, 6b en 12",
      "c. hoofdstuk 15, met uitzondering van de artikelen 15.2, 15.2a en 15.4"] },
  { regeling := "Tijdelijke wet Nationaal Groeifonds" },
  { regeling := "Uitvoeringswet EU-zeehavenverordening"
    omschrijving := "artikel 7, voor zover het betreft een besluit van de Autoriteit Consument en Markt" },
  { regeling := "Uitvoeringswet verordening Europese coöperatieve vennootschap"
    omschrijving := "het verzet, bedoeld in de artikelen 6, eerste lid, en 9" },
  { regeling := "Uitvoeringswet verordening Europese vennootschap"
    omschrijving := "het verzet, bedoeld in de artikelen 5, eerste lid, en 7" },
  { regeling := "Verordening (EG) nr. 1435/2003 van de Raad van 22 juli 2003 betreffende het statuut voor een \
                 Europese Coöperatieve Vennootschap (SCE) (PbEU 2003, L 207)"
    omschrijving := "artikel 7, veertiende lid, tweede alinea" },
  { regeling := "Verordening (EG) nr. 2157/2001 van de Raad van 8 oktober 2001 betreffende het statuut van de \
                 Europese vennootschap (SE) (PbEG 2001, L 294)"
    omschrijving := "artikel 8, veertiende lid, tweede alinea" },
  { regeling := "Verordening (EU) nr. 806/2014 van het Europees parlement en de Raad van 15 juli 2014 tot \
                 vaststelling van eenvormige regels en een eenvormige procedure voor de afwikkeling van \
                 kredietinstellingen en bepaalde beleggingsondernemingen in het kader van een \
                 gemeenschappelijk afwikkelingsmechanisme en een gemeenschappelijk bankenafwikkelingsfonds en \
                 tot wijziging van Verordening (EU) nr. 1093/2010 van het Europees parlement en de Raad (PbEU \
                 2014, L 225)"
    omschrijving := "de artikelen 16, 18 en 21" },
  { regeling := "Verordening (EU) nr. 2017/1129 van het Europees Parlement en de Raad van 14 juni 2017 \
                 betreffende het prospectus dat moet worden gepubliceerd wanneer effecten aan het publiek \
                 worden aangeboden of tot de handel op een gereglementeerde markt worden toegelaten en tot \
                 intrekking van Richtlijn 2003/71/EG (PbEU 2017, L 168)"
    omschrijving := "de artikelen 20, eerste en vijfde lid, en 23, eerste lid" },
  { regeling := "Verordening (EU) 2021/23 van het Europees Parlement en de Raad van 16 december 2020 \
                 betreffende een kader voor het herstel en de afwikkeling van centrale tegenpartijen en tot \
                 wijziging van de Verordeningen (EU) nr. 1095/2010, (EU) nr. 648/2012, (EU) nr. 600/2014, (EU) \
                 nr. 806/2014 en (EU) 2015/2365, en de Richtlijnen 2002/47/EG, 2004/25/EG, 2007/36/EG, \
                 2014/59/EU en (EU) 2017/1132 (PbEU 2021, L 22)"
    omschrijving := "de artikelen 21 tot en met 58" },
  { regeling := "Waarborgwet 2019", omschrijving := "met uitzondering van artikel 38" },
  { regeling := "Warmtewet"
    omschrijving := "met inbegrip van een op grond van artikel 5, eerste lid, genomen besluit tot vaststelling \
                     van een maximumprijs, en met uitzondering van artikel 18" },
  { regeling := "Wedervergeldingswet zeescheepvaart"
    onderdelen := [
      "a. een verlening of weigering van een vergunning of een ontheffing",
      "b. een intrekking van een vergunning of een ontheffing krachtens artikel 7",
      "c. een oplegging van een heffing"] },
  { regeling := "Wet capaciteitsbeheersing binnenvaartvloot" },
  { regeling := "Wet dieren", omschrijving := "met uitzondering van een besluit op grond van artikel 8.7" },
  { regeling := "Wet geneesmiddelenprijzen"
    omschrijving := "met uitzondering van artikel 11 en met inbegrip van een besluit tot vaststelling van een \
                     maximumprijs" },
  { regeling := "Wet gewasbeschermingsmiddelen en biociden"
    omschrijving := "met uitzondering van de artikelen 90 en 108" },
  { regeling := "Wet uitvoering EU-handelingen energie-efficiëntie"
    omschrijving := "met uitzondering van de artikelen 21 en 22" },
  { regeling := "Wet inkomstenbelasting 2001"
    onderdelen := [
      "a. de artikelen 3.37, eerste lid, en 3.42, eerste lid, voor zover het betreft een besluit van Onze \
       Minister van Economische Zaken en Klimaat, en",
      "b. artikel 3.52a, eerste, tweede en elfde lid, voor zover het betreft een besluit van Onze Minister van \
       Economische Zaken en Klimaat, met uitzondering van een boetebesluit als bedoeld in het elfde lid en een \
       daarmee samenhangende correctie-RDA-beschikking als bedoeld in het tweede lid"] },
  { regeling := "Wet langdurige zorg", omschrijving := "artikel 11.4.1 en artikel 11.4.2" },
  { regeling := "Wet luchtvaart"
    omschrijving := "de artikelen 8.25ea, vierde lid, 8.25f, tweede, vierde en vijfde lid, 8.25g, eerste lid, \
                     8.40f, vierde lid, en 8.40g, tweede, vierde en vijfde lid" },
  { regeling := "Wet marktordening gezondheidszorg"
    omschrijving := "met uitzondering van beschikkingen van de Nederlandse Zorgautoriteit als bedoeld in \
                     paragraaf 4 van hoofdstuk 6" },
  { regeling := "Wet medewerking verdedigingsvoorbereiding" },
  { regeling := "Wet nationaliteit zeeschepen in rompbevrachting" },
  { regeling := "Wet op de architectentitel"
    omschrijving := "met inbegrip van een besluit inzake een aanwijzing als bedoeld in de artikelen 9, eerste \
                     lid, onderdeel j, 10, eerste lid, onderdeel f, 11, eerste lid, onderdeel f, en 12, eerste \
                     lid, onderdeel f, dat kan worden aangemerkt als algemeen verbindend voorschrift als \
                     bedoeld in artikel 8:3, eerste lid, van de Algemene wet bestuursrecht, tenzij het betreft \
                     een besluit als bedoeld in artikel 8:4, derde lid, onderdeel b, van de Algemene wet \
                     bestuursrecht" },
  { regeling := "Wet op het accountantsberoep" },
  { regeling := "Wet op het financieel toezicht"
    onderdelen := [
      "a. artikel 1:26, eerste en tweede lid, de afdelingen 3A.1.3, 3A.1.4, 3A.1.5, 3A.2.3 en 3A.2.4 en de \
       artikelen 5:77, eerste lid, en 5:81, derde lid",
      "b. een besluit terzake van het ingevolge artikel 5:76, tweede lid, of 5:80b, vijfde lid, bepaalde, met \
       uitzondering van een besluit tot het opleggen van een bestuurlijke boete als bedoeld in artikel 1:80"] },
  { regeling := "Wet personenvervoer 2000"
    omschrijving := "met uitzondering van de artikelen 56, eerste lid, 59, eerste lid, 94, eerste lid, en 96, \
                     eerste lid" },
  { regeling := "Wet terugvordering staatssteun", omschrijving := "artikel 3" },
  { regeling := "Wet uitvoering Internationaal Energieprogramma" },
  { regeling := "Wet verbod pelsdierhouderij" },
  { regeling := "Wet van 22 juni 1994 tot wijziging van het Burgerlijk Wetboek, het Wetboek van Burgerlijke \
                 Rechtsvordering, het Wetboek van Koophandel en de Wet nationaliteit zeeschepen in \
                 rompbevrachting (wijziging voorwaarden nationaliteitsverlening en registratie zeeschepen) \
                 (Stb. 1994, 507)"
    omschrijving := "een verklaring als bedoeld in artikel V, eerste lid" },
  { regeling := "Wet vermindering afdracht loonbelasting en premie voor de volksverzekeringen"
    omschrijving := "een besluit genomen door een van de in artikel 30, eerste lid, genoemde bestuursorganen, \
                     tenzij toepassing of mede toepassing is gegeven aan artikel 26" },
  { regeling := "Wet vervoer over zee" },
  { regeling := "Wet voorraadvorming aardolieproducten 2012"
    omschrijving := "met uitzondering van artikel 26 en met inbegrip van een besluit van Onze Minister van \
                     Economische Zaken en Klimaat dat is genomen op grond van een bilateraal akkoord en \
                     betrekking heeft op het niet in Nederland aanhouden van een wettelijke voorraad" },
  { regeling := "Wet wegvervoer goederen" },
  { regeling := "Wet windenergie op zee", omschrijving := "artikelen 15, vierde lid, 16, 17, 21, tweede lid, en 25" },
  { regeling := "Wetboek van Koophandel", omschrijving := "artikel 311a" },
  { regeling := "Winkeltijdenwet" },
  { regeling := "Zaaizaad- en plantgoedwet 2005" },
  { regeling := "Zorgverzekeringswet", omschrijving := "artikel 122a" }]

/-- Bijlage 2, art. 5: beroep bij een gerechtshof. -/
@[artikel "5"]
def bijlage2_art5 : List Bijlagevermelding := [
  { regeling := "Wet financiering sociale verzekeringen"
    omschrijving := "een uitspraak op bezwaar als bedoeld in de artikelen 95 en 97" }]

/-- Bijlage 2, art. 6: beroep bij de rechtbank Den Haag. -/
@[artikel "6"]
def bijlage2_art6 : List Bijlagevermelding := [
  { regeling := "Besluit van 20 juni 1984, houdende vaststelling van een algemene maatregel van bestuur \
                 regelende de vergoeding van motorrijtuigenbelasting voor oorlogsgetroffenen (Stb. 1984, 364)" },
  { regeling := "Garantiewet Burgerlijk Overheidspersoneel Indonesië"
    omschrijving := "met uitzondering van een besluit op grond van de Algemene oorlogsongevallenregeling" },
  { regeling := "Garantiewet militairen K.N.I.L." },
  { regeling := "Garantiewet Surinaamse pensioenen" },
  { regeling := "Wet ambtenaren defensie" },
  { regeling := "de reglementen van de Stichting Maror-gelden Overheid, de Stichting Joods Humanitair Fonds, \
                 de Stichting Rechtsherstel Sinti en Roma en de Stichting Het Gebaar" },
  { regeling := "Samenloopregeling Indonesische pensioenen 1960" },
  { regeling := "Toeslagregeling pensioenen Suriname en Nederlandse Antillen" },
  { regeling := "Toeslagwet Indonesische pensioenen 1956" },
  { regeling := "Uitkeringswet gewezen militairen" },
  { regeling := "Uitkeringswet tegemoetkoming twee tot vijfjarige diensttijd veteranen" },
  { regeling := "Vreemdelingenwet 2000"
    omschrijving := "met uitzondering van de artikelen 43 en 45, vierde lid, en met dien verstande dat de \
                     rechtbank Den Haag het beroep kan behandelen in alle zittingsplaatsen van alle \
                     rechtbanken, bedoeld in artikel 21b, eerste en tweede lid, van de Wet op de rechterlijke \
                     organisatie" },
  { regeling := "Wet arbeid vreemdelingen"
    omschrijving := "met uitzondering van een besluit tot het opleggen van een bestuurlijke boete, en met dien \
                     verstande dat de rechtbank Den Haag beroepen tegen besluiten als bedoeld in die wet kan \
                     behandelen in alle zittingsplaatsen van alle rechtbanken, bedoeld in artikel 21b, eerste \
                     en tweede lid, van de Wet op de rechterlijke organisatie" },
  { regeling := "Wet arbeidsongeschiktheidsvoorziening militairen" },
  { regeling := "Wet bescherming oorspronkelijke topografieën van halfgeleiderprodukten"
    omschrijving := "voor zover het betreft een besluit van het bureau, bedoeld in artikel 1, omtrent de \
                     inschrijving van een depot op grond van die wet" },
  { regeling := "Wet Centraal Orgaan opvang asielzoekers"
    omschrijving := "de in artikel 5, eerste en tweede lid, bedoelde besluiten en handelingen, met dien \
                     verstande dat de rechtbank Den Haag de beroepen kan behandelen in alle zittingsplaatsen \
                     van alle rechtbanken, bedoeld in artikel 21b, eerste en tweede lid, van de Wet op de \
                     rechterlijke organisatie" },
  { regeling := "Wet financiële voorzieningen privatisering ABP" },
  { regeling := "Wet milieubeheer"
    omschrijving := "de artikelen 18.16a, eerste, tweede of vijfde lid, 18.16b, eerste lid, 18.16c, eerste \
                     lid, en 18.16s, eerste lid" },
  { regeling := "Wet op de inlichtingen- en veiligheidsdiensten 2017", omschrijving := "hoofdstuk 5" },
  { regeling := "Wet pensioenvoorzieningen K.N.I.L." },
  { regeling := "Wet rechtspositionele voorzieningen rampbestrijders" },
  { regeling := "Wet van 16 juli 2001 tot het stellen van nadere regels in verband met de introductie van een \
                 toeslagregeling ter compensatie van het gemis aan overhevelingstoeslag per 1 januari 2001 ten \
                 aanzien van de Toeslagwet Indonesische pensioenen 1956 en enkele andere overzeese \
                 pensioenwetten alsmede het actualiseren van die wetten in verband met de inwerkingtreding van \
                 de Algemene nabestaandenwet (Stb. 2001, 377)" },
  { regeling := "Wet van 21 december 1951, houdende een onderstandsregeling ingevolge artikel 2 Garantiewet \
                 Burgerlijk Overheidspersoneel Indonesië (Stb. 1951, 592)" }]

/-- Bijlage 2, art. 7: beroep bij de rechtbank Rotterdam. -/
@[artikel "7"]
def bijlage2_art7 : List Bijlagevermelding := [
  { regeling := "Aanbestedingswet 2012", omschrijving := "artikel 4.21" },
  { regeling := "Aanbestedingswet op defensie- en veiligheidsgebied", omschrijving := "artikel 3.8" },
  { regeling := "Bankwet 1998", omschrijving := "artikel 9c, eerste en tweede lid" },
  { regeling := "Burgerlijk Wetboek"
    onderdelen := [
      "a. Boek 2: de artikelen 63d, tweede lid, 156 en 266",
      "b. Boek 8: titel 6, afdeling 5"] },
  { regeling := "Drinkwaterwet"
    omschrijving := "artikel 50, derde lid, in samenhang met artikel 70a van de Mededingingswet" },
  { regeling := "Elektriciteitswet 1998", omschrijving := "de artikelen 77h en 77i" },
  { regeling := "Gaswet", omschrijving := "de artikelen 16, 60ac en 60ad" },
  { regeling := "Handelsregisterwet 2007", omschrijving := "de artikelen 47a en 47b" },
  { regeling := "Implementatiewet registratie uiteindelijk belanghebbenden van trusts en soortgelijke \
                 juridische constructies"
    omschrijving := "de artikelen 22 en 23" },
  { regeling := "Instellingswet Autoriteit Consument en Markt" },
  { regeling := "Invoerings- en aanpassingswet Pensioenwet" },
  { regeling := "Loodsenwet"
    omschrijving := "met uitzondering van de artikelen 21, derde lid, 27b, vierde lid, 27d, 27f, 27h en 27l" },
  { regeling := "Mededingingswet" },
  { regeling := "Muntwet 2002", omschrijving := "artikel 11, eerste en tweede lid" },
  { regeling := "Pensioenwet" },
  { regeling := "Postwet 2009", omschrijving := "met uitzondering van hoofdstuk 3A en artikel 58" },
  { regeling := "Sanctiewet 1977", omschrijving := "de artikelen 10ba tot en met 10d" },
  { regeling := "Spoorwegwet"
    omschrijving := "met uitzondering van de artikelen 19 en hoofdstuk 5, paragraaf 2, en artikel 71, tweede lid" },
  { regeling := "Tabaks- en rookwarenwet" },
  { regeling := "Telecommunicatiewet"
    omschrijving := "met inbegrip van de verordeningen genoemd in artikel 18.2a, met uitzondering van"
    onderdelen := [
      "a. de artikelen 3.5, 3.5a, 3.5b, 3.22, 15.2, derde lid, 15.4, vierde lid, en 18.9, eerste en tweede lid",
      "b. alsmede, voor zover het betreft een besluit van de Autoriteit Consument en Markt: 1. hoofdstuk 6, \
       tenzij beroep kon worden ingesteld voor de inwerkingtreding van de Wet implementatie Europees \
       regelgevingskader voor de elektronische communicatiesector 2002 2. de hoofdstukken 5a, 5c, 6a, 6b en 12 \
       3. hoofdstuk 15, met uitzondering van de artikelen 15.2, 15.2a en 15.4."] },
  { regeling := "Uitvoeringswet cyberbeveiligingsverordening" },
  { regeling := "Uitvoeringswet EU-zeehavenverordening", omschrijving := "artikel 9, eerste lid" },
  { regeling := "Verordening (EU) nr. 806/2014 van het Europees parlement en de Raad van 15 juli 2014 tot \
                 vaststelling van eenvormige regels en een eenvormige procedure voor de afwikkeling van \
                 kredietinstellingen en bepaalde beleggingsondernemingen in het kader van een \
                 gemeenschappelijk afwikkelingsmechanisme en een gemeenschappelijk bankenafwikkelingsfonds en \
                 tot wijziging van Verordening (EU) nr. 1093/2010 van het Europees parlement en de Raad (PbEU \
                 2014, L 225)"
    omschrijving := "met uitzondering van de artikelen 16, 18 en 21" },
  { regeling := "Verordening (EU) 2021/23 van het Europees Parlement en de Raad van 16 december 2020 \
                 betreffende een kader voor het herstel en de afwikkeling van centrale tegenpartijen en tot \
                 wijziging van de Verordeningen (EU) nr. 1095/2010, (EU) nr. 648/2012, (EU) nr. 600/2014, (EU) \
                 nr. 806/2014 en (EU) 2015/2365, en de Richtlijnen 2002/47/EG, 2004/25/EG, 2007/36/EG, \
                 2014/59/EU en (EU) 2017/1132 (PbEU 2021, L 22)"
    omschrijving := "met uitzondering van de artikelen 21 tot en met 58" },
  { regeling := "Warenwet" },
  { regeling := "Warmtewet", omschrijving := "artikel 18" },
  { regeling := "Wet bekostiging financieel toezicht" },
  { regeling := "Wet bestrijding maritieme ongevallen" },
  { regeling := "Wet bestrijding ongevallen Noordzee"
    omschrijving := "voor zover het betreft een beschikking van Onze Minister, genomen op een verzoek om een \
                     tegemoetkoming als bedoeld in artikel 13, eerste lid" },
  { regeling := "Wet beveiliging netwerk- en informatiesystemen"
    omschrijving := "voor zover het een besluit betreft dat betrekking heeft op een aanbieder van een \
                     essentiële dienst in de sectoren energie, digitale infrastructuur, bankwezen, \
                     infrastructuur voor de financiële markt, gezondheidszorg en spoor of op een \
                     digitaledienstverlener" },
  { regeling := "Wet dieren", omschrijving := "artikel 8.7" },
  { regeling := "Wet financiële betrekkingen buitenland 1994" },
  { regeling := "Wet geneesmiddelenprijzen", omschrijving := "artikel 11" },
  { regeling := "Wet gewasbeschermingsmiddelen en biociden", omschrijving := "artikel 90" },
  { regeling := "Wet handhaving consumentenbescherming" },
  { regeling := "Wet uitvoering EU-handelingen energie-efficiëntie", omschrijving := "de artikelen 21 en 22" },
  { regeling := "Wet informatie-uitwisseling bovengrondse en ondergrondse netten en netwerken" },
  { regeling := "Wet inkomstenbelasting 2001"
    omschrijving := "een boetebesluit als bedoeld in artikel 3.52a, elfde lid, en een daarmee samenhangende \
                     correctie-RDA-beschikking als bedoeld in het tweede lid van dit artikel" },
  { regeling := "Wet inzake de geldtransactiekantoren"
    omschrijving := "voor zover die wet nog van toepassing is op grond van artikel IX van de Wijzigingswet \
                     financiële markten 2012" },
  { regeling := "Wet lokaal spoor", omschrijving := "met uitzondering van artikel 12" },
  { regeling := "Wet luchtvaart", omschrijving := "artikel 11.24" },
  { regeling := "Wet marktordening gezondheidszorg"
    omschrijving := "voor zover het betreft beschikkingen van de Nederlandse Zorgautoriteit als bedoeld in \
                     paragraaf 4 van hoofdstuk 6" },
  { regeling := "Wet oneerlijke handelspraktijken landbouw- en voedselvoorzieningsketen"
    omschrijving := "artikel 9" },
  { regeling := "Wet op de inlichtingen- en veiligheidsdiensten 2017", omschrijving := "artikel 53, zevende lid" },
  { regeling := "Wet op het financieel toezicht"
    omschrijving := "met uitzondering van"
    onderdelen := [
      "a. de afdelingen 3A.1.3, 3A.1.4, 3A.1.5, 3A.2.3 en 3A.2.4",
      "b. de artikelen 5:77, eerste lid, en 5:81, derde lid",
      "c. een besluit terzake van het ingevolge artikel 5:76, tweede lid, of 5:80b, vijfde lid, bepaalde, met \
       uitzondering van een besluit tot het opleggen van een bestuurlijke boete als bedoeld in artikel 1:80",
      "d. de artikelen 6:1 en 6:2"] },
  { regeling := "Wet personenvervoer 2000"
    omschrijving := "de artikelen 56, eerste lid, 59, eerste lid, 94, eerste lid, en 96, eerste lid" },
  { regeling := "Wet privatisering APB"
    omschrijving := "voor zover het de overeenkomstige toepassing van de Wet verplichte deelneming in een \
                     bedrijfstakpensioenfonds 2000 betreft op grond van artikel 21, vierde lid" },
  { regeling := "Wet schadefonds olietankschepen" },
  { regeling := "Wet ter voorkoming van witwassen en financieren van terrorisme" },
  { regeling := "Wet toezicht accountantsorganisaties" },
  { regeling := "Wet toezicht financiële verslaggeving" },
  { regeling := "Wet toezicht trustkantoren 2018" },
  { regeling := "Wet van 12 juli 2012 tot wijziging van de Elektriciteitswet 1998 en van de Gaswet \
                 (implementatie van richtlijnen en verordeningen op het gebied van elektriciteit en gas) (Stb. \
                 2012, 334)"
    omschrijving := "artikel XX" },
  { regeling := "Wet van 23 november 2006 tot wijziging van de Elektriciteitswet 1998 en van de Gaswet in \
                 verband met nadere regels omtrent een onafhankelijk netbeheer ( Stb. 2006, 614 )" },
  { regeling := "Wet veiligheidstoets investeringen, fusies en overnames" },
  { regeling := "Wet vermindering afdracht loonbelasting en premie voor de volksverzekeringen"
    omschrijving := "een besluit genomen door een van de in artikel 30, eerste lid, genoemde bestuursorganen, \
                     waarin toepassing of mede toepassing is gegeven aan artikel 26" },
  { regeling := "Wet verplichte beroepspensioenregeling" },
  { regeling := "Wet verplichte deelneming in een bedrijfstakpensioenfonds 2000" }]

/-- Bijlage 2, art. 9: hoger beroep bij de Centrale Raad van Beroep. -/
@[artikel "9"]
def bijlage2_art9 : List Bijlagevermelding := [
  { regeling := ""
    omschrijving := "De volgende besluiten"
    onderdelen := [
      "a. een besluit over een gehandicaptenparkeerkaart als bedoeld in hoofdstuk IV van het Besluit \
       administratieve bepalingen inzake het wegverkeer",
      "b. een op grond van een gemeentelijke verordening of gemeenschappelijke regeling genomen besluit over \
       een gehandicaptenparkeerkaart",
      "c. een besluit over een gehandicaptenparkeerplaats voor een bepaald voertuig"] },
  { regeling := "Algemene Kinderbijslagwet" },
  { regeling := "Algemene nabestaandenwet" },
  { regeling := "Algemene Ouderdomswet" },
  { regeling := "Besluit bovenwettelijke werkloosheidsregeling voor onderwijspersoneel primair onderwijs"
    omschrijving := "voor zover het betreft een besluit van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Besluit Werkloosheid onderwijs- en onderzoekpersoneel"
    omschrijving := "voor zover het betreft een besluit van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Besluit ziekte en arbeidsongeschiktheid voor onderwijspersoneel primair onderwijs"
    omschrijving := "voor zover het betreft een besluit van Onze Minister van Onderwijs, Cultuur en Wetenschap" },
  { regeling := "Burgerlijk Wetboek", omschrijving := "Boek 7, artikel 673e" },
  { regeling := "Kaderwet SZW-subsidies"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur of een ministeriële regeling op \
                     grond van artikel 9" },
  { regeling := "Liquidatiewet Ongevallenwetten", omschrijving := "met uitzondering van artikel 24, eerste lid" },
  { regeling := "Participatiewet"
    omschrijving := "met uitzondering van de artikelen 52, 76, eerste en tweede lid, en 81 en paragraaf 6.5" },
  { regeling := "Tijdelijke wet beperking inkomensgevolgen arbeidsongeschiktheidscriteria" },
  { regeling := "Tijdelijke wet pilot loondispensatie" },
  { regeling := "Toeslagenwet" },
  { regeling := "Werkloosheidswet" },
  { regeling := "Wet arbeid en zorg", omschrijving := "hoofdstuk 3, afdeling 2, en de artikelen 4:2b en 6:3" },
  { regeling := "Wet arbeidsongeschiktheidsvoorziening jonggehandicapten" },
  { regeling := "Wet arbeidsongeschiktheidsvoorziening militairen" },
  { regeling := "Wet arbeidsongeschiktheidsverzekering zelfstandigen" },
  { regeling := "Wet financiering sociale verzekeringen"
    omschrijving := "voor zover het betreft een besluit van de Sociale verzekeringsbank of het \
                     Uitvoeringsinstituut werknemersverzekeringen" },
  { regeling := "Wet hersteloperatie toeslagen"
    omschrijving := "Artikelen 3.6, 3.7, 3.8, 3.10 met uitzondering van kwijtschelding die ziet op vorderingen \
                     die verband houden met de inning van de eigen bijdrage als bedoeld in artikel 2.1.4b van \
                     de Wet maatschappelijke ondersteuning 2015 en artikel 3.11" },
  { regeling := "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte gewezen zelfstandigen" },
  { regeling := "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte werkloze werknemers" },
  { regeling := "Wet inkomensvoorziening oudere werklozen" },
  { regeling := "Wet Invoering en financiering Wet werk en inkomen naar arbeidsvermogen"
    omschrijving := "een besluit van het Uitvoeringsinstituut werknemersverzekeringen op grond van artikel 2.3" },
  { regeling := "Wet langdurige zorg"
    omschrijving := "met uitzondering van"
    onderdelen := [
      "a. besluiten van Onze Minister van Volksgezondheid, Welzijn en Sport",
      "b. besluiten van een met het toezicht belaste ambtenaar, en",
      "c. een beschikking op grond van artikel 11.4.1 of 11.4.2"] },
  { regeling := "Wet maatschappelijke ondersteuning 2015", omschrijving := "artikel 3a.1.1" },
  { regeling := "Wet milieubeheer", omschrijving := "artikel 15.50" },
  { regeling := "Wet op de arbeidsongeschiktheidsverzekering" },
  { regeling := "Wet overheidspersoneel onder de werknemersverzekeringen" },
  { regeling := "Wet overige OCW-subsidies", omschrijving := "artikel 19a" },
  { regeling := "Wet sociale werkvoorziening" },
  { regeling := "Wet structuur uitvoeringsorganisatie werk en inkomen"
    omschrijving := "met uitzondering van artikel 9, vijfde lid" },
  { regeling := "Wet terugdringing beroep op de arbeidsongeschiktheidsregelingen" },
  { regeling := "Wet werk en inkomen naar arbeidsvermogen" },
  { regeling := "Ziektewet" },
  { regeling := "Zorgverzekeringswet"
    omschrijving := "de artikelen 9b, 9c, 18f, 18g, 69 en 70, behalve voor zover op grond van artikel 18f, \
                     eerste lid, in samenhang met artikel 18d of 18e, een besluit is genomen over de \
                     verschuldigdheid van de bestuursrechtelijke premie of de hoogte daarvan" }]

/-- Bijlage 2, art. 10: eveneens hoger beroep bij de Centrale Raad van Beroep. -/
@[artikel "10"]
def bijlage2_art10 : List Bijlagevermelding := [
  { regeling := "Algemene wet bestuursrecht"
    omschrijving := "artikel 4:126, voor zover het besluit betrekking heeft op schade, veroorzaakt door een \
                     besluit op grond van een ander voorschrift, genoemd in artikel 9 of 10 van deze \
                     Bevoegdheidsregeling bestuursrechtspraak, of door een handeling ter uitvoering van een \
                     zodanig besluit" },
  { regeling := ""
    omschrijving := "Een besluit waarbij een persoon met betrekking tot diens in artikel 3 van de \
                     Ambtenarenwet 2017 bedoelde hoedanigheid, zijn nagelaten betrekkingen of zijn \
                     rechtverkrijgenden belanghebbende zijn." },
  { regeling := "Besluit van 20 juni 1984, houdende vaststelling van een algemene maatregel van bestuur \
                 regelende de vergoeding van motorrijtuigenbelasting voor oorlogsgetroffenen (Stb. 1984, 364)" },
  { regeling := "Garantiewet Burgerlijk Overheidspersoneel Indonesië"
    omschrijving := "met uitzondering van een besluit op grond van de Algemene oorlogsongevallenregeling" },
  { regeling := "Garantiewet militairen K.N.I.L." },
  { regeling := "Garantiewet Surinaamse pensioenen" },
  { regeling := "Jeugdwet", omschrijving := "artikel 2.3 en paragraaf 8.1" },
  { regeling := "Noodwet Arbeidsvoorziening" },
  { regeling := "Noodwet Geneeskundigen" },
  { regeling := "de reglementen van de Stichting Maror-gelden Overheid, de Stichting Joods Humanitair Fonds, \
                 de Stichting Rechtsherstel Sinti en Roma en de Stichting Het Gebaar" },
  { regeling := "Samenloopregeling Indonesische pensioenen 1960" },
  { regeling := "Toeslagregeling pensioenen Suriname en Nederlandse Antillen" },
  { regeling := "Toeslagwet Indonesische pensioenen 1956" },
  { regeling := "Uitkeringswet gewezen militairen" },
  { regeling := "Uitkeringswet tegemoetkoming twee tot vijfjarige diensttijd veteranen" },
  { regeling := "Wet allocatie arbeidskrachten door intermediairs"
    omschrijving := "met uitzondering van artikel 15b en hoofdstuk 5" },
  { regeling := "Wet educatie en beroepsonderwijs"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in de artikelen \
                     4.1.2 en 4.3.2, voor zover het besluiten van Onze Minister van Onderwijs, Cultuur en \
                     Wetenschap betreft" },
  { regeling := "Wet financiële voorzieningen privatisering ABP" },
  { regeling := "Wet hersteloperatie toeslagen"
    omschrijving := "Artikel 3.10 voor zover kwijtschelding ziet op vorderingen die verband houden met de \
                     inning van de eigen bijdrage als bedoeld in artikel 2.1.4b van de Wet maatschappelijke \
                     ondersteuning 2015 en artikel 3.12 voor zover kwijtschelding betrekking heeft op \
                     vorderingen die verband houden met de uitvoering van de Wet maatschappelijke \
                     ondersteuning 2015" },
  { regeling := "Wet maatschappelijke ondersteuning 2015"
    omschrijving := "met uitzondering van de artikelen 2.6.8 en 3a.1.1" },
  { regeling := "Wet op de expertisecentra"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in de artikelen 33, \
                     tweede lid, en 55, voor zover het besluiten van Onze Minister van Onderwijs, Cultuur en \
                     Wetenschap betreft" },
  { regeling := "Wet op de Nederlandse organisatie voor Wetenschappelijk Onderzoek"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in artikel 14, voor \
                     zover het besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap betreft" },
  { regeling := "Wet op het hoger onderwijs en wetenschappelijk onderzoek"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in artikel 4.5, \
                     voor zover het besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap betreft" },
  { regeling := "Wet op het primair onderwijs"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in de artikelen 33, \
                     tweede lid, en 52, voor zover het besluiten van Onze Minister van Onderwijs, Cultuur en \
                     Wetenschap betreft" },
  { regeling := "Wet pensioenvoorzieningen K.N.I.L." },
  { regeling := "Wet privatisering ABP" },
  { regeling := "Wet rechtspositionele voorzieningen rampbestrijders" },
  { regeling := "Wet studiefinanciering 2000" },
  { regeling := "Wet tegemoetkoming onderwijsbijdrage en schoolkosten" },
  { regeling := "Wet van 21 december 1951, houdende een onderstandsregeling ingevolge artikel 2 Garantiewet \
                 Burgerlijk Overheidspersoneel Indonesië (Stb. 1951, 592)" },
  { regeling := "Wet van 25 mei 1962, houdende instelling van een Bijstandkorps van burgerlijke \
                 rijksambtenaren, dat bestemd is voor dienst in Nederlands-Nieuw-Guinea (Stb. 1962, 196)" },
  { regeling := "Wet van 16 juli 2001 tot het stellen van nadere regels in verband met de introductie van een \
                 toeslagregeling ter compensatie van het gemis aan overhevelingstoeslag per 1 januari 2001 ten \
                 aanzien van de Toeslagwet Indonesische pensioenen 1956 en enkele andere overzeese \
                 pensioenwetten alsmede het actualiseren van die wetten in verband met de inwerkingtreding van \
                 de Algemene nabestaandenwet (Stb. 2001, 377)" },
  { regeling := "Wet verevening pensioenrechten bij scheiding" },
  { regeling := "Wet voortgezet onderwijs 2020"
    omschrijving := "voor zover het betreft een algemene maatregel van bestuur als bedoeld in artikel 7.34, \
                     voor zover het besluiten van Onze Minister van Onderwijs, Cultuur en Wetenschap betreft" }]

/-- Bijlage 2, art. 11: hoger beroep bij het College van Beroep voor het bedrijfsleven. -/
@[artikel "11"]
def bijlage2_art11 : List Bijlagevermelding := [
  { regeling := "Aanbestedingswet 2012", omschrijving := "artikel 4.21" },
  { regeling := "Aanbestedingswet op defensie- en veiligheidsgebied", omschrijving := "artikel 3.8" },
  { regeling := "Algemene wet bestuursrecht"
    omschrijving := "artikel 4:126, voor zover het besluit betrekking heeft op schade, veroorzaakt door een \
                     besluit op grond van een ander voorschrift, genoemd in artikel 11 van deze \
                     Bevoegdheidsregeling bestuursrechtspraak, of door een handeling ter uitvoering van een \
                     zodanig besluit" },
  { regeling := "Bankwet 1998", omschrijving := "artikel 9c, eerste en tweede lid" },
  { regeling := "Burgerlijk Wetboek", omschrijving := "de artikelen 63d, tweede lid, 156 en 266 van Boek 2" },
  { regeling := "Drinkwaterwet"
    omschrijving := "artikel 50, derde lid, in samenhang met artikel 70a van de Mededingingswet" },
  { regeling := "Elektriciteitswet 1998", omschrijving := "de artikelen 77h en 77i" },
  { regeling := "Gaswet", omschrijving := "de artikelen 16, 60ac en 60ad" },
  { regeling := "Handelsregisterwet 2007", omschrijving := "de artikelen 47a en 47b" },
  { regeling := "Implementatiewet registratie uiteindelijk belanghebbenden van trusts en soortgelijke \
                 juridische constructies"
    omschrijving := "de artikelen 22 en 23" },
  { regeling := "Instellingswet Autoriteit Consument en Markt" },
  { regeling := "Invoerings- en aanpassingswet Pensioenwet" },
  { regeling := "Loodsenwet"
    omschrijving := "met uitzondering van de artikelen 21, derde lid, 27b, vierde lid, 27d, 27f, 27h en 27l" },
  { regeling := "Mededingingswet" },
  { regeling := "Meststoffenwet", omschrijving := "artikel 51" },
  { regeling := "Muntwet 2002", omschrijving := "artikel 11, eerste en tweede lid" },
  { regeling := "Overgangswet elektriciteitsproductiesector" },
  { regeling := "Pensioenwet" },
  { regeling := "Plantgezondheidswet", omschrijving := "artikel 26" },
  { regeling := "Postwet 2009", omschrijving := "met uitzondering van hoofdstuk 3A en artikel 58" },
  { regeling := "Sanctiewet 1977", omschrijving := "de artikelen 10ba tot en met 10d" },
  { regeling := "Spoorwegwet"
    omschrijving := "met uitzondering van de artikelen 19, 21 en hoofdstuk 5, paragraaf 2, en artikel 71, \
                     tweede lid" },
  { regeling := "Tabaks- en rookwarenwet" },
  { regeling := "Telecommunicatiewet"
    omschrijving := "met inbegrip van de verordeningen genoemd in artikel 18.2a, met uitzondering van"
    onderdelen := [
      "a. de artikelen 3.5, 3.5a, 3.5b, 3.22, 15.2, derde lid, 15.4, vierde lid, en 18.9, eerste en tweede lid",
      "b. alsmede, voor zover het betreft een besluit van de Autoriteit Consument en Markt: 1. hoofdstuk 6, \
       tenzij beroep kon worden ingesteld voor de inwerkingtreding van de Wet implementatie Europees \
       regelgevingskader voor de elektronische communicatiesector 2002 2. de hoofdstukken 5a, 5c, 6a, 6b en 12 \
       3. hoofdstuk 15, met uitzondering van de artikelen 15.2, 15.2a en 15.4."] },
  { regeling := "Uitvoeringswet cyberbeveiligingsverordening" },
  { regeling := "Uitvoeringswet EU-zeehavenverordening", omschrijving := "artikel 9, eerste lid" },
  { regeling := "Verordening (EU) nr. 806/2014 van het Europees parlement en de Raad van 15 juli 2014 tot \
                 vaststelling van eenvormige regels en een eenvormige procedure voor de afwikkeling van \
                 kredietinstellingen en bepaalde beleggingsondernemingen in het kader van een \
                 gemeenschappelijk afwikkelingsmechanisme en een gemeenschappelijk bankenafwikkelingsfonds en \
                 tot wijziging van Verordening (EU) nr. 1093/2010 van het Europees parlement en de Raad (PbEU \
                 2014, L 225)"
    omschrijving := "met uitzondering van de artikelen 16, 18 en 21" },
  { regeling := "Verordening (EU) 2021/23 van het Europees Parlement en de Raad van 16 december 2020 \
                 betreffende een kader voor het herstel en de afwikkeling van centrale tegenpartijen en tot \
                 wijziging van de Verordeningen (EU) nr. 1095/2010, (EU) nr. 648/2012, (EU) nr. 600/2014, (EU) \
                 nr. 806/2014 en (EU) 2015/2365, en de Richtlijnen 2002/47/EG, 2004/25/EG, 2007/36/EG, \
                 2014/59/EU en (EU) 2017/1132 (PbEU 2021, L 22)"
    omschrijving := "met uitzondering van de artikelen de artikelen 21 tot en met 58" },
  { regeling := "Waarborgwet 2019", omschrijving := "artikel 38" },
  { regeling := "Warenwet" },
  { regeling := "Warmtewet", omschrijving := "artikel 18" },
  { regeling := "Wet aanwijzing nationale accreditatie-instantie", omschrijving := "hoofdstuk 3" },
  { regeling := "Wet bekostiging financieel toezicht" },
  { regeling := "Wet bestrijding maritieme ongevallen" },
  { regeling := "Wet bestuurlijke boete meldingsplichten door ministers verstrekte subsidies"
    omschrijving := "voor zover de boete is opgelegd ter zake van het niet voldoen aan een bijzondere \
                     meldingsplicht die is verbonden aan een krachtens de Kaderwet EZK- en LNV-subsidies \
                     verstrekte subsidie" },
  { regeling := "Wet beveiliging netwerk- en informatiesystemen"
    omschrijving := "voor zover het een besluit betreft dat betrekking heeft op een aanbieder van een \
                     essentiële dienst in de sectoren energie, digitale infrastructuur, bankwezen, \
                     infrastructuur voor de financiële markt en spoor of op een digitaledienstverlener" },
  { regeling := "Wet dieren", omschrijving := "artikel 8.7" },
  { regeling := "Wet financiële betrekkingen buitenland 1994" },
  { regeling := "Wet geneesmiddelenprijzen", omschrijving := "artikel 11" },
  { regeling := "Wet gewasbeschermingsmiddelen en biociden", omschrijving := "artikel 90" },
  { regeling := "Wet handhaving consumentenbescherming" },
  { regeling := "Wet uitvoering EU-handelingen energie-efficiëntie", omschrijving := "de artikelen 21 en 22" },
  { regeling := "Wet informatie-uitwisseling bovengrondse en ondergrondse netten en netwerken" },
  { regeling := "Wet inkomstenbelasting 2001"
    omschrijving := "een boetebesluit als bedoeld in artikel 3.52a, elfde lid, en een daarmee samenhangende \
                     correctie-RDA-beschikking als bedoeld in het tweede lid van dit artikel" },
  { regeling := "Wet inzake de geldtransactiekantoren"
    omschrijving := "voor zover die wet nog van toepassing is op grond van artikel IX van de Wijzigingswet \
                     financiële markten 2012" },
  { regeling := "Wet lokaal spoor", omschrijving := "met uitzondering van artikel 12" },
  { regeling := "Wet luchtvaart", omschrijving := "artikel 11.24" },
  { regeling := "Wet marktordening gezondheidszorg"
    omschrijving := "voor zover het betreft een besluit van de Nederlandse Zorgautoriteit als bedoeld in \
                     hoofdstuk 6, paragraaf 4" },
  { regeling := "Wet oneerlijke handelspraktijken landbouw- en voedselvoorzieningsketen"
    omschrijving := "artikel 9" },
  { regeling := "Wet op de inlichtingen- en veiligheidsdiensten 2017", omschrijving := "artikel 53, zevende lid" },
  { regeling := "Wet op het financieel toezicht"
    omschrijving := "met uitzondering van"
    onderdelen := [
      "a. de afdelingen 3A.1.3, 3A.1.4, 3A.1.5, 3A.2.3 en 3A.2.4",
      "b. de artikelen 5:77, eerste lid, en 5:81, derde lid",
      "c. een besluit terzake van het ingevolge artikel 5:76, tweede lid, of 5:80b, vijfde lid, bepaalde, met \
       uitzondering van een besluit tot het opleggen van een bestuurlijke boete als bedoeld in artikel 1:80",
      "d. de artikelen 6:1 en 6:2"] },
  { regeling := "Wet op het notarisambt"
    omschrijving := "voor zover het de toepassing of overeenkomstige toepassing van de Wet verplichte \
                     beroepspensioenregeling betreft op grond van artikel 113c" },
  { regeling := "Wet personenvervoer 2000"
    omschrijving := "de artikelen 56, eerste lid, 59, eerste lid, 94, eerste lid, en 96, eerste lid" },
  { regeling := "Wet privatisering APB"
    omschrijving := "voor zover het de overeenkomstige toepassing van de Wet verplichte deelneming in een \
                     bedrijfstakpensioenfonds 2000 betreft op grond van artikel 21, vierde lid" },
  { regeling := "Wet schadefonds olietankschepen" },
  { regeling := "Wet ter voorkoming van witwassen en financieren van terrorisme" },
  { regeling := "Wet toezicht accountantsorganisaties" },
  { regeling := "Wet toezicht financiële verslaggeving" },
  { regeling := "Wet toezicht trustkantoren 2018" },
  { regeling := "Wet van 12 juli 2012 tot wijziging van de Elektriciteitswet 1998 en van de Gaswet \
                 (implementatie van richtlijnen en verordeningen op het gebied van elektriciteit en gas) (Stb. \
                 2012, 334)"
    omschrijving := "artikel XX" },
  { regeling := "Wet van 23 november 2006 tot wijziging van de Elektriciteitswet 1998 en van de Gaswet in \
                 verband met nadere regels omtrent een onafhankelijk netbeheer ( Stb. 2006, 614 )" },
  { regeling := "Wet veiligheidstoets investeringen, fusies en overnames" },
  { regeling := "Wet vermindering afdracht loonbelasting en premie voor de volksverzekeringen"
    omschrijving := "een besluit genomen door een van de in artikel 30, eerste lid, genoemde bestuursorganen, \
                     waarin toepassing of mede toepassing is gegeven aan artikel 26" },
  { regeling := "Wet verplichte beroepspensioenregeling" },
  { regeling := "Wet verplichte deelneming in een bedrijfstakpensioenfonds 2000" }]

/-- Bijlage 2, art. 12: hoger beroep bij een gerechtshof. -/
@[artikel "12"]
def bijlage2_art12 : List Bijlagevermelding := [
  { regeling := "Algemene douanewet", omschrijving := "artikel 8:2, tweede lid" },
  { regeling := "Algemene wet bestuursrecht"
    omschrijving := "artikel 4:126, voor zover het besluit betrekking heeft op schade, veroorzaakt door een \
                     besluit op grond van een ander voorschrift, genoemd in artikel 12 van deze \
                     Bevoegdheidsregeling bestuursrechtspraak, of door een handeling ter uitvoering van een \
                     zodanig besluit" },
  { regeling := "Algemene wet inzake rijksbelastingen", omschrijving := "artikel 26" },
  { regeling := "Mijnbouwwet", omschrijving := "de afdelingen 5.1.1, 5.1.2, 5.3, 5.4 en 5.5" },
  { regeling := "Wet strategische diensten", omschrijving := "artikel 18, derde lid" }]

end Wetgeving.Awb
