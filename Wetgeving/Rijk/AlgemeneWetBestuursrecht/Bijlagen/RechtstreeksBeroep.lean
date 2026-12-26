import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.Vermelding

/-!
# Awb, bijlage 1: Regeling rechtstreeks beroep

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

Tegen deze besluiten kan geen bezwaar worden gemaakt (art. 7:1 lid 1 onder g). De teksten zijn letterlijk overgenomen
uit het BWB-bestand, met fouten en al; zie `BEVINDINGEN.md`.
-/

namespace Wetgeving.Awb

/-- Bijlage 1: besluiten waartegen geen bezwaar mogelijk is. -/
def bijlage1 : List Bijlagevermelding := [
  { regeling := "Archiefwet 1995"
    omschrijving := "artikel 38, indien overeenkomstige toepassing is gegeven aan de artikelen 124, 124a en \
                     hoofdstuk XVII van de Gemeentewet" },
  { regeling := "Bekendmakingswet"
    omschrijving := "artikel 21, indien overeenkomstige toepassing is gegeven aan artikel 121 van de Provinciewet" },
  { regeling := "Energiewet", omschrijving := "de artikelen 5.4 en 5.5" },
  { regeling := "Gemeentewet"
    onderdelen := [
      "a. de artikelen 85, tweede lid, 124, 124a, 151d, derde lid, 155d en 268, eerste lid",
      "b. een beschikking tot ophouding als bedoeld in artikel 154a",
      "c. de artikelen 278a, vierde lid, en 281, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       de artikelen 124 en 124a"] },
  { regeling := "Kaderwet dienstplicht", omschrijving := "artikel 13" },
  { regeling := "Kieswet"
    onderdelen := [
      "a. de artikelen D 7, G 1 tot en met G 4, I 4, K 8, L 11, M 4, Q 6, S 2, X 4, derde lid, X 4a, derde \
       lid, X 5, derde lid, X 7, vierde lid, X 7a, vierde lid, en X 8, vierde lid",
      "b. artikel Y 2 in samenhang met artikel D 7, G 1, G 4, I 4, K 8, L 11 of M 4",
      "c. de artikelen Y 32 en Y 33"] },
  { regeling := "Landbouwkwaliteitswet"
    omschrijving := "een besluit van een tuchtgerecht of een centraal tuchtgerecht, ingesteld door een \
                     controle-instelling als bedoeld in artikel 13" },
  { regeling := "Mededingingswet", omschrijving := "de artikelen 37, eerste lid, 44, eerste lid, en 47, eerste lid" },
  { regeling := "Omgevingswet"
    onderdelen := [
      "a. artikel 2.32, voor zover het betreft de weigering om een ontheffing te verlenen van een regel die is \
       gesteld over een besluit waartegen geen bezwaar kan worden gemaakt",
      "b. de artikelen 2.33 en 2.34, voor zover artikel 16.85 van de Omgevingswet niet van toepassing is",
      "c. artikel 2.36, derde lid, betreffende de toepassing van artikel 121 van de Provinciewet, voor zover \
       het beroep wordt ingesteld door het dagelijks bestuur of het algemeen bestuur van een waterschap",
      "d. artikel 12.18",
      "e. artikel 13.3",
      "f. artikel 16.21"] },
  { regeling := "Postwet 2009", omschrijving := "hoofdstuk 3A en artikel 58" },
  { regeling := "Provinciewet"
    onderdelen := [
      "a. de artikelen 83, tweede lid, 121, 151d en 261, eerste lid",
      "b. de artikelen 271a, vierde lid, en 274, tweede lid, indien overeenkomstige toepassing is gegeven aan \
       artikel 121"] },
  { regeling := "Spoorwegwet", omschrijving := "hoofdstuk 5, paragraaf 2, en artikel 71, tweede lid" },
  { regeling := "Telecommunicatiewet"
    omschrijving := "voor zover het betreft een besluit van de Autoriteit Consument en Markt, genomen op grond \
                     van"
    onderdelen := [
      "a. hoofdstuk 5",
      "b. hoofdstuk 6, tenzij bezwaar kon worden ingesteld voor de inwerkingtreding van de Wet implementatie \
       Europees regelgevingskader voor de elektronische communicatiesector 2002",
      "c. de hoofdstukken 6A, 6B en 12"] },
  { regeling := "Tijdelijke experimentenwet nieuwe stembiljetten", omschrijving := "de artikelen 5 tot en met 10" },
  { regeling := "Tijdelijke wet bestuurlijke maatregelen terrorismebestrijding"
    omschrijving := "de artikelen 2 tot en met 4" },
  { regeling := "Uitvoeringswet EU-zeehavenverordening"
    omschrijving := "artikel 7, voor zover het betreft een besluit van de Autoriteit Consument en Markt" },
  { regeling := "Uitvoeringswet verordening Europees burgerinitiatief"
    omschrijving := "artikel 2, aanhef en onder c" },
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
  { regeling := "Vreemdelingenwet 2000"
    onderdelen := [
      "a. artikel 54, derde lid",
      "b. een aanwijzing als bedoeld in artikel 55, eerste lid",
      "c. een kennisgeving als bedoeld in artikel 62a, eerste lid, of 62b",
      "d. een inreisverbod als bedoeld in artikel 66a, eerste of tweede lid, dat door middel van een \
       zelfstandige beschikking is uitgevaardigd",
      "e. een ongewenstverklaring als bedoeld in artikel 67, eerste lid, waartoe is besloten door middel van \
       een zelfstandige beschikking jegens een vreemdeling voor wie ook een terugkeerbesluit geldt of wiens \
       aanvraag als bedoeld in artikel 28 niet is ingewilligd dan wel wiens vergunning als bedoeld in \
       artikel 28 is ingetrokken of niet is verlengd",
      "f. de opheffing of tijdelijke opheffing van een inreisverbod of van een ongewenstverklaring van een \
       vreemdeling jegens wie ook een terugkeerbesluit geldt of wiens aanvraag als bedoeld in artikel 28 \
       niet is ingewilligd dan wel wiens vergunning als bedoeld in artikel 28 is ingetrokken of niet is \
       verlengd",
      "g. de afdelingen 3 en 5 van hoofdstuk 7"] },
  { regeling := "Waterschapswet", omschrijving := "de artikelen 31, derde lid, 33, vierde lid, en 41, vijfde lid" },
  { regeling := "Wet administratiefrechtelijke handhaving verkeersvoorschriften", omschrijving := "artikel 32" },
  { regeling := "Wet gemeenschappelijke regelingen"
    onderdelen := [
      "a. een ontslagbesluit als bedoeld in artikel 16, vierde lid",
      "b. de artikelen 25, achtste lid, 32b, 32c, 36, eerste lid, 45a gelezen in samenhang met artikel 32b, 49 \
       gelezen in samenhang met artikel 36, eerste lid, en 50h, eerste lid",
      "c. de artikelen 39c, vierde lid en 39e, tweede lid, indien overeenkomstige toepassing is gegeven aan de \
       artikelen 32b en 32c, en artikel 49 gelezen in samenhang met dit onderdeel"] },
  { regeling := "Wet luchtvaart"
    omschrijving := "de artikelen 8.25ea, vierde lid, 8.25f, tweede, vierde en vijfde lid, 8.40f, vierde lid, \
                     en 8.40g, tweede, vierde en vijfde lid" },
  { regeling := "Wet marktordening gezondheidszorg", omschrijving := "artikel 49e, zevende lid" },
  { regeling := "Wet milieubeheer"
    onderdelen := [
      "a. artikel 16.31, tweede lid",
      "b. artikel 17.15, tweede lid, indien overeenkomstige toepassing is gegeven aan artikel 121 van de \
       Provinciewet"] },
  { regeling := "Wet Naleving Europese regelgeving publieke entiteiten"
    omschrijving := "de artikelen 2, eerste lid, 3 en 5" },
  { regeling := "Wet op het financieel toezicht"
    onderdelen := [
      "a. de afdelingen 3A.1.3, 3A.1.4, 3A.1.5, 3A.2.3 en 3A.2.4",
      "b. de artikelen 5:77, eerste lid, en 5:81, derde lid",
      "c. een besluit ter zake van het ingevolge artikel 5:76, tweede lid, of 5:80b, vijfde lid, bepaalde, met \
       uitzondering van een besluit tot het opleggen van een bestuurlijke boete als bedoeld in artikel 1:80",
      "d. de artikelen 6:1 en 6:2"] },
  { regeling := "Wet politiegegevens", omschrijving := "artikelen 25 en 28" },
  { regeling := "Wet tijdelijk huisverbod" }]

end Wetgeving.Awb
