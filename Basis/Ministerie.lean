import Basis.Looptijd

/-!
# Basis: ministeries, hun taken en de besluiten daarover

Een ministerie ontstaat, verandert van naam, gaat op in een ander of verdwijnt bij een besluit. Elk gelezen besluit heeft een eigen map onder
`Bekendmakingen/` en levert een `Organisatiebesluit`. Dit bestand kent alleen de begrippen en het rekenwerk; de geschiedenis
zelf staat in `Bronnen/Ministeries`.

Een ministerie is hier een naam. Zo volgt uit de besluiten, en niet uit een aanname, welke naam de voortzetting is van welke andere. Dezelfde
naam kan twee keer voorkomen: "Volkshuisvesting en Ruimtelijke Ordening" was er van 1965 tot 1982 en van 2024 tot 2026.
-/

namespace Wetgeving.Ministeries

/-- De namen van ministeries die in een gelezen besluit voorkomen. Oudere besluiten zeggen "departement"; hun spelling is hier de huidige, behalve in de namen van de erediensten. -/
inductive Ministerie where
  | algemeneZaken | arbeid | asielMigratie
  | binnenlandseZaken | binnenlandseZakenBezitsvormingPbo | binnenlandseZakenKoninkrijksrelaties
  | buitenlandseZaken | cultuurRecreatieMaatschappelijkWerk | defensie
  | economischeZaken | economischeZakenKlimaat | economischeZakenLandbouwInnovatie
  | financien | hervormdeEerediensten | infrastructuurMilieu
  | infrastructuurWaterstaat | justitie | justitieVeiligheid
  | klimaatGroeneGroei | landbouwNatuurVoedselkwaliteit | landbouwNatuurbeheerVisserij
  | landbouwNijverheidHandel | landbouwVisserij | landbouwVisserijVoedselvoorziening
  | landbouwVisserijVoedselzekerheidNatuur | maatschappelijkWerk | marine
  | onderwijsCultuurWetenschap | onderwijsCultuurWetenschappen | onderwijsKunstenWetenschappen
  | onderwijsWetenschappen | oorlog | overzeeseRijksdelen
  | roomsKatholiekeEeredienst | socialeZaken | socialeZakenVolksgezondheid
  | socialeZakenWerkgelegenheid | uniezakenOverzeeseRijksdelen | veiligheidJustitie
  | verkeerWaterstaat | volksgezondheidMilieuhygiene | volksgezondheidWelzijnSport
  | volkshuisvestingBouwnijverheid | volkshuisvestingRuimtelijkeOrdening | volkshuisvestingRuimtelijkeOrdeningMilieubeheer
  | waterstaat | waterstaatHandelNijverheid | wederopbouwVolkshuisvesting
  | welzijnVolksgezondheidCultuur | zakenOverzee
  | handelNijverheidScheepvaart | binnenlandseZakenWaterstaat | binnenlandseZakenOnderwijsWaterstaat
  | onderwijsNijverheidKolonien | nationaleNijverheidKolonien | binnenlandseZakenLandbouw
  | arbeidHandelNijverheid | economischeZakenArbeid | marineKolonien
  | kolonien | waterstaatWederopbouw | openbareWerken
  | openbareWerkenWederopbouw | verkeer | overzeeseGebiedsdelen
  | voedselvoorzieningLandbouwVisserij | handelNijverheidLandbouw | handelNijverheid
  | scheepvaartVisserij | scheepvaart | verkeerEnergie
  | algemeneOorlogvoering
  deriving DecidableEq, Repr

/-- De naam zoals het besluit haar schrijft, zonder "ministerie van". -/
def Ministerie.naam : Ministerie → String
  | .algemeneZaken => "Algemene Zaken"
  | .arbeid => "Arbeid"
  | .asielMigratie => "Asiel en Migratie"
  | .binnenlandseZaken => "Binnenlandse Zaken"
  | .binnenlandseZakenBezitsvormingPbo => "Binnenlandse Zaken, Bezitsvorming en Publiekrechtelijke Bedrijfsorganisatie"
  | .binnenlandseZakenKoninkrijksrelaties => "Binnenlandse Zaken en Koninkrijksrelaties"
  | .buitenlandseZaken => "Buitenlandse Zaken"
  | .cultuurRecreatieMaatschappelijkWerk => "Cultuur, Recreatie en Maatschappelijk Werk"
  | .defensie => "Defensie"
  | .economischeZaken => "Economische Zaken"
  | .economischeZakenKlimaat => "Economische Zaken en Klimaat"
  | .economischeZakenLandbouwInnovatie => "Economische Zaken, Landbouw en Innovatie"
  | .financien => "Financiën"
  | .hervormdeEerediensten => "de Zaken der Hervormde en andere Eerediensten"
  | .infrastructuurMilieu => "Infrastructuur en Milieu"
  | .infrastructuurWaterstaat => "Infrastructuur en Waterstaat"
  | .justitie => "Justitie"
  | .justitieVeiligheid => "Justitie en Veiligheid"
  | .klimaatGroeneGroei => "Klimaat en Groene Groei"
  | .landbouwNatuurVoedselkwaliteit => "Landbouw, Natuur en Voedselkwaliteit"
  | .landbouwNatuurbeheerVisserij => "Landbouw, Natuurbeheer en Visserij"
  | .landbouwNijverheidHandel => "Landbouw, Nijverheid en Handel"
  | .landbouwVisserij => "Landbouw en Visserij"
  | .landbouwVisserijVoedselvoorziening => "Landbouw, Visserij en Voedselvoorziening"
  | .landbouwVisserijVoedselzekerheidNatuur => "Landbouw, Visserij, Voedselzekerheid en Natuur"
  | .maatschappelijkWerk => "Maatschappelijk Werk"
  | .marine => "Marine"
  | .onderwijsCultuurWetenschap => "Onderwijs, Cultuur en Wetenschap"
  | .onderwijsCultuurWetenschappen => "Onderwijs, Cultuur en Wetenschappen"
  | .onderwijsKunstenWetenschappen => "Onderwijs, Kunsten en Wetenschappen"
  | .onderwijsWetenschappen => "Onderwijs en Wetenschappen"
  | .oorlog => "Oorlog"
  | .overzeeseRijksdelen => "Overzeese Rijksdelen"
  | .roomsKatholiekeEeredienst => "de Zaken der Rooms-Katholieke Eeredienst"
  | .socialeZaken => "Sociale Zaken"
  | .socialeZakenVolksgezondheid => "Sociale Zaken en Volksgezondheid"
  | .socialeZakenWerkgelegenheid => "Sociale Zaken en Werkgelegenheid"
  | .uniezakenOverzeeseRijksdelen => "Uniezaken en Overzeese Rijksdelen"
  | .veiligheidJustitie => "Veiligheid en Justitie"
  | .verkeerWaterstaat => "Verkeer en Waterstaat"
  | .volksgezondheidMilieuhygiene => "Volksgezondheid en Milieuhygiëne"
  | .volksgezondheidWelzijnSport => "Volksgezondheid, Welzijn en Sport"
  | .volkshuisvestingBouwnijverheid => "Volkshuisvesting en Bouwnijverheid"
  | .volkshuisvestingRuimtelijkeOrdening => "Volkshuisvesting en Ruimtelijke Ordening"
  | .volkshuisvestingRuimtelijkeOrdeningMilieubeheer => "Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer"
  | .waterstaat => "Waterstaat"
  | .waterstaatHandelNijverheid => "Waterstaat, Handel en Nijverheid"
  | .wederopbouwVolkshuisvesting => "Wederopbouw en Volkshuisvesting"
  | .welzijnVolksgezondheidCultuur => "Welzijn, Volksgezondheid en Cultuur"
  | .zakenOverzee => "Zaken Overzee"
  | .handelNijverheidScheepvaart => "Handel, Nijverheid en Scheepvaart"
  | .binnenlandseZakenWaterstaat => "Binnenlandse Zaken en Waterstaat"
  | .binnenlandseZakenOnderwijsWaterstaat => "Binnenlandse Zaken, Onderwijs en Waterstaat"
  | .onderwijsNijverheidKolonien => "Onderwijs, Nationale Nijverheid en Koloniën"
  | .nationaleNijverheidKolonien => "Nationale Nijverheid en Koloniën"
  | .binnenlandseZakenLandbouw => "Binnenlandse Zaken en Landbouw"
  | .arbeidHandelNijverheid => "Arbeid, Handel en Nijverheid"
  | .economischeZakenArbeid => "Economische Zaken en Arbeid"
  | .marineKolonien => "Marine en Koloniën"
  | .kolonien => "Koloniën"
  | .waterstaatWederopbouw => "Waterstaat en Wederopbouw"
  | .openbareWerken => "Openbare Werken"
  | .openbareWerkenWederopbouw => "Openbare Werken en Wederopbouw"
  | .verkeer => "Verkeer"
  | .overzeeseGebiedsdelen => "Overzeese Gebiedsdelen"
  | .voedselvoorzieningLandbouwVisserij => "Voedselvoorziening, Landbouw en Visserij"
  | .handelNijverheidLandbouw => "Handel, Nijverheid en Landbouw"
  | .handelNijverheid => "Handel en Nijverheid"
  | .scheepvaartVisserij => "Scheepvaart en Visserij"
  | .scheepvaart => "Scheepvaart"
  | .verkeerEnergie => "Verkeer en Energie"
  | .algemeneOorlogvoering => "Algemene Oorlogvoering van het Koninkrijk"

/-- Een minister die een taak kreeg zonder dat een ministerie haar kreeg (art. 44 lid 2 Grondwet kent zulke ministers). -/
inductive LosseMinister where
  | klimaatGroeneGroei | viceMinisterPresident
  | publiekrechtelijkeBedrijfsorganisatie
  deriving DecidableEq, Repr

def LosseMinister.naam : LosseMinister → String
  | .klimaatGroeneGroei => "Minister van Klimaat en Groene Groei, zonder ministerie"
  | .viceMinisterPresident => "Vice-Minister-President"
  | .publiekrechtelijkeBedrijfsorganisatie => "Minister voor Publiekrechtelijke Bedrijfsorganisatie, zonder ministerie"

/-- Bij wie een taak ligt. -/
inductive Drager where
  | bij (m : Ministerie)
  | los (p : LosseMinister)
  deriving DecidableEq, Repr

def Drager.naam : Drager → String
  | .bij m => m.naam
  | .los p => p.naam

/-- De taken die een gelezen besluit met zoveel woorden overdraagt. Twee besluiten krijgen alleen dezelfde taak als zij hetzelfde terrein
noemen; "vreemdelingenzaken" (2010) en "asiel en migratie" (2024) blijven dus twee taken. -/
inductive Taak where
  | waterstaatEnVervoer | landbouw | handelEnNijverheid
  | onderwijs | kunstEnWetenschap | cultuurgebouwen
  | arbeidsbescherming | volksgezondheid | volkshuisvesting
  | huurprijzen | algemeenRegeringsbeleid | spoorwegpensioenen
  | maatschappelijkWerk | uitvoeringVanWerken | economischMilitairHulpprogramma
  | rijksGeneeskundigeDienst | nederlandsIndonesischeUnie | indonesischeWeduwenpensioenen
  | cultureleBetrekkingenIndonesie | financieleBetrekkingenIndonesie | economischeBetrekkingenIndonesie
  | buskruit | bezitsvorming | bedrijfsorganisatie
  | coordinatieSurinameAntillen | nieuwGuinea | bronbeek
  | reiswezen | vaartuigen | kunstenEnRecreatie
  | woonruimteverdeling | organisatieRijksdienst | indonesischePensioenen
  | koninklijkeBibliotheek | buitenlandseInlichtingen | woonschepen
  | milieuhygiene | begrotingHoofdstukI | civieleVerdediging
  | kadaster | monstering | loodswezen
  | woonwagens | natuurbehoud | bijstandszaken
  | openluchtrecreatie | technologiebeleid | woonwagenwetCommissie
  | emigratie | kabinetAntilliaanseZaken | explosieven
  | kernfysischeDienst | grotestedenbeleid | integratie
  | inburgering | emancipatie | kinderopvang
  | wonenEnWijken | rijksgebouwendienst | energie
  | emissieautoriteit | internationaalMilieubeleid | vreemdelingenzaken
  | nederlanderschap | veiligheid | administratieveLasten
  | innovatie | justitieleJeugdzorg | kindregelingen
  | kernenergiewet | buitenlandseHandel | rijksvastgoed
  | dierproeven | langdurigeVisa | nucleaireVeiligheid
  | landbouwNatuurVoedsel | regionaleEconomie | ruimtelijkeOrdening
  | groenOnderwijs | maatschappelijkeStage | klimaatmitigatie
  | klimaatadaptatie | emissierechten | elektrischVervoer
  | digitaleOverheidBedrijven | architectentitel | pallasReactor
  | versterkingGroningen | schuldbemiddeling | beroepskwalificaties
  | windparkenNoordzee | maatschappelijkeDiensttijd | asielEnMigratie
  | volkshuisvestingEnRuimte2024 | klimaatEnGroeneGroei | herstelGroningen
  | digitaleZaken | circulaireEconomie | bijzondereUitkeringen
  | consumentenkrediet | kinderbeschermingsinrichtingen | internatenSchippers
  | visserijStaatswateren | recuperatieKunst | veiligheidApparatuur
  | cultuur | opvangAsielzoekers | tolkencentra
  | economischeControledienst | verbindingsbeveiliging | gehandicaptenvoorzieningen
  | coordinatieMinderheden | telecommunicatieEnPost | kabelEnEther
  | accountants
  | productiviteit | visserij | statistiek
  | werkloosheidsverzekering | arbeidsbemiddeling | eredienstRoomsKatholiek
  | eredienstHervormd | toezichtKerkgenootschappen | geldzakenEerediensten
  | eerediensteninKolonien
  | rentambten | afvalwater | mijnwezen
  | scheepvaart | binnenscheepvaart | vervoer
  | meteorologischInstituut | stormwaarschuwing | oorlogsmaatregelen
  | werkverschaffing | ambtenaren | hogeColleges
  | adelEnRidderorden | regeringspersdienst | voedselvoorziening
  | wederopbouw | energievoorziening | nationalePlan | rijksgebouwen
  | oorlogsschade | wederopbouwBoerderijen | werkloosheidswerken
  | zuiderzeewerken | vissershavenIJmuiden
  deriving DecidableEq, Repr

/-- Het terrein in gewone woorden. -/
def Taak.naam : Taak → String
  | .waterstaatEnVervoer => "waterstaat, spoorwegen, post, telegraaf en scheepvaart"
  | .landbouw => "landbouw"
  | .handelEnNijverheid => "handel en nijverheid"
  | .onderwijs => "onderwijs"
  | .kunstEnWetenschap => "wetenschap en kunst, archieven en monumenten"
  | .cultuurgebouwen => "gebouwen voor wetenschap en kunst"
  | .arbeidsbescherming => "arbeidsbescherming en arbeidersverzekering"
  | .volksgezondheid => "volksgezondheid"
  | .volkshuisvesting => "volkshuisvesting"
  | .huurprijzen => "huurprijzen en uitzetting van huurders"
  | .algemeenRegeringsbeleid => "algemeen regeringsbeleid"
  | .spoorwegpensioenen => "pensioenen van het spoorwegpersoneel"
  | .maatschappelijkWerk => "maatschappelijk werk"
  | .uitvoeringVanWerken => "Rijksdienst voor de uitvoering van werken (DUW)"
  | .economischMilitairHulpprogramma => "Economische en Militaire Hulpprogramma"
  | .rijksGeneeskundigeDienst => "Rijks Geneeskundige Dienst"
  | .nederlandsIndonesischeUnie => "Nederlands-Indonesische Unie"
  | .indonesischeWeduwenpensioenen => "Indonesische weduwenpensioenen en wezenonderstanden"
  | .cultureleBetrekkingenIndonesie => "culturele betrekkingen met Indonesië"
  | .financieleBetrekkingenIndonesie => "financiële betrekkingen met Indonesië"
  | .economischeBetrekkingenIndonesie => "economische betrekkingen met Indonesië"
  | .buskruit => "vervoer en opslag van buskruit en andere ontplofbare stoffen"
  | .bezitsvorming => "bezitsvorming"
  | .bedrijfsorganisatie => "publiekrechtelijke bedrijfsorganisatie"
  | .coordinatieSurinameAntillen => "coördinatie Suriname en de Nederlandse Antillen"
  | .nieuwGuinea => "Nederlands Nieuw-Guinea"
  | .bronbeek => "Koninklijk Militair Invalidenhuis Bronbeek"
  | .reiswezen => "reiswezen in de rijksdienst"
  | .vaartuigen => "zaken van de Afdeling Vaartuigen"
  | .kunstenEnRecreatie => "kunsten, natuurbescherming, jeugd, sport en omroep"
  | .woonruimteverdeling => "verdeling van de woongelegenheid"
  | .organisatieRijksdienst => "doelmatige organisatie in de rijksdienst"
  | .indonesischePensioenen => "Indonesische pensioenen"
  | .koninklijkeBibliotheek => "Koninklijke Bibliotheek en instellingen voor geschiedenis"
  | .buitenlandseInlichtingen => "buitenlandse inlichtingendienst"
  | .woonschepen => "woonschepen"
  | .milieuhygiene => "milieuhygiëne"
  | .begrotingHoofdstukI => "beheer van hoofdstuk I van de rijksbegroting"
  | .civieleVerdediging => "coördinatie van de civiele verdediging"
  | .kadaster => "Kadaster"
  | .monstering => "monstering van schepelingen"
  | .loodswezen => "Rijksloodswezen"
  | .woonwagens => "huisvesting van de woonwagenbevolking"
  | .natuurbehoud => "natuurbehoud"
  | .bijstandszaken => "bijstandszaken"
  | .openluchtrecreatie => "openluchtrecreatie"
  | .technologiebeleid => "innovatie- en technologiebeleid"
  | .woonwagenwetCommissie => "Woonwagenwet, artikelen 38 tot en met 44"
  | .emigratie => "Emigratiewet, artikel 28"
  | .kabinetAntilliaanseZaken => "beheer van het Kabinet voor Nederlands-Antilliaanse en Arubaanse Zaken"
  | .explosieven => "bijdragen voor het opruimen van explosieven uit de Tweede Wereldoorlog"
  | .kernfysischeDienst => "Kernfysische dienst"
  | .grotestedenbeleid => "grotestedenbeleid"
  | .integratie => "integratie"
  | .inburgering => "inburgering"
  | .emancipatie => "emancipatie"
  | .kinderopvang => "kinderopvang"
  | .wonenEnWijken => "wonen en wijken"
  | .rijksgebouwendienst => "Rijksgebouwendienst"
  | .energie => "energie"
  | .emissieautoriteit => "Nederlandse Emissieautoriteit"
  | .internationaalMilieubeleid => "Europees en internationaal milieubeleid"
  | .vreemdelingenzaken => "vreemdelingenzaken, met IND, COA en DT&V"
  | .nederlanderschap => "Rijkswet op het Nederlanderschap"
  | .veiligheid => "veiligheid"
  | .administratieveLasten => "minder administratieve lasten voor het bedrijfsleven"
  | .innovatie => "innovatie"
  | .justitieleJeugdzorg => "justitiële taken voor jeugd en gezin"
  | .kindregelingen => "kindgebonden budget en kinderbijslag"
  | .kernenergiewet => "Kernenergiewet"
  | .buitenlandseHandel => "buitenlandse handel"
  | .rijksvastgoed => "rijksvastgoed"
  | .dierproeven => "dierproeven"
  | .langdurigeVisa => "visa voor langer dan drie maanden"
  | .nucleaireVeiligheid => "nucleaire veiligheid en stralingsbescherming"
  | .landbouwNatuurVoedsel => "landbouw, visserij, natuur en voedselkwaliteit"
  | .regionaleEconomie => "regionale economische ontwikkeling"
  | .ruimtelijkeOrdening => "ruimtelijke ordening en Omgevingswet"
  | .groenOnderwijs => "groen onderwijs"
  | .maatschappelijkeStage => "maatschappelijke stage"
  | .klimaatmitigatie => "klimaatmitigatie"
  | .klimaatadaptatie => "klimaatadaptatie"
  | .emissierechten => "emissierechten en luchtemissies industrie"
  | .elektrischVervoer => "elektrisch vervoer"
  | .digitaleOverheidBedrijven => "generieke digitale overheid voor bedrijven"
  | .architectentitel => "Wet op de architectentitel"
  | .pallasReactor => "Stichting Voorbereiding PALLAS-reactor"
  | .versterkingGroningen => "versterking van gebouwen en perspectief voor Groningen"
  | .schuldbemiddeling => "schuldbemiddeling"
  | .beroepskwalificaties => "coördinatie erkenning van beroepskwalificaties"
  | .windparkenNoordzee => "doorvaart en medegebruik van windparken op de Noordzee"
  | .maatschappelijkeDiensttijd => "maatschappelijke diensttijd"
  | .asielEnMigratie => "asiel en migratie"
  | .volkshuisvestingEnRuimte2024 => "volkshuisvesting en ruimtelijke ordening (2024)"
  | .klimaatEnGroeneGroei => "klimaat en groene groei"
  | .herstelGroningen => "hersteloperatie Groningen"
  | .digitaleZaken => "digitale zaken"
  | .circulaireEconomie => "circulaire economie"
  | .bijzondereUitkeringen => "bijzondere uitkeringen voor lager en buitengewoon onderwijs"
  | .consumentenkrediet => "consumentenkrediet"
  | .kinderbeschermingsinrichtingen => "particuliere inrichtingen voor kinderbescherming"
  | .internatenSchippers => "internaten voor kinderen van schippers en kermisexploitanten"
  | .visserijStaatswateren => "visserij in de staatswateren"
  | .recuperatieKunst => "terughalen van in de oorlog weggevoerde kunst"
  | .veiligheidApparatuur => "veiligheid van elektrische apparatuur en gastoestellen"
  | .cultuur => "cultuur"
  | .opvangAsielzoekers => "opvang van asielzoekers"
  | .tolkencentra => "tolkencentra"
  | .economischeControledienst => "Economische Controledienst"
  | .verbindingsbeveiliging => "bevorderen van verbindingsbeveiliging"
  | .gehandicaptenvoorzieningen => "voorzieningen voor gehandicapten"
  | .coordinatieMinderheden => "coördinatie van de integratie van minderheden"
  | .telecommunicatieEnPost => "telecommunicatie en post"
  | .kabelEnEther => "marktordening van kabel en digitale ether"
  | .accountants => "wetten voor accountants"
  | .productiviteit => "productiviteit van het bedrijfsleven"
  | .visserij => "visserij"
  | .statistiek => "statistiek"
  | .werkloosheidsverzekering => "werkloosheidsverzekering"
  | .arbeidsbemiddeling => "arbeidsbemiddeling"
  | .eredienstRoomsKatholiek => "zaken van de Rooms-Katholieke Eeredienst"
  | .eredienstHervormd => "zaken van de Hervormde en andere Eerediensten"
  | .toezichtKerkgenootschappen => "kerkgenootschappen volgens hoofdstuk 6 van de Grondwet"
  | .geldzakenEerediensten => "geldmiddelen voor de kerkgenootschappen"
  | .eerediensteninKolonien => "erediensten in de koloniën"
  | .rentambten => "rentambten"
  | .afvalwater => "zuivering van afvalwater"
  | .mijnwezen => "mijnwezen"
  | .scheepvaart => "scheepvaart"
  | .binnenscheepvaart => "binnenscheepvaart"
  | .vervoer => "vervoer"
  | .meteorologischInstituut => "Koninklijk Meteorologisch Instituut"
  | .stormwaarschuwing => "stormwaarschuwingsdienst en kustwacht"
  | .oorlogsmaatregelen => "regelingen door de buitengewone omstandigheden van de oorlog (1922)"
  | .werkverschaffing => "werkverschaffing en steunverlening"
  | .ambtenaren => "rechtspositie, salarissen en pensioenen van rijksambtenaren"
  | .hogeColleges => "Staten-Generaal, Raad van State en Algemene Rekenkamer"
  | .adelEnRidderorden => "adelszaken, wapens en ridderorden"
  | .regeringspersdienst => "Regeringspersdienst"
  | .voedselvoorziening => "voedselvoorziening"
  | .wederopbouw => "herstel van verkeer en droogmaking, en technische uitvoering van de wederopbouw"
  | .energievoorziening => "energievoorziening"
  | .nationalePlan => "nationale plan"
  | .rijksgebouwen => "rijksgebouwen en huisvesting van rijksdiensten"
  | .oorlogsschade => "oorlogsschade aan gebouwen en schepen"
  | .wederopbouwBoerderijen => "wederopbouw van boerderijen"
  | .werkloosheidswerken => "werken tegen de werkloosheid"
  | .zuiderzeewerken => "Zuiderzeewerken en Noordoostpolder"
  | .vissershavenIJmuiden => "Staatsvissershavenbedrijf te IJmuiden"

/-- Wat een besluit met ministeries en taken doet. -/
inductive Verandering where
  /-- Hetzelfde ministerie, een andere naam. -/
  | naamswijziging (van naar : Ministerie)
  | instelling (m : Ministerie)
  | opheffing (m : Ministerie)
  /-- Alles wat `van` nog had, gaat naar `naar`. -/
  | alles (van : List Ministerie) (naar : Ministerie)
  /-- Alleen deze taken. `van` is leeg als het besluit niet zegt waar de taak lag. -/
  | taken (ts : List Taak) (van : List Ministerie) (naar : Drager)
  /-- Een eerder besluit vervalt. Aan ministeries en taken verandert dit niets zolang dat besluit niet werkte. -/
  | intrekking (besluit : String)
  deriving DecidableEq, Repr

/-- Waarop een besluit zegt te rusten. -/
inductive Grondslag where
  /-- Het artikel van de Grondwet, in de nummering van toen. -/
  | grondwet (artikel : Nat)
  /-- Een heel hoofdstuk van de Grondwet, in de nummering van toen. -/
  | hoofdstuk (nummer : Nat)
  /-- Een eerder besluit, dat de rest aan een volgend besluit overliet. -/
  | eerderBesluit (sleutel : String)
  /-- Een officieel stuk in hetzelfde blad zegt met datum en nummer wat een niet gevonden besluit deed. -/
  | vermelding
  /-- Een bericht in de Staatscourant over een besluit, zonder het nummer daarvan. -/
  | bericht
  /-- Het besluit noemt geen grondslag. -/
  | nietGenoemd
  /-- Een wet die de gevolgen van een eerder, niet gelezen besluit regelt en dat besluit noemt. -/
  | wet
  deriving DecidableEq, Repr

/-- Vanaf wanneer een besluit werkt. -/
inductive Ingang where
  /-- De dag die het besluit noemt. -/
  | op (d : Datum)
  /-- Het besluit treedt `dagen` dagen na de uitgifte van het blad in werking en werkt terug tot en met `d`. -/
  | terugTot (d : Datum) (dagen : Nat)
  /-- Het besluit noemt geen dag. -/
  | nietBepaald
  /-- Een later besluit moet de dag nog bepalen. -/
  | laterTeBepalen
  deriving DecidableEq, Repr

/-- Een besluit over ministeries. -/
structure Organisatiebesluit where
  /-- De mapnaam. -/
  sleutel : String
  /-- Bijvoorbeeld "Stcrt. 2010, 16523". -/
  vindplaats : String
  url : String
  grondslag : Grondslag
  ondertekend : Datum
  /-- De dag waarop het Staatsblad of de Staatscourant is uitgegeven. -/
  bekendgemaakt : Datum
  ingang : Ingang
  veranderingen : List Verandering
  deriving DecidableEq, Repr

namespace Organisatiebesluit

/-- De eerste dag waarvoor het besluit telt. Noemt het geen dag, dan nemen wij de dag van ondertekening: besluiten van dezelfde dag gebruiken
de nieuwe naam dan al. Dat is een lezing; zie `Bronnen/Ministeries/BEVINDINGEN.md`. -/
def vanaf (b : Organisatiebesluit) : Datum :=
  match b.ingang with
  | .op d | .terugTot d _ => d
  | .nietBepaald | .laterTeBepalen => b.ondertekend

/-- Heeft het besluit gewerkt? Niet als de dag nog bepaald moest worden. -/
def werkt (b : Organisatiebesluit) : Bool := b.ingang != .laterTeBepalen

end Organisatiebesluit

/-! ## Vooruit: van het oudste besluit naar nu -/

/-- Een ministerie zolang het bestaat. `sinds` is leeg als een besluit het ministerie noemt zonder dat een eerder gelezen besluit het instelde. -/
structure Bestaan where
  ministerie : Ministerie
  sinds : Option Datum
  deriving DecidableEq, Repr

/-- Een taak wordt overgedragen door een ander dan bij wie zij volgens de eerdere besluiten lag. Er ontbreekt dan een besluit, of de tekst
klopt niet met een eerder besluit. -/
structure Breuk where
  taak : Taak
  besluit : String
  volgensEerder : Drager
  volgensBesluit : List Ministerie
  deriving DecidableEq, Repr

/-- De toestand na een aantal besluiten. -/
structure Stand where
  bestaand : List Bestaan := []
  /-- Waarin een verdwenen naam is overgegaan en wanneer, het nieuwste eerst. -/
  opvolging : List (Datum × Ministerie × Ministerie) := []
  taken : List (Taak × Drager) := []
  breuken : List Breuk := []
  deriving DecidableEq, Repr

namespace Stand

def bestaat (s : Stand) (m : Ministerie) : Bool := s.bestaand.any (·.ministerie == m)

/-- De naam van nu voor een naam die een besluit nog gebruikt. "Voor zover opgedragen aan Onze Minister van Justitie" slaat na de
naamswijziging van diezelfde dag op Veiligheid en Justitie. Alleen veranderingen van dezelfde dag `d` tellen: noemt een besluit jaren later een
verdwenen naam, dan is dat ministerie intussen terug en ontbreekt er een besluit. -/
def volg (s : Stand) (d : Datum) (m : Ministerie) : Ministerie :=
  if s.bestaat m then m else
    s.opvolging.reverse.foldl (init := m) fun nu (dag, van, naar) => if dag == d && (van == m || van == nu) then naar else nu

/-- Een ministerie dat een besluit noemt, bestond. -/
def genoemd (s : Stand) (d : Datum) (m : Ministerie) : Stand :=
  if s.bestaat (s.volg d m) then s else { s with bestaand := s.bestaand ++ [⟨s.volg d m, none⟩] }

def zonder (s : Stand) (m : Ministerie) : Stand := { s with bestaand := s.bestaand.filter (·.ministerie != m) }

def verhuisAlles (s : Stand) (dag : Datum) (van naar : Ministerie) : Stand :=
  { s with
    taken := s.taken.map fun (t, d) => (t, if d == .bij van then .bij naar else d)
    opvolging := (dag, van, naar) :: s.opvolging }

def drager (s : Stand) (t : Taak) : Option Drager := (s.taken.find? (·.1 == t)).map (·.2)

/-- Eén taak naar een nieuwe drager, met een breuk als zij ergens anders lag dan het besluit zegt. -/
def verhuisTaak (s : Stand) (dag : Datum) (besluit : String) (van : List Ministerie) (naar : Drager) (t : Taak) : Stand :=
  let breuk := match s.drager t with
    | some d => if van.isEmpty || van.any (fun m => d == .bij (s.volg dag m)) then [] else [⟨t, besluit, d, van⟩]
    | none => []
  { s with taken := (t, naar) :: s.taken.filter (·.1 != t), breuken := s.breuken ++ breuk }

def verander (b : Organisatiebesluit) (s : Stand) : Verandering → Stand
  | .naamswijziging van naar =>
    let s := (s.genoemd b.vanaf van).zonder van
    { s.verhuisAlles b.vanaf van naar with bestaand := s.bestaand ++ [⟨naar, some b.vanaf⟩] }
  | .instelling m => { s with bestaand := s.bestaand ++ [⟨m, some b.vanaf⟩] }
  | .opheffing m => (s.genoemd b.vanaf m).zonder m
  | .intrekking _ => s
  | .alles van naar => 
    let s := van.foldl (·.genoemd b.vanaf ·) (s.genoemd b.vanaf naar)
    van.foldl (fun s m => s.verhuisAlles b.vanaf (s.volg b.vanaf m) naar) s
  | .taken ts van naar =>
    let s := van.foldl (·.genoemd b.vanaf ·) s
    let s := match naar with | .bij m => s.genoemd b.vanaf m | .los _ => s
    ts.foldl (fun s t => s.verhuisTaak b.vanaf b.sleutel van naar t) s

/-- Speel de besluiten af, het oudste eerst. -/
def na (bs : List Organisatiebesluit) : Stand :=
  (bs.filter (·.werkt)).foldl (init := {}) fun s b => b.veranderingen.foldl (verander b) s

end Stand

/-! ## Terug: van een ministerie van nu naar zijn oorsprong -/

/-- Hoe een ministerie uit een ander voortkomt. -/
inductive Band where
  | naam
  /-- Het nam alles over, bij een samenvoeging of een opheffing. -/
  | opname
  /-- Het is ingesteld met een deel van de taken van het andere. -/
  | afsplitsing
  deriving DecidableEq, Repr

def Band.naamTekst : Band → String
  | .naam => "nieuwe naam" | .opname => "opgenomen" | .afsplitsing => "afgesplitst"

/-- Eén stap terug, met het besluit dat haar bewijst. -/
structure Stap where
  naar : Ministerie
  van : Ministerie
  band : Band
  besluit : String
  datum : Datum
  deriving DecidableEq, Repr

/-- Wat over de herkomst van een ministerie is bewezen. -/
structure Herkomst where
  /-- De namen waarvan de oorsprong nog gezocht wordt. Wat hier na het oudste besluit overblijft, is een open einde. -/
  open_ : List Ministerie
  stappen : List Stap := []
  /-- Namen die eerder al eens verdwenen, met het besluit dat haar beëindigde. Later was de naam er weer, en hoe dat kwam is niet gevonden. Verder
  terug gaan zou een gok zijn: het hoeft niet hetzelfde ministerie te zijn. -/
  verbroken : List (Ministerie × String) := []
  /-- Ministeries die bij een gelezen besluit zijn ingesteld. -/
  ingesteld : List (Ministerie × String) := []
  deriving DecidableEq, Repr

namespace Herkomst

/-- De stappen die besluit `b` levert voor de namen die nog open staan. -/
def stappenIn (b : Organisatiebesluit) (namen : List Ministerie) : List Stap :=
  b.veranderingen.flatMap fun
    | .naamswijziging van naar => if namen.contains naar then [⟨naar, van, .naam, b.sleutel, b.vanaf⟩] else []
    | .alles van naar => if namen.contains naar then van.map fun v => ⟨naar, v, .opname, b.sleutel, b.vanaf⟩ else []
    | .taken _ van (.bij naar) =>
      if namen.contains naar && b.veranderingen.contains (.instelling naar) then
        van.map fun v => ⟨naar, v, .afsplitsing, b.sleutel, b.vanaf⟩ else []
    | _ => []

/-- Maakt het besluit een einde aan de naam `m`, zonder haar opnieuw in te stellen? -/
def eindigt (b : Organisatiebesluit) (m : Ministerie) : Bool :=
  b.veranderingen.any (fun | .naamswijziging van _ => van == m | .opheffing v => v == m | _ => false) &&
    !b.veranderingen.any (fun | .naamswijziging _ naar => naar == m | .instelling i => i == m | _ => false)

/-- Eén besluit terug: wie het instelde of hernoemde, vervalt, en waar hij uit voortkomt, komt erbij. -/
def terug (h : Herkomst) (b : Organisatiebesluit) : Herkomst :=
  -- een besluit van dezelfde dag noemt soms nog de oude naam; dat is geen gat
  let verbroken := h.open_.filter fun m => eindigt b m && !h.stappen.any fun s => s.van == m && s.datum == b.vanaf
  let namen := h.open_.filter fun m => !verbroken.contains m
  let nieuw := (stappenIn b namen).eraseDups
  let ingesteld := namen.filter fun m => b.veranderingen.contains (.instelling m)
  let hernoemd := namen.filter fun m => nieuw.any fun s => s.naar == m && s.band == .naam
  let over := namen.filter fun m => !ingesteld.contains m && !hernoemd.contains m
  { open_ := (over ++ nieuw.map (·.van)).eraseDups
    stappen := h.stappen ++ nieuw
    verbroken := h.verbroken ++ verbroken.map (·, b.sleutel)
    ingesteld := h.ingesteld ++ ingesteld.map (·, b.sleutel) }

/-- De herkomst van `m`, volgens de besluiten `bs` (het oudste eerst). Dat `m` nu bestaat, is de aanname; de rest volgt uit de besluiten. -/
def van (bs : List Organisatiebesluit) (m : Ministerie) : Herkomst :=
  (bs.filter (·.werkt)).reverse.foldl terug { open_ := [m] }

/-- Alle namen in de stamboom, zonder `m` zelf. -/
def voorgangers (h : Herkomst) : List Ministerie := (h.stappen.map (·.van)).eraseDups

end Herkomst

end Wetgeving.Ministeries
