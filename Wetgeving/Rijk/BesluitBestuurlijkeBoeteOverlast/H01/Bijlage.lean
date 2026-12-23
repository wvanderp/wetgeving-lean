import Basis.Verwijzing

/-!
# Besluit bestuurlijke boete overlast in de openbare ruimte, bijlage: de boetebedragen

Bron: BWBR0024941, toestand 1 januari 2024 (`BWBR0024941_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0024941/2024-02-09>

De omschrijvingen zijn de tekst van de bijlage. Bij een onderverdeeld voorschrift staat de aanhef voor
elk onderdeel.
-/

namespace Wetgeving.BesluitBestuurlijkeBoeteOverlast

/-- Het nummer van een voorschrift in de bijlage. `onderdeel` telt de bedragen onder een nummer van boven
naar beneden; het is 0 als er maar één bedrag staat. -/
@[artikel "4" 1]
inductive Nummer where
  /-- A: plaatselijke verordening. -/
  | a (nr onderdeel : Nat)
  /-- A.41a. -/
  | a41a
  /-- B: plaatselijke verordening (milieu). -/
  | b (nr onderdeel : Nat)
  /-- C: afvalstoffenverordening of omgevingsplan. -/
  | c (nr : Nat)
  deriving DecidableEq, Repr

/-- Een regel van de bijlage, met de boete in euro. -/
@[artikel "4" 1]
structure Bijlageregel where
  nummer : Nummer
  boete : Nat
  omschrijving : String
  deriving Repr

/-- De bijlage bij art. 4 lid 1. -/
@[artikel "4" 1]
def bijlage : List Bijlageregel := [
  ⟨.a 1 0, 150,
      "Zonder vergunning/ontheffing op door het college of de burgemeester aangewezen openbare \
      plaatsen gedrukte of geschreven stukken dan wel afbeeldingen onder publiek verspreiden dan \
      wel openlijk aanbieden"⟩,
  ⟨.a 2 0, 200,
      "Zonder vergunning/ontheffing op een openbare plaats als dienstverlener optreden of zijn \
      diensten als zodanig aanbieden"⟩,
  ⟨.a 3 0, 200,
      "Zonder vergunning/ontheffing als straatartiest, straatfotograaf, tekenaar, filmoperateur \
      of gids ten behoeve van publiek optreden op door het college of de burgemeester aangewezen \
      openbare plaatsen, waar dit niet is toegestaan"⟩,
  ⟨.a 4 1, 260,
      "De weg of een weggedeelte anders gebruiken dan overeenkomstig de publieke functie daarvan, \
      waardoor – aan de weg schade wordt toegebracht of kan worden toegebracht"⟩,
  ⟨.a 4 2, 260,
      "De weg of een weggedeelte anders gebruiken dan overeenkomstig de publieke functie daarvan, \
      waardoor – de bruikbaarheid van de weg wordt belemmerd of kan worden belemmerd"⟩,
  ⟨.a 4 3, 260,
      "De weg of een weggedeelte anders gebruiken dan overeenkomstig de publieke functie daarvan, \
      waardoor – het beheer of onderhoud van de weg wordt belemmerd of kan worden belemmerd"⟩,
  ⟨.a 5 0, 260,
      "Zonder vergunning/ontheffing of anders dan de daarin gestelde voorwaarden de weg of een \
      weggedeelte gebruiken anders dan overeenkomstig de publieke functie daarvan (bijv. \
      terrasverbod, reclameborden)"⟩,
  ⟨.a 6 0, 100,
      "Zich met een winkelwagentje op of aan de weg bevinden op meer dan de toegestane afstand \
      van het bedrijf dat het winkelwagentje ter beschikking heeft gesteld"⟩,
  ⟨.a 7 1, 300,
      "Als houder van een openbare inrichting na sluitingstijd zonder ontheffing/vergunning – die \
      inrichting voor bezoekers geopend hebben"⟩,
  ⟨.a 7 2, 300,
      "Als houder van een openbare inrichting na sluitingstijd zonder ontheffing/vergunning – in \
      die inrichting bezoekers laten verblijven"⟩,
  ⟨.a 8 1, 100,
      "Zich als bezoeker in een openbare inrichting bevinden – na sluitingstijd"⟩,
  ⟨.a 8 2, 100,
      "Zich als bezoeker in een openbare inrichting bevinden – gedurende de tijd dat de \
      inrichting gesloten dient te zijn"⟩,
  ⟨.a 9 0, 150,
      "Een openbare plaats of dat gedeelte van een onroerende zaak dat vanaf die plaats zichtbaar \
      is bekrassen of bekladden"⟩,
  ⟨.a 10 0, 150,
      "Op een openbare plaats of dat gedeelte van een onroerende zaak dat vanaf die plaats \
      zichtbaar is zonder schriftelijke toestemming van de rechthebbende een aanplakbiljet of \
      ander geschrift, afbeelding of aanduiding dan wel met enigerlei stof enige afbeelding, \
      letter, cijfer of teken aanplakken of op andere wijze aanbrengen"⟩,
  ⟨.a 11 0, 150,
      "Aanplakborden gebruiken voor het aanbrengen van handelsreclame"⟩,
  ⟨.a 12 0, 100,
      "Als houder van een schriftelijke toestemming niet voldoen aan de verplichting om op eerste \
      vordering van een opsporingsambtenaar de schriftelijke toestemming van de rechthebbende op \
      een openbare plaats/dat gedeelte van een onroerende zaak ter inzage af te geven"⟩,
  ⟨.a 13 0, 150,
      "Op de weg of openbaar water enig aanplakbiljet, aanplakdoek, kalk, teer, kleur- of \
      verfstof of verfgereedschap vervoeren of bij zich hebben"⟩,
  ⟨.a 14 0, 100,
      "Op een openbare plaats klimmen of zich bevinden op een beeld, monument, overkapping, \
      constructie, openbare toiletgelegenheid, voertuig, hek, heining of andere afsluiting, \
      verkeersmeubilair of daarvoor niet bestemd straatmeubilair"⟩,
  ⟨.a 15 0, 150,
      "Op een openbare plaats zich ophouden op een wijze die voor andere gebruikers of omwonenden \
      onnodig overlast of hinder veroorzaakt"⟩,
  ⟨.a 16 0, 100,
      "Zonder redelijk doel zich in een portiek of poort ophouden of in, op of tegen een \
      raamkozijn of een drempel van een gebouw zitten of liggen"⟩,
  ⟨.a 17 0, 100,
      "Zonder redelijk doel zich anders dan als bewoner of gebruiker van flatgebouwen, \
      appartementsgebouwen en soortgelijke meergezinshuizen of van publiek toegankelijke \
      gebouwen bevinden in een voor gemeenschappelijk gebruik bestemde ruimte van dat gebouw"⟩,
  ⟨.a 18 1, 150,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – zich zonder redelijk \
      doel en op een voor anderen hinderlijke wijze ophouden"⟩,
  ⟨.a 18 2, 150,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – verontreinigen"⟩,
  ⟨.a 18 3, 100,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – voor een ander doel \
      gebruiken dan waarvoor die ruimte bestemd is"⟩,
  ⟨.a 19 0, 100,
      "Als persoon die de leeftijd van 18 jaar heeft bereikt op een openbare plaats die deel \
      uitmaakt van een door het college of de burgemeester aangewezen gebied alcoholhoudende \
      drank bij zich hebben"⟩,
  ⟨.a 20 0, 100,
      "Als persoon die de leeftijd van 18 jaar heeft bereikt op een openbare plaats die deel \
      uitmaakt van een door het college of de burgemeester aangewezen gebied aangebroken \
      flessen, blikjes e.d. met alcoholhoudende drank bij zich hebben"⟩,
  ⟨.a 21 0, 50,
      "Op uren en/of plaatsen die door het college of de burgemeester zijn aangewezen zich met \
      een fiets of bromfiets bevinden op een door het college of de burgemeester aangewezen \
      terrein waar een markt, kermis, uitvoering, bijeenkomst of plechtigheid wordt gehouden, \
      welke publiek trekt en kenbaar is aan de bezoekers van dit terrein"⟩,
  ⟨.a 22 1, 100,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een \
      openbare plaats gelegen binnen de bebouwde kom zonder dat de hond is aangelijnd"⟩,
  ⟨.a 22 2, 150,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een voor \
      het publiek toegankelijke en kennelijk als zodanig ingerichte kinderspeelplaats, zandbak, \
      speelweide of op een andere door het college of de burgemeester aangewezen plaats"⟩,
  ⟨.a 22 3, 100,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een weg \
      zonder dat de hond is voorzien van een halsband die of een ander identificatiemerk dat de \
      eigenaar of houder van de hond duidelijk doet kennen"⟩,
  ⟨.a 22 4, 100,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een weg \
      zonder een deugdelijk middel dat is bestemd voor het verwijderen van uitwerpselen bij zich \
      te dragen en/of dit middel niet op eerste vordering tonen aan de met het toezicht belaste \
      ambtenaar"⟩,
  ⟨.a 22 5, 100,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een door \
      het college of de burgemeester aangewezen plaats buiten de bebouwde kom zonder dat de hond \
      is aangelijnd"⟩,
  ⟨.a 23 0, 150,
      "Als degene die zich met een hond op een openbare plaats begeeft, niet voldoen aan de \
      verplichting ervoor te zorgen dat de uitwerpselen van die hond onmiddellijk worden \
      verwijderd van die openbare plaats"⟩,
  ⟨.a 24 1, 260,
      "Als eigenaar of houder van een hond deze laten verblijven of laten lopen op een openbare \
      plaats of op een terrein van een ander – terwijl na aanzegging van de burgemeester deze \
      hond niet kort is aangelijnd"⟩,
  ⟨.a 24 2, 260,
      "Als eigenaar of houder van een hond deze laten verblijven of laten lopen op een openbare \
      plaats of op een terrein van een ander – terwijl na aanzegging van de burgemeester deze \
      hond niet kort is aangelijnd en gemuilkorfd"⟩,
  ⟨.a 24 3, 260,
      "Als eigenaar of houder van een hond deze laten verblijven of laten lopen op een openbare \
      plaats of op een terrein van een ander – zonder dat deze hond is voorzien van een \
      afleesbare microchip met uniek identificatienummer dat in verband met het gedrag van de \
      hond is verstrekt"⟩,
  ⟨.a 25 0, 150,
      "Als degene die buiten een inrichting de zorg heeft voor een dier, niet voorkomen dat dit \
      dier voor de omgeving (geluid)hinder veroorzaakt"⟩,
  ⟨.a 26 0, 150,
      "Als rechthebbende op herkauwende dieren, eenhoevige dieren of varkens die zich bevinden in \
      een weiland of op een terrein dat niet van de weg is afgescheiden door een deugdelijke \
      veekering, niet voldoen aan de verplichting om zodanige maatregelen te treffen dat dit vee \
      die weg niet kan bereiken"⟩,
  ⟨.a 27 0, 250,
      "Consumentenvuurwerk gebruiken op een door het college of de burgemeester in het belang van \
      het voorkomen van gevaar, schade of overlast aangewezen plaats waar dit gebruik verboden \
      is"⟩,
  ⟨.a 28 0, 250,
      "Op een openbare plaats consumentenvuurwerk gebruiken terwijl dat gevaar, schade of \
      overlast kan veroorzaken"⟩,
  ⟨.a 29 0, 150,
      "Binnen de bebouwde kom op een openbare plaats zijn natuurlijke behoefte doen buiten \
      daarvoor bestemde plaatsen"⟩,
  ⟨.a 30 0, 150,
      "Zonder ontheffing/vergunning buiten een daartoe bestemd kampeerterrein kampeermiddelen \
      plaatsen of geplaatst houden ten behoeve van recreatief nachtverblijf"⟩,
  ⟨.a 31 0, 150,
      "De weg als slaapplaats gebruiken"⟩,
  ⟨.a 32 1, 100,
      "Met of voor een vaartuig een ligplaats innemen, hebben of beschikbaar stellen op een door \
      het college of de burgemeester aangewezen gedeelte van een openbaar water waar dit niet is \
      toegestaan a. voor gezagvoerders/schippers"⟩,
  ⟨.a 32 2, 100,
      "Met of voor een vaartuig een ligplaats innemen, hebben of beschikbaar stellen op een door \
      het college of de burgemeester aangewezen gedeelte van een openbaar water waar dit niet is \
      toegestaan b. voor een ieder"⟩,
  ⟨.a 33 0, 150,
      "Als bader of zwemmer in openbaar water zich zodanig gedragen dat het scheepvaartverkeer \
      daarvan hinder of gevaar kan ondervinden"⟩,
  ⟨.a 34 0, 100,
      "Zich zonder redelijk doel aan een vaartuig in openbaar water vasthouden, daarop klimmen of \
      zich daarop of daarin begeven of bevinden"⟩,
  ⟨.a 35 1, 150,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets of \
      een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen a. voor bestuurders van motorvoertuigen op meer \
      dan twee wielen"⟩,
  ⟨.a 35 2, 150,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets of \
      een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen b. voor bestuurders van motorvoertuigen op twee \
      wielen"⟩,
  ⟨.a 35 3, 100,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets of \
      een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen c. voor bromfietsers en snorfietsers"⟩,
  ⟨.a 35 4, 60,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets of \
      een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen d. voor fietsers en bestuurders van \
      gehandicaptenvoertuigen met of zonder motor"⟩,
  ⟨.a 35 5, 60,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets of \
      een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen e. voor overige weggebruikers"⟩,
  ⟨.a 36 0, 50,
      "Zonder daartoe bevoegd te zijn zich bevinden buiten wegen of paden, die liggen in/op bij \
      de gemeente in onderhoud zijnde parken, wandelplaatsen, plantsoenen, groenstroken of \
      grasperken"⟩,
  ⟨.a 37 1, 150,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een van \
      gemeentewege aangelegde beplanting of groenstrook a. voor bestuurders van motorvoertuigen \
      op meer dan twee wielen"⟩,
  ⟨.a 37 2, 150,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een van \
      gemeentewege aangelegde beplanting of groenstrook b. voor bestuurders van motorvoertuigen \
      op twee wielen"⟩,
  ⟨.a 37 3, 100,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een van \
      gemeentewege aangelegde beplanting of groenstrook c. voor bromfietsers en snorfietsers"⟩,
  ⟨.a 37 4, 60,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een van \
      gemeentewege aangelegde beplanting of groenstrook d. voor fietsers en bestuurders van \
      gehandicaptenvoertuigen met of zonder motor"⟩,
  ⟨.a 37 5, 60,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een van \
      gemeentewege aangelegde beplanting of groenstrook e. voor overige weggebruikers"⟩,
  ⟨.a 38 0, 150,
      "Een recreatiegebied gebruiken in strijd met de bepalingen geldend voor dat gebied anders \
      dan tot doel van dagrecreatie"⟩,
  ⟨.a 39 0, 100,
      "Een recreatiegebied gebruiken in strijd met de bepalingen geldend voor dat gebied door \
      zich als eigenaar of houder van een hond zich met die hond in een vastgestelde periode te \
      bevinden buiten een aangewezen gebied, waar het verblijf van de hond is toegestaan"⟩,
  ⟨.a 40 0, 100,
      "Op of aan de weg, op een andere openbare plaats of in een voor publiek toegankelijk \
      gebouw, al dan niet binnen een door het college of de burgemeester aangewezen gebied, \
      softdrugs gebruiken"⟩,
  ⟨.a 41 1, 100,
      "Op een openbare plaats a. of op of aan de weg of in een voor publiek toegankelijk gebouw, \
      al dan niet binnen een door het college of de burgemeester aangewezen gebied, lachgas \
      gebruiken"⟩,
  ⟨.a 41 2, 150,
      "Op een openbare plaats b. lachgas recreatief als roesmiddel gebruiken, terwijl dit gepaard \
      gaat met overlast of andere gedragingen die de openbare orde verstoren, het woon- of \
      leefklimaat nadelig beïnvloeden of anderszins hinder veroorzaken"⟩,
  ⟨.a 41 3, 150,
      "Op een openbare plaats c. voorbereidingen verrichten ten behoeve van het recreatief als \
      roesmiddel gebruiken van lachgas, terwijl dit gepaard gaat met overlast of andere \
      gedragingen die de openbare orde verstoren, het woon- of leefklimaat nadelig beïnvloeden \
      of anderszins hinder veroorzaken"⟩,
  ⟨.a 41 4, 150,
      "Op een openbare plaats d. voorwerpen of stoffen bij zich hebben ten behoeve van het \
      recreatief als roesmiddel gebruiken van lachgas, terwijl dit gepaard gaat met overlast of \
      andere gedragingen die de openbare orde verstoren, het woon- of leefklimaat nadelig \
      beïnvloeden of anderszins hinder veroorzaken"⟩,
  ⟨.a 41 5, 100,
      "Op een openbare plaats e. die deel uitmaakt van een door het college ter bescherming van \
      de openbare orde of het woon- en leefklimaat aangewezen gebied: 1°. lachgas recreatief als \
      roesmiddel gebruiken"⟩,
  ⟨.a 41 6, 100,
      "Op een openbare plaats e. die deel uitmaakt van een door het college ter bescherming van \
      de openbare orde of het woon- en leefklimaat aangewezen gebied: 2°. voorbereidingen \
      verrichten ten behoeve van het recreatief als roesmiddel gebruiken van lachgas"⟩,
  ⟨.a 41 7, 100,
      "Op een openbare plaats e. die deel uitmaakt van een door het college ter bescherming van \
      de openbare orde of het woon- en leefklimaat aangewezen gebied: 3°. voorwerpen of stoffen \
      bij zich hebben ten behoeve van het recreatief als roesmiddel gebruiken van lachgas"⟩,
  ⟨.a41a, 260,
      "Zich ophouden op of aan de weg of op, aan of in een andere vanaf de weg zichtbare plaats, \
      niet zijnde een seksinrichting waarvoor een vergunning is verleend, met het kennelijke \
      doel prostitutie of het verrichten van seksuele handelingen in het kader van prostitutie"⟩,
  ⟨.a 42 0, 150,
      "Zonder vergunning/ontheffing van het college of de burgemeester een openbare inzameling \
      van geld of goederen houden of daartoe een intekenlijst aanbieden"⟩,
  ⟨.a 43 0, 150,
      "Venten op door het college of de burgemeester aangewezen (verboden) openbare plaatsen"⟩,
  ⟨.a 44 0, 150,
      "Venten op door het college of de burgemeester aangewezen (verboden) dagen of uren"⟩,
  ⟨.a 45 0, 150,
      "Zonder vergunning/ontheffing van het college of de burgemeester op of aan de weg of \
      openbaar water dan wel op een andere voor het publiek toegankelijke en in de open lucht \
      gelegen plaats een standplaats innemen of hebben teneinde in de uitoefening van de handel \
      goederen te koop aan te bieden, te verkopen of af te leveren, dan wel diensten aan te \
      bieden"⟩,
  ⟨.a 46 0, 420,
      "Een voertuig dat rijtechnisch in onvoldoende staat van onderhoud en in een kennelijk \
      verwaarloosde toestand verkeert op de weg parkeren"⟩,
  ⟨.b 1 0, 150,
      "Zonder ontheffing/vergunning als particulier buiten een inrichting toestellen of \
      geluidsapparaten in werking hebben of handelingen verrichten, waardoor voor een omwonende \
      of voor de omgeving geluidhinder wordt veroorzaakt"⟩,
  ⟨.b 2 1, 150,
      "In/op bossen, heide, veengronden, duingebieden dan wel binnen een afstand van dertig meter \
      daarvan – roken gedurende een door het college of de burgemeester aangewezen periode"⟩,
  ⟨.b 2 2, 300,
      "In/op bossen, heide, veengronden, duingebieden dan wel binnen een afstand van dertig meter \
      daarvan – in de open lucht brandende dan wel smeulende voorwerpen wegwerpen/laten vallen \
      of liggen"⟩,
  ⟨.b 3 0, 300,
      "In de open lucht vuur aanleggen, stoken of hebben"⟩,
  ⟨.c 1, 150,
      "Het inzamelen van huishoudelijke afvalstoffen"⟩,
  ⟨.c 2, 100,
      "Het ter inzameling aanbieden van huishoudelijke afvalstoffen"⟩,
  ⟨.c 3, 100,
      "Het ter inzameling aanbieden van bedrijfsafvalstoffen"⟩,
  ⟨.c 4, 420,
      "Buiten een daarvoor door het college bestemde plaats en buiten een locatie waarop een \
      milieubelastende activiteit die is aangewezen in hoofdstuk 3 van het Besluit activiteiten \
      leefomgeving wordt verricht een afvalstof, een stof of voorwerp in de bodem brengen, \
      storten, houden, achterlaten of anderszins plaatsen op een wijze die aanleiding kan geven \
      tot hinder of nadelige beïnvloeding van het milieu"⟩,
  ⟨.c 5, 150,
      "Het achterlaten van straatafval in de openbare ruimte"⟩,
  ⟨.c 6, 150,
      "Het doorzoeken of verspreiden van afvalstoffen of inzamelmiddelen die ter inzameling \
      gereed staan"⟩,
  ⟨.c 7, 150,
      "Het achterlaten van zwerfafval bij vervoeren, laden of lossen van afvalstoffen"⟩,
  ⟨.c 8, 260,
      "Het op een voor het publiek zichtbare plaats aanwezig hebben van afvalstoffen"⟩
]

/-- Elk nummer komt één keer voor. -/
theorem bijlage_nummersUniek : (bijlage.map (·.nummer)).Nodup := by decide +kernel

end Wetgeving.BesluitBestuurlijkeBoeteOverlast
