import Basis.Verwijzing

/-!
# Besluit bestuurlijke boete overlast in de openbare ruimte, bijlage: de boetebedragen

Bron: BWBR0024941, toestand 1 april 2026 (Stb. 2025, 400). <https://wetten.overheid.nl/BWBR0024941/2026-04-01>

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
  ⟨.a 1 0, 220,
      "Zonder vergunning/ontheffing als straatartiest, straatfotograaf, tekenaar, filmoperateur \
      of gids ten behoeve van publiek optreden op door het college of de burgemeester \
      aangewezen openbare plaatsen, waar dit niet is toegestaan"⟩,
  ⟨.a 2 0, 290,
      "Zonder vergunning/ontheffing of anders dan de daarin gestelde voorwaarden de weg of een \
      weggedeelte gebruiken anders dan overeenkomstig de publieke functie daarvan (bijv. \
      terrasverbod, reclameborden)"⟩,
  ⟨.a 3 0, 170,
      "Een openbare plaats of dat gedeelte van een onroerende zaak dat vanaf die plaats \
      zichtbaar is bekrassen of bekladden"⟩,
  ⟨.a 4 0, 170,
      "Op een openbare plaats of dat gedeelte van een onroerende zaak dat vanaf die plaats \
      zichtbaar is zonder schriftelijke toestemming van de rechthebbende een aanplakbiljet of \
      ander geschrift, afbeelding of aanduiding dan wel met enigerlei stof enige afbeelding, \
      letter, cijfer of teken aanplakken of op andere wijze aanbrengen"⟩,
  ⟨.a 5 0, 110,
      "Op een openbare plaats klimmen of zich bevinden op een beeld, monument, overkapping, \
      constructie, openbare toiletgelegenheid, voertuig, hek, heining of andere afsluiting, \
      verkeersmeubilair of daarvoor niet bestemd straatmeubilair"⟩,
  ⟨.a 6 0, 170,
      "Op een openbare plaats zich ophouden op een wijze die voor andere gebruikers of \
      omwonenden onnodig overlast of hinder veroorzaakt"⟩,
  ⟨.a 7 0, 110,
      "Zonder redelijk doel zich in een portiek of poort ophouden of in, op of tegen een \
      raamkozijn of een drempel van een gebouw zitten of liggen"⟩,
  ⟨.a 8 0, 110,
      "Zonder redelijk doel zich anders dan als bewoner of gebruiker van flatgebouwen, \
      appartementsgebouwen en soortgelijke meergezinshuizen of van publiek toegankelijke \
      gebouwen bevinden in een voor gemeenschappelijk gebruik bestemde ruimte van dat gebouw"⟩,
  ⟨.a 9 1, 170,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – zich zonder \
      redelijk doel en op een voor anderen hinderlijke wijze ophouden"⟩,
  ⟨.a 9 2, 170,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – verontreinigen"⟩,
  ⟨.a 9 3, 110,
      "(In of op) een portaal, telefooncel, wachtlokaal voor openbaar vervoer, parkeergarage, \
      rijwielstalling of een andere voor het publiek toegankelijke ruimte – voor een ander \
      doel gebruiken dan waarvoor die ruimte bestemd is"⟩,
  ⟨.a 10 0, 110,
      "Als persoon die de leeftijd van 18 jaar heeft bereikt op een openbare plaats die deel \
      uitmaakt van een door het college of de burgemeester aangewezen gebied alcoholhoudende \
      drank bij zich hebben"⟩,
  ⟨.a 11 0, 110,
      "Als persoon die de leeftijd van 18 jaar heeft bereikt op een openbare plaats die deel \
      uitmaakt van een door het college of de burgemeester aangewezen gebied aangebroken \
      flessen, blikjes e.d. met alcoholhoudende drank bij zich hebben"⟩,
  ⟨.a 12 0, 55,
      "Op uren en/of plaatsen die door het college of de burgemeester zijn aangewezen zich met \
      een fiets of bromfiets bevinden op een door het college of de burgemeester aangewezen \
      terrein waar een markt, kermis, uitvoering, bijeenkomst of plechtigheid wordt gehouden, \
      welke publiek trekt en kenbaar is aan de bezoekers van dit terrein"⟩,
  ⟨.a 13 1, 110,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een \
      openbare plaats gelegen binnen de bebouwde kom zonder dat de hond is aangelijnd"⟩,
  ⟨.a 13 2, 170,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een voor \
      het publiek toegankelijke en kennelijk als zodanig ingerichte kinderspeelplaats, \
      zandbak, speelweide of op een andere door het college of de burgemeester aangewezen \
      plaats"⟩,
  ⟨.a 13 3, 110,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een weg \
      zonder een deugdelijk middel dat is bestemd voor het verwijderen van uitwerpselen bij \
      zich te dragen en/of dit middel niet op eerste vordering tonen aan de met het toezicht \
      belaste ambtenaar"⟩,
  ⟨.a 13 4, 110,
      "Als eigenaar of houder van een hond, deze laten verblijven of laten lopen op – een door \
      het college of de burgemeester aangewezen plaats buiten de bebouwde kom zonder dat de \
      hond is aangelijnd"⟩,
  ⟨.a 14 0, 170,
      "Als degene die zich met een hond op een openbare plaats begeeft, niet voldoen aan de \
      verplichting ervoor te zorgen dat de uitwerpselen van die hond onmiddellijk worden \
      verwijderd van die openbare plaats"⟩,
  ⟨.a 15 0, 170,
      "Als degene die buiten een inrichting de zorg heeft voor een dier, niet voorkomen dat dit \
      dier voor de omgeving (geluid)hinder veroorzaakt"⟩,
  ⟨.a 16 0, 250,
      "Consumentenvuurwerk gebruiken op een door het college of de burgemeester in het belang \
      van het voorkomen van gevaar, schade of overlast aangewezen plaats waar dit gebruik \
      verboden is"⟩,
  ⟨.a 17 0, 250,
      "Op een openbare plaats consumentenvuurwerk gebruiken terwijl dat gevaar, schade of \
      overlast kan veroorzaken"⟩,
  ⟨.a 18 0, 170,
      "Binnen de bebouwde kom op een openbare plaats zijn natuurlijke behoefte doen buiten \
      daarvoor bestemde plaatsen"⟩,
  ⟨.a 19 0, 170,
      "Zonder ontheffing/vergunning buiten een daartoe bestemd kampeerterrein kampeermiddelen \
      plaatsen of geplaatst houden ten behoeve van recreatief nachtverblijf"⟩,
  ⟨.a 20 0, 170,
      "De weg als slaapplaats gebruiken"⟩,
  ⟨.a 21 0, 170,
      "Als bader of zwemmer in openbaar water zich zodanig gedragen dat het scheepvaartverkeer \
      daarvan hinder of gevaar kan ondervinden"⟩,
  ⟨.a 22 0, 110,
      "Zich zonder redelijk doel aan een vaartuig in openbaar water vasthouden, daarop klimmen \
      of zich daarop of daarin begeven of bevinden"⟩,
  ⟨.a 23 1, 170,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets \
      of een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen a. voor bestuurders van motorvoertuigen op meer \
      dan twee wielen"⟩,
  ⟨.a 23 2, 170,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets \
      of een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen b. voor bestuurders van motorvoertuigen op twee \
      wielen"⟩,
  ⟨.a 23 3, 110,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets \
      of een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen c. voor bromfietsers en snorfietsers"⟩,
  ⟨.a 23 4, 65,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets \
      of een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen d. voor fietsers en bestuurders van \
      gehandicaptenvoertuigen met of zonder motor"⟩,
  ⟨.a 23 5, 65,
      "Zonder ontheffing/vergunning rijden of zich bevinden met een motorvoertuig/(brom)fiets \
      of een paard binnen een voor publiek toegankelijk natuurgebied, park, plantsoen of voor \
      recreatief gebruik beschikbare terreinen e. voor overige weggebruikers"⟩,
  ⟨.a 24 0, 55,
      "Zonder daartoe bevoegd te zijn zich bevinden buiten wegen of paden, die liggen in/op bij \
      de gemeente in onderhoud zijnde parken, wandelplaatsen, plantsoenen, groenstroken of \
      grasperken"⟩,
  ⟨.a 25 1, 170,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een \
      van gemeentewege aangelegde beplanting of groenstrook a. voor bestuurders van \
      motorvoertuigen op meer dan twee wielen"⟩,
  ⟨.a 25 2, 170,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een \
      van gemeentewege aangelegde beplanting of groenstrook b. voor bestuurders van \
      motorvoertuigen op twee wielen"⟩,
  ⟨.a 25 3, 110,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een \
      van gemeentewege aangelegde beplanting of groenstrook c. voor bromfietsers en \
      snorfietsers"⟩,
  ⟨.a 25 4, 65,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een \
      van gemeentewege aangelegde beplanting of groenstrook d. voor fietsers en bestuurders \
      van gehandicaptenvoertuigen met of zonder motor"⟩,
  ⟨.a 25 5, 65,
      "Zonder ontheffing/vergunning met een voertuig rijden door een park/plantsoen of op een \
      van gemeentewege aangelegde beplanting of groenstrook e. voor overige weggebruikers"⟩,
  ⟨.a 26 0, 110,
      "Op of aan de weg, op een andere openbare plaats of in een voor publiek toegankelijk \
      gebouw, al dan niet binnen een door het college of de burgemeester aangewezen gebied, \
      softdrugs gebruiken"⟩,
  ⟨.a 27 0, 290,
      "Zich ophouden op of aan de weg of op, aan of in een andere vanaf de weg zichtbare \
      plaats, niet zijnde een seksinrichting waarvoor een vergunning is verleend, met het \
      kennelijke doel prostitutie of het verrichten van seksuele handelingen in het kader van \
      prostitutie"⟩,
  ⟨.a 28 0, 170,
      "Zonder vergunning/ontheffing van het college of de burgemeester een openbare inzameling \
      van geld of goederen houden of daartoe een intekenlijst aanbieden"⟩,
  ⟨.a 29 0, 170,
      "Venten op door het college of de burgemeester aangewezen (verboden) openbare plaatsen"⟩,
  ⟨.a 30 0, 470,
      "Een voertuig dat rijtechnisch in onvoldoende staat van onderhoud en in een kennelijk \
      verwaarloosde toestand verkeert op de weg parkeren"⟩,
  ⟨.b 1 0, 170,
      "Zonder ontheffing/vergunning als particulier buiten een inrichting toestellen of \
      geluidsapparaten in werking hebben of handelingen verrichten, waardoor voor een \
      omwonende of voor de omgeving geluidhinder wordt veroorzaakt"⟩,
  ⟨.b 2 0, 340,
      "In de open lucht vuur aanleggen, stoken of hebben"⟩,
  ⟨.c 1, 170,
      "Het inzamelen van huishoudelijke afvalstoffen"⟩,
  ⟨.c 2, 110,
      "Het ter inzameling aanbieden van huishoudelijke afvalstoffen"⟩,
  ⟨.c 3, 110,
      "Het ter inzameling aanbieden van bedrijfsafvalstoffen"⟩,
  ⟨.c 4, 470,
      "Buiten een daarvoor door het college bestemde plaats en buiten een locatie waarop een \
      milieubelastende activiteit die is aangewezen in hoofdstuk 3 van het Besluit \
      activiteiten leefomgeving wordt verricht een afvalstof, een stof of voorwerp in de bodem \
      brengen, storten, houden, achterlaten of anderszins plaatsen op een wijze die aanleiding \
      kan geven tot hinder of nadelige beïnvloeding van het milieu"⟩,
  ⟨.c 5, 170,
      "Het achterlaten van straatafval in de openbare ruimte"⟩,
  ⟨.c 6, 170,
      "Het doorzoeken of verspreiden van afvalstoffen of inzamelmiddelen die ter inzameling \
      gereed staan"⟩,
  ⟨.c 7, 170,
      "Het achterlaten van zwerfafval bij vervoeren, laden of lossen van afvalstoffen"⟩
]

/-- Elk nummer komt één keer voor. -/
theorem bijlage_nummersUniek : (bijlage.map (·.nummer)).Nodup := by decide +kernel

end Wetgeving.BesluitBestuurlijkeBoeteOverlast
