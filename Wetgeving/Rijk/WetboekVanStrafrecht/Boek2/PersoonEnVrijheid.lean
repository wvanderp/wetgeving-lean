import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden

/-!
# Wetboek van Strafrecht, Boek 2, titel XV–XVIII: verlating, belediging, geheimen en vrijheid (art. 255–286a)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 263 en 264 staan niet (meer) in de tekst. Art. 273fa, 273fb, 273h en 273i staan er al wel in maar gelden nog niet; zie
`Vanaf2027.lean`. Art. 285ba geldt sinds 1 januari 2027 (Stb. 2026, 294); de tekst komt uit de versie van 17 december 2026.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel XV: verlating van hulpbehoevenden -/

/-- Art. 255: iemand voor wie men moet zorgen in hulpeloze toestand brengen of laten. -/
@[artikel "255"]
def art255 : Strafbepaling := strafbaar sr!"255" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 256: een kind onder de zeven te vondeling leggen of verlaten. -/
@[artikel "256"]
def art256 : Strafbepaling := strafbaar sr!"256" 0 (gevangenisOfBoete (jaar 4 + maand 6) .vierde)
/-- Art. 257 lid 1: zwaar letsel als gevolg van art. 255 of 256. -/
@[artikel "257" 1]
def art257_lid1 : Strafbepaling := strafbaar sr!"257" 1 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde)
/-- Art. 257 lid 2: de dood als gevolg. -/
@[artikel "257" 2]
def art257_lid2 : Strafbepaling := strafbaar sr!"257" 2 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Wie een kind verlaat (art. 256, 258 en 259). -/
@[artikel "256", artikel "258", artikel "259"]
inductive Verlater where
  /-- Vader of moeder: de gevangenisstraf kan een derde hoger (art. 258). -/
  | ouder
  /-- De moeder, kort na de geboorte en uit vrees voor ontdekking van haar bevalling (art. 259). -/
  | moederUitVrees
  | ander
  deriving DecidableEq, Repr

/-- Art. 257: de straf naar het gevolg. -/
@[artikel "257" 1, artikel "257" 2]
def Letselgevolg.verlating (g : Letselgevolg) (basis : Strafbepaling) : Strafbepaling :=
  match g with | .dood => art257_lid2 | .zwaarLetsel => art257_lid1 | _ => basis

/-- Art. 255 en 257: de verzorger die iemand opzettelijk hulpeloos maakt of laat. -/
@[artikel "255", artikel "257" 1, artikel "257" 2]
def art255_toepasselijk (opzet zorgplichtKrachtensWetOfOvereenkomst hulpeloosGemaaktOfGelaten : Bool) (g : Letselgevolg) :
    Option Strafbepaling :=
  (g.verlating art255).als (opzet && zorgplichtKrachtensWetOfOvereenkomst && hulpeloosGemaaktOfGelaten)

/-- Art. 256–259: een kind onder de zeven te vondeling leggen, of verlaten met het oogmerk zich ervan te ontdoen. Voor de moeder
uit vrees halveert art. 259 het maximum, en gaat de geldboete van art. 257 naar de vierde categorie. Interpretatiekeuze:
zij krijgt dan niet ook de verhoging van art. 258, want art. 259 rekent met de maxima van art. 256 en 257 zelf. -/
@[artikel "256", artikel "258", artikel "259"]
def art256_toepasselijk (teVondelingOfVerlaten : Bool) (leeftijd : Nat) (door : Verlater) (g : Letselgevolg) :
    Option Strafbepaling :=
  (match door with
    | .ander => g.verlating art256
    | .ouder => (g.verlating art256).derdeHogerAls true
    | .moederUitVrees => (g.verlating art256).wijzig fun s =>
        { s.pasGevangenisstrafAan (· / 2) with geldboete := .categorie .vierde }).als
    (teVondelingOfVerlaten && decide (leeftijd < 7))

/-- Bij de dood van het kind: negen jaar, voor een ouder twaalf, voor de moeder uit vrees vier en een half. -/
example : (art256_toepasselijk true 0 .ander .dood).map (·.gevangenis) = some (jaar 9) ∧
    (art256_toepasselijk true 0 .ouder .dood).map (·.gevangenis) = some (jaar 12) ∧
    (art256_toepasselijk true 0 .moederUitVrees .dood).map (·.straf) =
      some (gevangenisOfBoete (jaar 4 + maand 6) .vierde) := by decide

/-- **Of de dood van een te vondeling gelegd kind verjaart, hangt van de ouder af.** Met de verhoging van art. 258 komt het
maximum op twaalf jaar, en dan verjaart het feit niet (art. 70). Voor een ander verjaart hetzelfde feit na twintig jaar. -/
theorem art258_verjaring :
    ((art256_toepasselijk true 0 .ouder .dood).map (·.verjaring)) = some none ∧
    ((art256_toepasselijk true 0 .ander .dood).map (·.verjaring)) = some (some 20) := by decide

/-- Art. 260: de bijkomende straffen van titel XV. -/
@[artikel "260" 1, artikel "260" 2]
def art260_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend :=
  if srs!"255 t/m 259".bevat a then { rechten := [.raadsmanOfBewindvoerder], beroep := inBeroepBegaan && a == sr!"255" } else {}

/-- De strafbepalingen van titel XV. -/
def titelXV : List Strafbepaling := [art255, art256, art257_lid1, art257_lid2]

/-! ## Titel XVI: belediging -/

/-- Art. 261 lid 1: smaad. -/
@[artikel "261" 1]
def art261_lid1 : Strafbepaling := strafbaar sr!"261" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 261 lid 2: smaadschrift. -/
@[artikel "261" 2]
def art261_lid2 : Strafbepaling := strafbaar sr!"261" 2 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 262 lid 1: laster. -/
@[artikel "262" 1]
def art262 : Strafbepaling := strafbaar sr!"262" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 266 lid 1: eenvoudige belediging. -/
@[artikel "266" 1]
def art266 : Strafbepaling := strafbaar sr!"266" 1 (gevangenisOfBoete (maand 3) .tweede)

/-- Een belediging van een levende. -/
@[artikel "261", artikel "262", artikel "266"]
structure Belediging where
  opzet : Bool
  /-- Een bepaald feit is ten laste gelegd, met het kennelijke doel er ruchtbaarheid aan te geven (art. 261). -/
  bepaaldFeitTenLaste : Bool := false
  /-- Door verspreide of openlijk getoonde geschriften of afbeeldingen, of door een geschrift voor te lezen. -/
  geschriftOfAfbeelding : Bool := false
  /-- Art. 262: de dader weet dat het feit onwaar is. -/
  weetOnwaar : Bool := false
  /-- Art. 261 lid 3: noodzakelijke verdediging. -/
  noodzakelijkeVerdediging : Bool := false
  /-- Art. 261 lid 3: te goeder trouw kunnen aannemen dat het waar was en het algemeen belang het eiste. -/
  teGoederTrouwWaarEnAlgemeenBelang : Bool := false
  /-- Art. 266: in het openbaar, in iemands tegenwoordigheid, of door een toegezonden of aangeboden geschrift. -/
  openbaarAanwezigOfToegezonden : Bool := true
  /-- Art. 266 lid 2: een oordeel over de behartiging van openbare belangen, dat niet verder grieft dan daarvoor nodig. -/
  oordeelOpenbareBelangen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 261 lid 3: is er een rechtvaardiging voor de aantijging? -/
@[artikel "261" 3]
def Belediging.gerechtvaardigd (b : Belediging) : Bool := b.noodzakelijkeVerdediging || b.teGoederTrouwWaarEnAlgemeenBelang

/-- Art. 261, 262 en 266: welke bepaling geldt? Wat gerechtvaardigde smaad is, wordt niet alsnog eenvoudige belediging, omdat
die alleen ziet op belediging "die niet het karakter van smaad of smaadschrift draagt". -/
@[artikel "261" 1, artikel "261" 2, artikel "261" 3, artikel "262" 1, artikel "266" 1, artikel "266" 2]
def Belediging.toepasselijk (b : Belediging) : Option Strafbepaling :=
  if !b.opzet then none
  else if b.bepaaldFeitTenLaste then
    if b.gerechtvaardigd then none
    else some (if b.weetOnwaar then art262 else if b.geschriftOfAfbeelding then art261_lid2 else art261_lid1)
  else art266.als (b.openbaarAanwezigOfToegezonden && !b.oordeelOpenbareBelangen)

/-- **Het belang van het publieke debat beschermt wel schelden, maar niet het noemen van feiten.** Art. 266 lid 2 heeft geen
tegenhanger bij smaad; daar moet de spreker te goeder trouw in de waarheid hebben kunnen geloven. -/
theorem belediging_publiekDebat :
    ({ opzet := true, oordeelOpenbareBelangen := true } : Belediging).toepasselijk = none ∧
    ({ opzet := true, bepaaldFeitTenLaste := true, oordeelOpenbareBelangen := true } : Belediging).toepasselijk =
      some art261_lid1 := by decide

/-- Hoe de strafrechter over het ten laste gelegde feit heeft beslist (art. 265). -/
@[artikel "265" 1, artikel "265" 2, artikel "265" 3]
inductive Waarheidsoordeel where
  | geenVervolging
  /-- Lid 3: tegen de beledigde loopt een strafvervolging. -/
  | loopt
  /-- Lid 1: de beledigde is onherroepelijk schuldig verklaard. -/
  | schuldig
  /-- Lid 2: hij is onherroepelijk vrijgesproken; de onwaarheid staat dan vast. -/
  | vrijgesproken
  deriving DecidableEq, Repr

/-- Wat de rechter over laster kan doen. -/
@[artikel "265"]
inductive Lastergevolg where
  | veroordelingUitgesloten | onwaarheidBewezen | geschorst | vrijeBeoordeling
  deriving DecidableEq, Repr

/-- Art. 265: het gevolg voor de vervolging wegens laster. -/
@[artikel "265" 1, artikel "265" 2, artikel "265" 3]
def Waarheidsoordeel.gevolg : Waarheidsoordeel → Lastergevolg
  | .schuldig => .veroordelingUitgesloten
  | .vrijgesproken => .onwaarheidBewezen
  | .loopt => .geschorst
  | .geenVervolging => .vrijeBeoordeling

/-- Tegen wie de belediging is gericht (art. 267 en 269). -/
@[artikel "267" 1, artikel "267" 2, artikel "269" 3]
inductive Beledigde where
  /-- Art. 267 lid 1 onder 1°. -/ | koninklijkHuis
  /-- 2°, en lid 2: ambtenaar, ook van een toegelaten vreemde dienst, tijdens of wegens zijn rechtmatige bediening. -/ | ambtenaar
  /-- 3° -/ | openbaarLichaamOfInstelling
  /-- Lid van een algemeen vertegenwoordigend lichaam: uitgezonderd van 2°. -/ | volksvertegenwoordiger
  | ander
  deriving DecidableEq, Repr

/-- Art. 267: mag de gevangenisstraf een derde hoger? -/
@[artikel "267" 1, artikel "267" 2]
def Beledigde.verzwaart : Beledigde → Bool
  | .koninklijkHuis | .ambtenaar | .openbaarLichaamOfInstelling => true
  | _ => false

/-- Art. 267: de straf. De verhoging geldt voor "de voorgaande artikelen van deze titel": art. 261, 262 en 266. -/
@[artikel "267" 1]
def art267_straf (b : Strafbepaling) (tegen : Beledigde) : Strafbepaling :=
  b.derdeHogerAls (tegen.verzwaart && srs!"261 t/m 266".bevat b.plaats.artikel)

/-- Art. 269: is een klacht nodig? Niet in de gevallen van art. 267, en niet bij een volksvertegenwoordiger. -/
@[artikel "269" 1, artikel "269" 2, artikel "269" 3]
def Beledigde.klachtNodig (b : Beledigde) : Bool := !b.verzwaart && b != .volksvertegenwoordiger

/-- **Het Kamerlid krijgt de halve bescherming.** De straf op een belediging stijgt niet, maar de officier kan wel zonder klacht
vervolgen. -/
theorem volksvertegenwoordiger_half : Beledigde.volksvertegenwoordiger.verzwaart = false ∧
    Beledigde.volksvertegenwoordiger.klachtNodig = false ∧
    ∀ b : Beledigde, b.verzwaart = true → b.klachtNodig = false := by
  refine ⟨rfl, rfl, fun b h => ?_⟩; simp [Beledigde.klachtNodig, h]

/-- Art. 262 lid 2 en 268 lid 2: ontzetting van de rechten onder 1° en 2° bij laster en lasterlijke aanklacht. -/
@[artikel "262" 2, artikel "268" 2]
def laster_bijkomend (a : Artikelnr) : Bijkomend := if srs!"262, 268".bevat a then { rechten := rechten1tot2 } else {}

/-- Art. 268 lid 1: lasterlijke aanklacht. -/
@[artikel "268" 1]
def art268 : Strafbepaling := strafbaar sr!"268" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 268 lid 1: een schriftelijke valse klacht of aangifte tegen een bepaald persoon. Een mondelinge die niet op schrift
wordt gesteld, valt onder art. 188. -/
@[artikel "268" 1]
def art268_vervuld (opzet valseKlachtOfAangifte tegenBepaaldPersoon schriftelijk eerAangerand : Bool) : Bool :=
  opzet && valseKlachtOfAangifte && tegenBepaaldPersoon && schriftelijk && eerAangerand

/-- Art. 270 lid 1: smaad tegen een overledene. -/
@[artikel "270" 1]
def art270 : Strafbepaling := strafbaar sr!"270" 1 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 270 lid 1: het zou smaad of smaadschrift zijn als de overledene nog leefde. -/
@[artikel "270" 1]
def art270_vervuld (overleden : Bool) (alsLevend : Belediging) : Bool :=
  overleden && alsLevend.bepaaldFeitTenLaste && alsLevend.opzet && !alsLevend.gerechtvaardigd

/-- Art. 270 lid 2: klacht door een bloed- of aanverwant in de rechte lijn of tot de tweede graad in de zijlijn, of de
echtgenoot. -/
@[artikel "270" 2]
def art270_lid2_klager (rechteLijn echtgenoot : Bool) (zijlijnGraad : Option Nat) : Bool :=
  rechteLijn || echtgenoot || zijlijnGraad.any (decide <| · ≤ 2)

/-- Art. 271 lid 1: een beledigend geschrift of beeld verspreiden. -/
@[artikel "271" 1]
def art271_lid1 : Strafbepaling := strafbaar sr!"271" 1 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 271 lid 2: zo'n geschrift ten gehore brengen. -/
@[artikel "271" 2]
def art271_lid2 : Strafbepaling := strafbaar sr!"271" 2 art271_lid1.straf
/-- Art. 271: welk lid geldt? -/
@[artikel "271" 1, artikel "271" 2]
def art271_toepasselijk (beledigendOfSmadelijk weetOfErnstigVermoeden : Bool) (v : Verspreiding) : Option Strafbepaling :=
  (if v == .tenGehoreBrengen then art271_lid2 else art271_lid1).als (beledigendOfSmadelijk && weetOfErnstigVermoeden)

/-- Art. 271 lid 3: beroepsontzetting bij herhaling binnen twee jaar. -/
@[artikel "271" 3]
def art271_bijkomend (inBeroepBegaan : Bool) (dagenSindsVeroordeling : Option Nat) : Bijkomend :=
  { beroep := inBeroepBegaan && dagenSindsVeroordeling.any fun d => decide (d < jaar 2) }

/-- Art. 271 lid 4: klacht, behalve in de gevallen van art. 267. De uitzondering voor volksvertegenwoordigers (art. 269
lid 3) noemt dit lid niet. -/
@[artikel "271" 4]
def art271_lid4_klachtNodig (tegen : Beledigde) : Bool := !tegen.verzwaart

/-- **Voor het verspreiden van een beledigend pamflet over een Kamerlid is weer wel een klacht nodig.** -/
theorem art271_volksvertegenwoordiger : art271_lid4_klachtNodig .volksvertegenwoordiger = true ∧
    Beledigde.volksvertegenwoordiger.klachtNodig = false := by decide

/-- De strafbepalingen van titel XVI. -/
def titelXVI : List Strafbepaling :=
  [art261_lid1, art261_lid2, art262, art266, art268, art270, art271_lid1, art271_lid2]

/-! ## Titel XVII: schending van geheimen -/

/-- Art. 272: een geheim schenden dat men wegens ambt, beroep of wet moet bewaren. -/
@[artikel "272" 1]
def art272 : Strafbepaling := strafbaar sr!"272" 1 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 272 lid 1: ook na afloop van ambt of beroep. -/
@[artikel "272" 1]
def art272_vervuld (geheim plichtWegensHuidigOfVroegerAmbtBeroepOfWet weetOfMoetVermoeden opzettelijkGeschonden : Bool) : Bool :=
  geheim && plichtWegensHuidigOfVroegerAmbtBeroepOfWet && weetOfMoetVermoeden && opzettelijkGeschonden
/-- Art. 272 lid 2: een klacht als het misdrijf tegen een bepaald persoon is gepleegd. -/
@[artikel "272" 2]
def art272_lid2_klachtNodig (tegenBepaaldPersoon : Bool) : Bool := tegenBepaaldPersoon

/-- Art. 273: bedrijfsgeheimen bekendmaken of gebruiken. -/
@[artikel "273" 1]
def art273 : Strafbepaling := strafbaar sr!"273" 1 (gevangenisOfBoete (maand 6) .vierde)

/-- Art. 273 lid 1: de twee gedragingen. -/
@[artikel "273" 1]
inductive Bedrijfsgeheim where
  /-- 1°: een (oud-)werknemer maakt bijzonderheden bekend waarvan hem geheimhouding is opgelegd. -/
  | doorWerknemer (geheimhoudingOpgelegd : Bool)
  /-- 2°: gegevens, door misdrijf verkregen uit een geautomatiseerd werk van de onderneming, bekendmaken of uit winstbejag
  gebruiken. -/
  | uitComputer (doorMisdrijfVerkregen algemeenBekend nadeelMogelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 273: is het strafbaar? Lid 2: niet als de dader te goeder trouw kon aannemen dat het algemeen belang bekendmaking
eiste. Lid 3: alleen op klacht van het bestuur van de onderneming. -/
@[artikel "273" 1, artikel "273" 2, artikel "273" 3]
def Bedrijfsgeheim.vervolgbaar (b : Bedrijfsgeheim) (opzet algemeenBelangTeGoederTrouw klachtBestuur : Bool) : Bool :=
  opzet && !algemeenBelangTeGoederTrouw && klachtBestuur && match b with
    | .doorWerknemer g => g
    | .uitComputer m b n => m && !b && n

/-- **Een geheim verklappen aan een vreemde staat: zestien maanden in plaats van twaalf** (art. 272 lid 3). Bij een bedrijfsgeheim acht in plaats
van zes (art. 273 lid 4). Verraad van vertrouwelijke gegevens blijft zo ver onder spionage (art. 98d). -/
theorem geheim_mogendheid : (art272.voorMogendheid true).gevangenis = maand 16 ∧ (art273.voorMogendheid true).gevangenis = maand 8 ∧
    (art272.voorMogendheid true).gevangenis < art98d_lid1.gevangenis := by decide

/-- Art. 273a: post openen, inzien of de inhoud bekendmaken door personeel van een openbare vervoersinstelling. -/
@[artikel "273a"]
def art273a : Strafbepaling := strafbaar sr!"273a" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)
/-- Art. 273b lid 1: post verkeerd afgeven, vernietigen, zich toe-eigenen of wijzigen. -/
@[artikel "273b" 1]
def art273b_lid1 : Strafbepaling := strafbaar sr!"273b" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 273b lid 2: zich een stuk of voorwerp met geldswaarde toe-eigenen. -/
@[artikel "273b" 2]
def art273b_lid2 : Strafbepaling := strafbaar sr!"273b" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 273c onder a: een telegram openen, inzien of bekendmaken. -/
@[artikel "273c"]
def art273c_a : Strafbepaling := strafbaar sr!"273c" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde) 1
/-- Art. 273c onder b: een telegram verkeerd afgeven, vernietigen, zich toe-eigenen of wijzigen. -/
@[artikel "273c"]
def art273c_b : Strafbepaling := strafbaar sr!"273c" 0 (gevangenisOfBoete (jaar 4) .vierde) 2
/-- Art. 273d: gegevens overnemen, tappen of bekendmaken door personeel van een communicatieaanbieder. -/
@[artikel "273d" 1]
def art273d : Strafbepaling := strafbaar sr!"273d" 1 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)

/-- Waar de dader werkt. -/
@[artikel "273a", artikel "273b", artikel "273c", artikel "273d"]
inductive Berichtendienst where
  | vervoer
  /-- Een ten algemenen nutte gebezigde telegraafinrichting. -/
  | telegraaf
  /-- Een communicatienetwerk of -dienst; ook een niet-openbare (art. 273d lid 2). -/
  | communicatie (openbaar : Bool)
  deriving DecidableEq, Repr

/-- Wat het personeel met een toevertrouwd bericht doet. -/
@[artikel "273a", artikel "273b", artikel "273c", artikel "273d"]
inductive Berichtfeit where
  /-- Openen, inzien, overnemen, aftappen of bekendmaken. -/
  | inzienOfBekendmaken (opzettelijkEnWederrechtelijk : Bool)
  /-- Verkeerd afgeven, vernietigen, wegmaken, wijzigen of zich toe-eigenen. -/
  | wegmakenOfWijzigen (opzet : Bool)
  /-- Zich iets met geldswaarde toe-eigenen. -/
  | toeeigenenGeldswaarde (opzet : Bool)
  /-- Art. 273d lid 1 onder b: een voorwerp met wederrechtelijk afgetapte gegevens hebben. -/
  | afgetaptVoorwerpHebben (weetOfMoetVermoeden : Bool)
  deriving DecidableEq, Repr

/-- Art. 273a–273e: welke bepaling geldt? Wie een ander opzettelijk zijn gang laat gaan of helpt, krijgt dezelfde straf
(art. 273e), waar art. 49 een medeplichtige twee derde geeft; het feit van die ander is dan de invoer. -/
@[artikel "273a", artikel "273b" 1, artikel "273b" 2, artikel "273c", artikel "273d" 1, artikel "273d" 2, artikel "273e"]
def Berichtfeit.toepasselijk (f : Berichtfeit) : Berichtendienst → Option Strafbepaling
  | .vervoer => match f with
    | .inzienOfBekendmaken o => art273a.als o
    | .wegmakenOfWijzigen o => art273b_lid1.als o
    | .toeeigenenGeldswaarde o => art273b_lid2.als o
    | .afgetaptVoorwerpHebben _ => none
  | .telegraaf => match f with
    | .inzienOfBekendmaken o => art273c_a.als o
    | .wegmakenOfWijzigen o | .toeeigenenGeldswaarde o => art273c_b.als o
    | .afgetaptVoorwerpHebben _ => none
  | .communicatie _ => match f with
    | .inzienOfBekendmaken o => art273d.als o
    | .afgetaptVoorwerpHebben w => art273d.als w
    | _ => none

/-- **Een providermedewerker die berichten wist, valt buiten deze titel.** Voor post en telegrammen is wegmaken of wijzigen
strafbaar met vier jaar; art. 273d noemt alleen kennisnemen, overnemen en bekendmaken. Voor het wissen is art. 350a
nodig. -/
theorem provider_wissen (o : Bool) : (Berichtfeit.wegmakenOfWijzigen true).toepasselijk (.communicatie o) = none ∧
    (Berichtfeit.wegmakenOfWijzigen true).toepasselijk .vervoer = some art273b_lid1 := by cases o <;> decide

/-- De strafbepalingen van titel XVII. -/
def titelXVII : List Strafbepaling := [art272, art273, art273a, art273b_lid1, art273b_lid2, art273c_a, art273c_b, art273d]

/-! ## Titel XVIII: mensenhandel en slavenhandel -/

/-- Art. 273f lid 1: mensenhandel. -/
@[artikel "273f" 1]
def art273f_lid1 : Strafbepaling := strafbaar sr!"273f" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 273f lid 3: verenigde personen, een minderjarige, misbruik van een kwetsbare positie, of geweld. -/
@[artikel "273f" 3]
def art273f_lid3 : Strafbepaling := strafbaar sr!"273f" 3 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 273f lid 4: zwaar letsel of te duchten levensgevaar. -/
@[artikel "273f" 4]
def art273f_lid4 : Strafbepaling := strafbaar sr!"273f" 4 (gevangenisOfBoete (jaar 18) .vijfde)
/-- Art. 273f lid 5: de dood. -/
@[artikel "273f" 5]
def art273f_lid5 : Strafbepaling := strafbaar sr!"273f" 5 levenslangOfBoete

/-- De middelen van art. 273f lid 1 onder 1°. -/
@[artikel "273f" 1, artikel "273f" 6]
inductive Uitbuitingsmiddel where
  | dwangGeweldOfDreiging | afpersing | fraude | misleiding | misbruikVanOverwicht
  /-- Lid 6: ook een situatie zonder andere werkelijke of aanvaardbare keuze. -/
  | misbruikKwetsbarePositie
  /-- Betalingen of voordelen voor de instemming van wie zeggenschap over de ander heeft. -/
  | betalingVoorInstemming
  deriving DecidableEq, Repr

/-- Art. 273f lid 2: vormen van uitbuiting ("ten minste"). -/
@[artikel "273f" 2]
inductive Uitbuiting where
  | prostitutie | andereSeksueleUitbuiting
  /-- Gedwongen of verplichte arbeid of diensten, ook bedelarij. -/
  | gedwongenArbeid
  | slavernijOfVergelijkbaar | dienstbaarheid | strafbareActiviteiten
  /-- Een andere vorm; de opsomming is niet uitputtend. -/
  | anders (uitbuitend : Bool)
  deriving DecidableEq, Repr

/-- Art. 273f lid 2: is het uitbuiting? -/
@[artikel "273f" 2]
def Uitbuiting.geldt : Uitbuiting → Bool
  | .anders u => u
  | _ => true

/-- Art. 273f lid 1: de negen gedragingen. -/
@[artikel "273f" 1]
inductive Mensenhandelfeit where
  /-- 1° en 2°: werven, vervoeren, overbrengen, huisvesten, opnemen of de controle overdragen, met oogmerk van uitbuiting of
  orgaanverwijdering. Een middel is alleen nodig bij een meerderjarige. -/
  | werven (oogmerk : Bool)
  /-- 3°: aanwerven, meenemen of ontvoeren voor seksuele handelingen tegen betaling in een ander land. -/
  | naarAnderLand (oogmerk : Bool)
  /-- 4°: met een middel dwingen of bewegen tot arbeid, diensten of orgaanafstand, of onder die omstandigheden een handeling
  verrichten waarvan hij weet of moet vermoeden dat de ander zich daardoor beschikbaar stelt. -/
  | totArbeidOfOrgaan
  /-- 5°: een minderjarige brengen tot seksuele handelingen of orgaanafstand tegen betaling. -/
  | minderjarigeBeschikbaar
  /-- 6°: opzettelijk voordeel trekken uit uitbuiting. -/
  | voordeelUitbuiting (opzet : Bool)
  /-- 7°: opzettelijk voordeel trekken uit orgaanverwijdering onder de omstandigheden van 1°. -/
  | voordeelOrgaan (opzet weetOfMoetVermoeden : Bool)
  /-- 8°: opzettelijk voordeel trekken uit betaalde seksuele handelingen of orgaanafstand van een minderjarige. -/
  | voordeelMinderjarige (opzet : Bool)
  /-- 9°: met een middel dwingen of bewegen tot afdracht van de opbrengst. -/
  | afdracht
  deriving DecidableEq, Repr

/-- De feiten van art. 273f. -/
@[artikel "273f"]
structure Mensenhandel where
  feit : Mensenhandelfeit
  middel : Option Uitbuitingsmiddel := none
  leeftijd : Nat
  personen : Nat := 1
  geweld : Bool := false
  zwaarLetselOfLevensgevaar : Bool := false
  dood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 273f lid 1: zijn de bestanddelen vervuld? -/
@[artikel "273f" 1]
def Mensenhandel.vervuld (m : Mensenhandel) : Bool :=
  let minderjarig := decide (m.leeftijd < 18)
  match m.feit with
  | .werven o => o && (m.middel.isSome || minderjarig)
  | .naarAnderLand o => o
  | .totArbeidOfOrgaan | .afdracht => m.middel.isSome
  | .minderjarigeBeschikbaar => minderjarig
  | .voordeelUitbuiting o => o
  | .voordeelOrgaan o w => o && w
  | .voordeelMinderjarige o => o && minderjarig

/-- Art. 273f lid 1 en 3 tot en met 5: welk lid bepaalt de straf? -/
@[artikel "273f" 1, artikel "273f" 3, artikel "273f" 4, artikel "273f" 5]
def Mensenhandel.toepasselijk (m : Mensenhandel) : Option Strafbepaling :=
  (if m.dood then art273f_lid5
    else if m.zwaarLetselOfLevensgevaar then art273f_lid4
    else if 2 ≤ m.personen || m.leeftijd < 18 || m.middel == some .misbruikKwetsbarePositie || m.geweld then art273f_lid3
    else art273f_lid1).als m.vervuld

/-- **Voor de onderdelen over minderjarigen bestaat de straf van twaalf jaar niet.** Onder 2°, 5° en 8° eisen dat het
slachtoffer minderjarig is, en lid 3 onder 2° maakt daar steeds vijftien jaar van. -/
theorem mensenhandel_minderjarig (m : Mensenhandel) (h : m.leeftijd < 18) (hv : m.vervuld = true) :
    m.toepasselijk ≠ some art273f_lid1 := by
  unfold Mensenhandel.toepasselijk
  simp only [hv, Strafbepaling.als, ite_true, h, decide_true]
  repeat' split
  all_goals first | decide | simp_all

/-- Art. 273f lid 7: art. 254a geldt ook hier. -/
@[artikel "273f" 7]
def art273f_bijkomend (inBeroepBegaan : Bool) : Bijkomend := art254a_straffen inBeroepBegaan

/-- Art. 273g lid 1: betaalde seks met iemand van wie men weet of moet vermoeden dat die daartoe is gebracht met een middel van
art. 273f. -/
@[artikel "273g" 1]
def art273g_lid1 : Strafbepaling := strafbaar sr!"273g" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 273g lid 2: met een minderjarige. -/
@[artikel "273g" 2]
def art273g_lid2 : Strafbepaling := strafbaar sr!"273g" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 273g: welk lid geldt? -/
@[artikel "273g" 1, artikel "273g" 2]
def art273g_toepasselijk (handelingen weetOfErnstigVermoeden onderMiddelArt273f : Bool) (leeftijd : Nat) : Option Strafbepaling :=
  (if leeftijd < 18 then art273g_lid2 else art273g_lid1).als (handelingen && weetOfErnstigVermoeden && onderMiddelArt273f)

/-- Art. 274: slavenhandel. -/
@[artikel "274"]
def art274 : Strafbepaling := strafbaar sr!"274" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 275 lid 1: schipper op een slavenschip. -/
@[artikel "275" 1]
def art275_lid1 : Strafbepaling := strafbaar sr!"275" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 275 lid 2: het vervoer heeft een of meer slaven gedood. -/
@[artikel "275" 2]
def art275_lid2 : Strafbepaling := strafbaar sr!"275" 2 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 276: schepeling op een slavenschip. -/
@[artikel "276"]
def art276 : Strafbepaling := strafbaar sr!"276" 0 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 277: meewerken aan verhuur, bevrachting of verzekering van een slavenschip. -/
@[artikel "277"]
def art277 : Strafbepaling := strafbaar sr!"277" 0 (gevangenisOfBoete (jaar 8) .vijfde)

/-- Wat iemand aan de slavenhandel bijdraagt. -/
@[artikel "274", artikel "275", artikel "276", artikel "277"]
inductive Slavenhandelrol where
  /-- Handelt voor eigen of vreemde rekening, of neemt opzettelijk deel. -/
  | handelaar
  | schipper (weetBestemming slavenGestorven : Bool)
  /-- Neemt dienst terwijl hij het weet, of blijft vrijwillig nadat hij het hoorde. -/
  | schepeling (weetBestemming : Bool)
  | verhuurOfVerzekering (weetBestemming : Bool)
  deriving DecidableEq, Repr

/-- Art. 274–277: welke bepaling geldt? -/
@[artikel "274", artikel "275" 1, artikel "275" 2, artikel "276", artikel "277"]
def Slavenhandelrol.toepasselijk : Slavenhandelrol → Option Strafbepaling
  | .handelaar => some art274
  | .schipper w d => (if d then art275_lid2 else art275_lid1).als w
  | .schepeling w => art276.als w
  | .verhuurOfVerzekering w => art277.als w

/-- **Mensenhandel weegt zwaarder dan slavenhandel.** Beide beginnen bij twaalf jaar, maar alleen mensenhandel kent verzwaring
bij letsel of een minderjarige. Sterven de slachtoffers, dan staat op slavenhandel hoogstens vijftien jaar en op
mensenhandel levenslang. -/
theorem slavenhandel_lichter : art274.straf = art273f_lid1.straf ∧ art275_lid2.straf.levenslang = false ∧
    art273f_lid5.straf.levenslang = true := by decide

/-! ## Art. 278–281: mensenroof, onttrekking en schaking -/

/-- Art. 278: mensenroof. -/
@[artikel "278"]
def art278 : Strafbepaling := strafbaar sr!"278" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 278: iemand over de grens van het Rijk in Europa voeren met een van twee oogmerken. -/
@[artikel "278"]
def art278_vervuld (overDeGrensGevoerd oogmerkMachtVanAnder oogmerkHulpeloos : Bool) : Bool :=
  overDeGrensGevoerd && (oogmerkMachtVanAnder || oogmerkHulpeloos)

/-- Art. 279 lid 1: een minderjarige aan het gezag onttrekken. -/
@[artikel "279" 1]
def art279_lid1 : Strafbepaling := strafbaar sr!"279" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 279 lid 2: met list of geweld, of een kind onder de twaalf. -/
@[artikel "279" 2]
def art279_lid2 : Strafbepaling := strafbaar sr!"279" 2 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 279: welk lid geldt? -/
@[artikel "279" 1, artikel "279" 2]
def art279_toepasselijk (opzettelijkOnttrokken listGeweldOfBedreiging : Bool) (leeftijd : Nat) : Option Strafbepaling :=
  (if listGeweldOfBedreiging || leeftijd < 12 then art279_lid2 else art279_lid1).als
    (opzettelijkOnttrokken && decide (leeftijd < 18))

/-- Art. 280 lid 1: een onttrokken of weggelopen minderjarige verbergen. -/
@[artikel "280" 1]
def art280 : Strafbepaling := strafbaar sr!"280" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 280 lid 1: jonger dan twaalf. -/
@[artikel "280" 1]
def art280_onder12 : Strafbepaling := strafbaar sr!"280" 1 (gevangenisOfBoete (jaar 6) .vierde)

/-- Waarom verbergen toch mag (art. 280 lid 2). -/
@[artikel "280" 2, artikel "280" 3]
structure Opvang where
  /-- a: de verblijfplaats onverwijld aan de raad voor de kinderbescherming gemeld. -/
  gemeldBijRaad : Bool := false
  /-- b: een jeugdhulpaanbieder die volgens de Jeugdwet handelt. -/
  jeugdhulpVolgensJeugdwet : Bool := false
  /-- c: zorgvuldige hulpverlening. -/
  hulpverlening : Bool := false
  /-- Lid 3: onverwijld gemeld dat hulp wordt verleend, met identiteit en verblijfplaats van de hulpverlener. -/
  onverwijldGemeldAanGezag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 280 lid 2 en 3: geldt een uitzondering? De meldingen van lid 3 zijn "bestanddelen" van zorgvuldige hulp. -/
@[artikel "280" 2, artikel "280" 3]
def Opvang.toegestaan (o : Opvang) : Bool :=
  o.gemeldBijRaad || o.jeugdhulpVolgensJeugdwet || (o.hulpverlening && o.onverwijldGemeldAanGezag)

/-- Art. 280: welke straf geldt? Lid 4 stelt toegelaten vreemde functionarissen gelijk met justitie en politie. -/
@[artikel "280" 1, artikel "280" 2, artikel "280" 4]
def art280_toepasselijk (opzet onttrokkenOfWeggelopen verborgenOfOnttrokkenAanNasporing : Bool) (leeftijd : Nat)
    (o : Opvang := {}) : Option Strafbepaling :=
  (if leeftijd < 12 then art280_onder12 else art280).als
    (opzet && onttrokkenOfWeggelopen && verborgenOfOnttrokkenAanNasporing && decide (leeftijd < 18) && !o.toegestaan)

/-- Art. 281 lid 1 onder 1°: schaking van een minderjarige vrouw met haar toestemming. -/
@[artikel "281" 1]
def art281_onder1 : Strafbepaling := strafbaar sr!"281" 1 (gevangenisOfBoete (jaar 6) .vierde) 1
/-- Art. 281 lid 1 onder 2°: schaking van een vrouw door list of geweld. -/
@[artikel "281" 1]
def art281_onder2 : Strafbepaling := strafbaar sr!"281" 1 (gevangenisOfBoete (jaar 9) .vijfde) 2
/-- Art. 281 lid 1: welk onderdeel geldt? Het oogmerk is zich haar bezit te verzekeren, in of buiten echt. -/
@[artikel "281" 1]
def art281_toepasselijk (vrouwWeggevoerd oogmerkBezit listGeweldOfBedreiging minderjarig zonderWilOuders metHaarToestemming :
    Bool) : Option Strafbepaling :=
  art281_onder2.als (vrouwWeggevoerd && oogmerkBezit && listGeweldOfBedreiging) <|>
    art281_onder1.als (vrouwWeggevoerd && oogmerkBezit && minderjarig && zonderWilOuders && metHaarToestemming)

/-- Wie bij schaking klaagt (art. 281 lid 3). -/
@[artikel "281" 3]
inductive SchakingKlager where
  | vrouw
  /-- Iemand wiens toestemming zij voor een huwelijk nodig heeft. -/
  | huwelijkstoestemminggever
  | echtgenoot
  deriving DecidableEq, Repr

/-- Art. 281 lid 2 en 3: alleen op klacht, van de juiste persoon. -/
@[artikel "281" 2, artikel "281" 3]
def SchakingKlager.bevoegd (minderjarigBijWegvoering : Bool) : SchakingKlager → Bool
  | .vrouw => true
  | .huwelijkstoestemminggever => minderjarigBijWegvoering
  | .echtgenoot => !minderjarigBijWegvoering

/-- Art. 281 lid 4: is de schaker met haar getrouwd, dan pas veroordeling na nietigverklaring van het
huwelijk. Dat geldt ook na list of geweld (lid 1 onder 2°). -/
@[artikel "281" 4]
def art281_lid4_veroordelingMogelijk (metHaarGetrouwd huwelijkNietigVerklaard : Bool) : Bool :=
  !metHaarGetrouwd || huwelijkNietigVerklaard

/-! ## Art. 282–283: vrijheidsberoving en gijzeling -/

/-- Art. 282 lid 1: wederrechtelijke vrijheidsberoving. -/
@[artikel "282" 1]
def art282_lid1 : Strafbepaling := strafbaar sr!"282" 1 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 282 lid 2: zwaar letsel. -/
@[artikel "282" 2]
def art282_lid2 : Strafbepaling := strafbaar sr!"282" 2 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 282 lid 3: de dood. -/
@[artikel "282" 3]
def art282_lid3 : Strafbepaling := strafbaar sr!"282" 3 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 282a lid 1: gijzeling. -/
@[artikel "282a" 1]
def art282a_lid1 : Strafbepaling := strafbaar sr!"282a" 1 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 282a lid 2: met de dood als gevolg. -/
@[artikel "282a" 2]
def art282a_lid2 : Strafbepaling := strafbaar sr!"282a" 2 levenslangOfBoete
/-- Art. 282b lid 1: vrijheidsberoving met een terroristisch oogmerk. -/
@[artikel "282b" 1]
def art282b : Strafbepaling := strafbaar sr!"282b" 1 levenslangOfBoete
/-- Art. 282c lid 1: samenspanning daartoe. -/
@[artikel "282c" 1]
def art282c_lid1 : Strafbepaling := strafbaar sr!"282c" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 282c lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "282c" 2]
def art282c_lid2 : Strafbepaling := strafbaar sr!"282c" 2 art282c_lid1.straf
/-- Art. 283 lid 1: vrijheidsberoving door schuld. -/
@[artikel "283" 1]
def art283_lid1 : Strafbepaling := strafbaar sr!"283" 1 (gevangenisOfBoete (maand 6) .tweede)
/-- Art. 283 lid 2: zwaar letsel. -/
@[artikel "283" 2]
def art283_lid2 : Strafbepaling := strafbaar sr!"283" 2 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 283 lid 3: de dood. -/
@[artikel "283" 3]
def art283_lid3 : Strafbepaling := strafbaar sr!"283" 3 (gevangenisOfBoete (jaar 2) .vierde)

/-- De feiten bij vrijheidsberoving. -/
@[artikel "282", artikel "282a", artikel "282b", artikel "283"]
structure Vrijheidsberoving where
  schuld : Schuld
  wederrechtelijk : Bool := true
  /-- Zelf beroven of beroofd houden, of daarvoor opzettelijk een plaats verschaffen (art. 282 lid 4). -/
  plaatsVerschaft : Bool := false
  /-- Art. 282a: oogmerk een ander te dwingen iets te doen of niet te doen. -/
  oogmerkDwingen : Bool := false
  oogmerk : Oogmerk := {}
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 282–283: welke bepaling geldt? Een plaats verschaffen telt als zelf plegen, ook bij gijzeling. -/
@[artikel "282" 1, artikel "282" 2, artikel "282" 3, artikel "282" 4, artikel "282a" 1, artikel "282a" 2, artikel "282a" 3,
  artikel "282b" 1, artikel "282b" 2, artikel "283" 1, artikel "283" 2, artikel "283" 3]
def Vrijheidsberoving.toepasselijk (v : Vrijheidsberoving) : Option Strafbepaling :=
  if !v.wederrechtelijk then none else match v.schuld with
  | .geen => none
  | .schuld => if v.plaatsVerschaft then none else some (match v.gevolg with
      | .dood => art283_lid3 | .zwaarLetsel => art283_lid2 | _ => art283_lid1)
  | .opzet => some <|
      if v.oogmerk.terroristisch then art282b
      else if v.oogmerkDwingen then if v.gevolg == .dood then art282a_lid2 else art282a_lid1
      else match v.gevolg with | .dood => art282_lid3 | .zwaarLetsel => art282_lid2 | _ => art282_lid1

/-- **Zwaar letsel bij een gijzeling verhoogt de straf niet, bij een gewone vrijheidsberoving met een jaar.** -/
theorem gijzeling_letsel :
    let g (l : Letselgevolg) : Vrijheidsberoving := { schuld := .opzet, oogmerkDwingen := true, gevolg := l }
    (g .geen).toepasselijk = (g .zwaarLetsel).toepasselijk ∧ art282_lid2.gevangenis = art282_lid1.gevangenis + jaar 1 := by
  decide

/-! ## Art. 284–285d: dwang, bedreiging, belaging -/

/-- Art. 284: dwang. -/
@[artikel "284" 1]
def art284 : Strafbepaling := strafbaar sr!"284" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 284a: dwang door bedreiging met diefstal of afpersing van splijtstof. -/
@[artikel "284a"]
def art284a : Strafbepaling := strafbaar sr!"284a" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)

/-- Waarmee iemand een ander dwingt iets te doen, niet te doen of te dulden. -/
@[artikel "284" 1, artikel "284a"]
inductive Dwangmiddel where
  /-- Art. 284 lid 1 onder 1°: geweld, een andere feitelijkheid of bedreiging daarmee, tegen hem of derden. -/
  | geweldFeitelijkheidOfBedreiging (wederrechtelijk : Bool)
  /-- Onder 2°: bedreiging met smaad of smaadschrift. -/
  | bedreigingMetSmaad
  /-- Art. 284a: splijtstof als bedoeld in de Kernenergiewet. -/
  | bedreigingMetSplijtstofdiefstal (wederrechtelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 284 en 284a: welke bepaling geldt? -/
@[artikel "284" 1, artikel "284a"]
def Dwangmiddel.toepasselijk : Dwangmiddel → Option Strafbepaling
  | .geweldFeitelijkheidOfBedreiging w => art284.als w
  | .bedreigingMetSmaad => some art284
  | .bedreigingMetSplijtstofdiefstal w => art284a.als w

/-- Art. 284 lid 2: bij bedreiging met smaad alleen op klacht. -/
@[artikel "284" 2]
def Dwangmiddel.klachtNodig (d : Dwangmiddel) : Bool := d == .bedreigingMetSmaad

/-- **Dreigen met gestolen splijtstof is lichter dan dreigen met een klap.** Anderhalf jaar tegen twee. -/
theorem art284a_lichter : art284a.gevangenis < art284.gevangenis := by decide

/-- Art. 285 lid 1: bedreiging met een zwaar misdrijf. -/
@[artikel "285" 1]
def art285_lid1 : Strafbepaling := strafbaar sr!"285" 1 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 285 lid 2: schriftelijk en onder een bepaalde voorwaarde. -/
@[artikel "285" 2]
def art285_lid2 : Strafbepaling := strafbaar sr!"285" 2 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 285 lid 3: bedreiging met een terroristisch misdrijf. -/
@[artikel "285" 3]
def art285_lid3 : Strafbepaling := strafbaar sr!"285" 3 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 285 lid 1: de misdrijven waarmee dreigen strafbaar is, op hun plaats in het wetboek: openlijk geweld (141), geweld
tegen een internationaal beschermd persoon (117, 117a, 117b), gevaar voor de algemene veiligheid (titel VII; daaronder
brandstichting), opzetaanranding (241), opzetverkrachting (243), misdrijven tegen het leven (titel XIX), gijzeling (282a) en zware
mishandeling (302, 303). -/
@[artikel "285" 1]
def art285_lid1_misdrijf (a : Artikelnr) : Bool :=
  srs!"117 t/m 117b, 141, 157 t/m 175b, 241, 243, 282a, 287 t/m 294, 302, 303".bevat a

/-- Beroepen die art. 285 lid 5 en 285d lid 2 extra beschermen. -/
@[artikel "285" 5, artikel "285d" 2]
inductive BeschermdeFunctie where
  | ministerOfStaatssecretaris | commissarisVanDeKoning | gedeputeerde | burgemeester | wethouder | volksvertegenwoordiger
  | rechterlijkAmbtenaar | advocaat
  /-- Journalist of publicist in het kader van nieuwsgaring. -/
  | journalistOfPublicist
  | politie | buitengewoonOpsporingsambtenaar
  deriving DecidableEq, Repr

/-- Een bedreiging. -/
@[artikel "285"]
structure Bedreiging where
  met : Wetsplaats
  /-- Het oogmerk waarmee het bedreigde misdrijf zou worden begaan. -/
  oogmerkBedreigdFeit : Oogmerk := {}
  schriftelijkOnderVoorwaarde : Bool := false
  /-- Lid 4: om een terroristisch misdrijf voor te bereiden of gemakkelijk te maken. -/
  oogmerkVoorbereiden : Bool := false
  /-- Lid 5: tegen iemand in deze hoedanigheid. -/
  tegen : Option BeschermdeFunctie := none
  deriving DecidableEq, Repr

/-- Art. 285: de straf. Lid 4 en lid 5 verhogen elk "de op het feit gestelde gevangenisstraf"; samen geeft dat hier één
derde (interpretatiekeuze, zoals bij art. 254; de andere lezing stapelt). -/
@[artikel "285" 1, artikel "285" 2, artikel "285" 3, artikel "285" 4, artikel "285" 5]
def Bedreiging.toepasselijk (b : Bedreiging) : Option Strafbepaling :=
  let basis := if terroristischMisdrijf b.met b.oogmerkBedreigdFeit then some art285_lid3
    else (if b.schriftelijkOnderVoorwaarde then art285_lid2 else art285_lid1).als (art285_lid1_misdrijf b.met.artikel)
  basis.map fun s =>
    if b.oogmerkVoorbereiden then strafbaar sr!"285" 4 s.straf.terroristischVoorbereidend
    else if b.tegen.isSome then strafbaar sr!"285" 5 s.straf.derdeHoger else s

/-- **Dreigen met ontvoering of een pak slaag is op zichzelf niet strafbaar.** Art. 285 noemt gijzeling, geen gewone
vrijheidsberoving (art. 282), en zware mishandeling, geen gewone (art. 300). Pas als de dreiging iemand ergens toe dwingt,
volgt art. 284. -/
theorem bedreiging_gaten : ({ met := art282_lid1.plaats } : Bedreiging).toepasselijk = none ∧
    ({ met := { artikel := sr!"300" } } : Bedreiging).toepasselijk = none ∧
    ({ met := art282a_lid1.plaats } : Bedreiging).toepasselijk = some art285_lid1 := by decide

/-- **Dreigen een kind te verkrachten staat niet in art. 285, dreigen een volwassene te verkrachten wel.** Lid 1 noemt art. 241 en 243, niet
art. 245 tot en met 250. De dreiging is alleen strafbaar als het bedreigde feit ook art. 243 oplevert: seks waarvan de dader weet dat het kind
die niet wil. -/
theorem bedreiging_kind : ([art245_lid1, art246_lid1, art247_lid1, art248_lid1, art249_lid1, art250_lid2].all fun b =>
      ({ met := b.plaats } : Bedreiging).toepasselijk == none) = true ∧
    ({ met := art243_lid1.plaats } : Bedreiging).toepasselijk = some art285_lid1 := by decide

/-- Art. 285a: een getuige beïnvloeden. -/
@[artikel "285a" 1]
def art285a : Strafbepaling := strafbaar sr!"285a" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 285a: zich zo uiten dat iemand kennelijk niet vrij is bij een rechter of ambtenaar naar waarheid of geweten te
verklaren; ook bij internationale gerechten en toegelaten vreemde functionarissen (lid 2). -/
@[artikel "285a" 1, artikel "285a" 2]
def art285a_vervuld (opzettelijkGeuit kennelijkOmTeBeinvloeden weetOfErnstigVermoedenVanVerklaring : Bool) : Bool :=
  opzettelijkGeuit && kennelijkOmTeBeinvloeden && weetOfErnstigVermoedenVanVerklaring

/-- Art. 285b: belaging. -/
@[artikel "285b" 1]
def art285b : Strafbepaling := strafbaar sr!"285b" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 285b: de bestanddelen; vervolging alleen op klacht (lid 2). -/
@[artikel "285b" 1, artikel "285b" 2]
def art285b_vervolgbaar (wederrechtelijk stelselmatig opzettelijkInbreukLevenssfeer oogmerkDwingenOfVrees klacht : Bool) : Bool :=
  wederrechtelijk && stelselmatig && opzettelijkInbreukLevenssfeer && oogmerkDwingenOfVrees && klacht

/-- Art. 285c: iemand uit of naar Nederland lokken om hem te dwingen. -/
@[artikel "285c"]
def art285c : Strafbepaling := strafbaar sr!"285c" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 285c: het oogmerk is een misdrijf van art. 284. -/
@[artikel "285c"]
def art285c_vervuld (opzettelijkGelokt oogmerkArt284 : Bool) : Bool := opzettelijkGelokt && oogmerkArt284

/-- Art. 285d lid 1: persoonsgegevens gebruiken om te intimideren. -/
@[artikel "285d" 1]
def art285d_lid1 : Strafbepaling := strafbaar sr!"285d" 1 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 285d lid 2: tegen iemand met een beschermde functie: een derde hoger. -/
@[artikel "285d" 2]
def art285d_lid2 : Strafbepaling := strafbaar sr!"285d" 2 art285d_lid1.straf.derdeHoger
/-- Art. 285d: welk lid geldt? Het oogmerk is vrees, ernstige overlast of ernstige hinder in ambt of beroep. -/
@[artikel "285d" 1, artikel "285d" 2]
def art285d_toepasselijk (gegevensVerschaftOfVerspreid oogmerk : Bool) (tegen : Option BeschermdeFunctie) : Option Strafbepaling :=
  (if tegen.isSome then art285d_lid2 else art285d_lid1).als (gegevensVerschaftOfVerspreid && oogmerk)

/-! ## Art. 285ba: conversiehandelingen (sinds 1 januari 2027) -/

/-- Art. 285ba lid 1: iemand onder de achttien van seksuele gerichtheid of genderidentiteit willen veranderen. -/
@[artikel "285ba" 1]
def art285ba_lid1 : Strafbepaling := strafbaar sr!"285ba" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 285ba lid 3: hetzelfde bij een meerderjarige, door misbruik van feitelijk overwicht. -/
@[artikel "285ba" 3]
def art285ba_lid3 : Strafbepaling := strafbaar sr!"285ba" 3 art285ba_lid1.straf
/-- Art. 285ba lid 4: zulke diensten openlijk aanbieden (a), of rechtstreeks aan een minderjarige (b). -/
@[artikel "285ba" 4]
def art285ba_lid4 : Strafbepaling := strafbaar sr!"285ba" 4 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 285ba lid 5: gewoonte of verenigde personen. -/
@[artikel "285ba" 5]
def art285ba_lid5 : Strafbepaling := strafbaar sr!"285ba" 5 (gevangenisOfBoete (jaar 2) .vierde)

/-- Waar de handelingen op zijn gericht (art. 285ba lid 1 en 2). -/
@[artikel "285ba" 1, artikel "285ba" 2]
inductive Conversieoogmerk where
  /-- Seksuele gerichtheid of genderidentiteit veranderen of onderdrukken. -/
  | veranderenOfOnderdrukken
  /-- Lid 2: oproepen tot terughoudendheid, voorzichtigheid of reflectie bij een sociale of medische transitie. -/
  | reflectieBijTransitie
  | ander
  deriving DecidableEq, Repr

/-- De feiten van art. 285ba. -/
@[artikel "285ba"]
structure Conversiehandeling where
  oogmerk : Conversieoogmerk
  /-- In de uitoefening van ambt, beroep of bedrijf, of in het verband van een organisatie. -/
  beroepOfOrganisatie : Bool
  /-- Stelselmatig of anderszins indringend. -/
  stelselmatigOfIndringend : Bool := true
  leeftijd : Nat
  misbruikOverwicht : Bool := false
  gewoonte : Bool := false
  personen : Nat := 1
  /-- Lid 7: een arts of andere zorgverlener die volgens zijn zorgvuldigheidseisen handelt. -/
  zorgvuldigeZorgverlener : Bool := false
  deriving DecidableEq, Repr

/-- Art. 285ba lid 1, 2, 3, 5 en 7: welk lid geldt voor de handeling zelf? -/
@[artikel "285ba" 1, artikel "285ba" 2, artikel "285ba" 3, artikel "285ba" 5, artikel "285ba" 7]
def Conversiehandeling.toepasselijk (c : Conversiehandeling) : Option Strafbepaling :=
  let minderjarig := decide (c.leeftijd < 18)
  (if c.gewoonte || 2 ≤ c.personen then art285ba_lid5 else if minderjarig then art285ba_lid1 else art285ba_lid3).als
    (c.oogmerk == .veranderenOfOnderdrukken && c.beroepOfOrganisatie && c.stelselmatigOfIndringend && (minderjarig || c.misbruikOverwicht) &&
      !c.zorgvuldigeZorgverlener)

/-- Art. 285ba lid 4: het aanbod van zulke diensten. -/
@[artikel "285ba" 4]
def art285ba_aanbod (openlijk rechtstreeks : Bool) (leeftijd : Nat) : Option Strafbepaling :=
  art285ba_lid4.als (openlijk || (rechtstreeks && decide (leeftijd < 18)))

/-- Art. 285ba lid 6: beroepsontzetting. -/
@[artikel "285ba" 6]
def art285ba_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { beroep := inBeroepBegaan }

/-- **Ouders die hun kind zelf willen "genezen", blijven buiten het verbod; de genezer die zij inhuren niet.** Het verbod geldt alleen in ambt,
beroep, bedrijf of organisatie. Doen vader en moeder het samen, dan helpt ook lid 5 niet, want dat bouwt op lid 1. -/
theorem art285ba_ouders (l n : Nat) (g : Bool) :
    ({ oogmerk := .veranderenOfOnderdrukken, beroepOfOrganisatie := false, leeftijd := l, personen := n, gewoonte := g } :
      Conversiehandeling).toepasselijk = none ∧
    ({ oogmerk := .veranderenOfOnderdrukken, beroepOfOrganisatie := true, leeftijd := 17 } : Conversiehandeling).toepasselijk =
      some art285ba_lid1 := by
  refine ⟨by simp [Conversiehandeling.toepasselijk, Strafbepaling.als], by decide⟩

/-- Wie tot nadenken over een transitie oproept, is niet strafbaar, ook niet als hij dat stelselmatig en beroepsmatig doet. -/
theorem art285ba_reflectie (c : Conversiehandeling) (h : c.oogmerk = .reflectieBijTransitie) : c.toepasselijk = none := by
  simp [Conversiehandeling.toepasselijk, h, Strafbepaling.als]

/-- **Een volwassene die er zelf om vraagt, mag worden behandeld, maar niemand mag dat openlijk aanbieden.** -/
theorem art285ba_volwassene (l : Nat) (h : 18 ≤ l) :
    ({ oogmerk := .veranderenOfOnderdrukken, beroepOfOrganisatie := true, leeftijd := l } : Conversiehandeling).toepasselijk = none ∧
    art285ba_aanbod true false l = some art285ba_lid4 ∧ art285ba_aanbod false true l = none := by
  have : ¬ l < 18 := by omega
  simp [Conversiehandeling.toepasselijk, art285ba_aanbod, Strafbepaling.als, this]

/-! ## Bijkomende straffen en overzicht -/

/-- Art. 286 en 286a: de bijkomende straffen van titel XVIII. -/
@[artikel "286", artikel "286a"]
def art286_bijkomend (p : Wetsplaats) : Bijkomend :=
  if srs!"274 t/m 282".bevat p.artikel || (p.artikel == sr!"285" && (p.lid == 1 || p.lid == 2)) ||
      (p.artikel == sr!"285ba" && decide (1 ≤ p.lid ∧ p.lid ≤ 4)) then { rechten := rechten1_2_4 }
  else if srs!"282b, 282c".bevat p.artikel || (p.artikel == sr!"285" && p.lid == 3) then { rechten := [.kiesrecht] }
  else {}

/-- **De gijzelnemer houdt al zijn rechten.** De reeks "274-282" van art. 286 eindigt vóór art. 282a, en art. 286a begint bij
282b. Op gijzeling staat meer straf dan op vrijheidsberoving, maar alleen bij de laatste kan de rechter ontzetten. -/
theorem art286_zonderGijzeling : art286_bijkomend art282a_lid1.plaats = {} ∧ art286_bijkomend art282a_lid2.plaats = {} ∧
    art286_bijkomend art282_lid1.plaats ≠ {} ∧ art282_lid1.gevangenis < art282a_lid1.gevangenis := by decide

/-- **Wie met een aanslag dreigt, houdt zijn recht op een ambt; wie met brandstichting dreigt niet.** Sinds 1 januari 2026 geldt art. 286 ook voor de gewone bedreiging (lid 1),
maar bij lid 3 kan de rechter alleen het kiesrecht ontnemen. -/
theorem art286_bedreiging : (art286_bijkomend art285_lid1.plaats).rechten = rechten1_2_4 ∧
    (art286_bijkomend art285_lid3.plaats).rechten = [.kiesrecht] := by decide

/-- **Bevinding: wie van conversiehandelingen een gewoonte maakt, houdt zijn rechten.** Art. 286 noemt art. 285ba lid 1 tot en met 4 (Stb. 2026, 294, art. I onder C), niet de zwaardere vorm van
lid 5. -/
theorem art286_conversie : [art285ba_lid1, art285ba_lid3, art285ba_lid4].all (fun b => (art286_bijkomend b.plaats).rechten == rechten1_2_4) = true ∧
    art286_bijkomend art285ba_lid5.plaats = {} ∧ art285ba_lid1.gevangenis < art285ba_lid5.gevangenis := by decide

/-- De strafbepalingen van titel XVIII. -/
def titelXVIII : List Strafbepaling :=
  [art273f_lid1, art273f_lid3, art273f_lid4, art273f_lid5, art273g_lid1, art273g_lid2, art274, art275_lid1, art275_lid2,
   art276, art277, art278, art279_lid1, art279_lid2, art280, art280_onder12, art281_onder1, art281_onder2, art282_lid1,
   art282_lid2, art282_lid3, art282a_lid1, art282a_lid2, art282b, art282c_lid1, art282c_lid2, art283_lid1, art283_lid2,
   art283_lid3, art284, art284a, art285_lid1, art285_lid2, art285_lid3, art285a, art285b, art285ba_lid1,
   art285ba_lid3, art285ba_lid4, art285ba_lid5, art285c, art285d_lid1,
   art285d_lid2]

end Wetgeving.WetboekVanStrafrecht
