import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Gemeengevaar
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.ToegangHandelaar

/-!
# Wetboek van Strafrecht, Boek 3, titel I en II: algemene veiligheid en openbare orde (art. 424–442a)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De bestanddelen van art. 424, 426bis, 427, 429, 431, 437, 437bis en 437ter staan in `Overtredingen`, omdat de APV ermee
rekent; hier staan hun plaats en straf naast die van de overige artikelen. Art. 430b was tot 1 juli 2024 art. 453. Art. 429bis, 429sexies en 435f zijn vervallen,
net als art. 435b lid 2; art. 432–434 staan niet (meer) in de tekst.

Bij een overtreding staat er nooit gevangenisstraf. Poging en medeplichtigheid zijn niet strafbaar (art. 45 en 52), en de
verjaring is altijd drie jaar (art. 70).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- De maxima naar Boek 1, voor een overtreding. -/
def Strafbepaling.overtredingsmaxima (b : Strafbepaling) : Strafmaxima := b.straf.maxima .overtreding

/-- De langste hechtenis in dagen; 0 als er geen op staat. -/
def Strafbepaling.hechtenis (b : Strafbepaling) : Nat := b.overtredingsmaxima.hechtenis.getD 0

/-- De verjaringstermijn van een overtreding in jaren (art. 70 lid 1 onder 1°). -/
def Strafbepaling.overtredingVerjaring (b : Strafbepaling) : Option Nat :=
  ({ artikel := b.plaats.artikel, lid := b.plaats.lid, soort := .overtreding, maxima := b.overtredingsmaxima } : Verjaringsfeit).termijn

/-- Is de vorige veroordeling wegens gelijke overtreding korter dan `termijn` dagen onherroepelijk? -/
def recidiveBinnen (termijn : Nat) (dagenSindsOnherroepelijk : Option Nat) : Bool :=
  dagenSindsOnherroepelijk.any (decide <| · < termijn)

/-! ## Titel I: algemene veiligheid van personen en goederen -/

/-- Art. 424 lid 1: straatschenderij. -/
@[artikel "424" 1]
def art424_lid1 : Strafbepaling := strafbaar sr!"424" 1 (art424_straf false)
/-- Art. 424 lid 2: herhaling binnen een jaar. -/
@[artikel "424" 2]
def art424_lid2 : Strafbepaling := strafbaar sr!"424" 2 (art424_straf true)
/-- Art. 424: welk lid geldt? -/
@[artikel "424" 1, artikel "424" 2]
def art424_toepasselijk (f : Art424_Feiten) (dagenSindsVeroordeling : Option Nat) : Option Strafbepaling :=
  (if recidiveBinnen (jaar 1) dagenSindsVeroordeling then art424_lid2 else art424_lid1).als (art424_lid1_vervuld f)

/-- Art. 425: een aanvallend dier niet terughouden (1°) of een gevaarlijk dier niet onschadelijk houden (2°). -/
@[artikel "425"]
def art425 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"425" 0 (hechtenisOfBoete (.maanden 6) .derde) onderdeel
/-- Art. 425: welk onderdeel geldt? -/
@[artikel "425"]
def art425_toepasselijk (onderHoede valtMensOfDierAan nietTeruggehouden gevaarlijkDier onvoldoendeZorg : Bool) :
    Option Strafbepaling :=
  (art425 1).als (onderHoede && valtMensOfDierAan && nietTeruggehouden) <|> (art425 2).als (onderHoede && gevaarlijkDier && onvoldoendeZorg)

/-- Art. 426 lid 1: dronken de orde verstoren, veiligheid bedreigen of gevaarlijk werk doen. -/
@[artikel "426" 1]
def art426_lid1 : Strafbepaling := strafbaar sr!"426" 1 (hechtenisOfBoete (.dagen 6) .eerste)
/-- Art. 426 lid 2: herhaling binnen een jaar, ook na een veroordeling wegens art. 430b. -/
@[artikel "426" 2]
def art426_lid2 : Strafbepaling := strafbaar sr!"426" 2 (hechtenisOfBoete (.dagen 14) .tweede)
/-- Art. 426: welk lid geldt? -/
@[artikel "426" 1, artikel "426" 2]
def art426_toepasselijk (dronken verkeerBelemmerdOfOrdeVerstoord veiligheidBedreigd handelingMetBijzondereOmzichtigheid : Bool)
    (dagenSindsVeroordeling426Of430b : Option Nat) : Option Strafbepaling :=
  (if recidiveBinnen (jaar 1) dagenSindsVeroordeling426Of430b then art426_lid2 else art426_lid1).als
    (dronken && (verkeerBelemmerdOfOrdeVerstoord || veiligheidBedreigd || handelingMetBijzondereOmzichtigheid))

/-- Art. 426bis: iemand op de openbare weg belemmeren. -/
@[artikel "426bis"]
def art426bis : Strafbepaling := strafbaar sr!"426bis" 0 art426bis_straf
/-- Art. 426ter: een hulpverlener belemmeren. -/
@[artikel "426ter"]
def art426ter : Strafbepaling := strafbaar sr!"426ter" 0 (hechtenisOfBoete (.maanden 3) .derde)
/-- Art. 426ter: anders dan art. 426bis geldt het overal, niet alleen op de openbare weg, maar alleen tijdens de uitoefening van
het beroep. Het veld `opOpenbareWeg` telt dus niet mee. -/
@[artikel "426ter"]
def art426ter_vervuld (f : Art426bis_Feiten) (hulpverlenerAanHetWerk : Bool) : Bool :=
  hulpverlenerAanHetWerk && art426bis_vervuld { f with opOpenbareWeg := true }

/-- **Een hulpverlener is driemaal zo zwaar beschermd, en overal.** Hinder in een woning of ziekenhuis valt alleen onder
art. 426ter. Op straat zijn beide artikelen vervuld en geldt art. 426ter als bijzondere bepaling. -/
theorem hulpverlener_beschermd (f : Art426bis_Feiten) (h : art426bis_vervuld f = true) :
    art426ter_vervuld f true = true ∧ art426ter.hechtenis = 3 * art426bis.hechtenis := by
  refine ⟨?_, by decide⟩
  obtain ⟨a, b, c, d, e, g⟩ := f
  revert h; revert a b c d e g; decide

/-- Art. 427: gevaar op de openbare weg, met het onderdeel. -/
@[artikel "427"]
def art427 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"427" 0 art427_straf onderdeel

/-- Art. 428: eigen onroerende zaken zonder verlof in brand steken. -/
@[artikel "428"]
def art428 : Strafbepaling := strafbaar sr!"428" 0 (alleenBoete .eerste)
/-- Art. 428: het verlof komt van de burgemeester of een aangewezen ambtenaar, en bij een ramp of crisis van meer dan plaatselijke
betekenis (art. 39 Wet veiligheidsregio's) van de voorzitter van de veiligheidsregio. -/
@[artikel "428"]
def art428_vervuld (eigenOnroerendeZaakInBrand bovenplaatselijkeSituatie verlofBurgemeesterOfAangewezene
    verlofVoorzitterOfAangewezene : Bool) : Bool :=
  eigenOnroerendeZaakInBrand && !(if bovenplaatselijkeSituatie then verlofVoorzitterOfAangewezene else verlofBurgemeesterOfAangewezene)

/-- Art. 429: brandgevaar en andere gevaren, met het onderdeel. -/
@[artikel "429"]
def art429 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"429" 0 art429_straf onderdeel

/-- **Zijn eigen huis in brand steken is lichter bestraft dan een vuurtje te dicht erbij.** Art. 428 stelt ten hoogste € 550,
art. 429 onder 1° hechtenis of € 5.500. Ontstaat er gevaar voor anderen, dan geldt art. 157 met minstens twaalf jaar. -/
theorem brand_eigenHuis : art428.hechtenis = 0 ∧ art428.overtredingsmaxima.geldboete = 550 ∧
    (art429 1).overtredingsmaxima.geldboete = 5500 ∧ art157_onder1.gevangenis = jaar 12 := by decide

/-- Art. 429a: verboden voorwerpen in een penitentiaire inrichting, tbs-kliniek of justitiële jeugdinrichting brengen. -/
@[artikel "429a" 1, artikel "429a" 2]
def art429a (lid : Nat) : Strafbepaling := strafbaar sr!"429a" lid (hechtenisOfBoete (.maanden 6) .derde)
/-- Art. 429a: lid 1 bij een verboden voorwerp, lid 2 bij een toegelaten voorwerp dat buiten de regels om wordt ingevoerd.
Proberen is hier al het voltooide feit. -/
@[artikel "429a" 1, artikel "429a" 2]
def art429a_toepasselijk (inrichting brengtOfTracht bezitVerboden strijdMetInvoerregels : Bool) : Option Strafbepaling :=
  (art429a 1).als (inrichting && brengtOfTracht && bezitVerboden) <|> (art429a 2).als (inrichting && brengtOfTracht && strijdMetInvoerregels)

/-- De strafbepalingen van titel I van Boek 3. -/
def boek3_titelI : List Strafbepaling :=
  [art424_lid1, art424_lid2, art425 1, art425 2, art426_lid1, art426_lid2, art426bis, art426ter] ++ [1, 2, 3, 4, 5, 6].map art427 ++
    [art428] ++ [1, 2, 3, 4, 5, 6].map art429 ++ [art429a 1, art429a 2]

/-! ## Titel II: openbare orde -/

/-- Art. 429ter: iemand in het openbaar indringend seksueel benaderen (seksuele straatintimidatie). -/
@[artikel "429ter"]
def art429ter : Strafbepaling := strafbaar sr!"429ter" 0 (hechtenisOfBoete (.maanden 3) .derde)

/-- Waarmee iemand een ander lastigvalt (art. 429ter). -/
@[artikel "429ter"]
inductive Intimidatiemiddel where
  | opmerkingen | gebaren | geluiden | aanrakingen
  deriving DecidableEq, Repr

/-- Art. 429ter: de bestanddelen. `effect`: vreesaanjagend, vernederend, kwetsend of onterend te achten. -/
@[artikel "429ter"]
def art429ter_vervuld (inHetOpenbaar indringendSeksueel : Bool) (_middel : Intimidatiemiddel) (effect : Bool) : Bool :=
  inHetOpenbaar && indringendSeksueel && effect

/-- **Naroepen op straat is zwaarder bedreigd dan hinderlijk volgen**: drie maanden tegen een (art. 426bis). Het geldt overal in het openbaar, ook
in een winkel of trein, en al bij één dader; volgen is pas strafbaar met een ander erbij. -/
theorem art429ter_naast426bis (m : Intimidatiemiddel) : art429ter.hechtenis = 3 * art426bis.hechtenis ∧
    art429ter_vervuld true true m true = true ∧ art429ter_vervuld false true m true = false := by cases m <;> decide

/-- Art. 429quater: discriminatie in ambt, beroep of bedrijf; lid 2 bij een handicap. -/
@[artikel "429quater" 1, artikel "429quater" 2]
def art429quater (lid : Nat) : Strafbepaling := strafbaar sr!"429quater" lid (hechtenisOfBoete (.maanden 2) .derde)
/-- Art. 429quater: welk lid geldt? Alleen bij een handicap kan een redelijke grond het onderscheid rechtvaardigen; daar is het
mogelijke gevolg genoeg en is discriminatie met opzet niet nodig. -/
@[artikel "429quater" 1, artikel "429quater" 2]
def art429quater_toepasselijk (inAmbtBeroepOfBedrijf discrimineert : Bool) (g : Discriminatiegrond) (redelijkeGrond : Bool) :
    Option Strafbepaling :=
  if g == .handicap then (art429quater 2).als (inAmbtBeroepOfBedrijf && discrimineert && !redelijkeGrond)
  else (art429quater 1).als (inAmbtBeroepOfBedrijf && discrimineert)

/-- **Een redelijke grond telt alleen bij een handicap.** Lid 1 kent dat voorbehoud niet. Wat een geoorloofd onderscheid is, moet
daar uit het begrip discriminatie komen (art. 90quater), of uit een strafuitsluitingsgrond. -/
theorem art429quater_redelijkeGrond (g : Discriminatiegrond) :
    (art429quater_toepasselijk true true g true).isSome = (g != .handicap) := by cases g <;> decide

/-- Art. 429quinquies: onbevoegd op een verboden plaats (art. 80ter) zijn. -/
@[artikel "429quinquies"]
def art429quinquies : Strafbepaling := strafbaar sr!"429quinquies" 0 (hechtenisOfBoete (.maanden 6) .derde)
/-- Art. 429quinquies: de bestanddelen. -/
@[artikel "429quinquies"]
def art429quinquies_vervuld (gerechtigd verbodenPlaats aanwezig : Bool) : Bool := !gerechtigd && verbodenPlaats && aanwezig

/-- Art. 430: een militair werk opnemen, tekenen of beschrijven. -/
@[artikel "430"]
def art430 : Strafbepaling := strafbaar sr!"430" 0 (hechtenisOfBoete (.maanden 2) .derde)
/-- Art. 430: ook openbaar maken telt. -/
@[artikel "430"]
def art430_vervuld (verlof militairWerk opgenomenGetekendOfBeschreven openbaarGemaakt : Bool) : Bool :=
  !verlof && militairWerk && (opgenomenGetekendOfBeschreven || openbaarGemaakt)

/-- Art. 430a: ongekleed op een ongeschikte openbare plaats. -/
@[artikel "430a"]
def art430a : Strafbepaling := strafbaar sr!"430a" 0 (alleenBoete .eerste)
/-- Art. 430a: niet strafbaar is wie op een door de raad aangewezen plaats is, of op een plaats die ook zonder aanwijzing geschikt
is. -/
@[artikel "430a"]
def art430a_vervuld (ongekleedOpOfAanPlaatsVoorOpenbaarVerkeer aangewezenDoorRaad geschikt : Bool) : Bool :=
  ongekleedOpOfAanPlaatsVoorOpenbaarVerkeer && !aangewezenDoorRaad && !geschikt

/-- **Een aanwijzing door de raad is voor ongeklede recreatie niet nodig.** Zonder aanwijzing beslist de vraag of de plaats
geschikt is. -/
theorem art430a_zonderAanwijzing (o : Bool) : art430a_vervuld o false true = false := by cases o <;> rfl

/-- Art. 431: burengerucht. -/
@[artikel "431"]
def art431 : Strafbepaling := strafbaar sr!"431" 0 art431_straf

/-- Art. 435: onbevoegd titels, ordetekens of een valse naam gebruiken, met het onderdeel. -/
@[artikel "435"]
def art435 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"435" 0 (alleenBoete .tweede) onderdeel
/-- Wat iemand voert, aanneemt of opgeeft. -/
@[artikel "435"]
inductive Titelgebruik where
  /-- 1°: een Nederlandse adellijke titel of ordeteken. -/ | adelOfOrdeteken (gerechtigd : Bool)
  /-- 2°: een vreemd ordeteken, titel, rang of waardigheid. -/ | vreemdeOnderscheiding (verlofVereist verlofVanDeKoning : Bool)
  /-- 3°: advocaat, gerechtsdeurwaarder of een academische titel of graad. -/ | beroepsOfAcademischeTitel (gerechtigd : Bool)
  /-- 4°: valse persoonsgegevens op vraag van het bevoegd gezag. -/ | valsePersoonsgegevens (gevraagdDoorBevoegdGezag : Bool)
  deriving DecidableEq, Repr
/-- Art. 435: welk onderdeel geldt? -/
@[artikel "435"]
def Titelgebruik.toepasselijk : Titelgebruik → Option Strafbepaling
  | .adelOfOrdeteken g => (art435 1).als !g
  | .vreemdeOnderscheiding v k => (art435 2).als (v && !k)
  | .beroepsOfAcademischeTitel g => (art435 3).als !g
  | .valsePersoonsgegevens g => (art435 4).als g

/-- Art. 435a: in het openbaar kleding of opzichtige tekens dragen die een staatkundig streven uitdrukken. -/
@[artikel "435a"]
def art435a : Strafbepaling := strafbaar sr!"435a" 0 (hechtenisOfBoete (.dagen 12) .tweede)
/-- Art. 435a: letterlijk is elk opzichtig politiek teken strafbaar, ook het T-shirt van een politieke partij. Of dat zo mag,
hangt af van de vrijheid van meningsuiting (art. 7 Grondwet, zie `art435a_grondwet`, en art. 10 EVRM), die hier niet meetelt. -/
@[artikel "435a"]
def art435a_vervuld (inHetOpenbaar kledingstukOfOpzichtigTeken uitdrukkingStaatkundigStreven : Bool) : Bool :=
  inHetOpenbaar && kledingstukOfOpzichtigTeken && uitdrukkingStaatkundigStreven

vereist Grondwet art "7" voor art435a_vervuld omdat "de vrijheid van meningsuiting begrenst het verbod"

/-- **Alleen de wet zelf mag politieke kleding verbieden.** Een politiek teken is een uiting die art. 7 lid 3 Grondwet beschermt.
Achteraf straffen mag volgens dat lid alleen "volgens de wet"; art. 435a staat in een formele wet en voldoet daaraan. Dezelfde regel in
een algemene plaatselijke verordening zou dat niet doen. Of art. 10 EVRM het verbod toelaat, is daarmee niet gezegd. -/
theorem art435a_grondwet : art435a_vervuld true true true = true ∧ Grondwet.art7_beschermd { middel := .ander } = true ∧
    Grondwet.art7_beperkingAchterafMogelijk .wet = true ∧ Grondwet.art7_beperkingAchterafMogelijk .krachtensWet = false := by decide

/-- Art. 435b lid 1: ten onrechte de steun of erkenning van een overheid suggereren. -/
@[artikel "435b" 1]
def art435b : Strafbepaling := strafbaar sr!"435b" 1 (hechtenisOfBoete (.maanden 1) .tweede)
/-- Art. 435b lid 3: openbaarmaking van de uitspraak. -/
@[artikel "435b" 3]
def art435b_bijkomend : Bijkomend := { openbaarmaking := true }
/-- Art. 435c: het rode kruis of een gelijkgesteld teken of woord gebruiken. -/
@[artikel "435c"]
def art435c : Strafbepaling := strafbaar sr!"435c" 0 (hechtenisOfBoete (.maanden 1) .tweede)
/-- Art. 435d: het Zwitserse wapen gebruiken, met het onderdeel. -/
@[artikel "435d"]
def art435d (onderdeel : Nat) : Strafbepaling := strafbaar sr!"435d" 0 (hechtenisOfBoete (.maanden 1) .tweede) onderdeel

/-- Een beschermd teken dat iemand gebruikt. -/
@[artikel "435b", artikel "435c", artikel "435d"]
inductive Tekengebruik where
  /-- Woorden of tekens die steun of erkenning suggereren van het Rijk, Aruba, Curaçao, Sint Maarten, een buitenlandse mogendheid
  of een volkenrechtelijke organisatie. -/
  | overheidssteun
  | rodeKruis
  /-- Het Zwitserse wapen: als merk (1), oneerlijk in de handel (2) of krenkend voor het nationale gevoel (3). -/
  | zwitsersWapen (alsMerk oneerlijkInHandel krenkend : Bool)
  deriving DecidableEq, Repr

/-- Art. 435b–435d: welke bepaling geldt? Bij het Zwitserse wapen telt niet of iemand gerechtigd is, wel waarvoor hij het
gebruikt. -/
@[artikel "435b" 1, artikel "435c", artikel "435d"]
def Tekengebruik.toepasselijk (gerechtigd : Bool) : Tekengebruik → Option Strafbepaling
  | .overheidssteun => art435b.als !gerechtigd
  | .rodeKruis => art435c.als !gerechtigd
  | .zwitsersWapen m o k => (art435d 1).als m <|> (art435d 2).als o <|> (art435d 3).als k

/-- **Een T-shirt met een Zwitsers kruis is vrij, een met een rood kruis niet.** -/
theorem zwitsersKruis : Tekengebruik.toepasselijk false (.zwitsersWapen false false false) = none ∧
    Tekengebruik.toepasselijk false .rodeKruis = some art435c := by decide

/-- Art. 435e: telefonisch verkopen met een beroep op een goed doel. -/
@[artikel "435e"]
def art435e : Strafbepaling := strafbaar sr!"435e" 0 (alleenBoete .derde)
/-- Art. 435e: of de opbrengst werkelijk naar een goed doel gaat, telt niet. -/
@[artikel "435e"]
def art435e_vervuld (beslotenKring perTelefoon tegenBetaling suggereertGoedDoel : Bool) : Bool :=
  !beslotenKring && perTelefoon && tegenBetaling && suggereertGoedDoel

/-- Art. 436 lid 1: een beroep zonder de vereiste toelating uitoefenen. -/
@[artikel "436" 1]
def art436_lid1 : Strafbepaling := strafbaar sr!"436" 1 (alleenBoete .tweede)
/-- Art. 436 lid 2: de grenzen van de toelating overschrijden. -/
@[artikel "436" 2]
def art436_lid2 : Strafbepaling := strafbaar sr!"436" 2 (alleenBoete .tweede)
/-- Art. 436 lid 3: herhaling van lid 1 (twee maanden) of lid 2 (een maand) binnen twee jaar. -/
@[artikel "436" 3]
def art436_lid3 (toegelaten : Bool) : Strafbepaling :=
  strafbaar sr!"436" 3 (hechtenisOfBoete (.maanden (if toegelaten then 1 else 2)) .derde)
/-- Art. 436: welk lid geldt? -/
@[artikel "436" 1, artikel "436" 2, artikel "436" 3]
def art436_toepasselijk (toelatingVereist oefentUit toegelaten grenzenOverschreden noodzaak : Bool)
    (dagenSindsVeroordeling : Option Nat) : Option Strafbepaling :=
  (if recidiveBinnen (jaar 2) dagenSindsVeroordeling then art436_lid3 toegelaten else if toegelaten then art436_lid2 else art436_lid1).als
    (toelatingVereist && oefentUit && !noodzaak && (!toegelaten || grenzenOverschreden))

/-- Art. 437: de aangewezen handelaar of wie voor hem optreedt; het lid volgt de dader. -/
@[artikel "437" 1, artikel "437" 2]
def art437 (lid : Nat) : Strafbepaling := strafbaar sr!"437" lid art437_straf
/-- Art. 437bis: verwerven van een minderjarige of een opgenomene. -/
@[artikel "437bis" 1, artikel "437bis" 2]
def art437bis (lid : Nat) : Strafbepaling := strafbaar sr!"437bis" lid art437bis_straf
/-- Art. 437bis lid 1 en 2: strafbaar is de aangewezen handelaar, of wie voor hem optreedt, in beroep of bedrijf. Dat een goed van
een minderjarige komt, hoeft hij niet te weten. -/
@[artikel "437bis" 1, artikel "437bis" 2]
def art437bis_strafbaar {P : Type} (amvb : Art437_Aanwijzing P) (dader handelaar : P) (treedtOpVoorHandelaar : Prop)
    (_g : Art437bis_Gedraging) (inUitoefeningBeroep : Prop) : Prop :=
  (art437_lid1_handelaar amvb dader ∨ art437_lid2_optredendVoor amvb handelaar treedtOpVoorHandelaar) ∧ inUitoefeningBeroep
/-- Art. 437 lid 3 en 437bis lid 3: ontzetting van het beroep. -/
@[artikel "437" 3, artikel "437bis" 3]
def art437_bijkomend : Bijkomend := { beroep := true }
/-- Art. 437ter: een helingverordening overtreden (lid 1) of ongemeld opkopen (lid 2). -/
@[artikel "437ter" 1, artikel "437ter" 2]
def art437ter (lid : Nat) : Strafbepaling := strafbaar sr!"437ter" lid art437ter_straf

/-- Art. 437 lid 1 onder c, d, f en g: wie kan inzage, bezichtiging, bewaring en opgaven vorderen? De ambtenaren van art. 552 Wetboek van
Strafvordering. -/
@[artikel "437" 1]
def art437_magVorderen (functie : WetboekVanStrafvordering.Art141_Functie)
    (boa : Option (WetboekVanStrafvordering.Boa WetboekVanStrafvordering.Helingfeit)) : Bool :=
  WetboekVanStrafvordering.art552_toegang functie boa true

/-- Art. 437quater: voorschriften tegen begunstiging op aangewezen water overtreden. -/
@[artikel "437quater"]
def art437quater : Strafbepaling := strafbaar sr!"437quater" 0 (hechtenisOfBoete (.maanden 3) .derde)
/-- Art. 437quater: er moet een algemene maatregel van bestuur zijn die het water aanwijst. -/
@[artikel "437quater"]
def art437quater_vervuld (voorschriftBijAmvb aangewezenWater overtreden : Bool) : Bool :=
  voorschriftBijAmvb && aangewezenWater && overtreden

/-- Art. 438: nachtverblijf zonder identiteitscontrole of register; lid 1 in een inrichting, lid 2 op een terrein of in een haven.
Het onderdeel is de nalatigheid. -/
@[artikel "438" 1, artikel "438" 2]
def art438 (lid : Nat) (onderdeel : Nat := 0) : Strafbepaling :=
  strafbaar sr!"438" lid (hechtenisOfBoete (.maanden 1) .tweede) onderdeel

/-- Nachtverblijf geven aan een ander. -/
@[artikel "438"]
structure Nachtverblijf where
  /-- Beroep; bij een terrein, haven of ander bouwwerk telt ook een gewoonte. -/
  beroep : Bool := true
  gewoonte : Bool := false
  /-- Een terrein, binnenhaven of bouwwerk voor kamperen of afmeren, geen inrichting (lid 2). -/
  terreinOfHaven : Bool := false
  gastMeerderjarig : Bool := true
  /-- Meereizende echtgenoot, minderjarig kind of reisgezelschap (lid 3). -/
  meereizend : Bool := false
  /-- 1e: het document dat de gast bij aankomst moest overleggen; `none`: er is niet naar gevraagd. -/
  document : Option WetOpDeIdentificatieplicht.Document := some (.reisdocument .nationaalPaspoort true)
  /-- 2e: het register bijgehouden met naam, woonplaats, aankomst, soort document en vertrek. -/
  registerBijgehouden : Bool := true
  /-- 3e: het register op aanvraag aan de burgemeester of zijn ambtenaar getoond. -/
  registerGetoond : Bool := true
  deriving DecidableEq, Repr

/-- Art. 438 lid 1 onder 1e: "een geldig reisdocument of een identiteitsbewijs als bedoeld in artikel 1 van de Wet op de
identificatieplicht". -/
@[artikel "438" 1]
def art438_document : WetOpDeIdentificatieplicht.Document → Bool
  | .reisdocument _ geldig => geldig
  | d => WetOpDeIdentificatieplicht.art1_identiteitsbewijs d

/-- Art. 438 lid 1 onder 1e: er is een goed document overgelegd. -/
@[artikel "438" 1]
def Nachtverblijf.documentOverlegd (n : Nachtverblijf) : Bool := n.document.any art438_document

/-- Art. 438: welke bepaling geldt? -/
@[artikel "438" 1, artikel "438" 2, artikel "438" 3]
def Nachtverblijf.toepasselijk (n : Nachtverblijf) : Option Strafbepaling :=
  let b := art438 (if n.terreinOfHaven then 2 else 1)
  (b.als !n.documentOverlegd |>.map fun _ => art438 (if n.terreinOfHaven then 2 else 1) 1) <|>
    ((art438 (if n.terreinOfHaven then 2 else 1) 2).als !n.registerBijgehouden) <|>
    ((art438 (if n.terreinOfHaven then 2 else 1) 3).als !n.registerGetoond) |>.bind
    (·.als (!n.meereizend && if n.terreinOfHaven then (n.beroep || n.gewoonte) && n.gastMeerderjarig else n.beroep))

/-- **Het hotel mag iets aannemen wat de politie niet hoeft te accepteren.** Een geldig nooddocument is geen identiteitsbewijs van art. 1
van de Wet op de identificatieplicht, maar wel een reisdocument, en dat is voor de hotelhouder genoeg. Verlopen papieren zijn dat niet. -/
theorem nachtverblijf_nooddocument :
    WetOpDeIdentificatieplicht.art1_identiteitsbewijs (.reisdocument .nooddocument true) = false ∧
    ({ document := some (.reisdocument .nooddocument true) } : Nachtverblijf).toepasselijk = none ∧
    ({ document := some (.identiteitskaart false) } : Nachtverblijf).toepasselijk = some (art438 1 1) := by decide

/-- Elk identiteitsbewijs van de Wet op de identificatieplicht is genoeg. -/
theorem art438_identiteitsbewijs (d : WetOpDeIdentificatieplicht.Document)
    (h : WetOpDeIdentificatieplicht.art1_identiteitsbewijs d = true) : art438_document d = true := by
  cases d <;> simp_all [art438_document, WetOpDeIdentificatieplicht.art1_identiteitsbewijs]

/-- **Wie af en toe een kamer verhuurt zonder er een beroep van te maken, hoeft geen register bij te houden.** Een gewoonte is
alleen bij een terrein of haven genoeg. -/
theorem nachtverblijf_gewoonte :
    ({ beroep := false, gewoonte := true, registerBijgehouden := false } : Nachtverblijf).toepasselijk = none ∧
    ({ beroep := false, gewoonte := true, terreinOfHaven := true, registerBijgehouden := false } : Nachtverblijf).toepasselijk =
      some (art438 2 2) := by decide

/-- Art. 439 lid 1: handel in uitrusting van een militair beneden officiersrang, met het onderdeel. -/
@[artikel "439" 1]
def art439_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"439" 1 (hechtenisOfBoete (.maanden 1) .tweede) onderdeel
/-- Art. 439 lid 2: herhaling binnen twee jaar: de hechtenis kan worden verdubbeld. -/
@[artikel "439" 2]
def art439_lid2 : Strafbepaling := strafbaar sr!"439" 2 (hechtenisOfBoete (.maanden 2) .tweede)
/-- Art. 439: welke bepaling geldt? -/
@[artikel "439" 1, artikel "439" 2]
def art439_toepasselijk (militairBenedenOfficier handelInUitrusting vergunning gewoonteEnRegisterNietNageleefd : Bool)
    (dagenSindsVeroordeling : Option Nat) : Option Strafbepaling :=
  ((art439_lid1 1).als (militairBenedenOfficier && handelInUitrusting && !vergunning) <|>
    (art439_lid1 2).als gewoonteEnRegisterNietNageleefd).map fun b =>
      if recidiveBinnen (jaar 2) dagenSindsVeroordeling then art439_lid2 else b

/-- Art. 440: voorwerpen die op geld, zegels of identiteitsbewijzen lijken. -/
@[artikel "440"]
def art440 : Strafbepaling := strafbaar sr!"440" 0 (alleenBoete .tweede)
/-- Art. 440: het gaat om de vorm; een bedoeling om te misleiden is niet vereist. -/
@[artikel "440"]
def art440_vervuld (lijktOpGeldZegelEdelmetaalOfIdentiteitsbewijs vervaardigdVoorhandenOfVervoerd : Bool) : Bool :=
  lijktOpGeldZegelEdelmetaalOfIdentiteitsbewijs && vervaardigdVoorhandenOfVervoerd

/-- Art. 441: radioberichten bekendmaken die niet voor de ontvanger bestemd zijn. -/
@[artikel "441"]
def art441 : Strafbepaling := strafbaar sr!"441" 0 (hechtenisOfBoete (.maanden 3) .derde)
/-- Art. 441: opvangen zelf is vrij. Doorvertellen telt alleen als openlijke bekendmaking te verwachten was en ook volgt. -/
@[artikel "441"]
def art441_vervuld (opgevangenMetRadio moetVermoedenNietVoorHem openlijkBekendgemaakt meegedeeldEnBekendmakingTeVerwachten
    bekendmakingGevolgd : Bool) : Bool :=
  opgevangenMetRadio && moetVermoedenNietVoorHem &&
    (openlijkBekendgemaakt || (meegedeeldEnBekendmakingTeVerwachten && bekendmakingGevolgd))

/-- Art. 441a: een voorwerp aanprijzen als afluisterapparaat. -/
@[artikel "441a"]
def art441a : Strafbepaling := strafbaar sr!"441a" 0 (hechtenisOfBoete (.maanden 2) .derde)
/-- Art. 441a: alleen ongevraagde reclame die op die geschiktheid wijst; verkopen zelf valt er niet onder. -/
@[artikel "441a"]
def art441a_vervuld (openlijkOfPerGeschrift ongevraagd verkrijgbaarOfVoorhanden wijstOpHeimelijkAfluisteren : Bool) : Bool :=
  openlijkOfPerGeschrift && ongevraagd && verkrijgbaarOfVoorhanden && wijstOpHeimelijkAfluisteren

/-- Art. 441b: heimelijk filmen of fotograferen op een publieke plaats. -/
@[artikel "441b"]
def art441b : Strafbepaling := strafbaar sr!"441b" 0 (hechtenisOfBoete (.maanden 2) .derde)
/-- Art. 441b: met een daartoe aangebracht hulpmiddel dat niet duidelijk kenbaar is gemaakt. -/
@[artikel "441b"]
def art441b_vervuld (aangebrachtHulpmiddel duidelijkKenbaar publiekePlaats wederrechtelijk afbeeldingGemaakt : Bool) : Bool :=
  aangebrachtHulpmiddel && !duidelijkKenbaar && publiekePlaats && wederrechtelijk && afbeeldingGemaakt

/-- **Heimelijk filmen verandert bij de voordeur van overtreding in misdrijf.** In een woning geldt art. 139f met een jaar
gevangenisstraf; in een winkel art. 441b met twee maanden hechtenis. De twee sluiten elkaar uit door de plaats. -/
theorem heimelijkFilmen : art139f.gevangenis = 6 * art441b.hechtenis ∧
    TitelBoek2.V.artikelen.bevat art139f.plaats.artikel = true ∧ boek2.bevat art441b.plaats.artikel = false := by decide

/-- Art. 442: tijdens surseance handelen zonder de bewindvoerders: de schuldenaar (1°) of bestuurder of commissaris (2°). -/
@[artikel "442"]
def art442 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"442" 0 (hechtenisOfBoete (.maanden 3) .derde) onderdeel
/-- Art. 442: welk onderdeel geldt? -/
@[artikel "442"]
def art442_toepasselijk (surseance bestuurderOfCommissaris daadZonderVereisteMedewerking : Bool) : Option Strafbepaling :=
  (art442 (if bestuurderOfCommissaris then 2 else 1)).als (surseance && daadZonderVereisteMedewerking)

vereist Faillissementswet art "228" voor art442_toepasselijk omdat "voor welke daden de medewerking van de bewindvoerders nodig is"

/-- Art. 442a: een kind jonger dan zes maanden zonder toestemming als pleegkind opnemen. -/
@[artikel "442a"]
def art442a : Strafbepaling := strafbaar sr!"442a" 0 (hechtenisOfBoete (.dagen 21) .tweede)
/-- Art. 442a: de bestanddelen. -/
@[artikel "442a"]
def art442a_vervuld (leeftijdInMaanden : Nat) (alsPleegkindOpgenomen toestemmingRaad voogdijRechtspersoon : Bool) : Bool :=
  decide (leeftijdInMaanden < 6) && alsPleegkindOpgenomen && !toestemmingRaad && !voogdijRechtspersoon

/-- **Wie art. 442a overtreedt, loopt ook het risico dat de kinderrechter ingrijpt** (art. 1:241 lid 3 van het Burgerlijk Wetboek): de
bestanddelen zijn dezelfde, met het begrip pleegkind uit dat artikel. Het verschil zit in het moment: de straf kijkt naar de leeftijd bij de
opname, de kinderrechter naar die van nu. `h`: het kind is op die dag `m` maanden; `o`: het is dan al opgenomen. -/
theorem art442a_als_art1_241 (p : BurgerlijkWetboek.Pleegsituatie) (op : Datum) (m : Nat) (o : p.opgenomen.nr ≤ op.nr) (h : op.nr < (p.geboren.plusMaanden 6).nr ↔ m < 6) :
    p.voorlopigeVoogdijMogelijk op = art442a_vervuld m p.pleegkind p.toestemmingVooraf p.voogdijRechtspersoon := by
  simp only [BurgerlijkWetboek.Pleegsituatie.voorlopigeVoogdijMogelijk, art442a_vervuld, h, o]
  cases p.pleegkind <;> cases p.toestemmingVooraf <;> cases p.voogdijRechtspersoon <;> simp

/-- Art. 430b: kennelijk dronken op de openbare weg. Tot 1 juli 2024 was dit art. 453; de tekst en de straf zijn gelijk. -/
@[artikel "430b"]
def art430b : Strafbepaling := strafbaar sr!"430b" 0 (hechtenisOfBoete (.dagen 12) .eerste)
/-- Art. 430b: de bestanddelen. -/
@[artikel "430b"]
def art430b_vervuld (kennelijkDronken opOpenbareWeg : Bool) : Bool := kennelijkDronken && opOpenbareWeg

/-- **Dronken over straat lopen is zwaarder bestraft dan dronken de orde verstoren.** Art. 430b stelt twaalf dagen hechtenis op de
dronkenschap alleen, art. 426 lid 1 zes dagen als daar ordeverstoring of gevaar bij komt. Pas bij herhaling keert het om, met
veertien dagen. Of men art. 426 als bijzondere bepaling ziet, bepaalt dus of verstoring de dader voordeel geeft. -/
theorem dronkenschap_omgekeerd : art430b.hechtenis = 2 * art426_lid1.hechtenis ∧ art430b.straf.geldboete = art426_lid1.straf.geldboete ∧
    art430b.hechtenis < art426_lid2.hechtenis := by decide

/-- De strafbepalingen van titel II van Boek 3. -/
def boek3_titelII : List Strafbepaling :=
  [art429ter, art429quater 1, art429quater 2, art429quinquies, art430, art430a, art430b, art431, art435 1, art435 2, art435 3, art435 4, art435a, art435b,
   art435c, art435d 1, art435d 2, art435d 3, art435e, art436_lid1, art436_lid2, art436_lid3 false, art436_lid3 true, art437 1, art437 2,
   art437bis 1, art437bis 2, art437ter 1, art437ter 2, art437quater, art438 1, art438 2, art439_lid1 1, art439_lid1 2, art439_lid2, art440,
   art441, art441a, art441b, art442 1, art442 2, art442a]

end Wetgeving.WetboekVanStrafrecht
