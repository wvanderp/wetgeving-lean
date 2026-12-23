import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wetboek van Strafrecht, Boek 3: de overtredingen die de APV aanhaalt

Bron: BWBR0001854, toestand 1 januari 2024 (`BWBR0001854_2024-01-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

De APV gebruikt deze artikelen op twee manieren:

* als **voorrangsregel**: het APV-verbod geldt niet "in situaties waarin wordt voorzien door"
  de strafbepaling. Dat geldt voor APV 2:17 lid 2 (art. 427 onder 1° en 3°), 2:47 lid 2
  (art. 424, 426bis en 431), 2:73 lid 3 (art. 429 onder 1°) en, zonder artikelnummer,
  2:11 lid 3 en 2:23 lid 2 (het hele wetboek; zie `Voorziening`);
* als **grondslag**: APV 2:32 en 2:66 gebruiken de handelaar die bij AMvB is aangewezen op
  grond van art. 437 lid 1; de helingvoorschriften van APV 2:67–2:68 worden voor die
  handelaar gehandhaafd via art. 437ter lid 1 (zij staan niet in APV 6:1).

"Voorzien" lezen we als: de delictsomschrijving is in de concrete situatie vervuld. Elke
delictsomschrijving is daarom een functie van de feiten. Open normen ("nodige
voorzorgsmaatregelen", "baldadigheid", "op zo korte afstand dat brandgevaar kan ontstaan")
zijn invoergegevens.

De misdrijven waar een APV-norm van afhangt staan in Boek 2 (`Boek2/`).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 424: straatschenderij -/

/-- Feiten bij art. 424 lid 1. -/
@[artikel "424"]
structure Art424_Feiten where
  /-- Op of aan de openbare weg of op een voor het publiek toegankelijke plaats. -/
  openbareWegOfPubliekePlaats : Bool
  /-- Een baldadigheid tegen personen of goederen. -/
  baldadigheid : Bool
  /-- Waardoor gevaar of nadeel kan worden teweeggebracht. -/
  gevaarOfNadeelMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 424 lid 1: straatschenderij. -/
@[artikel "424" 1]
def art424_lid1_vervuld (f : Art424_Feiten) : Bool :=
  f.openbareWegOfPubliekePlaats && f.baldadigheid && f.gevaarOfNadeelMogelijk

/-- Art. 424 lid 1: geldboete van de eerste categorie; lid 2: bij herhaling binnen een jaar
na een onherroepelijke veroordeling ook hechtenis van ten hoogste drie dagen. -/
@[artikel "424" 1]
def art424_straf (herhalingBinnenJaar : Bool) : Strafbedreiging :=
  if herhalingBinnenJaar then { hechtenis := some (.dagen 3), geldboete := .categorie .eerste }
  else { geldboete := .categorie .eerste }

/-! ## Art. 426bis: belemmeren en lastigvallen op de openbare weg -/

/-- Feiten bij art. 426bis. -/
@[artikel "426bis"]
structure Art426bis_Feiten where
  opOpenbareWeg : Bool
  wederrechtelijk : Bool
  /-- Een ander in zijn vrijheid van beweging belemmeren. -/
  belemmertBeweging : Bool
  /-- Met een of meer anderen. -/
  metAnderen : Bool
  /-- Zich tegen diens uitdrukkelijk verklaarde wil blijven opdringen. -/
  blijftOpdringen : Bool
  /-- Hem op hinderlijke wijze blijven volgen. -/
  blijftHinderlijkVolgen : Bool
  deriving DecidableEq, Repr

/-- Art. 426bis. Interpretatiekeuze: "met een of meer anderen" hoort bij zowel het opdringen
als het volgen, niet bij het belemmeren. -/
@[artikel "426bis"]
def art426bis_vervuld (f : Art426bis_Feiten) : Bool :=
  f.wederrechtelijk && f.opOpenbareWeg &&
    (f.belemmertBeweging || (f.metAnderen && (f.blijftOpdringen || f.blijftHinderlijkVolgen)))

/-- Art. 426bis: hechtenis van ten hoogste een maand of geldboete van de tweede categorie. -/
@[artikel "426bis"]
def art426bis_straf : Strafbedreiging :=
  { hechtenis := some (.maanden 1), geldboete := .categorie .tweede }

/-- Wie alleen iemand volgt, valt niet onder art. 426bis. -/
example : art426bis_vervuld
    ⟨true, true, false, false, false, true⟩ = false := by decide

/-! ## Art. 427: gevaar op de openbare weg -/

/-- Art. 427 onder 1°: feiten. -/
@[artikel "427"]
structure Art427_Onder1 where
  eigenaarOfGebruiker : Bool
  /-- Toegang tot of opening van een kluis, kelder, onderaards lokaal of ruimte, die op de
  openbare weg uitkomt. -/
  kelderToegangOpOpenbareWeg : Bool
  /-- De nodige voorzorgsmaatregelen voor de veiligheid van voorbijgangers zijn genomen. -/
  nodigeVoorzorg : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 1°. -/
@[artikel "427"]
def art427_onder1_vervuld (f : Art427_Onder1) : Bool :=
  f.eigenaarOfGebruiker && f.kelderToegangOpOpenbareWeg && !f.nodigeVoorzorg

/-- Art. 427 onder 2°: feiten. -/
@[artikel "427"]
structure Art427_Onder2 where
  /-- Een door of op last van hem gedane op- of uitgraving of geplaatst voorwerp op de
  openbare weg. -/
  opgravingOfVoorwerp : Bool
  behoorlijkVerlichtEnGemarkeerd : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 2°. -/
@[artikel "427"]
def art427_onder2_vervuld (f : Art427_Onder2) : Bool :=
  f.opgravingOfVoorwerp && !f.behoorlijkVerlichtEnGemarkeerd

/-- Art. 427 onder 3°: feiten. -/
@[artikel "427"]
structure Art427_Onder3 where
  verrichtingOpOfAanOpenbareWeg : Bool
  /-- De nodige maatregelen om voorbijgangers tegen mogelijk gevaar te waarschuwen. -/
  nodigeWaarschuwing : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 3°. -/
@[artikel "427"]
def art427_onder3_vervuld (f : Art427_Onder3) : Bool :=
  f.verrichtingOpOfAanOpenbareWeg && !f.nodigeWaarschuwing

/-- Art. 427 onder 4°: feiten. -/
@[artikel "427"]
structure Art427_Onder4 where
  /-- Iets plaatsen op of aan, of werpen of uitgieten uit een gebouw. -/
  plaatstWerptOfGietUitGebouw : Bool
  /-- Iemand die van de openbare weg gebruikmaakt, kan daardoor nadeel ondervinden. -/
  nadeelWeggebruikerMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 4°. -/
@[artikel "427"]
def art427_onder4_vervuld (f : Art427_Onder4) : Bool :=
  f.plaatstWerptOfGietUitGebouw && f.nadeelWeggebruikerMogelijk

/-- Art. 427 onder 5°: feiten. -/
@[artikel "427"]
structure Art427_Onder5 where
  /-- Een rij-, trek- of lastdier op de openbare weg laten staan. -/
  laatDierStaan : Bool
  /-- De nodige voorzorgsmaatregelen tegen het aanrichten van schade zijn genomen. -/
  nodigeVoorzorg : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 5°. -/
@[artikel "427"]
def art427_onder5_vervuld (f : Art427_Onder5) : Bool :=
  f.laatDierStaan && !f.nodigeVoorzorg

/-- Art. 427 onder 6°: feiten. -/
@[artikel "427"]
structure Art427_Onder6 where
  /-- Een openbare land- of waterweg. -/
  openbareLandOfWaterweg : Bool
  /-- De weg versperren of het verkeer daarop belemmeren. -/
  verspertOfBelemmert : Bool
  verlofBevoegdGezag : Bool
  deriving DecidableEq, Repr

/-- Art. 427 onder 6°. -/
@[artikel "427"]
def art427_onder6_vervuld (f : Art427_Onder6) : Bool :=
  f.openbareLandOfWaterweg && f.verspertOfBelemmert && !f.verlofBevoegdGezag

/-- Art. 427 aanhef: geldboete van de eerste categorie (voor alle onderdelen). -/
@[artikel "427"]
def art427_straf : Strafbedreiging := { geldboete := .categorie .eerste }

/-! ## Art. 429: brandgevaar en andere gevaren -/

/-- De handelingen van art. 429 onder 1°. -/
@[artikel "429"]
inductive Art429_Handeling where
  | vuurwapenAfschieten
  | vuurwerkOntsteken
  | vuurAanleggenVoedenOfOnderhouden
  deriving DecidableEq, Repr

/-- Art. 429 onder 1°: feiten. -/
@[artikel "429"]
structure Art429_Onder1 where
  handeling : Option Art429_Handeling
  /-- Op zo korte afstand van gebouwen of goederen dat daardoor brandgevaar kan ontstaan. -/
  brandgevaarDoorAfstand : Bool
  deriving DecidableEq, Repr

/-- Art. 429 onder 1°. -/
@[artikel "429"]
def art429_onder1_vervuld (f : Art429_Onder1) : Bool :=
  f.handeling.isSome && f.brandgevaarDoorAfstand

/-- Art. 429 onder 3°: feiten. -/
@[artikel "429"]
structure Art429_Onder3 where
  gebrekAanOmzichtigheidOfVoorzorg : Bool
  /-- Gevaar voor bos-, heide-, helm-, gras- of veenbrand. -/
  gevaarNatuurbrand : Bool
  deriving DecidableEq, Repr

/-- Art. 429 onder 3°. -/
@[artikel "429"]
def art429_onder3_vervuld (f : Art429_Onder3) : Bool :=
  f.gebrekAanOmzichtigheidOfVoorzorg && f.gevaarNatuurbrand

/-- De gedragingen van art. 429 onder 2° en 4°–6°. -/
@[artikel "429"]
inductive Art429_Overig where
  /-- 2°: een ballon oplaten waaraan brandende stoffen gehecht zijn. -/
  | brandendeBallon (toegelatenWetLuchtvaart : Bool)
  /-- 4°: een stof in oppervlaktewater brengen waardoor nadeel voor het gewone gebruik kan ontstaan. -/
  | stofInOppervlaktewater (wederrechtelijk nadeelGewoonGebruikMogelijk : Bool)
  /-- 5°: een vlieger aan een lijn; de kleinste afstand in meters tot een bovengrondse
  elektrische hoogspanningsleiding. -/
  | vlieger (afstandHoogspanningMeter : Nat)
  /-- 6°: gedrag dat het luchtverkeer in gevaar brengt of hindert, of dat kan doen. -/
  | luchtverkeer (gevaarOfHinderMogelijk : Bool)
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 429. -/
def Art429_Overig.onder : Art429_Overig → Nat
  | .brandendeBallon _ => 2
  | .stofInOppervlaktewater .. => 4
  | .vlieger _ => 5
  | .luchtverkeer _ => 6

/-- Art. 429 onder 2° en 4°–6°. "Binnen een afstand van vijfhonderd meter": minder dan 500 meter. -/
@[artikel "429"]
def art429_overig_vervuld : Art429_Overig → Bool
  | .brandendeBallon toegelaten => !toegelaten
  | .stofInOppervlaktewater w n => w && n
  | .vlieger m => decide (m < 500)
  | .luchtverkeer g => g

/-- Art. 429 aanhef: hechtenis van ten hoogste veertien dagen of geldboete van de tweede
categorie. -/
@[artikel "429"]
def art429_straf : Strafbedreiging :=
  { hechtenis := some (.dagen 14), geldboete := .categorie .tweede }

/-- Vuurwerk afsteken ver van gebouwen en goederen valt niet onder art. 429 onder 1°. -/
example : art429_onder1_vervuld ⟨some .vuurwerkOntsteken, false⟩ = false := rfl

/-! ## Art. 431: burengerucht -/

/-- Feiten bij art. 431. -/
@[artikel "431"]
structure Art431_Feiten where
  rumoerOfBurengerucht : Bool
  nachtrustKanWordenVerstoord : Bool
  deriving DecidableEq, Repr

/-- Art. 431. -/
@[artikel "431"]
def art431_vervuld (f : Art431_Feiten) : Bool :=
  f.rumoerOfBurengerucht && f.nachtrustKanWordenVerstoord

/-- Art. 431: geldboete van de eerste categorie. -/
@[artikel "431"]
def art431_straf : Strafbedreiging := { geldboete := .categorie .eerste }

/-! ## Art. 437–437ter: de handelaar in gebruikte en ongeregelde goederen -/

/-- De algemene maatregel van bestuur krachtens art. 437 lid 1 (het Uitvoeringsbesluit ex
artikel 437, eerste lid, Sr) is een **parameter**: welke personen als handelaar zijn
aangewezen staat niet in het wetboek. -/
@[artikel "437"]
structure Art437_Aanwijzing (Persoon : Type) where
  aangewezen : Persoon → Prop

/-- Art. 437 lid 1: "de bij algemene maatregel van bestuur aangewezen handelaar". -/
@[artikel "437" 1]
def art437_lid1_handelaar {P : Type} (amvb : Art437_Aanwijzing P) (p : P) : Prop :=
  amvb.aangewezen p

/-- Art. 437 lid 2: de voor de handelaar optredende persoon. -/
@[artikel "437" 2]
def art437_lid2_optredendVoor {P : Type} (amvb : Art437_Aanwijzing P) (handelaar : P)
    (treedtOpVoorHandelaar : Prop) : Prop :=
  art437_lid1_handelaar amvb handelaar ∧ treedtOpVoorHandelaar

/-- De gedragingen van art. 437 lid 1 onder a–g, in de uitoefening van beroep of bedrijf. -/
@[artikel "437"]
inductive Art437_Gedraging where
  /-- a: geen aantekening volgens de AMvB-regels van gebruikte of ongeregelde goederen. -/
  | a_geenAantekening
  /-- b: verwerven zonder opgegeven of aangetekende identificerende persoonsgegevens. -/
  | b_verwervenZonderIdentificatie
  /-- c: administratie niet op eerste aanvraag ter inzage geven. -/
  | c_geenInzage
  /-- d: goed niet ter bezichtiging afstaan. -/
  | d_geenBezichtiging
  /-- e: als gestolen of verloren aangegeven goed verwerven of voorhanden hebben. -/
  | e_gesignaleerdGoed
  /-- f: last tot bewaring (ten hoogste veertien dagen) niet opvolgen. -/
  | f_lastTotBewaring
  /-- g: gevraagde opgaven niet tijdig naar waarheid verschaffen. -/
  | g_geenOpgaven
  deriving DecidableEq, Repr

/-- Art. 437 leden 1 en 2: strafbaar is de handelaar, of de voor hem optredende persoon, die
een gedraging onder a–g begaat in de uitoefening van beroep of bedrijf. -/
@[artikel "437"]
def art437_strafbaar {P : Type} (amvb : Art437_Aanwijzing P) (dader handelaar : P)
    (treedtOpVoorHandelaar : Prop) (_g : Art437_Gedraging) (inUitoefeningBeroep : Prop) : Prop :=
  (art437_lid1_handelaar amvb dader ∨ art437_lid2_optredendVoor amvb handelaar treedtOpVoorHandelaar)
    ∧ inUitoefeningBeroep

/-- Art. 437 lid 4: ongeregelde goederen zijn goederen die wegens hun aard of uitvoering, hun
herkomst of de staat waarin zij verkeren niet tot de algemeen gangbare goederen kunnen worden
gerekend. -/
@[artikel "437" 4]
def art437_lid4_ongeregeld (afwijkendeAardOfUitvoering afwijkendeHerkomst afwijkendeStaat :
    Bool) : Bool :=
  afwijkendeAardOfUitvoering || afwijkendeHerkomst || afwijkendeStaat

/-- Art. 437 lid 1 (en lid 2, "dezelfde straf"): hechtenis van ten hoogste zes maanden of
geldboete van de derde categorie; lid 3: ontzetting van de uitoefening van het beroep is
mogelijk. -/
@[artikel "437" 1]
def art437_straf : Strafbedreiging :=
  { hechtenis := some (.maanden 6), geldboete := .categorie .derde }

/-- Art. 437bis lid 1: de gedragingen. -/
@[artikel "437bis" 1]
inductive Art437bis_Gedraging where
  /-- a: een goed van een minderjarige verwerven. -/
  | a_vanMinderjarige
  /-- b: een goed verwerven van iemand van wie hij weet of moet vermoeden dat hij is
  opgenomen in een strafinrichting, rijksinrichting voor kinderbescherming of psychiatrisch
  ziekenhuis. -/
  | b_vanOpgenomene
  deriving DecidableEq, Repr

/-- Art. 437bis: dezelfde straf als art. 437. -/
@[artikel "437bis"]
def art437bis_straf : Strafbedreiging := art437_straf

/-- Art. 437ter lid 1: de aangewezen handelaar die een gemeentelijke verordening ter
bestrijding van heling overtreedt. -/
@[artikel "437ter" 1]
def art437ter_lid1_strafbaar {P : Type} (amvb : Art437_Aanwijzing P) (p : P)
    (overtreedtHelingverordening : Prop) : Prop :=
  art437_lid1_handelaar amvb p ∧ overtreedtHelingverordening

/-- Art. 437ter lid 2: wie van opkopen een beroep of gewoonte maakt zonder de burgemeester (of
een door hem aangewezen ambtenaar) vooraf schriftelijk in kennis te stellen. -/
@[artikel "437ter" 2]
def art437ter_lid2_strafbaar (opkopenBeroepOfGewoonte voorafSchriftelijkGemeld : Bool) : Bool :=
  opkopenBeroepOfGewoonte && !voorafSchriftelijkGemeld

/-- Art. 437ter: hechtenis van ten hoogste drie maanden of geldboete van de derde categorie. -/
@[artikel "437ter"]
def art437ter_straf : Strafbedreiging :=
  { hechtenis := some (.maanden 3), geldboete := .categorie .derde }

/-! ## "Voorzien door het Wetboek van Strafrecht" -/

/-- De bepalingen van het wetboek waarvan de delictsomschrijving in een situatie vervuld kan
zijn. De misdrijven van Boek 2 staan in `Boek2/GevaarEnVernieling.lean`. Voor niet uitgewerkte
artikelen is er `overig`. -/
inductive Bepaling where
  /-- Een misdrijf van Boek 2: artikelnummer met toevoeging, bijvoorbeeld `"161bis"`. -/
  | boek2 (artikel : String)
  | art424
  | art426bis
  | art427 (onder : Nat)
  | art429 (onder : Nat)
  | art431
  | art437
  | art437bis
  | art437ter
  | overig (artikel : String)
  deriving DecidableEq, Repr

/-- Een situatie, voor zover het wetboek erin voorziet: de bepalingen waarvan de
delictsomschrijving vervuld is. Gebruikt voor de algemene voorrangsregels van APV 2:11 lid 3
en 2:23 lid 2, die geen artikel noemen. -/
structure Voorziening where
  vervuld : List Bepaling := []
  deriving DecidableEq, Repr

/-- Het wetboek voorziet in de situatie als minstens één delictsomschrijving vervuld is. -/
def Voorziening.voorziet (v : Voorziening) : Bool := !v.vervuld.isEmpty

/-- Bouw een voorziening uit de uitgewerkte onderdelen van art. 427 (de toelichtingen noemen
art. 427 onder 6° bij versperring van de weg) en de overige vervulde bepalingen. -/
def Voorziening.uit427 (o2 : Art427_Onder2) (o6 : Art427_Onder6) (overig : List Bepaling) :
    Voorziening :=
  { vervuld := (if art427_onder2_vervuld o2 then [.art427 2] else []) ++
      (if art427_onder6_vervuld o6 then [.art427 6] else []) ++ overig }

/-- Is een onderdeel van art. 427 vervuld, dan voorziet het wetboek in de situatie. -/
theorem Voorziening.uit427_onder6 (o2 : Art427_Onder2) (o6 : Art427_Onder6)
    (ov : List Bepaling) (h : art427_onder6_vervuld o6 = true) :
    (Voorziening.uit427 o2 o6 ov).voorziet = true := by
  unfold Voorziening.uit427 Voorziening.voorziet
  cases art427_onder2_vervuld o2 <;> simp [h]

/-! ## Eigenschappen van de strafbedreigingen -/

/-- Art. 437ter bedreigt een kortere hechtenis dan art. 437 (drie in plaats van zes maanden),
met dezelfde boetecategorie. -/
theorem art437ter_lichter_dan_437 :
    art437ter_straf.geldboete = art437_straf.geldboete ∧
    art437ter_straf.hechtenis = some (.maanden 3) ∧ art437_straf.hechtenis = some (.maanden 6) :=
  ⟨rfl, rfl, rfl⟩

/-- Op de peildatum: art. 437ter (en 437) maximaal € 10.300, art. 429 en 426bis € 5.150,
art. 424, 427 en 431 € 515. -/
example :
    art437ter_straf.maximumGeldboete .overtreding = 10300 ∧
    art429_straf.maximumGeldboete .overtreding = 5150 ∧
    art426bis_straf.maximumGeldboete .overtreding = 5150 ∧
    (art424_straf false).maximumGeldboete .overtreding = 515 ∧
    art427_straf.maximumGeldboete .overtreding = 515 ∧
    art431_straf.maximumGeldboete .overtreding = 515 := by decide

end Wetgeving.WetboekVanStrafrecht
