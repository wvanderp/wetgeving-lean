import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.CollectieveActie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.ElektronischVerkeer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 6: oneerlijke handelspraktijken (art. 6:193a–6:193j)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De begrippen consument, handelaar en handelspraktijk staan in `Overeenkomst.lean`. `Oneerlijkheidsgrond` zegt waarom een praktijk oneerlijk is en `Handelspraktijk.onrechtmatig` of de handelaar daarmee onrechtmatig handelt. "Een besluit dat hij anders niet
had genomen" gaat steeds over de gemiddelde consument (lid 2 van art. 6:193a) en is invoer: `anderBesluit`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Milieuclaims en keurmerken (art. 6:193a) -/

/-- Een keurmerk: een betrouwbaarheidskeurmerk, kwaliteitskeurmerk of gelijkwaardig keurmerk, publiek of privaat (art. 6:193a lid 1 onder s). -/
@[artikel "6:193a" 1]
structure Keurmerk where
  /-- Het Unierecht of het nationale recht verplicht het. -/
  wettelijkVerplicht : Bool := false
  /-- Het heeft tot doel een product, proces of bedrijfsactiviteit "te onderscheiden en te promoten". -/
  onderscheidtEnPromoot : Bool := true
  /-- Het doet dat door te verwijzen naar milieukenmerken, sociale kenmerken of beide. -/
  milieuOfSociaal : Bool
  deriving DecidableEq, Repr

/-- Onder s: een duurzaamheidskeurmerk is vrijwillig, "met uitsluiting van … verplichte keurmerken". -/
@[artikel "6:193a" 1]
def Keurmerk.duurzaamheid (k : Keurmerk) : Bool := !k.wettelijkVerplicht && k.onderscheidtEnPromoot && k.milieuOfSociaal

/-- Een boodschap over het milieu (art. 6:193a lid 1 onder q en r). -/
@[artikel "6:193a" 1]
structure Milieuboodschap where
  /-- Gedaan in een commerciële communicatie, in welke vorm ook, dus ook met een logo of merknaam. -/
  commercieel : Bool
  /-- Het recht verplicht haar. -/
  wettelijkVerplicht : Bool := false
  /-- Zij stelt of impliceert een positief, geen, minder schadelijk of verbeterd effect op het milieu. -/
  gunstigEffect : Bool
  /-- Zij is "schriftelijk of mondeling, waaronder via audiovisuele media" gedaan, dus niet alleen met een plaatje of symbool. -/
  inWoorden : Bool
  /-- Het keurmerk waarin zij is opgenomen. -/
  keurmerk : Option Keurmerk := none
  /-- Zij is op hetzelfde medium duidelijk en in het oog springend gespecificeerd. -/
  gespecificeerd : Bool := false
  deriving DecidableEq, Repr

/-- Onder q: een milieuclaim. -/
@[artikel "6:193a" 1]
def Milieuboodschap.claim (m : Milieuboodschap) : Bool := m.commercieel && !m.wettelijkVerplicht && m.gunstigEffect

/-- Onder r: een generieke milieuclaim, zoals "milieuvriendelijk" zonder uitleg. Een claim met alleen een beeld is wel een milieuclaim (onder q), maar geen generieke. -/
@[artikel "6:193a" 1]
def Milieuboodschap.generiek (m : Milieuboodschap) : Bool := m.claim && m.inWoorden && !m.keurmerk.any (·.duurzaamheid) && !m.gespecificeerd

/-- Een regeling achter een keurmerk (art. 6:193a lid 1 onder t). -/
@[artikel "6:193a" 1]
structure Certificeringsregeling where
  verificatieDoorDerde : Bool
  voorwaardenOpenbaar : Bool
  /-- 1°: open voor alle handelaren die kunnen en willen voldoen, op transparante, eerlijke en niet-discriminerende voorwaarden. -/
  openVoorAllen : Bool
  /-- 2°: de eisen zijn uitgewerkt in overleg met deskundigen en belanghebbenden. -/
  inOverleg : Bool
  /-- 3°: er zijn procedures bij niet-naleving, met intrekking of schorsing. -/
  sancties : Bool
  /-- 4°: het toezicht volgt een objectieve procedure door een bekwame en onafhankelijke derde. -/
  onafhankelijkToezicht : Bool
  deriving DecidableEq, Repr

@[artikel "6:193a" 1]
def Certificeringsregeling.voldoet (c : Certificeringsregeling) : Bool := c.verificatieDoorDerde && c.voorwaardenOpenbaar && c.openVoorAllen && c.inOverleg && c.sancties && c.onafhankelijkToezicht

/-- Waarop milieuprestaties steunen (art. 6:193a lid 1 onder u). -/
@[artikel "6:193a" 1]
inductive Prestatiegrondslag where
  /-- De EU-milieukeur volgens Verordening (EG) nr. 66/2010. -/
  | euMilieukeur
  /-- Een nationale of regionale milieukeurregeling volgens EN ISO 14024 type I. -/
  | milieukeurregeling (officieelErkendInLidstaat : Bool)
  /-- Ander toepasselijk Unierecht. -/
  | anderUnierecht (hoogstePrestaties : Bool)
  /-- Bijvoorbeeld een eigen onderzoek. -/
  | anders
  deriving DecidableEq, Repr

/-- Onder u: zijn het erkende voortreffelijke milieuprestaties? -/
@[artikel "6:193a" 1]
def Prestatiegrondslag.erkend : Prestatiegrondslag → Bool
  | .euMilieukeur => true
  | .milieukeurregeling b | .anderUnierecht b => b
  | .anders => false

/-- De milieuprestaties waarop een handelaar zich beroept (art. 6:193g onder ac). -/
@[artikel "6:193a" 1, artikel "6:193g"]
structure Milieuprestatie where
  grondslag : Prestatiegrondslag
  /-- Zij zijn "relevant … voor de claim": een keurmerk voor het papier van de doos bewijst niets over het product. -/
  relevantVoorClaim : Bool
  /-- De handelaar kan ze aantonen. -/
  aantoonbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 6:193g onder ac: dragen deze prestaties een generieke claim? -/
@[artikel "6:193g"]
def Milieuprestatie.draagtClaim (p : Milieuprestatie) : Bool := p.grondslag.erkend && p.relevantVoorClaim && p.aantoonbaar

/-- Art. 6:193a lid 1 onder m: een onlinemarktplaats is een dienst met software waarmee consumenten op afstand een overeenkomst kunnen sluiten met "andere handelaren of consumenten". -/
@[artikel "6:193a" 1]
def art6_193a_onlinemarktplaats (gebruiktSoftware sluitenOpAfstand metAnderenDanBeheerder : Bool) : Bool := gebruiktSoftware && sluitenOpAfstand && metAnderenDanBeheerder

/-! ## Misleiding (art. 6:193c en 6:193d) -/

/-- Regels waaraan handelaren zich kunnen binden (art. 6:193a lid 1 onder i). -/
@[artikel "6:193a" 1]
structure Gedragsregels where
  /-- Zij zeggen hoe handelaren die zich binden, zich gedragen bij bepaalde handelspraktijken of in bepaalde bedrijfssectoren. -/
  voorPraktijkOfSector : Bool := true
  /-- Zij zijn bij of krachtens wettelijke voorschriften vastgesteld. -/
  wettelijkVastgesteld : Bool := false
  deriving DecidableEq, Repr

/-- Onder i: een gedragscode. -/
@[artikel "6:193a" 1]
def Gedragsregels.gedragscode (r : Gedragsregels) : Bool := r.voorPraktijkOfSector && !r.wettelijkVastgesteld

/-- Wat er achter een claim over toekomstige milieuprestaties staat (art. 6:193c lid 2 onder d). -/
@[artikel "6:193c" 2]
structure Milieuplan where
  /-- De verplichtingen zijn duidelijk, objectief, openbaar toegankelijk en verifieerbaar. -/
  verplichtingen : Bool
  /-- Zij staan in "een uitvoerig en realistisch uitvoeringsplan". -/
  uitvoerigEnRealistisch : Bool
  /-- Het plan heeft "meetbare en tijdsgebonden doelen". -/
  meetbareDoelen : Bool
  /-- Het plan bevat ook de "andere relevante elementen die noodzakelijk zijn om dat plan te helpen verwezenlijken, zoals de toewijzing van middelen". -/
  middelenEnAndereElementen : Bool
  /-- Een onafhankelijke externe deskundige verifieert het regelmatig. -/
  externGeverifieerd : Bool
  /-- Diens bevindingen zijn voor consumenten beschikbaar. -/
  bevindingenBeschikbaar : Bool
  deriving DecidableEq, Repr

/-- Wat de informatie doet (art. 6:193c lid 1). Waarover zij gaat, staat in de lijst a–g, maar die geeft alleen voorbeelden ("zoals"). -/
@[artikel "6:193c" 1]
structure Verkoopinformatie where
  feitelijkOnjuist : Bool
  /-- Zij misleidt de gemiddelde consument of kan dat, al dan niet door de algemene presentatie. -/
  misleidt : Bool
  anderBesluit : Bool
  deriving DecidableEq, Repr

@[artikel "6:193c" 1]
def Verkoopinformatie.misleidend (i : Verkoopinformatie) : Bool := (i.feitelijkOnjuist || i.misleidt) && i.anderBesluit

/-- De bijzondere gevallen van art. 6:193c lid 2. -/
@[artikel "6:193c" 2]
inductive BijzondereMisleiding where
  /-- a: verwarring met producten, merken, namen of kenmerken van een concurrent, ook door vergelijkende reclame. -/
  | verwarring
  /-- b: een verplichting uit een gedragscode niet nakomen. -/
  | gedragscode (regels : Gedragsregels) (concreetEnKenbaar zegtGebondenTeZijn anderBesluit : Bool)
  /-- c: een goed als identiek voorstellen aan dat in een andere lidstaat, terwijl het aanzienlijk verschilt. -/
  | andereSamenstelling (aanzienlijkVerschil gerechtvaardigd : Bool)
  /-- d: een milieuclaim over toekomstige prestaties. `none`: er is geen plan. -/
  | toekomstigeMilieuclaim (plan : Option Milieuplan)
  /-- e: reclame met voordelen die irrelevant zijn en niet uit het product of de activiteit voortvloeien. -/
  | irrelevantVoordeel (irrelevant uitKenmerk : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193c lid 2. Leeskeuze: de eis dat de consument anders had besloten, staat in de tekst alleen bij onder b en geldt dus niet voor de andere onderdelen. Andere lezing: hij geldt ook onder a, c, d en e, want art. 6 lid 2 van Richtlijn 2005/29/EG stelt hem in de aanhef, voor al deze gevallen. Anders dan bij
art. 6:193g onder f ontbreken die woorden daar in de Nederlandse wet helemaal. -/
@[artikel "6:193c" 2]
def BijzondereMisleiding.misleidend : BijzondereMisleiding → Bool
  | .verwarring => true
  | .gedragscode r c g b => r.gedragscode && c && g && b
  | .andereSamenstelling v g => v && !g
  | .toekomstigeMilieuclaim p => !p.any fun p => p.verplichtingen && p.uitvoerigEnRealistisch && p.meetbareDoelen && p.middelenEnAndereElementen && p.externGeverifieerd && p.bevindingenBeschikbaar
  | .irrelevantVoordeel i k => i && !k

/-- **"Klimaatneutraal in 2040" mag alleen met een plan dat een buitenstaander controleert.** Elk onderdeel telt: een plan met doelen en data maar zonder geld is niet genoeg. -/
theorem art6_193c_klimaatneutraal (a b c d e f : Bool) : (BijzondereMisleiding.toekomstigeMilieuclaim none).misleidend = true ∧
    ((BijzondereMisleiding.toekomstigeMilieuclaim (some ⟨a, b, c, d, e, f⟩)).misleidend = false ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- **Een gedragscode schenden is misleidend als de handelaar zei zich eraan te houden en de consument daardoor kon kiezen** (art. 6:193c lid 2 onder b). Regels uit de wet zijn geen gedragscode, en regels die niet over een praktijk of sector gaan ook niet. -/
theorem art6_193c_gedragscode (c g b : Bool) : ((BijzondereMisleiding.gedragscode {} c g b).misleidend = true ↔ c = true ∧ g = true ∧ b = true) ∧ (BijzondereMisleiding.gedragscode { wettelijkVastgesteld := true } c g b).misleidend = false ∧
    (BijzondereMisleiding.gedragscode { voorPraktijkOfSector := false } c g b).misleidend = false := by cases c <;> cases g <;> cases b <;> decide

/-- Wat er met essentiële informatie gebeurde (art. 6:193d lid 2 en 3). -/
@[artikel "6:193d" 2, artikel "6:193d" 3]
inductive Informatielot where
  | weggelaten
  | verborgen
  /-- Onduidelijk, onbegrijpelijk of dubbelzinnig. -/
  | onduidelijk
  | teLaat
  /-- Het commerciële oogmerk blijkt niet, terwijl het ook niet duidelijk is uit de context. -/
  | oogmerkVerzwegen
  /-- Duidelijk en op tijd gegeven. -/
  | gegeven
  /-- Lid 4: het medium was beperkt, en de informatie is langs een andere weg beschikbaar gesteld (oordeel). -/
  | langsAndereWeg
  deriving DecidableEq, Repr

/-- Art. 6:193d: is dit een misleidende omissie? Lid 4 geldt voor weglaten en verbergen. -/
@[artikel "6:193d" 1, artikel "6:193d" 2, artikel "6:193d" 3, artikel "6:193d" 4]
def Informatielot.misleidendeOmissie (l : Informatielot) (essentieel anderBesluit : Bool) : Bool := anderBesluit && match l with
  | .weggelaten | .verborgen | .onduidelijk | .teLaat => essentieel
  | .oogmerkVerzwegen => true
  | .gegeven | .langsAndereWeg => false

/-! ## Wat essentieel is (art. 6:193e en 6:193f) -/

/-- Een boodschap aan consumenten (art. 6:193a lid 1 onder g). -/
@[artikel "6:193a" 1]
structure Verkoopboodschap where
  commercieel : Bool := true
  /-- Zij vermeldt de kenmerken en de prijs van het product, "op een aan het gebruikte medium aangepaste wijze". -/
  vermeldtKenmerken : Bool
  vermeldtPrijs : Bool
  /-- De consument kan daardoor een aankoop doen (oordeel). -/
  aankoopMogelijk : Bool := true
  deriving DecidableEq, Repr

/-- Onder g: een uitnodiging tot aankoop. -/
@[artikel "6:193a" 1]
def Verkoopboodschap.uitnodigingTotAankoop (b : Verkoopboodschap) : Bool := b.commercieel && b.vermeldtKenmerken && b.vermeldtPrijs && b.aankoopMogelijk

/-- Informatie bij een uitnodiging tot aankoop (art. 6:193e lid 1). -/
@[artikel "6:193e" 1]
inductive Aankoopinformatie where
  /-- a -/ | kenmerken
  /-- b -/ | identiteitEnAdres
  /-- c: de prijs met belastingen, of hoe die wordt berekend, en de extra kosten. -/
  | prijs
  /-- d: betaling, levering en uitvoering, als die afwijken van professionele toewijding. -/
  | afwijkendeUitvoering (wijktAf : Bool)
  /-- e -/ | herroepingsrecht (bestaat : Bool)
  /-- f: op een onlinemarktplaats (`art6_193a_onlinemarktplaats`): of de aanbieder een handelaar is. -/
  | aanbiederIsHandelaar (opOnlinemarktplaats : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193e lid 1: is de informatie essentieel? Alleen bij een uitnodiging tot aankoop (`Verkoopboodschap.uitnodigingTotAankoop`), en niet als zij al uit de context blijkt. -/
@[artikel "6:193e" 1]
def Aankoopinformatie.essentieel (a : Aankoopinformatie) (uitnodigingTotAankoop blijktUitContext : Bool) : Bool := uitnodigingTotAankoop && !blijktUitContext && match a with
  | .kenmerken | .identiteitEnAdres | .prijs => true
  | .afwijkendeUitvoering b | .herroepingsrecht b | .aanbiederIsHandelaar b => b

/-- Andere informatie die de wet essentieel noemt (art. 6:193e lid 2–4 en 6:193f). -/
@[artikel "6:193e" 2, artikel "6:193e" 3, artikel "6:193e" 4, artikel "6:193f"]
inductive BijzondereInformatie where
  /-- 6:193e lid 2: de belangrijkste parameters van de rangschikking van zoekresultaten en hun relatieve gewicht. De consument kan zoeken naar producten "die worden aangeboden door verschillende handelaren of door consumenten". `zoekmachine`: de aanbieder is een online zoekmachine
  volgens Verordening (EU) 2019/1150; dan geldt het lid niet. -/
  | rangschikking (vanVerschillendeHandelaren vanConsumenten zoekmachine : Bool)
  /-- Lid 3: of en hoe is nagegaan dat beoordelingen van echte gebruikers komen. -/
  | echtheidBeoordelingen (toontBeoordelingen : Bool)
  /-- Lid 4: hoe een vergelijkingsdienst producten op milieu- of sociale kenmerken vergelijkt. -/
  | vergelijkingsmethode (vergelijktDuurzaamheid : Bool)
  /-- 6:193f, bij commerciële communicatie. a: art. 3:15d lid 1 en 2 en 3:15e lid 1. -/
  | elektronischeDienst (commercieel : Bool)
  /-- b: art. 6:230m lid 1 onder a, b, c, e–h, o en p, en 6:230v lid 1–3, 5, 6 (eerste zin) en 7. -/
  | overeenkomstOpAfstand (commercieel : Bool)
  /-- c: art. 7:502 lid 1–3: wat de organisator en de doorverkoper van een pakketreis vooraf vertellen, zoals bestemming, vervoer, adres en totaalprijs. -/
  | pakketreis (commercieel : Bool)
  /-- d: art. 73–75 van de Geneesmiddelenwet. Die zijn sinds 10 december 2013 vervallen (Stb. 2013, 407). -/
  | geneesmiddel (commercieel : Bool)
  /-- e: art. 4:20 en 4:25b van de Wet op het financieel toezicht: de informatie vooraf over een financieel product of een financiële dienst, ook over beloning en belangen. -/
  | financieelProduct (commercieel : Bool)
  /-- f: art. 2b van de Prijzenwet: wat bij of krachtens algemene maatregel van bestuur over prijzen moet worden bekendgemaakt, ook per meeteenheid, over vergoedingen bij diensten, op rekeningen (lid 1) en over prijsverminderingen (lid 2). -/
  | prijsaanduiding (commercieel : Bool)
  /-- g: art. 6 van Verordening (EU) 2017/1129: het prospectus bij effecten. -/
  | prospectus (commercieel : Bool)
  deriving DecidableEq, Repr

/-- Is de informatie essentieel (art. 6:193e lid 2–4 en 6:193f)? Leeskeuze bij 6:193f onder d: vervallen artikelen noemen geen informatie, dus dat onderdeel maakt niets essentieel. Andere lezing: het verwijst nog naar de artikelen zoals zij luidden. -/
@[artikel "6:193e" 2, artikel "6:193e" 3, artikel "6:193e" 4, artikel "6:193f"]
def BijzondereInformatie.essentieel : BijzondereInformatie → Bool
  | .rangschikking h c m => (h || c) && !m
  | .echtheidBeoordelingen b | .vergelijkingsmethode b | .elektronischeDienst b | .overeenkomstOpAfstand b | .pakketreis b | .financieelProduct b | .prijsaanduiding b | .prospectus b => b
  | .geneesmiddel _ => false

/-- **De informatie die een andere wet voorschrijft, mag in reclame niet ontbreken** (art. 6:193f): dat geldt voor de webwinkel, de verkoop op afstand, de pakketreis, het financiële product, de prijs en het prospectus, maar alleen bij commerciële communicatie. Voor geneesmiddelen
verwijst de wet naar vervallen artikelen. -/
theorem art6_193f_perOnderdeel : let onderdelen : List (Bool → BijzondereInformatie) := [.elektronischeDienst, .overeenkomstOpAfstand, .pakketreis, .geneesmiddel, .financieelProduct, .prijsaanduiding, .prospectus]
    onderdelen.map (fun o => Informatielot.weggelaten.misleidendeOmissie (o true).essentieel true) = [true, true, true, false, true, true, true] ∧ onderdelen.all (fun o => !(o false).essentieel) = true := by decide

vereist WetOpHetFinancieelToezicht art "4:20" voor BijzondereInformatie omdat "art. 6:193f onder e: informatie over financiële producten"
vereist WetOpHetFinancieelToezicht art "4:25b" voor BijzondereInformatie omdat "art. 6:193f onder e: informatie over beleggingsproducten"
vereist VerordeningOnlineTussenhandel art "2" voor BijzondereInformatie omdat "art. 6:193e lid 2: wat een online zoekmachine is"

/-- **Een prijs zonder btw in een advertentie met bestelknop is een misleidende omissie; in een naamsreclame zonder prijs of product niet.** Een advertentie zonder prijs, of een waarmee de consument nog niets kan kopen, is ook geen uitnodiging tot aankoop. -/
theorem art6_193e_prijs : let advertentie : Verkoopboodschap := { vermeldtKenmerken := true, vermeldtPrijs := true }; let zonderBtw (b : Verkoopboodschap) (l : Informatielot) := l.misleidendeOmissie (Aankoopinformatie.prijs.essentieel b.uitnodigingTotAankoop false) true
    zonderBtw advertentie .weggelaten = true ∧ zonderBtw { advertentie with vermeldtKenmerken := false } .weggelaten = false ∧ zonderBtw { advertentie with vermeldtPrijs := false } .weggelaten = false ∧ zonderBtw { advertentie with aankoopMogelijk := false } .weggelaten = false ∧
    zonderBtw { advertentie with commercieel := false } .weggelaten = false ∧ zonderBtw advertentie .gegeven = false ∧ zonderBtw advertentie .langsAndereWeg = false := by decide

/-- **Een marktplaats vertelt of de verkoper een handelaar is; een webwinkel met alleen eigen spullen hoeft dat niet** (art. 6:193a lid 1 onder m en 6:193e lid 1 onder f). Een prikbord in de supermarkt en een site waar je niets kunt sluiten, zijn geen onlinemarktplaats. -/
theorem art6_193e_marktplaats (s a o : Bool) : (Aankoopinformatie.aanbiederIsHandelaar (art6_193a_onlinemarktplaats s a o)).essentieel true false = true ↔ s = true ∧ a = true ∧ o = true := by cases s <;> cases a <;> cases o <;> decide

/-- **Een marktplaats of vergelijker legt uit hoe hij zoekresultaten ordent, een winkel met alleen zijn eigen assortiment niet**; het lid gaat over producten van verschillende handelaren of van consumenten. Een zoekmachine hoeft het volgens dit artikel ook niet; daarvoor verwijst het naar
de Europese verordening. -/
theorem art6_193e_lid2_rangschikking (h c m : Bool) : (BijzondereInformatie.rangschikking h c m).essentieel = true ↔ (h = true ∨ c = true) ∧ m = false := by cases h <;> cases c <;> cases m <;> decide

/-- **Een webwinkel die zijn adres weglaat, schendt twee regels**: hij voldoet niet aan art. 3:15d, wat hij verder ook toont, en in reclame is het een misleidende omissie (art. 6:193f onder a). -/
theorem art6_193f_en_3_15d (a : Dienstaanbod) (hd : a.dienst.informatiemaatschappij = true) (hg : .adresVanVestiging ∉ a.getoond) :
    art3_15d_voldaan a = false ∧ Informatielot.weggelaten.misleidendeOmissie (BijzondereInformatie.elektronischeDienst true).essentieel true = true := ⟨art3_15d_adresVerplicht a hd hg, rfl⟩

/-! ## De zwarte lijst (art. 6:193g) -/

/-- Wat de handelaar deed nadat hij een product voor een genoemde prijs aanbood (art. 6:193g onder f). -/
@[artikel "6:193g"]
inductive Lokwijze where
  /-- 1°: hij weigert het te tonen. -/
  | nietTonen
  /-- 2°: hij weigert een bestelling op te nemen of binnen een redelijke termijn te leveren. -/
  | nietLeveren
  /-- 3°: hij toont een exemplaar met gebreken. -/
  | gebrekkigTonen
  deriving DecidableEq, Repr

/-- Praktijken die onder alle omstandigheden misleidend zijn. Heeft het onderdeel een voorwaarde of uitzondering, dan staat die als feit bij de constructor.

Leeskeuze bij "bedrieglijk" (g, q en w): een onware bewering is genoeg; de lijst vraagt daar niet of de handelaar het wist, en onder ai wel ("op de hoogte is"). Andere lezing: "bedrieglijk" vraagt dat hij wist dat het niet klopte. -/
@[artikel "6:193g"]
inductive ZwarteLijst where
  /-- a: beweren aan een gedragscode gebonden te zijn "en daarnaar te handelen". -/
  | a_gedragscode (isGebonden handeltErnaar : Bool)
  /-- b: een label aanbrengen. -/
  | b_label (toestemming : Bool)
  /-- c: beweren dat een instantie een gedragscode heeft erkend. -/
  | c_codeErkend (isWaar : Bool)
  /-- d: beweren dat een instelling de handelaar of het product aanbeveelt, erkent of goedkeurt. -/
  | d_aanbevolen (isWaar voorwaardenVervuld : Bool)
  /-- e: lokken met een prijs terwijl er een gegrond vermoeden is dat niet genoeg voor die prijs kan worden geleverd. -/
  | e_lokvoorraad (vermoedenVanTekort gemeld : Bool)
  /-- f: lokken met een prijs. `omAnderAanTePrijzen`: "met de bedoeling een ander product aan te prijzen". Leeskeuze: die bedoeling hoort bij alle drie de gevallen, zoals in Richtlijn 2005/29/EG, bijlage I punt 6, waar de zin op een eigen regel na a), b) en c) staat. Andere, letterlijke lezing: in de
  Nederlandse wet staat zij alleen onder 3°, zodat weigeren te tonen of te leveren altijd misleidend is. -/
  | f_lokken (daarna : Lokwijze) (omAnderAanTePrijzen : Bool)
  /-- g: bedrieglijk beweren dat het product, al dan niet onder speciale voorwaarden, maar zeer beperkte tijd beschikbaar is. `omSnelTeBeslissen`: "om de consument onmiddellijk te doen beslissen en hem geen kans of onvoldoende tijd te geven een geïnformeerd besluit te nemen". Over de voorraad gaat onder r. -/
  | g_valseHaast (isWaar omSnelTeBeslissen : Bool)
  /-- h: klantendienst beloven en die "enkel" in een andere taal geven dan die waarin vooraf met de consument is gecommuniceerd. `officieleTaal`: dat was een officiële taal van de lidstaat waar de handelaar is gevestigd; dan geldt het onderdeel niet. -/
  | h_andereTaal (officieleTaal ookInTaalVanVooraf voorafGemeld : Bool)
  /-- i: doen alsof verkoop legaal is. -/
  | i_legaal (isWaar : Bool)
  /-- j: wettelijke rechten als eigen voordeel voorstellen. -/
  | j_wettelijkRecht
  /-- k: betaalde redactionele inhoud. -/
  | k_advertorial (duidelijkHerkenbaar : Bool)
  /-- l: onjuiste beweringen over gevaar voor de veiligheid. -/
  | l_gevaar (isWaar : Bool)
  /-- m: doelbewust doen denken dat een bepaalde fabrikant het maakte. -/
  | m_nabootsing (doelbewust isWaar : Bool)
  /-- n: een piramidesysteem: de vergoeding komt eerder uit nieuwe deelnemers dan uit verkoop. -/
  | n_piramide (tegenBetaling vooralUitAanbrengen : Bool)
  /-- o: beweren te stoppen of te verhuizen. -/
  | o_opheffing (isWaar : Bool)
  /-- p: beweren dat een product helpt bij kansspelen. -/
  | p_kansspel
  /-- q: bedrieglijk beweren dat een product geneest. -/
  | q_genezing (isWaar : Bool)
  /-- r: onjuiste marktinformatie om ongunstiger voorwaarden te laten aanvaarden. -/
  | r_markt (isWaar metDieBedoeling : Bool)
  /-- s: een wedstrijd zonder de prijs of een redelijk alternatief toe te kennen. -/
  | s_prijsvraag (prijsOfAlternatiefToegekend : Bool)
  /-- t: "gratis", terwijl er meer te betalen is dan onvermijdelijke kosten van reactie, afhalen of bezorgen. -/
  | t_gratis (alleenOnvermijdelijkeKosten : Bool)
  /-- u: reclame met een factuur, alsof er al is besteld. -/
  | u_factuur (alBesteld : Bool)
  /-- v: bedrieglijk beweren of de indruk wekken dat hij niet voor zijn handel, bedrijf, ambacht of beroep optreedt, bijvoorbeeld als goed doel, of zich als consument voordoen. -/
  | v_nietAlsHandelaar
  /-- w: bedrieglijk doen denken dat er service is in een andere lidstaat. -/
  | w_service (isWaar : Bool)
  /-- x: betaalde zoekresultaten. -/
  | x_betaaldeRangschikking (betaald duidelijkGemeld : Bool)
  /-- y: doorverkoop van tickets die met een bot zijn gekocht. -/
  | y_tickets (limietenElektronischOmzeild : Bool)
  /-- z: beweren dat beoordelingen van echte gebruikers komen. -/
  | z_beoordelingen (redelijkeStappenGenomen : Bool)
  /-- aa: valse beoordelingen of aanbevelingen plaatsen, of misleidend voorstellen. -/
  | aa_valseBeoordelingen
  /-- ab: een duurzaamheidskeurmerk tonen. De tekst verbiedt het als het "niet op een certificeringsregeling is gebaseerd of niet door overheidsinstanties is ingesteld". Leeskeuze: één van beide is genoeg om het te mogen tonen. Andere, letterlijke lezing: allebei zijn nodig. -/
  | ab_keurmerk (k : Keurmerk) (regeling : Option Certificeringsregeling) (doorOverheid : Bool)
  /-- ac: een generieke milieuclaim. `prestatie`: de milieuprestaties die de handelaar aanvoert. -/
  | ac_milieuclaim (m : Milieuboodschap) (prestatie : Option Milieuprestatie)
  /-- ad: een claim over het hele product of bedrijf, terwijl zij een deel betreft. -/
  | ad_geheel (m : Milieuboodschap) (betreftAlleenDeel : Bool)
  /-- ae: beweren dat door compensatie van broeikasgassen het effect neutraal, verminderd of positief is. `vanProduct`: de bewering gaat over "een product", en niet alleen over het bedrijf. -/
  | ae_compensatie (vanProduct : Bool)
  /-- af: wettelijke eisen aan alle producten in de categorie als eigen kenmerk voorstellen. -/
  | af_wettelijkeEis
  /-- ag: verzwijgen dat een update slecht is voor de werking. -/
  | ag_slechteUpdate
  /-- ah: een update noodzakelijk noemen die alleen functionaliteit verbetert. -/
  | ah_onnodigeUpdate (alleenFunctionaliteit : Bool)
  /-- ai: reclame voor een zaak met een ingebouwde beperking van de duurzaamheid. -/
  | ai_ingebouwdeSlijtage (handelaarWist : Bool)
  /-- aj: valse claim over de levensduur. -/
  | aj_levensduur (isWaar : Bool)
  /-- ak: een zaak repareerbaar noemen. -/
  | ak_repareerbaar (isWaar : Bool)
  /-- al: aanzetten tot eerder vervangen van verbruiksgoederen, zoals inkt. -/
  | al_vervangen (technischNodig : Bool)
  /-- am: verzwijgen dat onderdelen van een ander de werking aantasten, of dat ten onrechte beweren. -/
  | am_onderdelenVanAnder (verzwegenOfOnwaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193g: valt het gedrag onder de lijst? Zo ja, dan is het "onder alle omstandigheden" misleidend. -/
@[artikel "6:193g"]
def ZwarteLijst.misleidend : ZwarteLijst → Bool
  | .a_gedragscode g h => !(g && h)
  | .c_codeErkend w | .i_legaal w | .l_gevaar w | .o_opheffing w | .q_genezing w | .w_service w | .aj_levensduur w | .ak_repareerbaar w => !w
  | .b_label t => !t
  | .d_aanbevolen w v => !(w && v)
  | .e_lokvoorraad v g => v && !g
  | .f_lokken _ a => a
  | .g_valseHaast w o => !w && o
  | .h_andereTaal o t g => !o && !t && !g
  | .k_advertorial h => !h
  | .m_nabootsing d w => d && !w
  | .n_piramide b n => b && n
  | .r_markt w b => !w && b
  | .s_prijsvraag t => !t
  | .t_gratis o => !o
  | .u_factuur b => !b
  | .x_betaaldeRangschikking b g => b && !g
  | .y_tickets o => o
  | .z_beoordelingen s => !s
  | .ab_keurmerk k r o => k.duurzaamheid && !(r.any (·.voldoet) || o)
  | .ac_milieuclaim m p => m.generiek && !p.any (·.draagtClaim)
  | .ad_geheel m d => m.claim && d
  | .ae_compensatie p => p
  | .ah_onnodigeUpdate f => f
  | .ai_ingebouwdeSlijtage w => w
  | .al_vervangen t => !t
  | .am_onderdelenVanAnder v => v
  | .j_wettelijkRecht | .p_kansspel | .v_nietAlsHandelaar | .aa_valseBeoordelingen | .af_wettelijkeEis | .ag_slechteUpdate => true

/-- **"Groen" zonder uitleg mag niet, "dit flesje is van 100% gerecycled plastic" wel.** Alleen een plaatje van een groen blad is geen generieke claim. Met de EU-milieukeur mag "groen" wel, maar niet als die alleen voor het papier van de doos geldt of als de handelaar haar niet kan aantonen. -/
theorem art6_193g_groen (e : Option Milieuprestatie) : let groen : Milieuboodschap := { commercieel := true, gunstigEffect := true, inWoorden := true }; let keur : Milieuprestatie := { grondslag := .euMilieukeur, relevantVoorClaim := true, aantoonbaar := true }
    let fout (p : Milieuprestatie) := (ZwarteLijst.ac_milieuclaim groen (some p)).misleidend
    (ZwarteLijst.ac_milieuclaim groen none).misleidend = true ∧ (ZwarteLijst.ac_milieuclaim { groen with gespecificeerd := true } e).misleidend = false ∧ ({ groen with inWoorden := false } : Milieuboodschap).claim = true ∧ (ZwarteLijst.ac_milieuclaim { groen with inWoorden := false } e).misleidend = false ∧
    fout keur = false ∧ fout { keur with relevantVoorClaim := false } = true ∧ fout { keur with aantoonbaar := false } = true ∧ fout { keur with grondslag := .anders } = true ∧ (∀ b, fout { keur with grondslag := .milieukeurregeling b } = !b ∧ fout { keur with grondslag := .anderUnierecht b } = !b) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun b => ?_⟩
  cases b <;> exact ⟨rfl, rfl⟩

/-- **"Dit product is klimaatneutraal door compensatie" mag nooit, hoe goed onderbouwd ook.** Over het bedrijf zegt dit onderdeel niets; dan kunnen onder ac en ad en art. 6:193c nog gelden. -/
theorem art6_193g_compensatie (p : Bool) : (ZwarteLijst.ae_compensatie p).misleidend = p := by cases p <;> rfl

/-- **Een zelfbedacht duurzaamheidskeurmerk mag niet**: er moet een certificeringsregeling met onafhankelijk toezicht achter zitten, of de overheid moet het hebben ingesteld. Een wettelijk verplicht label en een keurmerk dat niets over milieu of mensen zegt, vallen erbuiten. Wie een claim in een
duurzaamheidskeurmerk opneemt, doet geen generieke claim; opname in een ander keurmerk helpt niet. -/
theorem art6_193g_keurmerk (r : Option Certificeringsregeling) : let k : Keurmerk := { milieuOfSociaal := true }; let groen : Milieuboodschap := { commercieel := true, gunstigEffect := true, inWoorden := true }; let ander : Keurmerk := { milieuOfSociaal := false }
    (ZwarteLijst.ab_keurmerk k none false).misleidend = true ∧ (ZwarteLijst.ab_keurmerk k (some ⟨true, true, true, true, true, false⟩) false).misleidend = true ∧ (ZwarteLijst.ab_keurmerk k (some ⟨true, true, true, true, true, true⟩) false).misleidend = false ∧ (ZwarteLijst.ab_keurmerk k none true).misleidend = false ∧
    (ZwarteLijst.ab_keurmerk { k with wettelijkVerplicht := true } r false).misleidend = false ∧ (ZwarteLijst.ab_keurmerk ander r false).misleidend = false ∧ (ZwarteLijst.ab_keurmerk { k with onderscheidtEnPromoot := false } r false).misleidend = false ∧
    ({ groen with keurmerk := some k } : Milieuboodschap).generiek = false ∧ ({ groen with keurmerk := some ander } : Milieuboodschap).generiek = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **"Gratis" met alleen verzendkosten mag, en een echte opheffingsuitverkoop ook.** "Alleen vandaag" als dat niet waar is mag niet, als het de klant moet opjagen. "Nog één op voorraad" als dat niet waar is, valt onder r: dat is verboden als het hem slechtere voorwaarden moet laten slikken. -/
theorem art6_193g_winkel (w o : Bool) : (ZwarteLijst.t_gratis true).misleidend = false ∧ (ZwarteLijst.t_gratis false).misleidend = true ∧ ((ZwarteLijst.g_valseHaast w o).misleidend = true ↔ w = false ∧ o = true) ∧ ((ZwarteLijst.r_markt w o).misleidend = true ↔ w = false ∧ o = true) ∧
    (ZwarteLijst.o_opheffing true).misleidend = false ∧ (ZwarteLijst.x_betaaldeRangschikking true true).misleidend = false := by cases w <;> cases o <;> decide

/-- **Wie zegt dat hij een gedragscode naleeft, moet dat ook doen**: aangesloten zijn is niet genoeg. -/
theorem art6_193g_naleven (g h : Bool) : (ZwarteLijst.a_gedragscode g h).misleidend = false ↔ g = true ∧ h = true := by cases g <;> cases h <;> decide

/-- **Een Nederlandse webwinkel mag een Nederlandse klant in het Engels helpen, een Duitse webwinkel die eerst Nederlands sprak niet zomaar** (onder h): Nederlands is geen officiële taal van Duitsland. Hij moet het vooraf melden of ook in het Nederlands helpen. -/
theorem art6_193g_taal (o t g : Bool) : (ZwarteLijst.h_andereTaal o t g).misleidend = true ↔ o = false ∧ t = false ∧ g = false := by cases o <;> cases t <;> cases g <;> decide

/-! ## Agressie (art. 6:193h en 6:193i) -/

/-- Wat meetelt bij het oordeel of een praktijk agressief is (art. 6:193h lid 2). -/
@[artikel "6:193h" 2]
inductive Agressieomstandigheid where
  /-- a -/ | tijdstipPlaatsAardOfVasthoudendheid
  /-- b -/ | dreigendOfGrof
  /-- c: tegenslag of omstandigheden die zo ernstig zijn dat zij het oordeel van de consument kunnen beperken, uitbuiten. Dat is de handelaar bekend, en hij doet het "met het oogmerk het besluit van de consument … te beïnvloeden". -/
  | uitbuitenTegenslag (handelaarWist metOogmerk : Bool)
  /-- d: bezwarende of disproportionele niet-contractuele belemmeringen, bijvoorbeeld bij opzeggen. -/
  | belemmering
  /-- e -/ | dreigenMetOnwettigeMaatregel
  deriving DecidableEq, Repr

/-- Art. 6:193h lid 2: wordt met de omstandigheid rekening gehouden? Zij weegt mee in het oordeel van lid 1 (`Druk.vrijheidAanzienlijkBeperkt`) en is geen vereiste: lid 1 kijkt naar "al haar kenmerken en omstandigheden". -/
@[artikel "6:193h" 2]
def Agressieomstandigheid.teltMee : Agressieomstandigheid → Bool
  | .uitbuitenTegenslag w o => w && o
  | _ => true

/-- Het middel waarmee druk wordt gezet (art. 6:193h lid 1). -/
@[artikel "6:193h" 1, artikel "6:193a" 1]
inductive Drukmiddel where
  | intimidatie
  /-- Ook lichamelijk geweld. -/
  | dwang
  /-- Pressie, "zelfs zonder gebruik van of dreiging met fysiek geweld". `machtspositieUitgebuit`: door een machtspositie ten aanzien van de consument uit te buiten; `vermogenAanzienlijkBeperkt`: op een wijze die zijn vermogen om geïnformeerd te besluiten aanzienlijk beperkt. -/
  | pressie (machtspositieUitgebuit vermogenAanzienlijkBeperkt : Bool)
  /-- Bijvoorbeeld een vriendelijk aanbod. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:193h lid 1: is het intimidatie, dwang of ongepaste beïnvloeding? Dat laatste volgens art. 6:193a lid 1 onder h. -/
@[artikel "6:193h" 1, artikel "6:193a" 1]
def Drukmiddel.telt : Drukmiddel → Bool
  | .intimidatie | .dwang => true
  | .pressie m v => m && v
  | .geen => false

/-- Druk op de consument (art. 6:193h lid 1). -/
@[artikel "6:193h" 1]
structure Druk where
  middel : Drukmiddel
  /-- De keuzevrijheid of vrijheid van handelen wordt of kan aanzienlijk worden beperkt, gelet op de omstandigheden van lid 2 (oordeel). -/
  vrijheidAanzienlijkBeperkt : Bool
  anderBesluit : Bool
  deriving DecidableEq, Repr

@[artikel "6:193h" 1]
def Druk.agressief (d : Druk) : Bool := d.middel.telt && d.vrijheidAanzienlijkBeperkt && d.anderBesluit

/-- **Aandringen is pas ongepast als de handelaar een machtspositie uitbuit en de klant daardoor niet meer goed kan nadenken** (art. 6:193a lid 1 onder h). Dwang en intimidatie tellen altijd, maar ook dan moet zijn vrijheid aanzienlijk beperkt zijn en zijn besluit kunnen veranderen. -/
theorem art6_193h_pressie (m v b a : Bool) : ((Druk.mk (.pressie m v) b a).agressief = true ↔ m = true ∧ v = true ∧ b = true ∧ a = true) ∧ ((Druk.mk .dwang b a).agressief = true ↔ b = true ∧ a = true) ∧ ((Druk.mk .intimidatie b a).agressief = true ↔ b = true ∧ a = true) ∧
    (Druk.mk .geen b a).agressief = false := by cases m <;> cases v <;> cases b <;> cases a <;> decide

/-- Praktijken die onder alle omstandigheden agressief zijn (art. 6:193i). -/
@[artikel "6:193i"]
inductive AgressieveLijst where
  /-- a: doen denken dat de consument het pand niet mag verlaten zonder overeenkomst. -/
  | a_nietWeg
  /-- b: een verzoek negeren om het huis te verlaten of weg te blijven. `rechtmatigInvorderen`: voor zover wettelijk gerechtvaardigd, om een contractuele verplichting te doen naleven. -/
  | b_blijvenZitten (rechtmatigInvorderen : Bool)
  /-- c: hardnekkig en ongewenst aandringen op afstand. -/
  | c_aandringen (hardnekkigEnOngewenst rechtmatigInvorderen : Bool)
  /-- d: bij een verzekeringsclaim om irrelevante stukken vragen of stelselmatig niet antwoorden, om de consument af te houden. -/
  | d_verzekering (metDieBedoeling : Bool)
  /-- e: kinderen rechtstreeks aanzetten tot kopen of tot zeuren. -/
  | e_kinderen
  /-- f: betaling, terugzending of bewaring vragen van wat niet is besteld. -/
  | f_ongevraagd (gevraagdDoorConsument : Bool)
  /-- g: zeggen dat de baan of het inkomen van de handelaar op het spel staat. -/
  | g_medelijden
  /-- h: bedrieglijk een prijs voorspiegelen die er niet is of die geld kost. -/
  | h_prijsGewonnen (prijsBestaat kostGeld : Bool)
  deriving DecidableEq, Repr

@[artikel "6:193i"]
def AgressieveLijst.agressief : AgressieveLijst → Bool
  | .a_nietWeg | .e_kinderen | .g_medelijden => true
  | .b_blijvenZitten i => !i
  | .c_aandringen h i => h && !i
  | .d_verzekering b => b
  | .f_ongevraagd g => !g
  | .h_prijsGewonnen b k => !b || k

/-- **Een incassobureau mag blijven bellen over een echte schuld, een verkoper niet.** En "u heeft gewonnen, bel dit betaalnummer" mag nooit, ook niet als er echt een prijs is. -/
theorem art6_193i_bellen : (AgressieveLijst.c_aandringen true true).agressief = false ∧ (AgressieveLijst.c_aandringen true false).agressief = true ∧ (AgressieveLijst.h_prijsGewonnen true true).agressief = true ∧ (AgressieveLijst.h_prijsGewonnen true false).agressief = false := by decide

/-- **Klanten opsluiten, kinderen laten zeuren en "anders verlies ik mijn baan" mogen nooit** (onder a, e en g); een verzekeraar die stukken vraagt of zwijgt pas niet als hij de klant wil afhouden (onder d). -/
theorem art6_193i_altijd (b : Bool) : [AgressieveLijst.a_nietWeg, .e_kinderen, .g_medelijden].all (·.agressief) = true ∧ (AgressieveLijst.d_verzekering b).agressief = b := ⟨rfl, rfl⟩

/-! ## Oneerlijk en onrechtmatig (art. 6:193b) -/

/-- Waarom een praktijk oneerlijk is (art. 6:193b lid 2 en 3). -/
@[artikel "6:193b" 2, artikel "6:193b" 3]
inductive Oneerlijkheidsgrond where
  /-- Lid 2: in strijd met professionele toewijding, waarbij het vermogen om geïnformeerd te besluiten merkbaar is of kan zijn beperkt. -/
  | algemeen (strijdMetToewijding vermogenBeperkt anderBesluit : Bool)
  | informatie (i : Verkoopinformatie)
  | bijzonder (b : BijzondereMisleiding)
  | omissie (l : Informatielot) (essentieel anderBesluit : Bool)
  | zwarteLijst (z : ZwarteLijst)
  | druk (d : Druk)
  | agressieveLijst (a : AgressieveLijst)
  /-- Lid 4: gangbare en rechtmatige reclame met overdreven uitspraken die niemand letterlijk neemt. -/
  | overdrijving
  deriving DecidableEq, Repr

/-- Lid 3 onder a: misleidend volgens art. 6:193c–6:193g. -/
@[artikel "6:193b" 3]
def Oneerlijkheidsgrond.misleidend : Oneerlijkheidsgrond → Bool
  | .informatie i => i.misleidend
  | .bijzonder b => b.misleidend
  | .omissie l e a => l.misleidendeOmissie e a
  | .zwarteLijst z => z.misleidend
  | _ => false

/-- Lid 3 onder b: agressief volgens art. 6:193h en 6:193i. -/
@[artikel "6:193b" 3]
def Oneerlijkheidsgrond.agressief : Oneerlijkheidsgrond → Bool
  | .druk d => d.agressief
  | .agressieveLijst a => a.agressief
  | _ => false

/-- Art. 6:193b lid 2–4: is de praktijk oneerlijk? -/
@[artikel "6:193b" 2, artikel "6:193b" 3, artikel "6:193b" 4]
def Oneerlijkheidsgrond.oneerlijk (g : Oneerlijkheidsgrond) : Bool := g.misleidend || g.agressief || match g with
  | .algemeen s v a => s && v && a
  | _ => false

/-- **Bij de zwarte lijst hoeft niemand te bewijzen dat een consument erin trapte.** Bij de algemene norm, misleidende informatie, een omissie en druk moet de praktijk het besluit van de gemiddelde consument wel kunnen beïnvloeden. Bij de bijzondere gevallen van art. 6:193c lid 2 vraagt de tekst dat
alleen onder b: verwarring met een concurrent is dus zonder dat al oneerlijk. "Red Bull geeft je vleugels" is overdrijving en niet oneerlijk. -/
theorem art6_193b_zonderEffect (o m s v c g e w : Bool) (l : Informatielot) (d : Drukmiddel) : (Oneerlijkheidsgrond.zwarteLijst .aa_valseBeoordelingen).oneerlijk = true ∧ (Oneerlijkheidsgrond.bijzonder .verwarring).oneerlijk = true ∧ (Oneerlijkheidsgrond.bijzonder (.gedragscode {} c g false)).oneerlijk = false ∧
    (Oneerlijkheidsgrond.informatie ⟨o, m, false⟩).oneerlijk = false ∧ (Oneerlijkheidsgrond.algemeen s v false).oneerlijk = false ∧ (Oneerlijkheidsgrond.omissie l e false).oneerlijk = false ∧ (Oneerlijkheidsgrond.druk ⟨d, w, false⟩).oneerlijk = false ∧ Oneerlijkheidsgrond.overdrijving.oneerlijk = false := by
  simp [Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Oneerlijkheidsgrond.agressief, Verkoopinformatie.misleidend, Druk.agressief, ZwarteLijst.misleidend, BijzondereMisleiding.misleidend, Informatielot.misleidendeOmissie]

/-- Een praktijk van een bepaalde partij (art. 6:193a lid 1 en 3 en 6:193b lid 1). -/
@[artikel "6:193a" 1, artikel "6:193a" 3, artikel "6:193b" 1]
structure Handelspraktijk where
  van : Partij
  /-- Hij handelt ten behoeve van een handelaar, zoals een ingehuurde influencer. -/
  voorHandelaar : Bool := false
  verbandMetVerkoop : Bool := true
  aanConsumenten : Bool := true
  /-- Lid 3: het gaat om het gehalte of de keuring van goederen van edelmetaal. -/
  edelmetaal : Bool := false
  grond : Oneerlijkheidsgrond
  deriving DecidableEq, Repr

/-- Art. 6:193b lid 1: handelt de handelaar onrechtmatig jegens de consument? -/
@[artikel "6:193b" 1, artikel "6:193a" 3]
def Handelspraktijk.onrechtmatig (h : Handelspraktijk) : Bool := art6_193a_handelspraktijk h.van h.voorHandelaar h.verbandMetVerkoop h.aanConsumenten && !h.edelmetaal && h.grond.oneerlijk

/-- **Een influencer die zegt dat een product gratis was terwijl hij betaald kreeg, handelt onrechtmatig; een tevreden klant met hetzelfde bericht niet**, want die is geen handelaar en handelt ook niet voor een. -/
theorem art6_193b_influencer (g : Oneerlijkheidsgrond) (h : g.oneerlijk = true) : (Handelspraktijk.mk ⟨true, false⟩ true true true false g).onrechtmatig = true ∧ (Handelspraktijk.mk ⟨true, false⟩ false true true false g).onrechtmatig = false := by
  simp [Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, h]

/-- Voor wie de gemiddelde consument staat (art. 6:193a lid 2). -/
@[artikel "6:193a" 2]
inductive Doelgroep where
  | iedereen
  /-- De groep waarop de handelaar zich richt. -/
  | gericht (groep : String)
  /-- Een groep die door beperking, leeftijd of goedgelovigheid bijzonder vatbaar is, wat de handelaar redelijkerwijs kon voorzien. -/
  | vatbaar (groep : String) (voorzienbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193a lid 2: van welke groep telt het gemiddelde lid? `none`: van alle consumenten. -/
@[artikel "6:193a" 2]
def Doelgroep.maatgevend : Doelgroep → Option String
  | .iedereen => none
  | .gericht g => some g
  | .vatbaar g v => if v then some g else none

/-- **Reclame die volwassenen doorzien, kan voor kinderen misleidend zijn**, als de handelaar wist dat zij keken. -/
theorem art6_193a_lid2_kinderen : (Doelgroep.vatbaar "kinderen" true).maatgevend = some "kinderen" ∧ (Doelgroep.vatbaar "kinderen" false).maatgevend = Doelgroep.iedereen.maatgevend := by decide

/-! ## Bewijs en gevolgen (art. 6:193j) -/

/-- Wat er tegen de handelaar is ingesteld (art. 6:193j lid 1). -/
@[artikel "6:193j" 1]
inductive Praktijkzaak where
  | vordering
  /-- Een verzoek aan het gerechtshof Den Haag (art. 3:305d lid 1) om deze maatregel. -/
  | hofverzoek (gevraagd : Hofmaatregel)
  deriving DecidableEq, Repr

/-- Art. 6:193j lid 1: valt de zaak onder de bewijsregel? Een vordering wel, en van de verzoeken aan het hof alleen dat van art. 3:305d lid 1 onder a: een overtreding laten staken. -/
@[artikel "6:193j" 1]
def Praktijkzaak.onderBewijsregel : Praktijkzaak → Bool
  | .vordering => true
  | .hofverzoek m => m == .staken

/-- Art. 6:193j lid 1: ligt de bewijslast voor de juistheid en volledigheid van zijn informatie bij de handelaar? `ingevolgeAfdeling`: de zaak steunt op art. 6:193b–6:193i; `passend`: dat lijkt passend, gelet op de omstandigheden en de belangen van de partijen (oordeel). Dit is een "andere
verdeling" volgens art. 150 Rv. -/
@[artikel "6:193j" 1]
def art6_193j_handelaarBewijst (z : Praktijkzaak) (ingevolgeAfdeling passend : Bool) : Bool := z.onderBewijsregel && ingevolgeAfdeling && passend

/-- Art. 6:193j lid 2: is hij voor de schade aansprakelijk? Ja, tenzij hij bewijst dat de daad niet aan zijn schuld is te wijten en ook niet op een andere grond voor zijn rekening komt. -/
@[artikel "6:193j" 2]
def Handelspraktijk.aansprakelijk (h : Handelspraktijk) (schade bewijstGeenSchuld bewijstNietVoorRekening : Bool) : Bool := h.onrechtmatig && schade && !(bewijstGeenSchuld && bewijstNietVoorRekening)

/-- Art. 6:193j lid 3: een overeenkomst die als gevolg van "een oneerlijke handelspraktijk" tot stand kwam, is vernietigbaar. Dat vraagt een praktijk van een handelaar (art. 6:193a lid 1 onder d) waarvoor de afdeling geldt (lid 3). -/
@[artikel "6:193j" 3]
def Handelspraktijk.overeenkomst (h : Handelspraktijk) (gevolgDaarvan : Bool) : Geldigheid := if h.onrechtmatig && gevolgDaarvan then .vernietigbaar else .geldig

/-- De schadevergoeding is die van art. 6:162, met een omgekeerde bewijslast voor de toerekening. -/
theorem art6_193j_alsArt6_162 (h : Handelspraktijk) (s g r : Bool) : h.aansprakelijk s g r = art6_162_lid1_schadevergoeding { strijdMetWettelijkePlicht := h.onrechtmatig } (art6_162_lid3_toerekenbaar (!g) (!r)) s := by
  simp only [Handelspraktijk.aansprakelijk, art6_162_lid1_schadevergoeding, art6_162_lid2_onrechtmatig, art6_162_lid3_toerekenbaar]
  generalize h.onrechtmatig = o
  cases o <;> cases s <;> cases g <;> cases r <;> rfl

/-- **Wie door een valse opheffingsuitverkoop een bank kocht, heeft drie jaar om de koop te vernietigen**, vanaf de dag waarop hij dat kon (art. 3:52 lid 1 onder d). -/
theorem art6_193j_bank (h : Handelspraktijk) (d op : Dag) (hg : h.onrechtmatig = true) (ho : op ≤ termijnEinde d 3) : h.overeenkomst true = .vernietigbaar ∧ h.overeenkomst false = .geldig ∧
    Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := .andere (some d), op := op } = true := by
  refine ⟨by simp [Handelspraktijk.overeenkomst, hg], by simp [Handelspraktijk.overeenkomst], ?_⟩
  simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Vernietigingspoging.laatsteDag_gewoon, Partijkring.volledig, Zijdigheid.medePartij, isVerjaard, Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, ho]

/-- **Van een particulier die liegt, koop je niet volgens dit artikel vernietigbaar**: hij is geen handelaar. Dwaling en bedrog staan elders (art. 6:228 en 3:44). Bij het gehalte van goud geldt de afdeling ook niet. -/
theorem art6_193j_lid3_particulier (g : Oneerlijkheidsgrond) (h : g.oneerlijk = true) : let verkoper : Handelspraktijk := { van := ⟨true, true⟩, grond := g }
    verkoper.overeenkomst true = .vernietigbaar ∧ ({ verkoper with van := ⟨true, false⟩ } : Handelspraktijk).overeenkomst true = .geldig ∧ ({ verkoper with edelmetaal := true } : Handelspraktijk).overeenkomst true = .geldig ∧
    ({ verkoper with aanConsumenten := false } : Handelspraktijk).overeenkomst true = .geldig := by
  simp [Handelspraktijk.overeenkomst, Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, h]

/-- **Tegen misleiding kan het hof een rectificatie bevelen, tegen agressie niet** (art. 3:305d lid 1 onder c). Het staken van de overtreding kan bij allebei; de rectificatie komt daar bij misleiding bij ("tevens"). -/
theorem art3_305d_rectificatie (g : Oneerlijkheidsgrond) (h : g.agressief = true) : let verzoek (g : Oneerlijkheidsgrond) : Hofverzoek := { overtreding := g.oneerlijk, misleidend := g.misleidend, bevolen := [.staken] }
    (verzoek g).mogelijk .rectificatie = false ∧ (verzoek g).mogelijk .staken = true ∧ (verzoek (.zwarteLijst .aa_valseBeoordelingen)).mogelijk .rectificatie = true := by
  have hm : g.misleidend = false := by cases g <;> simp_all [Oneerlijkheidsgrond.agressief, Oneerlijkheidsgrond.misleidend]
  have hl : (Oneerlijkheidsgrond.zwarteLijst .aa_valseBeoordelingen).misleidend = true := rfl
  simp [Hofverzoek.mogelijk, Hofverzoek.toegang, Hofverzoek.bevelsgrond, Overleg.genoeg, hm, Oneerlijkheidsgrond.oneerlijk, h, hl]

/-- **Wie zijn gelijk moet bewijzen, wint niet bij twijfel**: als dat passend is, draagt de handelaar de bewijslast, bij een vordering en ook als een consumentenorganisatie het hof vraagt de praktijk te laten staken. Bij een verzoek om een gedragscode aan te passen niet, en ook niet als de zaak niet op
deze afdeling steunt. -/
theorem art6_193j_bewijslast (i p : Bool) : art6_193j_handelaarBewijst .vordering i p = (i && p) ∧ art6_193j_handelaarBewijst (.hofverzoek .staken) i p = (i && p) ∧ art6_193j_handelaarBewijst (.hofverzoek .gedragscodeAanpassen) i p = false := by
  cases i <;> cases p <;> decide

/-- **Verdriet van een klant telt pas mee als de handelaar ervan wist én hem ermee wilde beïnvloeden** (art. 6:193h lid 2 onder c). De andere omstandigheden tellen altijd mee. -/
theorem art6_193h_tegenslag (w o : Bool) : ((Agressieomstandigheid.uitbuitenTegenslag w o).teltMee = true ↔ w = true ∧ o = true) ∧
    [Agressieomstandigheid.tijdstipPlaatsAardOfVasthoudendheid, .dreigendOfGrof, .belemmering, .dreigenMetOnwettigeMaatregel].all (·.teltMee) = true := by cases w <;> cases o <;> decide

/-! ## De voorwaarden van de lijsten -/

/-- **Een ware bewering staat niet op de zwarte lijst, een onware wel.** Een keurmerk met toestemming mag, een aanbeveling alleen als zij klopt én aan de voorwaarden is voldaan. -/
theorem art6_193g_beweringen (w : Bool) : (ZwarteLijst.b_label w).misleidend = !w ∧ (ZwarteLijst.d_aanbevolen true w).misleidend = !w ∧ (ZwarteLijst.d_aanbevolen w true).misleidend = !w ∧ (ZwarteLijst.k_advertorial w).misleidend = !w ∧
    (ZwarteLijst.s_prijsvraag w).misleidend = !w ∧ (ZwarteLijst.u_factuur w).misleidend = !w ∧ (ZwarteLijst.z_beoordelingen w).misleidend = !w ∧ (ZwarteLijst.al_vervangen w).misleidend = !w := by cases w <;> decide

/-- **Waar de lijst twee dingen eist, is één niet genoeg.** Lokken met een prijs is verboden bij een verzwegen tekort; weigeren te tonen of te leveren of een kapot exemplaar tonen als de handelaar zo iets anders wil verkopen, dus niet als alleen de levering stilligt; nabootsen als het doelbewust en onwaar is; een piramide als er betaald wordt voor het aanbrengen; onjuiste marktinformatie als
zij de consument slechtere voorwaarden moet laten aanvaarden. -/
theorem art6_193g_beideEisen (a b : Bool) : ((ZwarteLijst.e_lokvoorraad a b).misleidend = true ↔ a = true ∧ b = false) ∧ [Lokwijze.nietTonen, .nietLeveren, .gebrekkigTonen].map (fun d => (ZwarteLijst.f_lokken d a).misleidend) = [a, a, a] ∧ ((ZwarteLijst.m_nabootsing a b).misleidend = true ↔ a = true ∧ b = false) ∧
    ((ZwarteLijst.n_piramide a b).misleidend = true ↔ a = true ∧ b = true) ∧ ((ZwarteLijst.r_markt a b).misleidend = true ↔ a = false ∧ b = true) := by cases a <;> cases b <;> decide

/-- **Een milieuclaim is er alleen in reclame, vrijwillig, en met een gunstig effect.** Een verplicht energielabel valt erbuiten; "100% groen" over een product waarvan alleen de doos is gerecycled niet. -/
theorem art6_193a_milieuclaim : let m : Milieuboodschap := { commercieel := true, gunstigEffect := true, inWoorden := false }
    m.claim = true ∧ ({ m with commercieel := false } : Milieuboodschap).claim = false ∧ ({ m with wettelijkVerplicht := true } : Milieuboodschap).claim = false ∧ ({ m with gunstigEffect := false } : Milieuboodschap).claim = false ∧
    (ZwarteLijst.ad_geheel m true).misleidend = true ∧ (ZwarteLijst.ad_geheel m false).misleidend = false ∧ (ZwarteLijst.ad_geheel { m with commercieel := false } true).misleidend = false := by decide

/-- **Juiste informatie kan misleiden, en onjuiste informatie is al genoeg**, als het besluit erdoor kan veranderen (art. 6:193c lid 1). -/
theorem art6_193c_eenVanBeide (o m : Bool) : (Verkoopinformatie.mk o m true).misleidend = false ↔ o = false ∧ m = false := by cases o <;> cases m <;> decide

/-- **Een ander recept onder dezelfde naam moet te rechtvaardigen zijn, en een irrelevant voordeel is er een dat niet uit het product komt** (art. 6:193c lid 2 onder c en e). -/
theorem art6_193c_receptEnVoordeel (a b : Bool) : ((BijzondereMisleiding.andereSamenstelling a b).misleidend = true ↔ a = true ∧ b = false) ∧ ((BijzondereMisleiding.irrelevantVoordeel a b).misleidend = true ↔ a = true ∧ b = false) := by cases a <;> cases b <;> decide

/-- **Een deurverkoper moet weg als de bewoner dat vraagt, een deurwaarder met een echte vordering niet meteen; en voor wat je niet bestelde, mag de verkoper geen geld vragen.** Dat je dan ook niet hoeft te betalen, volgt uit art. 7:7. -/
theorem art6_193i_deur (b : Bool) : (AgressieveLijst.b_blijvenZitten b).agressief = !b ∧ (AgressieveLijst.f_ongevraagd b).agressief = !b := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
