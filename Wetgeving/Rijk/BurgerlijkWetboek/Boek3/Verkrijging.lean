import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel4.Verpandingsverboden

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 1 en 2: verkrijging, overdracht en levering (art. 3:80–3:85 en 3:89–3:98)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Goed.levering` geeft voor elk goed de vereiste levering, ook voor een beperkt recht of aandeel daarop (art. 3:96 en 3:98). `Overdracht.geldig` telt de eisen van art. 3:83 en 3:84 op: een overdraagbaar goed, titel, beschikkingsbevoegdheid en levering. Of de verkrijger
op een bepaalde dag ook rechthebbende is, ook als de vervreemder onbevoegd was, staat in `Derdenbescherming.lean` (`Overdracht.verkrijgt`). Hoe men een goed verliest zonder dat een ander het verkrijgt (art. 3:80 lid 4), staat in `Boek5/RoerendeZaken.lean`. Art. 3:92a is vervallen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Verkrijgen (art. 3:80 en 3:82) -/

/-- Manieren om een goed te verkrijgen (art. 3:80 lid 2 en 3). -/
@[artikel "3:80" 1, artikel "3:80" 2, artikel "3:80" 3]
inductive Verkrijgingswijze where
  | erfopvolging
  /-- Door te trouwen in gemeenschap van goederen. -/
  | boedelmenging
  /-- Art. 2:309. -/
  | fusie
  /-- Art. 2:334a. -/
  | splitsing
  /-- Een besluit tot overgang of een afwikkelingsinstrument bij een bank, verzekeraar of centrale tegenpartij (Wet op het financieel toezicht). -/
  | financieleAfwikkeling
  | overdracht
  | verjaring
  | onteigening
  /-- Een andere wijze die de wet voor een soort goed noemt, zoals natrekking of vinderschap (Boek 5). -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 3:80 lid 2: onder algemene titel volgt iemand een ander op in een heel vermogen of een deel daarvan, met de schulden. -/
@[artikel "3:80" 2, artikel "3:80" 3]
def Verkrijgingswijze.algemeneTitel : Verkrijgingswijze → Bool
  | .erfopvolging | .boedelmenging | .fusie | .splitsing | .financieleAfwikkeling => true
  | .overdracht | .verjaring | .onteigening | .overig => false

vereist WetOpHetFinancieelToezicht art "3a:1" voor Verkrijgingswijze omdat "art. 3:80 lid 2: de afwikkelingsinstrumenten"

/-- Art. 3:82: een afhankelijk recht gaat mee met het recht waar het aan vastzit: wie de vordering krijgt, krijgt het pand- of hypotheekrecht. `afhankelijkVan`: het recht waarvan een opstalrecht afhankelijk is gemaakt (art. 5:101 lid 2). -/
@[artikel "3:82"]
def art3_82_gaatMee (r : Recht) (hoofdrechtGaatOver : Bool) (afhankelijkVan : Option Recht := none) : Bool := art3_7_afhankelijk r afhankelijkVan && hoofdrechtGaatOver

/-- Wie er bij een overdracht handelt. -/
inductive Overdrachtspartij where
  | vervreemder
  | verkrijger
  /-- Iemand die voor geen van beiden optreedt. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 3:89 lid 1, tweede zin, en 3:94 lid 1 en 3: de vervreemder én de verkrijger kunnen, ieder alleen, de akte laten inschrijven of de cessie meedelen. Een ander niet. -/
@[artikel "3:89" 1, artikel "3:94" 1, artikel "3:94" 3]
def Overdrachtspartij.kanVoltooien : Overdrachtspartij → Bool
  | .vervreemder | .verkrijger => true
  | .buitenstaander => false

/-- **De koper van een huis hoeft voor de inschrijving niet op de verkoper te wachten**, en omgekeerd ook niet; een buitenstaander kan het niet. -/
theorem art3_89_inschrijven (p : Overdrachtspartij) : p.kanVoltooien = true ↔ p = .vervreemder ∨ p = .verkrijger := by cases p <;> decide

/-! ## Overdraagbaarheid en titel (art. 3:83–3:85) -/

/-- Geldvorderingen uit beroep of bedrijf waarvoor een verbod op overdracht wel mag (art. 3:83 lid 4). -/
@[artikel "3:83" 4]
inductive VerbodToegestaan where
  /-- a -/
  | betaalOfSpaarrekening
  /-- b: een krediet of lening met meer partijen aan de kant van de kredietgever, nu of later. -/
  | kredietMeerdereKredietgevers
  /-- c: van of op een clearinginstelling, centrale tegenpartij, afwikkelende instantie, verrekeningsinstituut of centrale bank. -/
  | clearingOfCentraleBank
  /-- d: volgens afspraak te betalen op een rekening voor loonbelasting, omzetbelasting en premies (Invorderingswet 1990). -/
  | geblokkeerdeRekening
  deriving DecidableEq, Repr

/-- Wat voor vordering het is, voor het verbod op verpandingsverboden (art. 3:83 lid 3 en 4). -/
@[artikel "3:83" 3, artikel "3:83" 4]
inductive Vorderingssoort where
  /-- Geen geldvordering op naam uit beroep of bedrijf, zoals een vordering van een particulier of een recht op levering. -/
  | gewoon
  /-- Een geldvordering op naam uit de uitoefening van een beroep of bedrijf, eventueel met een uitzondering van lid 4. -/
  | handel (uitzondering : Option VerbodToegestaan)
  deriving DecidableEq, Repr

/-- Lid 3 geldt, en lid 4 niet. -/
@[artikel "3:83" 3, artikel "3:83" 4]
def Vorderingssoort.lid3Geldt : Vorderingssoort → Bool
  | .handel none => true
  | _ => false

/-- Art. 3:94 lid 5 en 3:239 lid 5: bij een handelsvordering gebeurt de mededeling aan de schuldenaar schriftelijk. Leeskeuze: een mondelinge mededeling telt dan niet (art. 3:39). Andere lezing: een ordevoorschrift, zodat zij wel werkt. -/
@[artikel "3:94" 5, artikel "3:239" 5]
def Vorderingssoort.mededelingTelt (s : Vorderingssoort) (schriftelijk : Bool) : Bool := !s.lid3Geldt || schriftelijk

vereist WetOpHetFinancieelToezicht art "1:1" voor VerbodToegestaan omdat "art. 3:83 lid 4 onder c: clearinginstelling"
vereist Faillissementswet art "212a" voor VerbodToegestaan omdat "art. 3:83 lid 4 onder c: centrale tegenpartij, afwikkelende instantie, verrekeningsinstituut en centrale bank"
vereist Invorderingswet1990 art "34" lid 3 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"
vereist Invorderingswet1990 art "35" lid 5 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"
vereist Invorderingswet1990 art "35a" lid 4 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"

/-- Wat een beding tussen schuldeiser en schuldenaar wil (art. 3:83 lid 2 en 3). -/
@[artikel "3:83" 2, artikel "3:83" 3]
inductive Verbodstrekking where
  /-- Overdracht is uitgesloten, en daarmee ook verpanding (art. 3:228). -/
  | sluitOverdrachtUit
  /-- Alleen verpanding is uitgesloten. -/
  | sluitVerpandingUit
  /-- Overdracht of verpanding wordt alleen tegengegaan, zoals met een boete. -/
  | gaatTegen
  deriving DecidableEq, Repr

/-- Een beding tussen schuldeiser en schuldenaar tegen overdracht of verpanding (art. 3:83 lid 2 en 3). -/
@[artikel "3:83" 2, artikel "3:83" 3]
structure Overdrachtsverbod where
  gemaaktOp : Dag
  soort : Vorderingssoort := .gewoon
  strekking : Verbodstrekking := .sluitOverdrachtUit
  deriving DecidableEq, Repr

/-- Art. 3:83 lid 3 met art. 85a van de Overgangswet: is het beding op dag `op` nietig? De strekking maakt niet uit: ook een beding dat overdracht of verpanding alleen tegengaat, is nietig. -/
@[artikel "3:83" 3, artikel "3:83" 4]
def Overdrachtsverbod.nietig (b : Overdrachtsverbod) (op : Dag) : Bool :=
  b.soort.lid3Geldt && decide (OvergangswetNieuwBurgerlijkWetboek.art85a_nietigVanaf b.gemaaktOp ≤ op)

/-- Geldt het beding op dag `op`: is het al gemaakt en niet nietig? -/
@[artikel "3:83" 2, artikel "3:83" 3]
def Overdrachtsverbod.geldt (b : Overdrachtsverbod) (op : Dag) : Bool := decide (b.gemaaktOp ≤ op) && !b.nietig op

/-- Een recht en wat zich tegen overdracht kan verzetten (art. 3:83). -/
@[artikel "3:83" 1, artikel "3:83" 2, artikel "3:83" 5]
inductive Overdraagbaarheid where
  /-- Lid 1: eigendom of een beperkt recht; `verzet`: de wet of de aard van het recht staat overdracht in de weg. -/
  | eigendomOfBeperktRecht (verzet : Bool)
  /-- Lid 1–4: een vordering; `verbod`: schuldeiser en schuldenaar hebben overdracht uitgesloten. -/
  | vordering (verzet : Bool) (verbod : Option Overdrachtsverbod)
  /-- Lid 5: elk ander recht; `wetBepaalt`: de wet zegt dat het overdraagbaar is. -/
  | ander (wetBepaalt : Bool)
  deriving DecidableEq, Repr

/-- Is het recht op dag `op` over te dragen? Een beding telt pas vanaf de dag waarop het is gemaakt, en alleen als het overdracht uitsluit: een boete of een verbod op verpanding laat de overdracht geldig (lid 2). Lid 3 zet alleen een afspraak opzij; de wet of de aard van
het recht (lid 1) kan ook een handelsvordering nog onoverdraagbaar maken. -/
@[artikel "3:83" 1, artikel "3:83" 2, artikel "3:83" 3, artikel "3:83" 5]
def Overdraagbaarheid.overdraagbaar (o : Overdraagbaarheid) (op : Dag) : Bool := match o with
  | .eigendomOfBeperktRecht verzet => !verzet
  | .vordering verzet verbod => !verzet && !verbod.any fun b => b.geldt op && b.strekking == .sluitOverdrachtUit
  | .ander wet => wet

/-- Is het recht op dag `op` te verpanden (art. 3:228)? Het moet overdraagbaar zijn, en er mag geen geldend beding zijn dat verpanding uitsluit. Leeskeuze: zo'n beding werkt net als een overdrachtsverbod, omdat lid 3 het voor handelsvorderingen "niet mogelijk" noemt en dus
voor andere wel, en omdat art. 3:98 de regels over overdracht van overeenkomstige toepassing verklaart op de vestiging van een beperkt recht. Andere lezing: lid 2 noemt alleen de overdraagbaarheid, zodat het beding alleen partijen bindt. -/
@[artikel "3:83" 2, artikel "3:83" 3]
def Overdraagbaarheid.verpandbaar (o : Overdraagbaarheid) (op : Dag) : Bool := o.overdraagbaar op && match o with
  | .vordering _ verbod => !verbod.any fun b => b.geldt op && b.strekking == .sluitVerpandingUit
  | _ => true

/-- **Een particulier kan zijn vordering bij afspraak onoverdraagbaar maken, een huis niet**: art. 3:83 lid 2 geldt alleen voor vorderingen. Een verbod om het huis door te verkopen bindt alleen de koper zelf. De afspraak werkt niet voor de dag waarop zij is gemaakt. -/
theorem art3_83_beding (d op : Dag) : (Overdraagbaarheid.vordering false (some { gemaaktOp := d })).overdraagbaar op = decide (op < d) ∧ (Overdraagbaarheid.eigendomOfBeperktRecht false).overdraagbaar op = true := by
  refine ⟨?_, rfl⟩
  by_cases h : d ≤ op
  · simp [Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, Vorderingssoort.lid3Geldt, h, Nat.not_lt.2 h]
  · simp [Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.geldt, h, Nat.lt_of_not_le h]

/-- **Een verbod op verpanding of een boete op overdracht houdt een cessie niet tegen**; alleen een beding dat de overdracht zelf uitsluit, doet dat. Verpanden kan bij een boete wel en bij de twee andere bedingen niet. -/
theorem art3_83_strekking (d : Dag) : let v (s : Verbodstrekking) : Overdraagbaarheid := .vordering false (some { gemaaktOp := d, strekking := s })
    [Verbodstrekking.sluitOverdrachtUit, .sluitVerpandingUit, .gaatTegen].map (fun s => ((v s).overdraagbaar d, (v s).verpandbaar d)) = [(false, false), (true, false), (true, true)] := by
  simp [Overdraagbaarheid.overdraagbaar, Overdraagbaarheid.verpandbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, Vorderingssoort.lid3Geldt]

/-- **Staat de wet of de aard van het recht overdracht in de weg, dan helpt niets.** Een ander recht is alleen overdraagbaar als de wet dat zegt (lid 5). -/
theorem art3_83_verzet (verbod : Option Overdrachtsverbod) (op : Dag) : (Overdraagbaarheid.vordering true verbod).overdraagbaar op = false ∧ (Overdraagbaarheid.vordering false none).overdraagbaar op = true ∧ (Overdraagbaarheid.eigendomOfBeperktRecht true).overdraagbaar op = false ∧
    (Overdraagbaarheid.ander true).overdraagbaar op = true ∧ (Overdraagbaarheid.ander false).overdraagbaar op = false ∧ (Overdraagbaarheid.ander false).verpandbaar op = false ∧ (Overdraagbaarheid.eigendomOfBeperktRecht false).verpandbaar op = true := by
  refine ⟨by simp [Overdraagbaarheid.overdraagbaar], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Sinds 1 oktober 2025 maakt een verbod op overdracht of verpanding voor een handelsvordering niets meer uit, hoe oud de afspraak ook is en wat zij ook inhoudt.** -/
theorem art3_83_lid3_zonderGevolg (v : Bool) (b : Overdrachtsverbod) (op : Dag) (h : b.soort.lid3Geldt = true) (hg : b.gemaaktOp ≤ op) (ho : Datum.nr ⟨2025, 10, 1⟩ ≤ op) :
    (Overdraagbaarheid.vordering v (some b)).overdraagbaar op = (Overdraagbaarheid.vordering v none).overdraagbaar op ∧ (Overdraagbaarheid.vordering v (some b)).verpandbaar op = (Overdraagbaarheid.vordering v none).verpandbaar op := by
  simp [Overdraagbaarheid.overdraagbaar, Overdraagbaarheid.verpandbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, h, OvergangswetNieuwBurgerlijkWetboek.art85a_uitgewerkt _ _ hg ho]

/-- **Een oud verbod hield de overdracht nog tot en met 30 september 2025 tegen.** Een cessie van die dag mislukt dus, een van de dag erna niet. -/
theorem art3_83_lid3_overgang : let v : Overdraagbaarheid := .vordering false (some { gemaaktOp := Datum.nr ⟨2024, 2, 9⟩, soort := .handel none })
    v.overdraagbaar (Datum.nr ⟨2025, 9, 30⟩) = false ∧ v.overdraagbaar (Datum.nr ⟨2025, 10, 1⟩) = true := by decide +kernel

/-- **Een bank kan nog wel afspreken dat een tegoed op een zakelijke rekening niet mag worden overgedragen**, en hetzelfde geldt voor de andere uitzonderingen van lid 4. -/
theorem art3_83_lid4_uitzondering (u : VerbodToegestaan) (d op : Dag) (h : d ≤ op) : (Overdraagbaarheid.vordering false (some { gemaaktOp := d, soort := .handel (some u) })).overdraagbaar op = false := by
  simp [Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, Vorderingssoort.lid3Geldt, h]

/-- Wat er met het goed gebeurt (art. 3:84 en 3:98). -/
@[artikel "3:84" 1, artikel "3:98"]
inductive Goederenhandeling where
  /-- Overdracht van het goed, ook van een beperkt recht dat al bestaat. -/
  | overdracht
  /-- Vestiging van een beperkt recht. -/
  | vestiging
  /-- Afstand van een beperkt recht. -/
  | afstand
  deriving DecidableEq, Repr

/-- De titel: de rechtsverhouding die tot overdracht verplicht, zoals koop of schenking (art. 3:84 lid 1–3). -/
@[artikel "3:84" 1, artikel "3:84" 2, artikel "3:84" 3]
structure Overdrachtstitel where
  geldigheid : Geldigheid := .geldig
  /-- Lid 2: het goed is voldoende bepaald omschreven. -/
  voldoendeBepaald : Bool := true
  /-- Lid 3: bedoeld als zekerheid, of zonder de strekking dat het goed in het vermogen van de verkrijger valt. -/
  totZekerheidOfZonderVermogensstrekking : Bool := false
  deriving DecidableEq, Repr

/-- Een vernietigbare titel is geldig zolang hij niet is vernietigd; wordt hij dat, dan met terugwerkende kracht (`vernietigd`, art. 3:53). Leeskeuze: lid 3 noemt alleen de "titel van overdracht" en geldt dus niet bij vestiging of afstand van een beperkt recht. Bij pand en hypotheek kan het niet anders: die
strekken juist tot zekerheid (art. 3:227 lid 1), zodat "de wet anders bepaalt" (art. 3:98). Andere lezing: via art. 3:98 kan ook bijvoorbeeld een vruchtgebruik niet tot zekerheid worden gevestigd. -/
@[artikel "3:84" 1, artikel "3:84" 2, artikel "3:84" 3]
def Overdrachtstitel.geldig (t : Overdrachtstitel) (vernietigd : Bool := false) (handeling : Goederenhandeling := .overdracht) : Bool :=
  t.geldigheid != .nietig && !(t.geldigheid == .vernietigbaar && vernietigd) && t.voldoendeBepaald && !(handeling == .overdracht && t.totZekerheidOfZonderVermogensstrekking)

/-- **Elk gebrek in de titel is er een te veel**: nietig, vernietigd, onbepaald, of een overdracht tot zekerheid. Een vernietigbare titel houdt stand zolang niemand hem vernietigt. -/
theorem art3_84_titel (v : Bool) : Overdrachtstitel.geldig {} v = true ∧ Overdrachtstitel.geldig { geldigheid := .nietig } v = false ∧ Overdrachtstitel.geldig { geldigheid := .vernietigbaar } v = !v ∧ Overdrachtstitel.geldig { voldoendeBepaald := false } v = false ∧
    Overdrachtstitel.geldig { totZekerheidOfZonderVermogensstrekking := true } v = false := by cases v <;> decide

/-- Hoe een verbintenis tot overdracht voor een tijd wordt gelezen (art. 3:85). -/
@[artikel "3:85" 1, artikel "3:85" 2]
inductive TijdelijkeOverdracht where
  /-- Lid 1: voor een bepaalde tijd. -/
  | voorBepaaldeTijd
  /-- Lid 2: pas vanaf een later moment. -/
  | vanafLater
  deriving DecidableEq, Repr

/-- De verbintenis na de omzetting: wie vruchtgebruiker wordt en wie meteen eigenaar is. -/
inductive Omgezet where
  /-- De verkrijger krijgt alleen vruchtgebruik voor de tijd. -/
  | vruchtgebruikVerkrijger
  /-- De verkrijger wordt meteen eigenaar, de vervreemder houdt vruchtgebruik voor de tijd. -/
  | eigendomMetVruchtgebruikVervreemder
  deriving DecidableEq, Repr

@[artikel "3:85" 1, artikel "3:85" 2]
def TijdelijkeOverdracht.gelezenAls : TijdelijkeOverdracht → Omgezet
  | .voorBepaaldeTijd => .vruchtgebruikVerkrijger
  | .vanafLater => .eigendomMetVruchtgebruikVervreemder

/-- Art. 3:85: wie op dag `op` na uitvoering eigenaar is, en wie er vruchtgebruik heeft. `laatsteDag`: de laatste dag van "de gestelde tijd": bij lid 1 de tijd waarvoor is overgedragen, bij lid 2 de tijd voordat de verkrijger de zaak vrij krijgt. -/
@[artikel "3:85" 1, artikel "3:85" 2]
def TijdelijkeOverdracht.gerechtigden (t : TijdelijkeOverdracht) (laatsteDag op : Dag) : Overdrachtspartij × Option Overdrachtspartij := match t.gelezenAls with
  | .vruchtgebruikVerkrijger => (.vervreemder, if op ≤ laatsteDag then some .verkrijger else none)
  | .eigendomMetVruchtgebruikVervreemder => (.verkrijger, if op ≤ laatsteDag then some .vervreemder else none)

/-- **Wie een huis "voor tien jaar" koopt, wordt nooit eigenaar; wie het "over tien jaar" krijgt, is het meteen.** De eigenaar blijft steeds dezelfde; na de gestelde tijd vervalt alleen het vruchtgebruik van de ander. -/
theorem art3_85_eigenaar (tot op : Dag) : (TijdelijkeOverdracht.voorBepaaldeTijd.gerechtigden tot op).1 = .vervreemder ∧ (TijdelijkeOverdracht.vanafLater.gerechtigden tot op).1 = .verkrijger ∧
    TijdelijkeOverdracht.voorBepaaldeTijd.gerechtigden tot tot = (.vervreemder, some .verkrijger) ∧ TijdelijkeOverdracht.vanafLater.gerechtigden tot tot = (.verkrijger, some .vervreemder) ∧
    TijdelijkeOverdracht.voorBepaaldeTijd.gerechtigden tot (tot + 1) = (.vervreemder, none) ∧ TijdelijkeOverdracht.vanafLater.gerechtigden tot (tot + 1) = (.verkrijger, none) := by
  simp [TijdelijkeOverdracht.gerechtigden, TijdelijkeOverdracht.gelezenAls]

/-! ## Levering (art. 3:89–3:98) -/

/-- De leveringen die de wet kent. -/
@[artikel "3:89" 1, artikel "3:90" 1, artikel "3:91", artikel "3:93", artikel "3:94" 1, artikel "3:94" 3, artikel "3:95"]
inductive Levering where
  /-- Art. 3:89: een notariële leveringsakte tussen partijen met inschrijving; elk van beiden kan laten inschrijven. -/
  | akteEnInschrijving
  /-- Art. 3:90: het bezit verschaffen. -/
  | bezitsverschaffing
  /-- Art. 3:91: de macht over de zaak verschaffen, bij een opschortende voorwaarde (eigendomsvoorbehoud). -/
  | machtsverschaffing
  /-- Art. 3:93: het toonderpapier leveren als een zaak. -/
  | papier
  /-- Art. 3:93: het orderpapier leveren, met endossement. -/
  | papierMetEndossement
  /-- Art. 3:94 lid 1: een akte en mededeling aan de schuldenaar, door vervreemder of verkrijger. -/
  | akteEnMededeling
  /-- Art. 3:94 lid 3: stille cessie, met een authentieke of geregistreerde akte. -/
  | authentiekeOfGeregistreerdeAkte
  /-- Art. 3:95: een akte, voor al het andere. -/
  | akte
  deriving DecidableEq, Repr

/-- De omstandigheden die de vorm van de levering bepalen. -/
structure Leveringsomstandigheden where
  /-- De zaak of het papier is in de macht van de vervreemder. -/
  inMachtVervreemder : Bool := true
  /-- De voorwaarde van de verbintenis die met de levering wordt uitgevoerd (art. 3:84 lid 4); een opschortende bepaalt ook de vorm (art. 3:91). -/
  voorwaarde : Option Voorwaarde := none
  /-- Art. 3:94 lid 3: de vordering bestaat al of volgt rechtstreeks uit een bestaande rechtsverhouding. -/
  bestaatOfUitBestaandeVerhouding : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:89–3:98: de leveringen die voor dit goed volstaan. Een beperkt recht (art. 3:98) en een aandeel (art. 3:96) volgen het goed waar zij op rusten. Huur, pacht en bruikleen zijn rechten tegen een bepaalde persoon en gaan als een vordering op naam (art. 3:94); de hele overeenkomst overdragen is iets anders (art. 6:159). Rust pand, hypotheek of een ander recht op een vordering, dan volgt ook dat de vordering. Voor het vestigen van pand
geven art. 3:236 en 3:237 nog eigen vormen. -/
@[artikel "3:89" 1, artikel "3:89" 4, artikel "3:90" 1, artikel "3:91", artikel "3:93", artikel "3:94" 1, artikel "3:94" 3, artikel "3:95", artikel "3:96", artikel "3:98"]
def Goed.levering (o : Leveringsomstandigheden) : Goed → List Levering
  | .zaak z teboekgesteld =>
    if art3_3_onroerend z || teboekgesteld then [.akteEnInschrijving]
    else if o.inMachtVervreemder then [if o.voorwaarde == some .opschortend then .machtsverschaffing else .bezitsverschaffing] else [.akte]
  | .vordering .aanToonder => if o.inMachtVervreemder then [.papier] else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .vordering .aanOrder => if o.inMachtVervreemder then [.papierMetEndossement] else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .vordering .opNaam => .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .beperktRecht r g => if r.soort == .zakelijk then g.levering o else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .aandeel g => g.levering o
  | .anderRecht inschrijving => [if inschrijving then .akteEnInschrijving else .akte]

/-- **Voor elk registergoed is er precies één weg: notaris en register.** Voor andere goederen komt die weg nooit voor. -/
theorem art3_89_registergoed (g : Goed) (o : Leveringsomstandigheden) : g.registergoed = true ↔ g.levering o = [.akteEnInschrijving] := by
  induction g with
  | zaak z t =>
    simp only [Goed.registergoed, Goed.levering]
    split
    · simp_all
    · obtain ⟨a, b, c⟩ := o
      cases a <;> rcases b with _ | _ | _ <;> simp_all
  | vordering v =>
    obtain ⟨a, b, c⟩ := o
    cases v <;> cases a <;> cases c <;> simp [Goed.registergoed, Goed.levering]
  | beperktRecht r _ ih =>
    obtain ⟨a, b, c⟩ := o
    cases r <;> cases c <;> simp [Goed.registergoed, Goed.levering, Recht.soort, ih]
  | aandeel _ ih => simpa [Goed.registergoed, Goed.levering] using ih
  | anderRecht i => cases i <;> simp [Goed.registergoed, Goed.levering]

/-- **Huur, pacht en bruikleen gaan over als een vordering op naam, wat het verhuurde goed ook is**: de huur van een huis niet langs de notaris, die van een fiets niet door de fiets te geven (art. 3:94). -/
theorem art3_94_huur (g : Goed) (o : Leveringsomstandigheden) : (Goed.beperktRecht .huur g).levering o = (Goed.vordering .opNaam).levering o ∧ (Goed.beperktRecht .pacht g).levering o = (Goed.vordering .opNaam).levering o ∧
    (Goed.beperktRecht .bruikleen g).levering o = (Goed.vordering .opNaam).levering o ∧ .akteEnMededeling ∈ (Goed.vordering .opNaam).levering o ∧ .akte ∉ (Goed.vordering .opNaam).levering o := by
  obtain ⟨a, b, c⟩ := o
  cases c <;> simp [Goed.levering, Recht.soort]

/-- **Bij een roerende zaak beslissen de macht en de voorwaarde over de vorm** (art. 3:90, 3:91 en 3:95): bezit verschaffen, bij een opschortende voorwaarde alleen de macht, en buiten de macht van de vervreemder een akte. Een ontbindende voorwaarde verandert de vorm niet. Papier buiten
de macht van de vervreemder gaat als een vordering op naam, en een aandeel als het goed zelf (art. 3:94 en 3:96). -/
theorem art3_90_vorm : voorbeeldFiets.levering {} = [.bezitsverschaffing] ∧ voorbeeldFiets.levering { voorwaarde := some .opschortend } = [.machtsverschaffing] ∧ voorbeeldFiets.levering { voorwaarde := some .ontbindend } = [.bezitsverschaffing] ∧
    voorbeeldFiets.levering { inMachtVervreemder := false } = [.akte] ∧ (Goed.aandeel voorbeeldFiets).levering {} = [.bezitsverschaffing] ∧ (Goed.anderRecht false).levering {} = [.akte] ∧
    (Goed.vordering .aanToonder).levering {} = [.papier] ∧ (Goed.vordering .aanOrder).levering {} = [.papierMetEndossement] ∧
    ∀ (v : Vorderingsvorm) (b : Bool), (Goed.vordering v).levering { inMachtVervreemder := false, bestaatOfUitBestaandeVerhouding := b } = (Goed.vordering .opNaam).levering { bestaatOfUitBestaandeVerhouding := b } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v b; cases v <;> cases b <;> decide

/-- Is dit een levering "overeenkomstig artikel 90, 91 of 93"? Alleen dan kan art. 3:86 gelden. -/
@[artikel "3:86" 1, artikel "3:93"]
def Levering.alsZaakOfPapier : Levering → Bool
  | .bezitsverschaffing | .machtsverschaffing | .papier | .papierMetEndossement => true
  | .akteEnInschrijving | .akteEnMededeling | .authentiekeOfGeregistreerdeAkte | .akte => false

/-- Art. 3:89 lid 2 en 3: de leveringsakte vermeldt nauwkeurig de titel en een volmacht; bijkomende bedingen mogen weg. -/
@[artikel "3:89" 2, artikel "3:89" 3]
def art3_89_akteVoldoet (titelNauwkeurig gevolmachtigdeTreedtOp volmachtNauwkeurig : Bool) : Bool := titelNauwkeurig && (!gevolmachtigdeTreedtOp || volmachtNauwkeurig)

/-- Wat er in de notariële leveringsakte staat (art. 3:89 lid 2 en 3). -/
@[artikel "3:89" 2, artikel "3:89" 3]
structure Leveringsakte where
  /-- Lid 2: de titel is nauwkeurig vermeld. -/
  titelNauwkeurig : Bool := true
  /-- Lid 3: trad een gevolmachtigde op, dan of de volmacht nauwkeurig is vermeld; `none`: er trad geen gevolmachtigde op. -/
  volmachtNauwkeurig : Option Bool := none
  deriving DecidableEq, Repr

@[artikel "3:89" 2, artikel "3:89" 3]
def Leveringsakte.voldoet (a : Leveringsakte) : Bool := art3_89_akteVoldoet a.titelNauwkeurig a.volmachtNauwkeurig.isSome (a.volmachtNauwkeurig == some true)

/-- Art. 3:84 lid 1: de overdracht. Via art. 3:98 ook de vestiging, overdracht of afstand van een beperkt recht (`handeling`): `goed` is dan dat recht. -/
@[artikel "3:84" 1, artikel "3:98"]
structure Overdracht where
  goed : Goed
  handeling : Goederenhandeling := .overdracht
  titel : Overdrachtstitel := {}
  /-- De vervreemder is bevoegd over het goed te beschikken. -/
  bevoegd : Bool := true
  levering : Levering
  omstandigheden : Leveringsomstandigheden := {}
  /-- Art. 3:89 lid 2 en 3; telt alleen bij levering door een notariële akte met inschrijving. -/
  akte : Leveringsakte := {}
  /-- Art. 3:90 lid 2: de zaak of het papier blijft na de levering in handen van de vervreemder. -/
  blijftBijVervreemder : Bool := false
  /-- Art. 3:83: wat zich tegen de overdracht kan verzetten, met de dag van de overdracht; `none`: niets bijzonders, dus de hoofdregel (`Overdracht.hoofdregel`). Bij vestiging gaat het om het goed waarop het recht komt te rusten. -/
  overdraagbaarheid : Option (Overdraagbaarheid × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 3:83: de hoofdregel per goed. Eigendom, beperkte rechten en vorderingen zijn overdraagbaar (lid 1), een ander recht niet (lid 5). Een aandeel volgt het goed. Bij een recht van gebruik en bewoning verzet de wet zich (art. 3:226 lid 4), bij pand, hypotheek en erfdienstbaarheid de aard:
een afhankelijk recht gaat alleen mee met het recht waaraan het is verbonden (art. 3:7 en 3:82). Of een opstal of erfpacht afhankelijk is verleend, zegt `Goed` niet: hier geldt zij als zelfstandig. Is zij afhankelijk, vul dan `Overdracht.overdraagbaarheid` in met `.eigendomOfBeperktRecht true`. -/
@[artikel "3:83" 1, artikel "3:83" 5, artikel "3:226" 4]
def Goed.overdraagbaarheid : Goed → Overdraagbaarheid
  | .zaak .. => .eigendomOfBeperktRecht false
  | .beperktRecht r _ => .eigendomOfBeperktRecht (r == .gebruikOfBewoning || art3_7_afhankelijk r)
  | .vordering _ => .vordering false none
  | .aandeel g => g.overdraagbaarheid
  | .anderRecht _ => .ander false

/-- Art. 3:227 lid 1: het zekerheidsrecht op een goed: hypotheek op een registergoed, anders pand. -/
@[artikel "3:227" 1]
def zekerheidsrecht (g : Goed) : Recht := if g.registergoed then .hypotheek else .pand

/-- De zaak die een beperkt recht op dit goed rechtstreeks belast: de zaak zelf, of de zaak onder een beperkt recht. Een aandeel is geen zaak: wie alleen een aandeel heeft, kan de zaak zelf niet belasten (art. 3:170 lid 3 en 3:175 lid 1). Een appartementsrecht wel, ook al omvat het een aandeel (art. 5:106 lid 4,
5:118 en 5:118a); schrijf het daarvoor als `.beperktRecht .appartementsrecht` van het aandeel. -/
@[artikel "3:81" 1, artikel "3:175" 1]
def Goed.belasteZaak : Goed → Option Object
  | .zaak z _ => some z
  | .beperktRecht .appartementsrecht (.aandeel g) => g.belasteZaak
  | .beperktRecht r g => if r.soort == .zakelijk then g.belasteZaak else none
  | _ => none

/-- Art. 3:81 lid 1 en 3:98: kan dit recht op dit goed worden gevestigd? Alleen een beperkt recht. Hypotheek kan op een registergoed en pand op een ander goed (art. 3:227 lid 1); erfdienstbaarheid, erfpacht en opstal alleen op een onroerende zaak of een recht daarop, niet op een aandeel (`Goed.belasteZaak` en `Recht.mogelijkOp`).
Gebruik en bewoning kunnen alleen op een zaak, een recht daarop of een aandeel daarin, omdat art. 3:226 lid 2 en 3 over "zaken" en een "woning" gaan. Vruchtgebruik kan op elk goed. -/
@[artikel "3:81" 1, artikel "3:98", artikel "3:226" 2, artikel "3:226" 3, artikel "3:227" 1]
def Recht.vestigbaarOp (r : Recht) (g : Goed) : Bool := art3_8_beperkt r && match r with
  | .pand | .hypotheek => r == zekerheidsrecht g
  | .erfdienstbaarheid | .erfpacht | .opstal => g.belasteZaak.any r.mogelijkOp
  | .gebruikOfBewoning => match g.kern with
    | .zaak z _ => r.mogelijkOp z
    | _ => false
  | _ => true

/-- Welk recht overdraagbaar moet zijn: bij overdracht het goed zelf, bij vestiging het goed waarop het nieuwe beperkte recht komt te rusten (art. 3:81 lid 1). -/
@[artikel "3:81" 1, artikel "3:83" 1, artikel "3:98"]
def Overdracht.hoofdregel (o : Overdracht) : Overdraagbaarheid := match o.handeling, o.goed with
  | .vestiging, .beperktRecht _ g => g.overdraagbaarheid
  | _, g => g.overdraagbaarheid

/-- Laat art. 3:83 de handeling toe? Vestigen kan men alleen een beperkt recht dat op dit goed kan rusten (`Recht.vestigbaarOp`), wat er ook in `overdraagbaarheid` staat. Bij pand en hypotheek houdt ook een beding tegen dat alleen verpanding uitsluit (`Overdraagbaarheid.verpandbaar`, met de leeskeuze; art. 3:228). Afstand vraagt geen overdraagbaar recht, alleen een beperkt recht: het gaat niet over op een ander maar eindigt (art. 3:81 lid 2 onder c). -/
@[artikel "3:83" 1, artikel "3:83" 2, artikel "3:83" 5, artikel "3:98"]
def Overdracht.overdraagbaar (o : Overdracht) : Bool :=
  let (x, op) := o.overdraagbaarheid.getD (o.hoofdregel, 0)
  match o.handeling, o.goed with
  | .overdracht, _ => x.overdraagbaar op
  | .vestiging, .beperktRecht r g => r.vestigbaarOp g && if r == .pand || r == .hypotheek then x.verpandbaar op else x.overdraagbaar op
  | .afstand, .beperktRecht r _ => art3_8_beperkt r
  | .vestiging, _ | .afstand, _ => false

/-- Is er geleverd op de voorgeschreven manier? Leeskeuze: een notariële akte die de titel of de volmacht niet nauwkeurig vermeldt, is geen levering, omdat art. 3:89 lid 2 en 3 "moet" zeggen en een gebrek in de voorgeschreven vorm nietig maakt (art. 3:39). Andere lezing: deze eisen gaan over de inhoud en niet over de vorm, en zijn een ordevoorschrift, zodat de levering toch geldt. -/
@[artikel "3:84" 1, artikel "3:89" 2, artikel "3:89" 3, artikel "3:89" 4]
def Overdracht.geleverd (o : Overdracht) : Bool := (o.goed.levering o.omstandigheden).contains o.levering && (o.levering != .akteEnInschrijving || o.akte.voldoet)

/-- Alles wat een overdracht behalve de bevoegdheid nodig heeft: een overdraagbaar goed, een geldige titel en de levering. Derdenbescherming (art. 3:86 en 3:88) herstelt alleen de bevoegdheid. -/
@[artikel "3:83" 1, artikel "3:84" 1]
def Overdracht.inOrdeBuitenBevoegdheid (o : Overdracht) (titelVernietigd : Bool := false) : Bool := o.overdraagbaar && o.titel.geldig titelVernietigd o.handeling && o.geleverd

/-- Is de overdracht geldig, bij een bevoegde vervreemder? Bij een voorwaardelijke verbintenis is wat daardoor wordt verkregen "slechts" een voorwaardelijk recht (lid 4); of de verkrijger al rechthebbende is, zegt `Overdracht.verkrijgt`. -/
@[artikel "3:84" 1]
def Overdracht.geldig (o : Overdracht) (titelVernietigd : Bool := false) : Bool := o.bevoegd && o.inOrdeBuitenBevoegdheid titelVernietigd

/-- **Met een geldig cessieverbod draagt een cessie niets over**, hoe goed titel en akte ook zijn. Van een dag voor het verbod wel, en bij een handelsvordering ook erna. Een recht dat geen eigendom, beperkt recht of vordering is, gaat alleen over als de wet dat toelaat (art. 3:83 lid 5). -/
theorem art3_84_overdraagbaar : let verbod (s : Vorderingssoort) (op : Dag) : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling, overdraagbaarheid := some (.vordering false (some { gemaaktOp := Datum.nr ⟨2026, 1, 1⟩, soort := s }), op) }
    (verbod .gewoon (Datum.nr ⟨2026, 1, 1⟩)).geldig = false ∧ (verbod .gewoon (Datum.nr ⟨2025, 12, 31⟩)).geldig = true ∧ (verbod (.handel none) (Datum.nr ⟨2026, 1, 1⟩)).geldig = true ∧
    Overdracht.geldig { goed := .anderRecht false, levering := .akte } = false ∧ Overdracht.geldig { goed := .aandeel (.anderRecht false), levering := .akte } = false ∧ Overdracht.geldig { goed := .anderRecht false, levering := .akte, overdraagbaarheid := some (.ander true, 0) } = true ∧
    Overdracht.geldig { goed := .vordering .opNaam, levering := .akteEnMededeling } = true := by decide +kernel

/-- **Een woonrecht kan men niet verkopen en niet bezwaren, maar wel opgeven** (art. 3:226 lid 4). Een erfdienstbaarheid, pand of hypotheek kan men wel vestigen, maar niet los overdragen; een vruchtgebruik wel. Huur is geen beperkt recht: men kan haar overdragen, maar niet zo vestigen of er afstand van doen. -/
theorem art3_98_handeling : let mag (h : Goederenhandeling) (g : Goed) : Bool := Overdracht.geldig { goed := g, handeling := h, levering := .akteEnInschrijving }; let recht (r : Recht) : Goed := .beperktRecht r voorbeeldGrond
    [Goederenhandeling.overdracht, .vestiging, .afstand].map (mag · (recht .gebruikOfBewoning)) = [false, true, true] ∧ [Goederenhandeling.overdracht, .vestiging, .afstand].map (mag · (recht .vruchtgebruik)) = [true, true, true] ∧
    [Recht.erfdienstbaarheid, .hypotheek].all (fun r => !mag .overdracht (recht r) && mag .vestiging (recht r) && mag .afstand (recht r)) = true ∧
    [Goederenhandeling.overdracht, .vestiging, .afstand].map (fun h => Overdracht.geldig { goed := .beperktRecht .pand voorbeeldFiets, handeling := h, levering := .bezitsverschaffing }) = [false, true, true] ∧ mag .vestiging (.beperktRecht .hypotheek (recht .gebruikOfBewoning)) = false ∧ mag .vestiging (.beperktRecht .hypotheek (recht .erfpacht)) = true ∧
    mag .vestiging voorbeeldGrond = false ∧ mag .afstand voorbeeldGrond = false ∧
    Overdracht.geldig { goed := recht .gebruikOfBewoning, handeling := .afstand, levering := .akteEnInschrijving, overdraagbaarheid := some (.eigendomOfBeperktRecht true, 0) } = true ∧
    (let huur (h : Goederenhandeling) : Overdracht := { goed := recht .huur, handeling := h, levering := .akteEnMededeling }; (huur .overdracht).geldig = true ∧ (huur .vestiging).geldig = false ∧ (huur .afstand).geldig = false) := by decide

/-- **Dat iets overdraagbaar is, maakt het nog geen beperkt recht**: huur en de grond zelf kan men niet vestigen, ook niet als `overdraagbaarheid` is ingevuld (art. 3:81 lid 1). -/
theorem art3_81_alleenBeperktRecht (o : Overdracht) (x : Overdraagbaarheid × Dag) (r : Recht) (g : Goed) (hh : o.handeling = .vestiging) (hx : o.overdraagbaarheid = some x) (hg : (o.goed = .beperktRecht r g ∧ art3_8_beperkt r = false) ∨ o.goed = voorbeeldGrond) (v : Bool) : o.geldig v = false := by
  rcases hg with ⟨hg, hr⟩ | hg <;> simp_all [Overdracht.geldig, Overdracht.inOrdeBuitenBevoegdheid, Overdracht.overdraagbaar, Recht.vestigbaarOp, voorbeeldGrond]

/-- **Pand op grond, hypotheek op een fiets en erfpacht op een fiets of een vordering kan men niet vestigen**, ook niet met de levering die bij dat goed past (art. 3:227 lid 1, 5:70, 5:85 en 5:101). Vruchtgebruik kan op alle drie, en ondererfpacht op erfpacht. -/
theorem art3_98_pastBijGoed : let kan (r : Recht) (g : Goed) (l : Levering) : Bool := Overdracht.geldig { goed := .beperktRecht r g, handeling := .vestiging, levering := l }
    kan .pand voorbeeldGrond .akteEnInschrijving = false ∧ kan .hypotheek voorbeeldFiets .bezitsverschaffing = false ∧ kan .hypotheek (.zaak {} true) .akteEnInschrijving = true ∧ kan .pand (.vordering .opNaam) .akteEnMededeling = true ∧
    [Recht.erfdienstbaarheid, .erfpacht, .opstal].all (fun r => !kan r voorbeeldFiets .bezitsverschaffing && !kan r (.vordering .opNaam) .akteEnMededeling && kan r voorbeeldGrond .akteEnInschrijving && kan r (.beperktRecht .erfpacht voorbeeldGrond) .akteEnInschrijving) = true ∧
    kan .vruchtgebruik voorbeeldGrond .akteEnInschrijving = true ∧ kan .vruchtgebruik voorbeeldFiets .bezitsverschaffing = true ∧ kan .vruchtgebruik (.vordering .opNaam) .akteEnMededeling = true := by decide

/-- **Wie de helft van een stuk grond heeft, kan zijn helft verhypothekeren of in vruchtgebruik geven, maar er geen erfpacht, opstal of erfdienstbaarheid op vestigen**, ook niet als het aandeel een aandeel in een erfpacht is of er een vruchtgebruik op rust: die rechten belasten de grond zelf, en dat kunnen de deelgenoten alleen
samen (art. 3:170 lid 3). Op een appartement kunnen zij wel (art. 5:118 en 5:118a), ook na ondersplitsing. Een woonrecht op een vordering bestaat niet (art. 3:226 lid 2 en 3), vruchtgebruik daarop wel. -/
theorem art3_81_aandeel : let kan (r : Recht) (g : Goed) (l : Levering) : Bool := Overdracht.geldig { goed := .beperktRecht r g, handeling := .vestiging, levering := l }; let appartement (g : Goed) : Goed := .beperktRecht .appartementsrecht (.aandeel g)
    [Recht.erfdienstbaarheid, .erfpacht, .opstal].all (fun r => [Goed.aandeel voorbeeldGrond, .aandeel (.beperktRecht .erfpacht voorbeeldGrond), .beperktRecht .vruchtgebruik (.aandeel voorbeeldGrond), .beperktRecht .huur voorbeeldGrond].all fun g => !kan r g .akteEnInschrijving && !r.vestigbaarOp g) = true ∧
    [Recht.erfdienstbaarheid, .erfpacht, .opstal].all (fun r => [appartement voorbeeldGrond, appartement (appartement voorbeeldGrond), appartement (.beperktRecht .erfpacht voorbeeldGrond), .beperktRecht .erfpacht (appartement voorbeeldGrond)].all (kan r · .akteEnInschrijving)) = true ∧
    [Recht.hypotheek, .vruchtgebruik, .gebruikOfBewoning].all (kan · (.aandeel voorbeeldGrond) .akteEnInschrijving) = true ∧ kan .pand (.aandeel voorbeeldFiets) .bezitsverschaffing = true ∧
    kan .gebruikOfBewoning voorbeeldGrond .akteEnInschrijving = true ∧ kan .gebruikOfBewoning voorbeeldFiets .bezitsverschaffing = true ∧ kan .gebruikOfBewoning (.beperktRecht .erfpacht voorbeeldGrond) .akteEnInschrijving = true ∧
    kan .gebruikOfBewoning (.vordering .opNaam) .akteEnMededeling = false ∧ Recht.gebruikOfBewoning.vestigbaarOp (.anderRecht true) = false ∧ kan .vruchtgebruik (.vordering .opNaam) .akteEnMededeling = true := by decide

/-- **Een notariële akte moet de titel en de volmacht nauwkeurig noemen**, in de gekozen lezing op straffe van een mislukte levering, ook bij een schip (art. 3:89 lid 4). Handelde er geen gevolmachtigde, dan hoeft er niets over in. Bij een fiets speelt de akte geen rol. -/
theorem art3_89_akte (g : Goed) (a : Leveringsakte) (h : g.registergoed = true) : (Overdracht.geleverd { goed := g, levering := .akteEnInschrijving, akte := a } = true ↔ a.titelNauwkeurig = true ∧ a.volmachtNauwkeurig ≠ some false) ∧
    Overdracht.geleverd { goed := voorbeeldFiets, levering := .bezitsverschaffing, akte := a } = true := by
  have hl := (art3_89_registergoed g {}).1 h
  obtain ⟨t, v⟩ := a
  refine ⟨?_, by cases t <;> rcases v with _ | _ | _ <;> decide⟩
  cases t <;> rcases v with _ | _ | _ <;> simp [Overdracht.geleverd, hl, Leveringsakte.voldoet, art3_89_akteVoldoet]

/-- **Betalen maakt je geen eigenaar, en de sleutel van een huis krijgen ook niet**: wie een woning onderhands koopt, betaalt en betrekt, heeft nog geen eigendom. -/
theorem art3_84_sleutel (t : Overdrachtstitel) (o : Leveringsomstandigheden) (l : Levering) (h : l ≠ .akteEnInschrijving) : Overdracht.geldig { goed := voorbeeldGrond, titel := t, levering := l, omstandigheden := o } = false := by
  have : voorbeeldGrond.levering o = [.akteEnInschrijving] := (art3_89_registergoed _ o).1 rfl
  simp [Overdracht.geldig, Overdracht.inOrdeBuitenBevoegdheid, Overdracht.geleverd, this, h]

/-- **De vernietiging van de koop neemt ook de eigendom weg.** Nederland kent het causale stelsel: zonder geldige titel geen overdracht, ook niet na een goede levering. -/
theorem art3_84_causaal (o : Overdracht) (h : o.titel.geldigheid = .vernietigbaar) : o.geldig true = false := by simp [Overdracht.geldig, Overdracht.inOrdeBuitenBevoegdheid, Overdrachtstitel.geldig, h]

/-- **Een auto overdragen "tot zekerheid" werkt niet, en een bestaand vruchtgebruik of aandeel evenmin**: daarvoor zijn pand en hypotheek. Die vestigt men wel tot zekerheid, en ook afstand van een beperkt recht valt niet onder lid 3. -/
theorem art3_84_zekerheid (o : Overdracht) (h : o.titel.totZekerheidOfZonderVermogensstrekking = true) (hh : o.handeling = .overdracht) (v : Bool) : o.geldig v = false ∧
    (let totZekerheid (h : Goederenhandeling) (g : Goed) (l : Levering) : Bool := Overdracht.geldig { goed := g, handeling := h, titel := { totZekerheidOfZonderVermogensstrekking := true }, levering := l };
      totZekerheid .vestiging (.beperktRecht .hypotheek voorbeeldGrond) .akteEnInschrijving = true ∧ totZekerheid .vestiging (.beperktRecht .pand voorbeeldFiets) .bezitsverschaffing = true ∧ totZekerheid .afstand (.beperktRecht .erfpacht voorbeeldGrond) .akteEnInschrijving = true) := by
  refine ⟨?_, by decide⟩
  simp [Overdracht.geldig, Overdracht.inOrdeBuitenBevoegdheid, Overdrachtstitel.geldig, h, hh]

/-- Art. 3:84 lid 4: is geleverd om een voorwaardelijke verbintenis uit te voeren, dan is het verkregen recht aan dezelfde voorwaarde onderworpen. -/
@[artikel "3:84" 4]
def art3_84_lid4_isRechthebbende (v : Option Voorwaarde) (vervuld : Option Dag) (op : Dag) : Bool := v.elim true (·.werkt vervuld op)

/-- Art. 3:90 lid 2: blijft de zaak na levering bij de vervreemder, dan werkt de levering tegen een ouder gerechtigde pas als de zaak bij de verkrijger is, tenzij die ouder gerechtigde met de vervreemding instemde. -/
@[artikel "3:90" 2]
def art3_90_lid2_werktTegenOudere (inHandenVerkrijger ingestemd : Bool) : Bool := inHandenVerkrijger || ingestemd

/-- Wat er na de levering is gebeurd, gezien op dag `op`. -/
structure Overdrachtsstand where
  op : Dag := 0
  /-- De titel was vernietigbaar en is vernietigd, met terugwerkende kracht (art. 3:53). -/
  titelVernietigd : Bool := false
  /-- De dag waarop de voorwaarde van art. 3:84 lid 4 is vervuld. -/
  voorwaardeVervuldOp : Option Dag := none
  /-- Art. 3:90 lid 2: de zaak die eerst bij de vervreemder bleef, is in handen van de verkrijger gekomen. -/
  inHandenVerkrijger : Bool := false
  /-- Art. 3:90 lid 2: wie het oudere recht heeft, stemde met de vervreemding in. -/
  oudereStemdeIn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:84 lid 4: laat de voorwaarde van de verbintenis de verkrijger op dag `s.op` rechthebbende zijn? -/
@[artikel "3:84" 4]
def Overdracht.voorwaardeLaatToe (o : Overdracht) (s : Overdrachtsstand) : Bool := art3_84_lid4_isRechthebbende o.omstandigheden.voorwaarde s.voorwaardeVervuldOp s.op

/-- Art. 3:90 lid 2, ook voor papier (art. 3:93): werkt de levering op dit moment tegen iemand met een ouder recht op de zaak? -/
@[artikel "3:90" 2, artikel "3:93"]
def Overdracht.werktTegenOudere (o : Overdracht) (s : Overdrachtsstand) : Bool := !(o.levering.alsZaakOfPapier && o.blijftBijVervreemder) || art3_90_lid2_werktTegenOudere s.inHandenVerkrijger s.oudereStemdeIn

/-! ## Beperkte rechten vestigen en laten eindigen (art. 3:81 en 3:98) -/

/-- Art. 3:81 lid 1, tweede zin: overdracht onder voorbehoud van het beperkte recht `nieuw` op hetzelfde goed. De voorschriften van beide moeten zijn gevolgd: die voor de overdracht van het goed en die voor de vestiging van het recht (art. 3:98), dus ook een geldige titel en bevoegdheid (art. 3:84). Voor pand gelden andere vormen (`Pandvestiging.geldig`). -/
@[artikel "3:81" 1, artikel "3:98"]
def art3_81_voorbehoud (nieuw : Recht) (overdracht vestiging : Overdracht) : Bool := vestiging.goed == .beperktRecht nieuw overdracht.goed && { overdracht with handeling := .overdracht }.geldig && { vestiging with handeling := .vestiging }.geldig

/-- Art. 3:81 lid 1: wie een zelfstandig en overdraagbaar recht heeft, kan er de beperkte rechten op vestigen die de wet noemt, "binnen de grenzen van dat recht". Dat gaat over de inhoud (`binnenGrenzen`): niet meer bevoegdheden dan hij zelf heeft. De duur houdt de vestiging niet tegen
(`art3_81_laatsteDag`). `voorbehoud`: hij draagt zijn recht over en houdt het beperkte recht zelf. -/
@[artikel "3:81" 1]
def art3_81_kanVestigen (zelfstandig overdraagbaar : Bool) (nieuw : Recht) (binnenGrenzen : Bool := true) (voorbehoud : Option (Overdracht × Overdracht) := none) : Bool :=
  zelfstandig && overdraagbaar && art3_8_beperkt nieuw && binnenGrenzen && voorbehoud.all fun (o, v) => art3_81_voorbehoud nieuw o v

/-- Art. 5:84 lid 3 en 5:93 lid 2: bij welk recht (`nieuw`), gevestigd door wie zelf het recht `van` heeft, kan de eigenaar van de zaak door in te stemmen zorgen dat het blijft als `van` eindigt? Bij een erfdienstbaarheid van een erfpachter, opstaller of vruchtgebruiker, bij ondererfpacht, en bij opstal van
wie een zelfstandig opstalrecht heeft (art. 5:104 lid 2). Voor een hypotheek of vruchtgebruik op de erfpacht zegt de wet zoiets niet. -/
@[artikel "5:84" 3, artikel "5:93" 2, artikel "5:104" 2]
def instemmingEigenaarHelpt (van nieuw : Recht) : Bool := match van, nieuw with
  | .erfpacht, .erfdienstbaarheid | .opstal, .erfdienstbaarheid | .vruchtgebruik, .erfdienstbaarheid | .erfpacht, .erfpacht | .opstal, .opstal => true
  | _, _ => false

/-- Art. 3:81 lid 2 onder a en b: de laatste dag van een beperkt recht dat voor de tijd tot en met `nieuwTot` is gevestigd op een recht dat zelf tot en met `eigenTot` loopt. Het eindigt uiterlijk met het recht waaruit het is afgeleid, tenzij de eigenaar bij ingeschreven akte (voor ondererfpacht een notariële)
met de vestiging instemde en dat helpt (art. 5:84 lid 3 en 5:93 lid 2). `ingestemd`: het recht van wie vestigde en het nieuwe recht, als hij instemde. `none` bij een dag: zonder einddag. Alleen tijdsverloop; voor afstand, vermenging en opzegging zie `Tenietgaan.werktTegenover`. -/
@[artikel "3:81" 1, artikel "3:81" 2, artikel "5:84" 3, artikel "5:93" 2]
def art3_81_laatsteDag (eigenTot nieuwTot : Option Dag) (ingestemd : Option (Recht × Recht) := none) : Option Dag :=
  if ingestemd.any fun (van, nieuw) => instemmingEigenaarHelpt van nieuw then nieuwTot else eerste eigenTot nieuwTot

/-- **Een erfpachter kan een hypotheek geven, maar niet meer dan hij heeft**: het eigen recht moet zelfstandig en overdraagbaar zijn, het nieuwe een beperkt recht uit de wet, en de inhoud binnen de grenzen van het eigen recht. -/
theorem art3_81_grenzen : art3_81_kanVestigen true true .hypotheek = true ∧ art3_81_kanVestigen true true .vruchtgebruik = true ∧ art3_81_kanVestigen false true .hypotheek = false ∧ art3_81_kanVestigen true false .hypotheek = false ∧ art3_81_kanVestigen true true .huur = false ∧
    art3_81_kanVestigen true true .hypotheek (binnenGrenzen := false) = false := by decide

/-- **Een hypotheek zonder einddag op een erfpacht tot 2050 is geldig en eindigt met de erfpacht.** Hetzelfde geldt voor een vruchtgebruik dat langer zou duren; een korter recht eindigt op zijn eigen dag. -/
theorem art3_81_eindigtMetMoederrecht (e n : Dag) : art3_81_kanVestigen true true .hypotheek = true ∧ art3_81_laatsteDag (some e) none = some e ∧ (e ≤ n → art3_81_laatsteDag (some e) (some n) = some e) ∧ (n ≤ e → art3_81_laatsteDag (some e) (some n) = some n) ∧
    art3_81_laatsteDag none (some n) = some n ∧ art3_81_laatsteDag none none = none :=
  ⟨by decide, rfl, fun h => congrArg some (Nat.min_eq_left h), fun h => congrArg some (Nat.min_eq_right h), rfl, rfl⟩

/-- **Een voorbehoud van vruchtgebruik bij een nietige koop, of door wie niet bevoegd is, levert niets op** (art. 3:81 lid 1, tweede zin, met 3:84). -/
theorem art3_81_voorbehoudTitel : let kan (t : Geldigheid) (b : Bool) := art3_81_voorbehoud .vruchtgebruik { goed := voorbeeldGrond, titel := { geldigheid := t }, bevoegd := b, levering := .akteEnInschrijving } { goed := .beperktRecht .vruchtgebruik voorbeeldGrond, levering := .akteEnInschrijving }
    kan .geldig true = true ∧ kan .nietig true = false ∧ kan .geldig false = false := by decide

/-- **Wie zijn huis verkoopt en het vruchtgebruik houdt, moet voor beide langs de notaris**, en het vruchtgebruik moet op datzelfde huis rusten. Wat hij houdt, moet ook het recht zijn dat wordt gevestigd: een akte voor erfpacht levert geen vruchtgebruik op. -/
theorem art3_81_voorbehoudHuis : let kan (huis recht : Levering) (op : Goed) (r : Recht) := art3_81_kanVestigen true true .vruchtgebruik (voorbehoud := some ({ goed := voorbeeldGrond, levering := huis }, { goed := .beperktRecht r op, levering := recht }))
    kan .akteEnInschrijving .akteEnInschrijving voorbeeldGrond .vruchtgebruik = true ∧ kan .akte .akteEnInschrijving voorbeeldGrond .vruchtgebruik = false ∧ kan .akteEnInschrijving .akte voorbeeldGrond .vruchtgebruik = false ∧
    kan .akteEnInschrijving .bezitsverschaffing voorbeeldFiets .vruchtgebruik = false ∧ kan .akteEnInschrijving .akteEnInschrijving voorbeeldGrond .erfpacht = false ∧ art3_81_voorbehoud .vruchtgebruik { goed := voorbeeldGrond, levering := .akteEnInschrijving } { goed := voorbeeldGrond, levering := .akteEnInschrijving } = false := by decide

/-- Wie een beperkt recht opzegt (art. 3:81 lid 2 onder d). -/
@[artikel "3:81" 2]
inductive OpzeggerBeperktRecht where
  | hoofdgerechtigde
  | beperktGerechtigde
  deriving DecidableEq, Repr

/-- Art. 3:258 lid 2: de verklaring waaruit bij afstand van pand de toestemming van de pandhouder blijkt: schriftelijk, of elektronisch volgens art. 6:227a lid 1. -/
@[artikel "3:258" 2]
structure Afstandsverklaring where
  schriftelijk : Bool
  elektronisch : Option ElektronischeVorm := none
  deriving DecidableEq, Repr

@[artikel "3:258" 2]
def Afstandsverklaring.voldoet (v : Afstandsverklaring) : Bool := v.schriftelijk || v.elektronisch.any (·.alsSchriftelijk)

/-- Hoe een beperkt recht tenietgaat (art. 3:81 lid 2). -/
@[artikel "3:81" 2, artikel "3:98"]
inductive Tenietgaan where
  /-- a: het moederrecht gaat teniet. -/
  | moederrecht
  /-- b -/
  | tijdOfOntbindendeVoorwaarde
  /-- c: afstand, met de vereisten van een overdracht (art. 3:98). `s`: wat er daarna is gebeurd. `pandverklaring`: bij pand de verklaring van de pandhouder (art. 3:258 lid 2). -/
  | afstand (o : Overdracht) (s : Overdrachtsstand := {}) (pandverklaring : Option Afstandsverklaring := none)
  /-- d: opzegging; `toegekendAan`: aan wie de wet of de vestiging die bevoegdheid geeft. -/
  | opzegging (door : OpzeggerBeperktRecht) (toegekendAan : List OpzeggerBeperktRecht)
  /-- e: het moederrecht en het beperkte recht komen in één hand. -/
  | vermenging
  /-- Een andere wijze die de wet voor een soort noemt, zoals verjaring (art. 3:106). -/
  | overig
  deriving DecidableEq, Repr

/-- Gaat het recht hierdoor teniet, bij afstand op dag `s.op`? Opzeggen kan alleen wie die bevoegdheid heeft. Afstand vraagt een geldige titel die niet is vernietigd, bevoegdheid en de juiste levering, en bij een voorwaarde beslist art. 3:84 lid 4. Voor pand bepaalt de wet anders: daar "kan" ook een enkele
overeenkomst volstaan, met een verklaring van de pandhouder (art. 3:258 lid 2). Bescherming bij afstand door een onbevoegde (art. 3:86 en 3:88 met 3:98) zit hier niet in. -/
@[artikel "3:81" 2, artikel "3:84" 4, artikel "3:98", artikel "3:258" 2]
def Tenietgaan.voltooid : Tenietgaan → Bool
  | .afstand o s verklaring =>
    let a := { o with handeling := .afstand }
    let bijOvereenkomst := match o.goed with
      | .beperktRecht .pand _ => a.bevoegd && a.titel.geldig s.titelVernietigd .afstand && verklaring.any (·.voldoet)
      | _ => false
    (a.geldig s.titelVernietigd || bijOvereenkomst) && a.voorwaardeLaatToe s
  | .opzegging door toegekendAan => toegekendAan.contains door
  | .moederrecht | .tijdOfOntbindendeVoorwaarde | .vermenging | .overig => true

/-- Wie er last of voordeel van heeft dat een beperkt recht wegvalt. -/
@[artikel "3:81" 3]
inductive DerdeBijTenietgaan where
  /-- Heeft een recht op het tenietgaande recht, zoals een hypotheek op de erfpacht. -/
  | rechtOpBeperktRecht
  /-- Heeft zo'n recht, en de eigenaar van de zaak stemde bij ingeschreven akte met de vestiging in, zoals bij ondererfpacht of erfdienstbaarheid kan (`instemmingEigenaarHelpt`; art. 5:84 lid 3 en 5:93 lid 2). -/
  | onderrechtMetInstemming
  /-- Heeft een later recht op het bezwaarde goed zelf en moest het tenietgaande recht eerbiedigen. -/
  | lagerOpBezwaardGoed
  deriving DecidableEq, Repr

/-- Art. 3:81 lid 2 en 3: is het beperkte recht tegenover deze derde verdwenen? Afstand en vermenging werken niet in het nadeel van wie er zelf een recht op had, en vermenging niet in het voordeel van lagere gerechtigden. Een onderrecht waarmee de eigenaar instemde, blijft hoe het recht ook eindigt (art. 5:84 lid 3 en 5:93 lid 2). -/
@[artikel "3:81" 2, artikel "3:81" 3, artikel "5:84" 3, artikel "5:93" 2]
def Tenietgaan.werktTegenover (t : Tenietgaan) (d : DerdeBijTenietgaan) : Bool := t.voltooid && match t, d with
  | .afstand .., .rechtOpBeperktRecht | .vermenging, _ | _, .onderrechtMetInstemming => false
  | _, _ => true

/-- **Koopt de erfpachter de grond, dan houdt de bank haar hypotheek op de erfpacht. Zegt de eigenaar de erfpacht op, dan is ook de hypotheek weg.** Art. 3:81 lid 3 noemt opzegging niet, en ook tijdsverloop, het einde van het moederrecht en verjaring niet. -/
theorem art3_81_bank : Tenietgaan.vermenging.werktTegenover .rechtOpBeperktRecht = false ∧ (Tenietgaan.opzegging .hoofdgerechtigde [.hoofdgerechtigde]).werktTegenover .rechtOpBeperktRecht = true ∧
    [Tenietgaan.moederrecht, .tijdOfOntbindendeVoorwaarde, .overig].all (·.werktTegenover .rechtOpBeperktRecht) = true := by decide

/-- **Mag alleen de eigenaar opzeggen, dan doet de opzegging van de erfpachter niets**, en omgekeerd. Is de bevoegdheid aan beiden gegeven, dan kan ieder het. -/
theorem art3_81_wieOpzegt (d : OpzeggerBeperktRecht) : (Tenietgaan.opzegging .beperktGerechtigde [.hoofdgerechtigde]).voltooid = false ∧ (Tenietgaan.opzegging .hoofdgerechtigde [.beperktGerechtigde]).voltooid = false ∧ (Tenietgaan.opzegging d [.hoofdgerechtigde, .beperktGerechtigde]).voltooid = true ∧
    (Tenietgaan.opzegging d []).werktTegenover .lagerOpBezwaardGoed = false := by cases d <;> decide

/-- Een geldige afstand van erfpacht op grond. -/
def voorbeeldAfstand : Overdracht := { handeling := .afstand, goed := .beperktRecht .erfpacht voorbeeldGrond, levering := .akteEnInschrijving }

/-- **Met een briefje komt niemand van zijn erfpacht af**: afstand vraagt dezelfde weg als overdracht, dus notaris en register (art. 3:98). Afstand van het vruchtgebruik van een fiets kan door haar terug te geven. Afstand door wie niet bevoegd is of van iets dat geen beperkt recht is, doet niets. -/
theorem art3_98_afstand : (Tenietgaan.afstand voorbeeldAfstand).voltooid = true ∧ (Tenietgaan.afstand { voorbeeldAfstand with levering := .akte }).voltooid = false ∧ (Tenietgaan.afstand { voorbeeldAfstand with bevoegd := false }).voltooid = false ∧
    (Tenietgaan.afstand { goed := .beperktRecht .vruchtgebruik voorbeeldFiets, levering := .bezitsverschaffing }).voltooid = true ∧ (Tenietgaan.afstand { goed := .beperktRecht .huur voorbeeldGrond, levering := .akteEnMededeling }).voltooid = false ∧
    (Tenietgaan.afstand { goed := voorbeeldGrond, levering := .akteEnInschrijving }).voltooid = false := by decide

/-- **Een pandhouder kan zijn pand met een ondertekend briefje opgeven, een vruchtgebruiker zijn recht niet** (art. 3:258 lid 2 tegenover 3:98). Een onbevoegde, een vernietigde overeenkomst of een mondelinge toezegging helpt ook bij pand niet. -/
theorem art3_98_afstandPand (g : Goed) : let briefje : Option Afstandsverklaring := some { schriftelijk := true }; let o (r : Recht) (g : Goed) : Overdracht := { goed := .beperktRecht r g, handeling := .afstand, levering := .akte }
    (Tenietgaan.afstand (o .pand g) {} briefje).voltooid = true ∧ (Tenietgaan.afstand (o .pand voorbeeldFiets)).voltooid = false ∧ (Tenietgaan.afstand (o .pand voorbeeldFiets) {} (some { schriftelijk := false })).voltooid = false ∧ (Tenietgaan.afstand (o .vruchtgebruik voorbeeldFiets) {} briefje).voltooid = false ∧
    (Tenietgaan.afstand { o .pand voorbeeldFiets with bevoegd := false } {} briefje).voltooid = false ∧ (Tenietgaan.afstand { o .pand voorbeeldFiets with titel := { geldigheid := .vernietigbaar } } { titelVernietigd := true } briefje).voltooid = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [Tenietgaan.voltooid, Afstandsverklaring.voldoet, Overdrachtstitel.geldig, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende]

/-- **Wie zijn vruchtgebruik opgeeft zodra hij is betaald, houdt het tot de dag van betaling** (art. 3:84 lid 4 met 3:98), en wie de afstand vernietigt, heeft het nog. Bij pand werkt de voorwaarde net zo. -/
theorem art3_98_afstandVoorwaarde : let o (r : Recht) : Overdracht := { goed := .beperktRecht r voorbeeldFiets, handeling := .afstand, levering := .machtsverschaffing, omstandigheden := { voorwaarde := some .opschortend } }; let op (d : Dag) : Overdrachtsstand := { op := d, voorwaardeVervuldOp := some 10 }
    (Tenietgaan.afstand (o .vruchtgebruik)).voltooid = false ∧ (Tenietgaan.afstand (o .vruchtgebruik) (op 9)).voltooid = false ∧ (Tenietgaan.afstand (o .vruchtgebruik) (op 10)).voltooid = true ∧ (Tenietgaan.afstand { o .pand with levering := .akte } (op 9) (some { schriftelijk := true })).voltooid = false ∧
    (Tenietgaan.afstand { voorbeeldAfstand with titel := { geldigheid := .vernietigbaar } }).voltooid = true ∧ (Tenietgaan.afstand { voorbeeldAfstand with titel := { geldigheid := .vernietigbaar } } { titelVernietigd := true }).voltooid = false := by decide

/-- **Afstand geeft een lagere hypotheekhouder voordeel, vermenging niet.** Wie een recht op de erfpacht zelf had, heeft van geen van beide last. -/
theorem art3_81_afstandOfVermenging : (Tenietgaan.afstand voorbeeldAfstand).werktTegenover .lagerOpBezwaardGoed = true ∧ Tenietgaan.vermenging.werktTegenover .lagerOpBezwaardGoed = false ∧ ∀ o s v, (Tenietgaan.afstand o s v).werktTegenover .rechtOpBeperktRecht = false :=
  ⟨by decide, by decide, fun _ _ _ => by simp [Tenietgaan.werktTegenover]⟩

/-! ## Eigendomsvoorbehoud (art. 3:92) -/

/-- Art. 3:92 lid 1: de voorwaarde waaronder is geleverd. Heeft de overeenkomst de strekking dat de een de eigendom voorbehoudt tot de ander heeft gepresteerd, en komt de zaak in de macht van die ander, dan "wordt hij vermoed" onder opschortende voorwaarde te leveren. `tegenbewijs`: partijen
bedoelden iets anders. `none`: het artikel geeft geen voorwaarde. -/
@[artikel "3:92" 1]
def art3_92_vermoedeVoorwaarde (strekkingVoorbehoud inMachtVanAnder tegenbewijs : Bool) : Option Voorwaarde := if strekkingVoorbehoud && inMachtVanAnder && !tegenbewijs then some .opschortend else none

/-- **Elk van de drie is nodig**: de strekking, de macht bij de ander, en geen tegenbewijs. -/
theorem art3_92_vermoeden (s m t : Bool) : art3_92_vermoedeVoorwaarde s m t = some .opschortend ↔ s = true ∧ m = true ∧ t = false := by cases s <;> cases m <;> cases t <;> decide

/-- Waarvoor een eigendomsvoorbehoud wordt bedongen (art. 3:92 lid 2). -/
@[artikel "3:92" 2]
inductive Voorbehoudvordering where
  /-- De tegenprestatie voor geleverde of te leveren zaken. -/
  | geleverdeZaken
  /-- Werkzaamheden voor de verkrijger krachtens zo'n overeenkomst. -/
  | bijbehorendeWerkzaamheden
  /-- Tekortschieten in de nakoming van zo'n overeenkomst. -/
  | tekortkoming
  /-- Iets anders, zoals een geldlening. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:92 lid 2: het voorbehoud geldt alleen voor deze vorderingen; voor de rest wordt het voor ongeschreven gehouden. -/
@[artikel "3:92" 2]
def Voorbehoudvordering.geldig (v : Voorbehoudvordering) : Bool := v != .anders

/-- Hoe de voorwaarde van een eigendomsvoorbehoud is afgelopen (art. 3:92 lid 1 en 3). -/
@[artikel "3:92" 1, artikel "3:92" 3]
inductive Voorbehoudafloop where
  | openstaand
  | betaald
  /-- De vervreemder is op een andere manier bevredigd. -/
  | andersBevredigd
  /-- Art. 6:60: de verkrijger is van zijn verplichting bevrijd. -/
  | bevrijd
  /-- De vordering tot betaling is verjaard. -/
  | vorderingVerjaard
  /-- Afstand van de tegenprestatie; `afwijkendBeding`: afgesproken dat dit niet telt. -/
  | afstand (afwijkendBeding : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:92 lid 1 en 3: gaat de eigendom over op de verkrijger? De overeenkomst wordt vermoed een overdracht onder opschortende voorwaarde van voldoening te zijn. -/
@[artikel "3:92" 1, artikel "3:92" 3]
def Voorbehoudafloop.eigendomOver : Voorbehoudafloop → Bool
  | .openstaand => false
  | .betaald | .andersBevredigd | .bevrijd | .vorderingVerjaard => true
  | .afstand beding => !beding

/-- **Een verkoper die zijn rekening laat verjaren, verliest ook de spullen waarvan hij de eigendom had voorbehouden.** Hetzelfde geldt als hij anders is bevredigd, de koper is bevrijd, of hij afstand doet van de prijs en niets anders heeft bedongen. -/
theorem art3_92_verjaard : [Voorbehoudafloop.vorderingVerjaard, .andersBevredigd, .bevrijd, .betaald, .afstand false].all (·.eigendomOver) = true ∧ [Voorbehoudafloop.openstaand, .afstand true].any (·.eigendomOver) = false := by decide

/-- Art. 3:92 lid 2 en 3: gaat de eigendom over bij een voorbehoud voor meer vorderingen? Elke vordering waarvoor het geldig kon worden bedongen, moet zijn afgelopen. Een voorwaarde voor iets anders is "voor ongeschreven gehouden" en houdt niets tegen. -/
@[artikel "3:92" 1, artikel "3:92" 2, artikel "3:92" 3]
def art3_92_eigendomOver (vorderingen : List (Voorbehoudvordering × Voorbehoudafloop)) : Bool := vorderingen.all fun (v, a) => !v.geldig || a.eigendomOver

/-- **Zijn de zaken betaald, dan is de koper eigenaar, ook al staat er nog een lening open** waarvoor de leverancier zich de eigendom had voorbehouden. Voor een andere levering, bijbehorend werk of schade door wanbetaling kan het voorbehoud wel doorlopen. -/
theorem art3_92_lening (a : Voorbehoudafloop) : art3_92_eigendomOver [(.geleverdeZaken, .betaald), (.anders, a)] = true ∧ art3_92_eigendomOver [(.geleverdeZaken, .openstaand), (.anders, .betaald)] = false ∧
    [Voorbehoudvordering.geleverdeZaken, .bijbehorendeWerkzaamheden, .tekortkoming].all (fun v => !art3_92_eigendomOver [(.geleverdeZaken, .betaald), (v, .openstaand)]) = true := by
  refine ⟨by simp [art3_92_eigendomOver, Voorbehoudvordering.geldig, Voorbehoudafloop.eigendomOver], by decide, by decide⟩

/-! ## Vorderingen en toekomstige goederen (art. 3:94 en 3:97) -/

/-- De akte van cessie (art. 3:94 lid 1 en 3). -/
@[artikel "3:94" 1, artikel "3:94" 3]
inductive Cessievorm where
  /-- Lid 1: een gewone akte; de levering is pas af met de mededeling. -/
  | openbaar
  /-- Lid 3: een authentieke akte, zonder mededeling. -/
  | stilAuthentiek
  /-- Lid 3: een onderhandse akte, zonder mededeling, met de dag waarop zij is geregistreerd. -/
  | stilGeregistreerd (op : Dag)
  deriving DecidableEq, Repr

/-- Was de vordering al van de vervreemder toen de akte werd opgemaakt? -/
@[artikel "3:94" 2, artikel "3:94" 3]
inductive GecedeerdeVordering where
  | vanVervreemder
  /-- Nog niet. `vanaf`: de dag waarop zij van hem wordt (`none`: nog niet gebeurd). `bestaatOfUitBestaandeVerhouding`: zij bestond bij de levering al, of volgt rechtstreeks uit een rechtsverhouding die toen al bestond (lid 3). -/
  | toekomstig (vanaf : Option Dag) (bestaatOfUitBestaandeVerhouding : Bool)
  deriving DecidableEq, Repr

/-- Een mededeling van de cessie aan een schuldenaar (art. 3:94 lid 1, 3 en 5). -/
@[artikel "3:94" 1, artikel "3:94" 3, artikel "3:94" 5]
structure Cessiemededeling where
  op : Dag
  door : Overdrachtspartij := .vervreemder
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- Telt de mededeling: door vervreemder of verkrijger gedaan, en bij een handelsvordering op schrift (lid 5)? -/
@[artikel "3:94" 1, artikel "3:94" 3, artikel "3:94" 5]
def Cessiemededeling.telt (m : Cessiemededeling) (s : Vorderingssoort) : Bool := m.door.kanVoltooien && s.mededelingTelt m.schriftelijk

/-- Een cessie: de levering van een vordering op naam (art. 3:94). -/
@[artikel "3:94" 1, artikel "3:94" 2, artikel "3:94" 3]
structure Cessie where
  akteOp : Dag
  vorm : Cessievorm := .openbaar
  vordering : GecedeerdeVordering := .vanVervreemder
  /-- Voor elke schuldenaar de mededeling aan hem; `none`: hem is niets meegedeeld. -/
  mededelingen : List (Option Cessiemededeling) := [none]
  /-- Lid 2: wie de schuldenaar was, was op de dag van de akte onbekend. -/
  schuldenaarOnbekend : Bool := false
  /-- Lid 2: de mededeling is "met bekwame spoed" gedaan nadat hij bekend werd. -/
  metBekwameSpoed : Bool := false
  soort : Vorderingssoort := .gewoon
  deriving DecidableEq, Repr

/-- De dag waarop schuldenaar nummer `i` (vanaf 0) een mededeling kreeg die telt. -/
@[artikel "3:94" 3, artikel "3:94" 5]
def Cessie.meegedeeldAan (c : Cessie) (i : Nat) : Option Dag := c.mededelingen[i]?.join.bind fun m => if m.telt c.soort then some m.op else none

/-- Lid 1: "mededeling daarvan aan die personen": de dag waarop de laatste schuldenaar is ingelicht. `none`: nog niet alle. -/
@[artikel "3:94" 1]
def Cessie.mededeling (c : Cessie) : Option Dag :=
  let dagen := (List.range c.mededelingen.length).filterMap c.meegedeeldAan
  if dagen.length == c.mededelingen.length then dagen.max? else none

/-- De vordering behoorde op dag `d` aan de vervreemder toe. -/
@[artikel "3:94" 2]
def GecedeerdeVordering.vanVervreemderOp (v : GecedeerdeVordering) (d : Dag) : Bool := match v with
  | .vanVervreemder => true
  | .toekomstig vanaf _ => vanaf.any (· ≤ d)

/-- Vanaf welke dag de levering van dag `geleverd` de vordering kan doen overgaan: bij een vordering die de vervreemder pas later krijgt, niet eerder dan die dag (levering bij voorbaat, art. 3:97). -/
@[artikel "3:94" 1, artikel "3:97" 1]
def GecedeerdeVordering.overVanaf (v : GecedeerdeVordering) (geleverd : Dag) : Option Dag := match v with
  | .vanVervreemder => some geleverd
  | .toekomstig vanaf _ => vanaf.map (max geleverd)

/-- Lid 3: is stille cessie mogelijk? -/
@[artikel "3:94" 3]
def GecedeerdeVordering.stilMogelijk : GecedeerdeVordering → Bool
  | .vanVervreemder => true
  | .toekomstig _ bestaat => bestaat

/-- Vanaf welke dag de vordering is geleverd aan de verkrijger. Alleen de levering: titel, bevoegdheid en een overdrachtsverbod (art. 3:83 en 3:84) toetst `Overdracht.geldig`. Openbaar (lid 1): als akte en mededeling er allebei zijn, met terugwerking tot de akte als de schuldenaar toen onbekend was, de vordering toen al van de vervreemder was en met bekwame spoed is meegedeeld (lid 2). Stil (lid 3): met de authentieke
akte, of als de onderhandse akte is geregistreerd. -/
@[artikel "3:94" 1, artikel "3:94" 2, artikel "3:94" 3]
def Cessie.overgegaanOp (c : Cessie) : Option Dag := match c.vorm with
  | .openbaar => c.mededeling.bind fun m =>
    if c.schuldenaarOnbekend && c.metBekwameSpoed && c.vordering.vanVervreemderOp c.akteOp then some c.akteOp else c.vordering.overVanaf (max c.akteOp m)
  | .stilAuthentiek => if c.vordering.stilMogelijk then c.vordering.overVanaf c.akteOp else none
  | .stilGeregistreerd r => if c.vordering.stilMogelijk then c.vordering.overVanaf (max c.akteOp r) else none

/-- Art. 3:94 lid 3: tegen een schuldenaar werkt ook een stille cessie pas na mededeling aan hem. Moet schuldenaar `i` op dag `op` aan de verkrijger betalen? -/
@[artikel "3:94" 3]
def Cessie.schuldenaarMoetAanVerkrijgerBetalen (c : Cessie) (op : Dag) (i : Nat := 0) : Bool := (c.meegedeeldAan i).any (· ≤ op) && c.overgegaanOp.any (· ≤ op)

/-- De levering waar deze cessie onder valt. -/
@[artikel "3:94" 1, artikel "3:94" 3]
def Cessievorm.levering : Cessievorm → Levering
  | .openbaar => .akteEnMededeling
  | .stilAuthentiek | .stilGeregistreerd _ => .authentiekeOfGeregistreerdeAkte

/-- **Wat als cessie werkt, is ook een levering volgens `Goed.levering`**: de twee beschrijvingen van art. 3:94 spreken elkaar niet tegen. -/
theorem art3_94_alsLevering (c : Cessie) (h : c.overgegaanOp.isSome = true) : ((Goed.vordering .opNaam).levering { bestaatOfUitBestaandeVerhouding := c.vordering.stilMogelijk }).contains c.vorm.levering = true := by
  obtain ⟨a, vorm, v, m, o, b, s⟩ := c
  cases vorm <;> cases hs : v.stilMogelijk <;> simp_all [Cessie.overgegaanOp, Goed.levering, Cessievorm.levering]

/-- **Bij een stille cessie is de nieuwe schuldeiser meteen rechthebbende, maar wie niets hoorde betaalt bevrijdend aan de oude.** Een onderhandse akte werkt pas als zij is geregistreerd. -/
theorem art3_94_stil (d op n : Dag) : Cessie.overgegaanOp { akteOp := d, vorm := .stilAuthentiek } = some d ∧ Cessie.overgegaanOp { akteOp := d, vorm := .stilGeregistreerd (d + n) } = some (d + n) ∧ Cessie.schuldenaarMoetAanVerkrijgerBetalen { akteOp := d, vorm := .stilAuthentiek } op = false ∧
    Cessie.schuldenaarMoetAanVerkrijgerBetalen { akteOp := d, vorm := .stilAuthentiek, mededelingen := [some { op := d + n }] } op = decide (d + n ≤ op) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [Cessie.overgegaanOp, GecedeerdeVordering.stilMogelijk, GecedeerdeVordering.overVanaf]
  · show (decide (d + n ≤ op) && decide (d ≤ op)) = decide (d + n ≤ op)
    by_cases h : d + n ≤ op
    · simp [h, Nat.le_trans (Nat.le_add_right d n) h]
    · simp [h]

/-- **Facturen aan klanten die er nog niet zijn, kan men niet stil overdragen** (lid 3, "mits"). Volgt de vordering uit een lopend contract, dan gaat zij over zodra zij ontstaat, en eerder niet. Openbaar kan het in beide gevallen. Zolang de vordering er niet is, hoeft de klant de verkrijger niet te betalen, ook niet na de mededeling. -/
theorem art3_94_toekomstig : let c (vorm : Cessievorm) (vanaf : Option Dag) (b : Bool) : Cessie := { akteOp := 10, vorm := vorm, vordering := .toekomstig vanaf b, mededelingen := [some { op := 12 }] }
    (c .stilAuthentiek (some 30) false).overgegaanOp = none ∧ (c (.stilGeregistreerd 11) (some 30) false).overgegaanOp = none ∧ (c .stilAuthentiek (some 30) true).overgegaanOp = some 30 ∧ (c (.stilGeregistreerd 11) (some 5) true).overgegaanOp = some 11 ∧
    (c .stilAuthentiek none true).overgegaanOp = none ∧ (c .openbaar (some 30) false).overgegaanOp = some 30 ∧ (c .openbaar none true).overgegaanOp = none ∧
    (c .openbaar none true).schuldenaarMoetAanVerkrijgerBetalen 40 = false ∧ (c .openbaar (some 30) true).schuldenaarMoetAanVerkrijgerBetalen 29 = false ∧ (c .openbaar (some 30) true).schuldenaarMoetAanVerkrijgerBetalen 30 = true := by decide

/-- **Terugwerken tot de akte vraagt drie dingen tegelijk** (lid 2): de schuldenaar was toen onbekend, hij is daarna snel ingelicht, en de vordering was op die dag al van de vervreemder. Kreeg de vervreemder haar pas later, dan telt de mededeling, en kreeg hij haar nooit, dan gaat er niets over. -/
theorem art3_94_lid2 (onbekend spoed : Bool) : let c (v : GecedeerdeVordering) : Cessie := { akteOp := 10, vordering := v, mededelingen := [some { op := 90 }], schuldenaarOnbekend := onbekend, metBekwameSpoed := spoed }
    (c .vanVervreemder).overgegaanOp = some (if onbekend && spoed then 10 else 90) ∧ (c (.toekomstig (some 10) true)).overgegaanOp = some (if onbekend && spoed then 10 else 90) ∧ (c (.toekomstig (some 11) true)).overgegaanOp = some 90 ∧ (c (.toekomstig none true)).overgegaanOp = none := by
  cases onbekend <;> cases spoed <;> decide

/-- **Een openbare cessie is pas rond als elke schuldenaar het van de vervreemder of de verkrijger heeft gehoord.** Een roddel van een buitenstaander telt niet, en met een van de twee schuldenaren is het nog niet klaar. Bij een stille cessie betaalt wie het hoorde al aan de nieuwe. -/
theorem art3_94_alleSchuldenaren : let c (vorm : Cessievorm) (l : List (Option Cessiemededeling)) : Cessie := { akteOp := 10, vorm := vorm, mededelingen := l }
    (c .openbaar [some { op := 12 }]).overgegaanOp = some 12 ∧ (c .openbaar [some { op := 8 }]).overgegaanOp = some 10 ∧ (c .openbaar [some { op := 12, door := .verkrijger }]).overgegaanOp = some 12 ∧ (c .openbaar [some { op := 12, door := .buitenstaander }]).overgegaanOp = none ∧
    (c .openbaar [some { op := 12 }, none]).overgegaanOp = none ∧ (c .openbaar [some { op := 12 }, some { op := 15 }]).overgegaanOp = some 15 ∧ (c .openbaar [some { op := 15 }, some { op := 12 }]).overgegaanOp = some 15 ∧
    (c .openbaar [some { op := 12 }, some { op := 15 }]).schuldenaarMoetAanVerkrijgerBetalen 14 = false ∧ (c .openbaar [some { op := 12 }, some { op := 15 }]).schuldenaarMoetAanVerkrijgerBetalen 15 = true ∧
    (c .stilAuthentiek [some { op := 12 }, none]).schuldenaarMoetAanVerkrijgerBetalen 12 = true ∧ (c .stilAuthentiek [some { op := 12 }, none]).schuldenaarMoetAanVerkrijgerBetalen 12 1 = false := by decide

/-- **Een telefoontje aan de klant is niet genoeg om een factuur over te dragen.** Bij een openbare cessie van een handelsvordering gaat er dan niets over; bij een stille cessie wel, maar de klant betaalt nog bevrijdend aan de oude schuldeiser. Bij een gewone vordering volstaat het telefoontje. -/
theorem art3_94_lid5_mondeling (d m op : Dag) (s : Vorderingssoort) (h : s.lid3Geldt = true) : let c (vorm : Cessievorm) (s : Vorderingssoort) : Cessie := { akteOp := d, vorm := vorm, soort := s, mededelingen := [some { op := m, schriftelijk := false }] }
    (c .openbaar s).overgegaanOp = none ∧ (c .stilAuthentiek s).overgegaanOp = some d ∧ (c .stilAuthentiek s).schuldenaarMoetAanVerkrijgerBetalen op = false ∧ (c .openbaar .gewoon).overgegaanOp = some (max d m) := by
  have hs : s = .handel none := by
    rcases s with _ | (_ | u)
    · simp [Vorderingssoort.lid3Geldt] at h
    · rfl
    · simp [Vorderingssoort.lid3Geldt] at h
  subst hs
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **De uitzonderingen van art. 3:83 lid 4 gelden ook hier**: een zakelijk banktegoed gaat met een mondelinge mededeling over, een gewone factuur niet (art. 3:94 lid 5). -/
theorem art3_94_lid5_uitzondering (u : VerbodToegestaan) (b : Bool) : (Vorderingssoort.handel (some u)).mededelingTelt b = true ∧ (Vorderingssoort.handel none).mededelingTelt b = b ∧ Vorderingssoort.gewoon.mededelingTelt b = true := by cases b <;> simp [Vorderingssoort.mededelingTelt, Vorderingssoort.lid3Geldt]

/-- Een stuk dat de schuldenaar kan verlangen (art. 3:94 lid 4). Bedingen die voor hem niet van belang zijn, mogen eruit. -/
@[artikel "3:94" 4]
inductive BewijsVoorSchuldenaar where
  /-- Een door de vervreemder gewaarmerkt uittreksel van de akte van cessie. -/
  | uittrekselCessieakte
  /-- Een door de vervreemder gewaarmerkt uittreksel van de titel. -/
  | uittrekselTitel
  /-- De inhoud van de titel op schrift, voor zover voor hem van belang. -/
  | inhoudTitelOpSchrift
  deriving DecidableEq, Repr

/-- Art. 3:94 lid 4: de stukken die de schuldenaar kan verlangen: altijd een uittreksel van de cessieakte, en van de titel een uittreksel of, als daarvan geen akte is, de inhoud op schrift. -/
@[artikel "3:94" 4]
def art3_94_bewijs (titelOpAkte : Bool) : List BewijsVoorSchuldenaar := [.uittrekselCessieakte, if titelOpAkte then .uittrekselTitel else .inhoudTitelOpSchrift]

/-- **Ook na een mondelinge koop krijgt de schuldenaar een uittreksel van de cessieakte te zien**; alleen voor de titel komt een brief in de plaats. -/
theorem art3_94_lid4_mondelingeKoop (b : Bool) : .uittrekselCessieakte ∈ art3_94_bewijs b ∧ (.uittrekselTitel ∈ art3_94_bewijs b ↔ b = true) ∧ (.inhoudTitelOpSchrift ∈ art3_94_bewijs b ↔ b = false) := by cases b <;> decide

/-- Art. 3:97 lid 1: toekomstige goederen zijn bij voorbaat te leveren, behalve registergoederen en wat niet het onderwerp van een overeenkomst mag zijn. -/
@[artikel "3:97" 1]
def art3_97_bijVoorbaat (g : Goed) (overeenkomstVerboden : Bool) : Bool := !g.registergoed && !overeenkomstVerboden

/-- Een huis dat men nog moet kopen, kan niet alvast worden doorgeleverd. -/
theorem art3_97_huis (b : Bool) : art3_97_bijVoorbaat voorbeeldGrond b = false := rfl

/-- Art. 3:97 lid 2: van twee leveringen bij voorbaat gaat de eerste voor. Bij een roerende zaak werkt de tweede tegen de eerste verkrijger zodra de zaak in handen van de tweede is. -/
@[artikel "3:97" 2]
def art3_97_tweedeWerktTegenEerste (roerendeZaak inHandenVanTweede : Bool) : Bool := roerendeZaak && inHandenVanTweede

/-- **Van een vordering die twee keer bij voorbaat is overgedragen, wint altijd de eerste verkrijger; een machine is van wie haar het eerst in handen krijgt.** -/
theorem art3_97_tweeKeer (b : Bool) : art3_97_tweedeWerktTegenEerste false b = false ∧ art3_97_tweedeWerktTegenEerste true b = b ∧ art3_97_bijVoorbaat voorbeeldFiets b = !b := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
