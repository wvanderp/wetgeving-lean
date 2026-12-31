import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zekerheid

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 2 en 3: pandrecht (art. 3:236–3:259)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Er zijn vier vormen: vuistpand en openbaar pand (art. 3:236), stil pand op zaken en papier (art. 3:237) en stil pand op vorderingen (art. 3:239). `Pandvestiging.geldig` toetst de vorm bij het goed. Daarna volgen de bescherming, de inning, de verkoop en de verdeling van de opbrengst.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vestiging (art. 3:236, 3:237, 3:239 en 3:240) -/

/-- Hoe het pandrecht is gevestigd. -/
@[artikel "3:236" 1, artikel "3:236" 2, artikel "3:237" 1, artikel "3:239" 1]
inductive Pandvestiging where
  /-- Art. 3:236 lid 1: de zaak of het papier in de macht van de pandhouder of een afgesproken derde; `endossement`: bij orderpapier. -/
  | inMacht (endossement : Bool)
  /-- Art. 3:236 lid 2: op de wijze waarop het goed wordt geleverd. -/
  | zoalsLevering (l : Levering)
  /-- Art. 3:237 lid 1 en 3:239 lid 1: een authentieke of geregistreerde onderhandse akte, zonder afgifte of mededeling. -/
  | stil
  deriving DecidableEq, Repr

/-- De goederen van art. 3:236 lid 1: ook een vruchtgebruik van zo'n zaak of papier, en een aandeel erin (art. 3:240). -/
@[artikel "3:236" 1, artikel "3:240"]
def Goed.pandAlsZaak : Goed → Bool
  | .beperktRecht .vruchtgebruik g | .aandeel g => g.pandAlsZaak
  | g => g.roerendOfToonder

/-- Is het papier een orderpapier? Daarvoor kan stil pand niet: art. 3:237 noemt het recht aan order niet. -/
def Goed.aanOrder (g : Goed) : Bool := g.kern == .vordering .aanOrder

/-- Art. 3:236, 3:237, 3:239 en 3:240: past deze vestiging bij dit goed? Op een registergoed kan geen pand (art. 3:227). `bestaatOfUitBestaandeVerhouding`: voor stil pand op een vordering (art. 3:239 lid 1). -/
@[artikel "3:236" 1, artikel "3:236" 2, artikel "3:237" 1, artikel "3:239" 1, artikel "3:240"]
def Pandvestiging.geldig (v : Pandvestiging) (g : Goed) (o : Leveringsomstandigheden := {}) : Bool := !g.registergoed && match v with
  | .inMacht endossement => g.pandAlsZaak && (!g.aanOrder || endossement)
  | .zoalsLevering l => !g.pandAlsZaak && l != .authentiekeOfGeregistreerdeAkte && (g.levering o).contains l
  | .stil => (g.pandAlsZaak && !g.aanOrder) || (g.kern == .vordering .opNaam && o.bestaatOfUitBestaandeVerhouding)

/-- **Een registergoed is met geen enkele vorm te verpanden.** -/
theorem art3_236_registergoed (v : Pandvestiging) (g : Goed) (o : Leveringsomstandigheden) (h : g.registergoed = true) : v.geldig g o = false := by simp [Pandvestiging.geldig, h]

/-- **Een bank kan een voorraad verpanden met alleen een akte, een wissel niet**: orderpapier moet worden overhandigd en geëndosseerd. -/
theorem art3_237_voorraadEnWissel : Pandvestiging.stil.geldig voorbeeldFiets = true ∧ Pandvestiging.stil.geldig (.vordering .aanOrder) = false ∧ (Pandvestiging.inMacht true).geldig (.vordering .aanOrder) = true := by decide

/-- **Vorderingen op klanten die er nog niet zijn, kan men niet stil verpanden**: daarvoor moet de rechtsverhouding al bestaan (art. 3:239 lid 1). -/
theorem art3_239_toekomstigeKlanten : Pandvestiging.stil.geldig (.vordering .opNaam) { bestaatOfUitBestaandeVerhouding := false } = false ∧ Pandvestiging.stil.geldig (.vordering .opNaam) = true := by decide

/-- Art. 3:237 lid 2 en 3:239 lid 2: de pandgever verklaart in de akte dat hij bevoegd is en welke beperkte rechten er al op rusten. Een onjuiste verklaring maakt het pand niet ongeldig; de tekst stelt geen gevolg. -/
@[artikel "3:237" 2, artikel "3:239" 2]
structure Pandverklaring where
  bevoegd : Bool
  /-- De beperkte rechten die er volgens hem op rusten; leeg betekent: geen. -/
  beperkteRechten : List Recht := []
  deriving DecidableEq, Repr

/-- Art. 3:237 lid 3 en 3:239 lid 3: mag de stille pandhouder de zaak opeisen of het pand meedelen? Bij tekortschieten of goede grond om dat te vrezen. Voor de mededeling kan een ander moment zijn afgesproken (`afgesprokenMoment`); voor de afgifte noemt de wet dat niet. -/
@[artikel "3:237" 3, artikel "3:239" 3]
def pandOpenbaarMaken (tekortgeschoten goedeVrees : Bool) (vordering : Bool) (afgesprokenMoment : Option Bool := none) : Bool :=
  if vordering then afgesprokenMoment.getD (tekortgeschoten || goedeVrees) else tekortgeschoten || goedeVrees

/-- Art. 3:237 lid 3, tweede zin: aan wie wordt afgegeven als er meer pandhouders zijn: aan de hoogste zelf, of anders aan wie de pandhouders samen of de rechter aanwijzen. `none`: nog niemand. -/
@[artikel "3:237" 3]
def art3_237_afgifteAan (eiser hoogste : String) (aangewezen : Option String) : Option String := if eiser == hoogste then some hoogste else aangewezen

/-- Art. 3:237 lid 4 en 5: bij pand op gewas te velde kan de kantonrechter de pandhouder machtigen zelf te oogsten; geen beroep. De beschikking is in te schrijven als de pandgever eigenaar is of zijn recht aan een beperkt recht op de grond ontleent, dus niet bij een pachter. -/
@[artikel "3:237" 4, artikel "3:237" 5]
def art3_237_oogstInschrijfbaar (gemachtigd eigenaarGrond uitBeperktRecht : Bool) : Bool := gemachtigd && (eigenaarGrond || uitBeperktRecht)

/-! ## Bescherming van de pandhouder (art. 3:238 en 3:239 lid 4) -/

/-- Art. 3:238 lid 1: pand van een onbevoegde is geldig als de pandhouder te goeder trouw is op het moment dat hij of een derde de zaak of het papier in handen krijgt. `inMacht`: zijn wetenschap op dat moment; `none` zolang het pand stil is. -/
@[artikel "3:238" 1]
def art3_238_beschermd (g : Goed) (inMacht : Option Wetenschap) : Bool := g.pandAlsZaak && inMacht.any (·.teGoederTrouw)

/-- **Een stil pandrecht van een onbevoegde is niets waard, hoe goed het vertrouwen van de bank ook was.** Eerst moet de zaak worden afgegeven, en dan moet zij nog steeds te goeder trouw zijn. -/
theorem art3_238_stil (g : Goed) : art3_238_beschermd g none = false := by simp [art3_238_beschermd]

/-- **Voor een vuistpand op een geleende fiets beslist art. 3:238 en niet art. 3:86 of 3:88**: `Overdracht.verkrijgt` zegt daar dus nee, terwijl de pandhouder te goeder trouw wel een geldig pandrecht heeft. -/
theorem art3_238_nietArt86 (v : Verkrijgerspositie) : Overdracht.verkrijgt { goed := .beperktRecht .pand voorbeeldFiets, handeling := .vestiging, bevoegd := false, levering := .bezitsverschaffing } v = false ∧ art3_238_beschermd voorbeeldFiets (some {}) = true := by
  have h : (Goed.beperktRecht .pand voorbeeldFiets).pandVolgensArt3_238 = true := by decide
  refine ⟨?_, by decide⟩
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, Overdracht.valtOnderArt86, h]

/-- Art. 3:238 lid 2: een ouder beperkt recht dat hij op dat moment "kent noch behoort te kennen", komt in rang na zijn pand. Wie goede reden tot twijfel had, geldt als iemand die het behoorde te kennen (art. 3:11). Bij eigendomsoverdracht vervalt zo'n recht (art. 3:86 lid 2), hier zakt het alleen. -/
@[artikel "3:238" 2]
def art3_238_gaatVoor (g : Goed) (kendeRecht : Option Wetenschap) : Bool := g.pandAlsZaak && kendeRecht.any (·.teGoederTrouw)

/-- **Een bank die een ouder vruchtgebruik kon vermoeden en niets onderzocht, krijgt geen voorrang**, ook niet als onderzoek onmogelijk was. Wist zij van niets, dan gaat haar pand voor; zolang het pand stil is, nog niet. -/
theorem art3_238_lid2_twijfel (g : Goed) (w : Wetenschap) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art3_238_gaatVoor g (some w) = false ∧
    art3_238_gaatVoor voorbeeldFiets (some {}) = true ∧ art3_238_gaatVoor voorbeeldFiets (some { kende := true }) = false ∧ art3_238_gaatVoor voorbeeldFiets (some { behoordeTeKennen := true }) = false ∧ art3_238_gaatVoor g none = false := by
  refine ⟨?_, by decide, by decide, by decide, by simp [art3_238_gaatVoor]⟩
  rcases hn with hn | hn <;> simp [art3_238_gaatVoor, Wetenschap.teGoederTrouw, h, hn]

/-- Art. 3:238 lid 3: een gestolen zaak kan drie jaar worden opgeëist, ook bij de pandhouder. Alleen de uitzondering voor geld en toonderpapier geldt; die voor de consument in de winkel (art. 3:86 lid 3 onder a) is niet overgenomen. -/
@[artikel "3:238" 3]
def art3_238_diefstalOpeisbaar (d : Diefstal) (op : Dag) : Bool := { d with winkelkoop := none }.opeisbaar op

/-- **Voor de pandhouder is geen zaak veilig omdat hij uit een winkel kwam.** -/
theorem art3_238_winkel (d op : Dag) (h : op ≤ termijnEinde d 3) : let g : Diefstal := { gestolenOp := d, winkelkoop := some {} }
    g.opeisbaar op = false ∧ art3_238_diefstalOpeisbaar g op = true := by
  simp [art3_238_diefstalOpeisbaar, Diefstal.opeisbaar, Winkelkoop.veilig, Diefstal.geldigeStuitingen, stuitingenVan, isVerjaard, verjaringMet, verlengMet, Nat.not_lt.2 h]

/-- Wie zich van de bescherming van art. 3:238 niets hoeft aan te trekken (lid 4): de eisers van cultuurgoederen en de minister van art. 6.15 Erfgoedwet. -/
@[artikel "3:238" 4]
def art3_238_lid4_nietTegenwerpbaar (e : Cultuurgoedeiser) (ministerArt6_15 : Bool) : Bool := e.doorbreektBescherming || ministerArt6_15

vereist Erfgoedwet art "6.15" voor art3_238_lid4_nietTegenwerpbaar omdat "art. 3:238 lid 4: de vordering van de minister"

/-- Art. 3:239 lid 4: bij stil pand op een vordering beschermt art. 3:88 alleen wie ook bij de mededeling nog te goeder trouw is. Leeskeuze: dat komt bij de goede trouw die art. 3:88 zelf al bij de vestiging vraagt, net als bij stille cessie (`art3_94_goedeTrouwBeslissend`). Andere lezing: alleen het tijdstip van de mededeling telt.
`bijMededeling`: `none` zolang niet is meegedeeld. -/
@[artikel "3:239" 4]
def art3_239_lid4_beschermd (bijVestiging : Wetenschap) (bijMededeling : Option Wetenschap) (oorzaak : OorzaakOnbevoegdheid) : Bool := bijVestiging.teGoederTrouw && bijMededeling.any (·.teGoederTrouw) && oorzaak == .gebrekInVroegereTitelOfLevering

/-- **Wist de bank bij de akte al dat de vordering niet van de pandgever was, dan helpt het niet dat zij bij de mededeling te goeder trouw lijkt**; hoort zij het tussen akte en mededeling, dan is zij ook niet beschermd. -/
theorem art3_239_lid4_tweeTijdstippen : let f (a : Wetenschap) (b : Option Wetenschap) := art3_239_lid4_beschermd a b .gebrekInVroegereTitelOfLevering
    f {} (some {}) = true ∧ f { kende := true } (some {}) = false ∧ f {} (some { kende := true }) = false ∧ f {} none = false ∧ art3_239_lid4_beschermd {} (some {}) .anders = false := by decide

/-- **Wie een vordering stil koopt, is op dezelfde momenten en onder dezelfde voorwaarden beschermd als wie haar stil in pand neemt**: art. 3:94 lid 3 en 3:239 lid 4 vragen allebei goede trouw bij de akte en bij de mededeling. -/
theorem art3_239_lid4_alsCessie (v : Verkrijgerspositie) : Overdracht.verkrijgt { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } v = art3_239_lid4_beschermd v.wetenschap v.bijMededeling v.oorzaak := by
  have h1 : Overdracht.valtOnderArt86 { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } = false := by decide
  have h2 : Overdracht.inOrdeBuitenBevoegdheid { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } false = true := by decide
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende, art3_94_goedeTrouwBeslissend, art3_239_lid4_beschermd, Goed.pandVolgensArt3_238, h1, h2]

/-- Art. 3:239 lid 3 en 5: is het stille pand meegedeeld aan de schuldenaar? Bij een handelsvordering alleen als dat op schrift is gebeurd. -/
@[artikel "3:239" 3, artikel "3:239" 5]
def art3_239_meegedeeld (s : Vorderingssoort) (gedaan schriftelijk : Bool) : Bool := gedaan && s.mededelingTelt schriftelijk

/-! ## Rechten en plichten (art. 3:241–3:247) -/

/-- Art. 3:241: op verzoek verklaart de pandhouder schriftelijk waarvoor en, als dat kan, voor hoeveel het pand dient. -/
@[artikel "3:241"]
def art3_241_verklaring (gevorderdDoorPandgever : Bool) : Bool := gevorderdDoorPandgever

/-- Art. 3:242: herverpanden mag alleen als dat ondubbelzinnig is toegestaan. -/
@[artikel "3:242"]
def art3_242_herverpanden (ondubbelzinnigToegekend : Bool) : Bool := ondubbelzinnigToegekend

/-- Kosten die de pandhouder maakte (art. 3:243 lid 2). -/
@[artikel "3:243" 1, artikel "3:243" 2]
inductive Pandkosten where
  /-- Behoud, onderhoud en lasten: altijd terug, en ook door het pand gedekt. Zorgen als een goed pandhouder is zijn plicht (lid 1). -/
  | behoudOnderhoudOfLasten
  /-- Andere kosten ten behoeve van het pand: alleen met toestemming (los van art. 6:198 en 6:212). -/
  | andere (toestemming : Bool)
  deriving DecidableEq, Repr

@[artikel "3:243" 2]
def Pandkosten.terug : Pandkosten → Bool
  | .behoudOnderhoudOfLasten => true
  | .andere b => b

/-- Alleen de eerste soort valt onder de zekerheid zelf. -/
@[artikel "3:243" 2]
def Pandkosten.gedektDoorPand (k : Pandkosten) : Bool := k == .behoudOnderhoudOfLasten

/-- De pandhouder kan toegestane verbeteringskosten terugvragen, maar
alleen behoud, onderhoud en lasten worden ook door het pand gedekt. -/
theorem art3_243_vergoedingEnDekking :
    Pandkosten.behoudOnderhoudOfLasten.terug = true ∧
    Pandkosten.behoudOnderhoudOfLasten.gedektDoorPand = true ∧
    (Pandkosten.andere true).terug = true ∧ (Pandkosten.andere true).gedektDoorPand = false ∧
    (Pandkosten.andere false).terug = false := by decide

/-- Art. 3:244 en 3:263 lid 1: de zekerheid dekt naast de hoofdsom drie jaar rente, tenzij anders is bedongen. `jaren`: het aantal jaren achterstallige rente. -/
@[artikel "3:244", artikel "3:263" 1]
def metDrieJaarRente (hoofdsom rentePerJaar jaren : Nat) : Nat := hoofdsom + rentePerJaar * min jaren 3

/-- **Wie een schuld vijf jaar laat oplopen, heeft voor de laatste twee jaar rente geen voorrang.** -/
theorem art3_244_vijfJaar (h r : Nat) : metDrieJaarRente h r 5 = metDrieJaarRente h r 3 := rfl

/-- Art. 3:245: pandhouder en pandgever kunnen allebei tegen derden procederen om het goed te beschermen, als de ander op tijd wordt opgeroepen. -/
@[artikel "3:245"]
def art3_245_magProcederen (partijBijPand anderOpgeroepen : Bool) : Bool := partijBijPand && anderOpgeroepen

/-- Wie een verpande vordering wil innen of opzeggen (art. 3:246). -/
@[artikel "3:246" 1, artikel "3:246" 2, artikel "3:246" 3, artikel "3:246" 4]
inductive Inner where
  /-- De pandhouder met deze rang; 0 is de hoogste. -/
  | pandhouder (rang : Nat)
  /-- De pandgever; `toestemmingOfMachtiging`: van de pandhouder of de kantonrechter. -/
  | pandgever (toestemmingOfMachtiging : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:246 lid 1–4: is hij bevoegd om te innen en, als dat nodig is, op te zeggen? Niet nodeloos opzeggen (lid 2). -/
@[artikel "3:246" 1, artikel "3:246" 2, artikel "3:246" 3, artikel "3:246" 4]
def Inner.magInnen (i : Inner) (meegedeeld : Bool) : Bool := match i with
  | .pandhouder rang => meegedeeld && rang == 0
  | .pandgever toestemming => !meegedeeld || toestemming

/-- **Er is altijd precies één partij aan wie de schuldenaar moet betalen**: vóór de mededeling de pandgever, erna de hoogste pandhouder. -/
theorem art3_246_een (m : Bool) : (Inner.pandhouder 0).magInnen m = !(Inner.pandgever false).magInnen m := by cases m <;> rfl

/-- **Belt de bank de klant alleen op, dan mag zij de verpande factuur nog niet innen en de ondernemer nog wel.** -/
theorem art3_239_lid5_mondeling (s : Vorderingssoort) (h : s.lid3Geldt = true) (rang : Nat) :
    (Inner.pandhouder rang).magInnen (art3_239_meegedeeld s true false) = false ∧ (Inner.pandgever false).magInnen (art3_239_meegedeeld s true false) = true := by
  simp [Inner.magInnen, art3_239_meegedeeld, Vorderingssoort.mededelingTelt, h]

/-- Art. 3:246 lid 5: op het geïnde geld komen de pandrechten te rusten als de pandhouder int, of de pandgever met machtiging van de kantonrechter. Niet als de pandgever int met toestemming van de pandhouder, of voordat het pand was meegedeeld. -/
@[artikel "3:246" 5]
def art3_246_lid5_pandOpGeinde (doorPandhouder metMachtigingKantonrechter : Bool) : Bool := doorPandhouder || metMachtigingKantonrechter

/-- **Een stille pandhouder die wacht met meedelen, verliest zijn zekerheid op elke betaling die intussen binnenkomt.** -/
theorem art3_246_wachten : (Inner.pandgever false).magInnen false = true ∧ art3_246_lid5_pandOpGeinde false false = false := ⟨rfl, rfl⟩

/-- Art. 3:247: het stemrecht blijft bij de pandgever, tenzij anders is bedongen. Voor aandelen gelden art. 2:89 en 2:198. -/
@[artikel "3:247"]
def art3_247_stemrechtPandhouder (andersBedongen : Bool) : Bool := andersBedongen

/-! ## Verkoop (art. 3:248–3:252 en 3:254) -/

/-- Art. 3:248 lid 1 en 2: mag de pandhouder verkopen? Bij verzuim, zonder rechter; tenzij is bedongen dat de rechter het verzuim eerst vaststelt. -/
@[artikel "3:248" 1, artikel "3:248" 2]
def art3_248_magVerkopen (verzuim eerstRechterBedongen verzuimVastgesteld : Bool) : Bool := verzuim && (!eerstRechterBedongen || verzuimVastgesteld)

/-- Art. 3:248 lid 3: verkoopt een lagere pandhouder of beslaglegger, dan blijven de hogere pandrechten op het goed rusten. Gelijke of lagere rechten vallen weg. -/
@[artikel "3:248" 3]
def art3_248_blijftRusten (rangRecht rangVerkoper : Nat) : Bool := decide (rangRecht < rangVerkoper)

/-- Art. 3:249 lid 1: de laatste dag om de verkoop aan te kondigen: drie dagen tevoren, als het redelijkerwijs kan en niets anders is bedongen. Leeskeuze: drie volle dagen ertussen; andere lezing: drie dagen terugtellen, dan is een dag later nog op tijd. -/
@[artikel "3:249" 1]
def art3_249_aangekondigd (mededeling verkoop : Dag) (andersBedongen redelijkerwijsMogelijk : Bool) : Bool := andersBedongen || !redelijkerwijsMogelijk || decide (mededeling + 3 < verkoop)

/-- Art. 3:249 lid 2 en 3:269: lossen kan tot de verkoop (bij hypotheek tot de toewijzing ter veiling of de goedkeuring van de onderhandse verkoop), door alles te betalen met de executiekosten. -/
@[artikel "3:249" 2, artikel "3:269"]
def gelost (betaald verschuldigd executiekosten : Nat) (voorVerkoop : Bool) : Bool := voorVerkoop && decide (verschuldigd + executiekosten ≤ betaald)

/-- **Alleen de achterstand betalen als de veilingkosten al lopen, is niet genoeg.** -/
theorem art3_249_kosten (v k : Nat) (h : 0 < k) : gelost v v k true = false := by simp [gelost]; omega

/-- Hoe het pand wordt verkocht (art. 3:250 en 3:251). -/
@[artikel "3:250" 1, artikel "3:250" 2, artikel "3:250" 3, artikel "3:251" 1, artikel "3:251" 2]
inductive Pandverkoop where
  /-- Art. 3:250 lid 1: in het openbaar; de pandhouder mag meebieden (lid 3). -/
  | openbaar
  /-- Art. 3:250 lid 2: op een markt of beurs via een tussenpersoon; `verhandelbaar`: de goederen worden daar verhandeld. -/
  | marktOfBeurs (verhandelbaar : Bool)
  /-- Art. 3:251 lid 1: de voorzieningenrechter bepaalt een andere wijze, op verzoek van pandhouder of pandgever; `uitgesloten`: dat was anders bedongen. -/
  | doorRechterBepaald (uitgesloten : Bool)
  /-- Art. 3:251 lid 1: de pandhouder houdt het voor een door de rechter bepaald bedrag. -/
  | verblijfBijPandhouder (opVerzoekPandhouder uitgesloten : Bool)
  /-- Art. 3:251 lid 2: een afspraak met de pandgever; `naVerzuim`: gemaakt toen de pandhouder al mocht verkopen; `anderenWerkenMee`: beperkt gerechtigden en beslagleggers, als die er zijn. -/
  | afgesproken (naVerzuim anderenWerkenMee : Bool)
  deriving DecidableEq, Repr

@[artikel "3:250" 1, artikel "3:250" 2, artikel "3:251" 1, artikel "3:251" 2]
def Pandverkoop.toegestaan : Pandverkoop → Bool
  | .openbaar => true
  | .marktOfBeurs b => b
  | .doorRechterBepaald u => !u
  | .verblijfBijPandhouder v u => v && !u
  | .afgesproken na mee => na && mee

/-- **Vooraf afspreken dat het pand onderhands mag worden verkocht, werkt niet; achteraf wel.** Zo kan een pandhouder de zwakke positie van de pandgever bij het sluiten van de lening niet gebruiken (vergelijk art. 3:235). -/
theorem art3_251_vooraf (m : Bool) : (Pandverkoop.afgesproken false m).toegestaan = false ∧ (Pandverkoop.afgesproken true true).toegestaan = true := ⟨rfl, rfl⟩

/-- Art. 3:252 (ook bij art. 3:255 lid 2): de laatste dag om te melden dat er is verkocht: de volgende dag. De Algemene termijnenwet verlengt in weekend en op feestdagen. -/
@[artikel "3:252", artikel "3:255" 2]
def art3_252_meldenTot (verkoop : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verkoop (.dagen 1)

/-- Verkocht op vrijdag 9 februari 2024: melden kan tot en met maandag. -/
theorem art3_252_weekend : art3_252_meldenTot (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 2, 12⟩) := by decide +kernel

/-- Art. 3:254: machines of hulpzaken stil verpand én een hypotheek op de fabriek voor dezelfde vordering: is bedongen dat alles samen volgens de hypotheekregels wordt verkocht, dan gelden art. 3:268–3:273 en niet 3:248–3:253. Het beding kan worden ingeschreven (lid 3). -/
@[artikel "3:254" 1, artikel "3:254" 2, artikel "3:254" 3]
def art3_254_hypotheekregels (hulpzaakOfBedrijfsmachine stilPand zelfdeVordering bedongen : Bool) : Bool := hulpzaakOfBedrijfsmachine && stilPand && zelfdeVordering && bedongen

/-! ## De opbrengst (art. 3:253 en 3:255) -/

/-- Art. 3:253 lid 1: de opbrengst: eerst de executiekosten, dan de pandhouders op volgorde, dan de pandgever. Uitkomst: wat elke pandhouder krijgt, en het overschot. -/
@[artikel "3:253" 1]
def art3_253_afrekening (opbrengst kosten : Nat) (pandhouders : List Nat) : List Nat × Nat :=
  let netto := opbrengst - kosten
  ((verdeelOpbrengst netto (pandhouders.map ([·]))).map List.sum, netto - pandhouders.sum)

/-- Een pand brengt 1000 op, met 100 kosten. De eerste pandhouder heeft 700 te vorderen, de tweede 500. -/
theorem art3_253_voorbeeld : art3_253_afrekening 1000 100 [700, 500] = ([700, 200], 0) ∧ art3_253_afrekening 1000 100 [700] = ([700], 200) := by decide

/-- **De volgorde beslist alles**: was de tweede de eerste, dan kreeg hij alles en de ander bijna niets. -/
theorem art3_253_andersom : art3_253_afrekening 1000 100 [500, 700] = ([500, 400], 0) := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "490b" voor art3_253_afrekening omdat "art. 3:253 lid 1: handelen bij andere gerechtigden en beslagleggers"

/-- Mag de pandhouder een uitkering verrekenen met wat hij nog te vorderen heeft (art. 3:253 lid 2)? -/
@[artikel "3:253" 2]
structure Pandverrekening where
  /-- De uitkering gaat naar de pandgever, niet naar een andere gerechtigde. -/
  aanPandgever : Bool
  /-- Faillissement, surseance of vereffening van zijn nalatenschap. -/
  failliet : Bool := false
  schuldsanering : Bool := false
  /-- Pand, vordering en schuld zijn van na de uitspraak tot schuldsanering. -/
  allesNaSchuldsanering : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:253" 2]
def Pandverrekening.toegestaan (p : Pandverrekening) : Bool := p.aanPandgever && !p.failliet && (!p.schuldsanering || p.allesNaSchuldsanering)

/-- **De bank mag het overschot niet houden voor een andere lening als de klant failliet is.** -/
theorem art3_253_faillissement (p : Pandverrekening) (h : p.failliet = true) : p.toegestaan = false := by simp [Pandverrekening.toegestaan, h]

/-- Art. 3:255 lid 1: bestaat het pand uit geld, dan mag de pandhouder zich meteen voldoen zodra zijn vordering opeisbaar is, zonder aankondiging en zonder verzuim. Hij moet het als de pandgever het vraagt en in die valuta mag betalen. -/
@[artikel "3:255" 1]
def art3_255_magNemen (geld opeisbaar : Bool) : Bool := geld && opeisbaar

@[artikel "3:255" 1]
def art3_255_moetNemen (geld opeisbaar pandgeverVordert valutaBevoegd : Bool) : Bool := art3_255_magNemen geld opeisbaar && pandgeverVordert && valutaBevoegd

/-! ## Einde en misbruik (art. 3:256–3:258) -/

/-- Art. 3:256: na het einde moet de pandhouder de zaak terug laten komen en, als dat gevraagd wordt, een bewijs geven. Dat geldt ook voor wie een beperkt recht op de vordering heeft. Art. 3:257: bij ernstig verwaarlozen kan de rechtbank de zaak laten afgeven of in bewaring laten geven. -/
@[artikel "3:256", artikel "3:257"]
def pandzaakWeg (pandGeeindigd ernstigVerwaarloosd rechtbankBeveelt : Bool) : Bool := pandGeeindigd || (ernstigVerwaarloosd && rechtbankBeveelt)

/-- Hoe een pandrecht eindigt, naast art. 3:81 lid 2 (art. 3:258). -/
@[artikel "3:258" 1, artikel "3:258" 2]
inductive Pandeinde where
  /-- Lid 1: de zaak komt in de macht van de pandgever. -/
  | terugBijPandgever (stilGevestigd : Bool)
  /-- Lid 2: afstand bij overeenkomst; de toestemming van de pandhouder blijkt uit een schriftelijke verklaring, of uit een elektronische volgens art. 6:227a lid 1. -/
  | afstand (schriftelijk : Bool) (elektronisch : Option ElektronischeVorm := none)
  deriving DecidableEq, Repr

@[artikel "3:258" 1, artikel "3:258" 2]
def Pandeinde.eindigt : Pandeinde → Bool
  | .terugBijPandgever stil => !stil
  | .afstand schriftelijk elektronisch => Afstandsverklaring.voldoet { schriftelijk, elektronisch }

/-- **Mondeling een pandrecht prijsgeven kan niet, per e-mail alleen als aan alle eisen van art. 6:227a is voldaan.** -/
theorem art3_258_lid2_vorm (e : ElektronischeVorm) : (Pandeinde.afstand false).eindigt = false ∧ (Pandeinde.afstand true).eindigt = true ∧
    ((Pandeinde.afstand false (some e)).eindigt = true ↔ e = ⟨true, true, true, true⟩) := by
  obtain ⟨a, b, c, d⟩ := e
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Afstand van pand volgens art. 3:258 lid 2 is ook afstand volgens art. 3:81 lid 2 onder c**, op welk goed het pand ook rust. Is er niet zo geleverd als art. 3:98 vraagt, dan hangt alles van de verklaring af. -/
theorem art3_258_lid2_alsTenietgaan (g : Goed) (s : Bool) (e : Option ElektronischeVorm) : let o (g : Goed) : Overdracht := { goed := .beperktRecht .pand g, handeling := .afstand, levering := .akte }
    ((Pandeinde.afstand s e).eindigt = true → (Tenietgaan.afstand (o g) {} (some ⟨s, e⟩)).voltooid = true) ∧ (Tenietgaan.afstand (o voorbeeldFiets) {} (some ⟨s, e⟩)).voltooid = (Pandeinde.afstand s e).eindigt := by
  have h : Overdracht.geldig { goed := .beperktRecht .pand voorbeeldFiets, handeling := .afstand, levering := .akte } = false := by decide
  refine ⟨fun hv => ?_, ?_⟩ <;>
    simp_all [Tenietgaan.voltooid, Pandeinde.eindigt, Overdrachtstitel.geldig, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende]

/-- **Geeft de bank van lening het horloge "even" terug, dan is zij haar pand kwijt; een stil pand gaat daardoor niet verloren.** Dat laatste moet ook wel: bij stil pand heeft de pandgever de zaak de hele tijd. -/
theorem art3_258_horloge : (Pandeinde.terugBijPandgever false).eindigt = true ∧ (Pandeinde.terugBijPandgever true).eindigt = false := by decide

/-! ## Certificaathouders (art. 3:259) -/

/-- Hoe de certificaten zijn uitgegeven (art. 3:259 lid 2). -/
@[artikel "3:259" 1, artikel "3:259" 2]
inductive Certificering where
  /-- Van aandelen op naam; met medewerking van de vennootschap of met vergaderrecht volgens de statuten. -/
  | aandelenOpNaam (medewerking vergaderrecht : Bool)
  /-- Van schuldvorderingen op naam; met medewerking van de schuldenaar of met mededeling aan hem. -/
  | vorderingenOpNaam (medewerking meegedeeld : Bool)
  | aanToonder
  deriving DecidableEq, Repr

/-- Hebben de certificaathouders naast hun vordering op de uitgever (lid 1) samen een pandrecht op de onderliggende aandelen of vorderingen? -/
@[artikel "3:259" 1, artikel "3:259" 2]
def Certificering.pandrecht : Certificering → Bool
  | .aandelenOpNaam a b | .vorderingenOpNaam a b => a || b
  | .aanToonder => true

/-- **Certificaten van aandelen op naam zonder medewerking en vergaderrecht geven alleen een vordering.** Mededeling helpt daar niet; de tweede zin van lid 2 geldt alleen voor schuldvorderingen. -/
theorem art3_259_zonderMedewerking : (Certificering.aandelenOpNaam false false).pandrecht = false ∧ (Certificering.vorderingenOpNaam false true).pandrecht = true := by decide

/-- Art. 3:259 lid 3: verkoop alleen bij niet-uitbetaling, via een door de voorzieningenrechter benoemde bewindvoerder. Stemmen niet alle houders in, dan wordt alleen het deel van de anderen verkocht. `instemmend` van `totaal` certificaten. -/
@[artikel "3:259" 3]
def art3_259_teVerkopen (nietUitbetaald : Bool) (pand instemmend totaal : Nat) : Nat := if nietUitbetaald then pand * instemmend / totaal else 0

end Wetgeving.BurgerlijkWetboek
