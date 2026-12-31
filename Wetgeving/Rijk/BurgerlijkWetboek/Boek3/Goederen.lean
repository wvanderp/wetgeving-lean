import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 1: begripsbepalingen (art. 3:1 en 3:4–3:15)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Goed` is het gedeelde begrip van Boek 3: een zaak of een vermogensrecht, waarbij een beperkt recht en een aandeel zelf weer op een
goed rusten. Of iets een registergoed is, volgt daaruit (`Goed.registergoed`). Zaken en onroerend staan in `Zaken.lean`, de
soorten rechten in `Boek5/Rechten.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Goederen (art. 3:1, 3:6 en 3:10) -/

/-- Hoe een vordering luidt (art. 3:93 en 3:94). -/
inductive Vorderingsvorm where
  | opNaam
  | aanToonder
  | aanOrder
  deriving DecidableEq, Repr

/-- Art. 3:1: een goed is een zaak of een vermogensrecht. -/
@[artikel "3:1"]
inductive Goed where
  /-- Een zaak. `teboekgesteld`: een roerende zaak waarvoor de wet bij overdracht of vestiging inschrijving in openbare registers eist, zoals een teboekgesteld schip of luchtvaartuig (Boek 8).
  Een auto in het kentekenregister is dat niet: voor de overdracht is die inschrijving niet nodig. -/
  | zaak (o : Object) (teboekgesteld : Bool)
  | vordering (vorm : Vorderingsvorm)
  /-- Een recht op een ander goed, meestal een beperkt recht (art. 3:8). Huur, pacht en bruikleen geven alleen een recht tegen de wederpartij; zie `Goed.kern`. -/
  | beperktRecht (r : Recht) (op : Goed)
  /-- Een aandeel in een gemeenschappelijk goed (art. 3:166). -/
  | aandeel (inGoed : Goed)
  /-- Een ander vermogensrecht, zoals een octrooi; `inschrijvingNodig`: de wet eist inschrijving voor overdracht of vestiging. -/
  | anderRecht (inschrijvingNodig : Bool)
  deriving DecidableEq, Repr

/-- Het goed waar een beperkt recht of aandeel uiteindelijk op rust. Eigendom en een appartementsrecht volgen ook het goed zelf. Een persoonlijk recht, zoals huur, rust niet op het goed: het is een recht tegen een bepaalde persoon
en telt als vordering op naam (art. 3:94). -/
def Goed.kern : Goed → Goed
  | .beperktRecht r g => if r.soort == .zakelijk then g.kern else .vordering .opNaam
  | .aandeel g => g.kern
  | g => g

/-- Art. 3:10: een registergoed is een goed waarvan de overdracht of vestiging inschrijving vraagt. Voor onroerende zaken volgt dat uit art. 3:89 lid 1, voor een
aandeel uit art. 3:96 en voor een beperkt recht uit art. 3:98. Huur, pacht en bruikleen zijn geen beperkte rechten en dus nooit een registergoed, ook niet op grond. -/
@[artikel "3:10"]
def Goed.registergoed : Goed → Bool
  | .zaak o teboekgesteld => art3_3_onroerend o || teboekgesteld
  | .vordering _ => false
  | .beperktRecht r g => r.soort == .zakelijk && g.registergoed
  | .aandeel g => g.registergoed
  | .anderRecht inschrijving => inschrijving

/-- **Of iets een registergoed is, beslist alleen het goed waar het op rust.** Een hypotheek op een aandeel in erfpacht op grond is een registergoed omdat grond dat is. -/
theorem Goed.registergoed_kern (g : Goed) : g.registergoed = g.kern.registergoed := by
  induction g with
  | beperktRecht r _ ih => cases r <;> simp [registergoed, kern, Recht.soort, ih]
  | aandeel _ ih => simpa [registergoed, kern] using ih
  | _ => rfl

def voorbeeldGrond : Goed := .zaak { grond := true } false
def voorbeeldFiets : Goed := .zaak {} false

/-- **Onroerend en registergoed zijn niet hetzelfde**: een teboekgesteld schip is roerend en toch een registergoed; erfpacht is geen zaak, dus niet onroerend, en toch een registergoed. -/
theorem art3_10_nietOnroerend : (Goed.zaak {} true).registergoed = true ∧ art3_3_lid2_roerend {} = true ∧
    (Goed.beperktRecht .erfpacht voorbeeldGrond).registergoed = true := by decide

/-- **De erfpacht op een stuk grond gaat langs de notaris, de huur ervan niet.** Elk beperkt recht op een registergoed is er zelf een; huur, pacht en bruikleen zijn het nooit. -/
theorem art3_10_huur (r : Recht) (g : Goed) : (art3_8_beperkt r = true → (Goed.beperktRecht r g).registergoed = g.registergoed) ∧ (Goed.beperktRecht .huur g).registergoed = false ∧
    (Goed.beperktRecht .pacht g).registergoed = false ∧ (Goed.beperktRecht .bruikleen g).registergoed = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases r <;> simp [art3_8_beperkt, Goed.registergoed, Recht.soort]

/-- "Een roerende zaak, niet-registergoed, of een recht aan toonder of order": de goederen van art. 3:86, 3:99, 3:236–3:238 en 3:291. Dieren vallen eronder door art. 3:2a lid 2. -/
def Goed.roerendOfToonder : Goed → Bool
  | .zaak o teboekgesteld => art3_2a_zaakbepalingenGelden o && !art3_3_onroerend o && !teboekgesteld
  | .vordering v => v != .opNaam
  | _ => false

/-- **Een octrooi, de huur van een fiets en een aandeel in een fiets zijn geen roerende zaak en geen papier**, ook niet als het goed eronder dat wel is. -/
theorem Goed.roerendOfToonder_alleenZaakOfPapier (i : Bool) (r : Recht) (g : Goed) : (Goed.anderRecht i).roerendOfToonder = false ∧ (Goed.beperktRecht r g).roerendOfToonder = false ∧ (Goed.aandeel g).roerendOfToonder = false ∧
    voorbeeldFiets.roerendOfToonder = true := ⟨rfl, rfl, rfl, by decide⟩

/-- Art. 3:6: wanneer een recht een vermogensrecht is. Een van de drie is genoeg; overdraagbaar kan het afzonderlijk zijn of alleen tezamen met een ander recht. -/
@[artikel "3:6"]
def art3_6_vermogensrecht (afzonderlijkOverdraagbaar tezamenOverdraagbaar stoffelijkVoordeel inRuilVoorVoordeel : Bool) : Bool :=
  afzonderlijkOverdraagbaar || tezamenOverdraagbaar || stoffelijkVoordeel || inRuilVoorVoordeel

/-- Een recht dat niet kan worden overgedragen, kan toch een vermogensrecht zijn: een recht van gebruik en bewoning (art. 3:226 lid 4) geeft stoffelijk voordeel. Een recht dat alleen met een ander recht mee kan, zoals een erfdienstbaarheid, is het ook. -/
theorem art3_6_nietOverdraagbaar : art3_6_vermogensrecht false false true false = true ∧ art3_6_vermogensrecht false true false false = true ∧ art3_6_vermogensrecht false false false false = false := ⟨rfl, rfl, rfl⟩

/-! ## Bestanddelen, inboedel en vruchten (art. 3:4, 3:5 en 3:9) -/

/-- De band tussen twee zaken (art. 3:4). -/
@[artikel "3:4" 1, artikel "3:4" 2]
structure Zaakverband where
  /-- Lid 1: volgens verkeersopvatting onderdeel van de zaak. -/
  onderdeelNaarVerkeersopvatting : Bool := false
  /-- Lid 2: met de hoofdzaak verbonden. -/
  verbonden : Bool := false
  /-- Lid 2: afscheiden geeft beschadiging van betekenis aan een van de zaken. -/
  afscheidenBeschadigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:4: bestanddeel door verkeersopvatting (lid 1) of door een hechte verbinding (lid 2). -/
@[artikel "3:4" 1, artikel "3:4" 2]
def art3_4_bestanddeel (z : Zaakverband) : Bool := z.onderdeelNaarVerkeersopvatting || (z.verbonden && z.afscheidenBeschadigt)

/-- **Loszitten helpt niet**: wat volgens verkeersopvatting onderdeel is, is bestanddeel, ook als het zonder schade te verwijderen is (een motor die zo uit de auto kan). -/
theorem art3_4_los (verbonden : Bool) : art3_4_bestanddeel { onderdeelNaarVerkeersopvatting := true, verbonden := verbonden } = true := by cases verbonden <;> rfl

/-- **Vastzitten alleen is niet genoeg, schade alleen ook niet** (lid 2): een aangekoppelde aanhanger is geen bestanddeel van de auto, een ingemetselde balk wel van het huis. -/
theorem art3_4_lid2_beide : art3_4_bestanddeel { verbonden := true } = false ∧ art3_4_bestanddeel { afscheidenBeschadigt := true } = false ∧ art3_4_bestanddeel { verbonden := true, afscheidenBeschadigt := true } = true := ⟨rfl, rfl, rfl⟩

/-- Art. 3:5: inboedel: roerende zaken die dienen tot huisraad, stoffering of meubilering, en wel van een woning, zonder boekerijen en verzamelingen van kunst, wetenschap of geschiedenis. -/
@[artikel "3:5"]
def art3_5_inboedel (o : Object) (huisraadStofferingOfMeubilering vanWoning boekerijOfVerzameling : Bool) : Bool :=
  art3_3_lid2_roerend o && huisraadStofferingOfMeubilering && vanWoning && !boekerijOfVerzameling

/-- **De bank in de woonkamer is inboedel, dezelfde bank op kantoor niet.** Een kunstverzameling in de woning is het ook niet, en het huis zelf evenmin. -/
theorem art3_5_bank : art3_5_inboedel {} true true false = true ∧ art3_5_inboedel {} true false false = false ∧ art3_5_inboedel {} true true true = false ∧ art3_5_inboedel {} false true false = false ∧
    art3_5_inboedel voorbeeldWoning true true false = false := by decide

/-- Art. 3:9 lid 1–3: vruchten. -/
@[artikel "3:9" 1, artikel "3:9" 2, artikel "3:9" 3]
inductive Vruchtsoort where
  /-- Lid 1: een zaak, zoals appels. -/
  | natuurlijk
  /-- Lid 2: een recht, zoals huur of rente. -/
  | burgerlijk
  /-- Lid 3: een termijn van een lijfrente geldt als vrucht van het recht op de lijfrente. -/
  | lijfrentetermijn
  deriving DecidableEq, Repr

/-- Art. 3:9 lid 1–3: is de opbrengst een vrucht van het goed, en welke? Een natuurlijke vrucht is een zaak uit een andere zaak, een burgerlijke een recht uit een goed (een zaak of een recht). Beslissend is de verkeersopvatting; alleen bij de
termijnen van een lijfrente beslist de wet zelf. Het jong van een dier telt mee door art. 3:2a lid 2. -/
@[artikel "3:9" 1, artikel "3:9" 2, artikel "3:9" 3]
def art3_9_vrucht (opbrengst van : Goed) (volgensVerkeersopvatting : Bool) (termijnVanLijfrente : Bool := false) : Option Vruchtsoort := match opbrengst, van with
  | .zaak a _, .zaak b _ => if art3_2a_zaakbepalingenGelden a && art3_2a_zaakbepalingenGelden b && volgensVerkeersopvatting then some .natuurlijk else none
  | .zaak .., _ => none
  | _, .zaak .. => if volgensVerkeersopvatting then some .burgerlijk else none
  | _, _ => if termijnVanLijfrente then some .lijfrentetermijn else if volgensVerkeersopvatting then some .burgerlijk else none

/-- **Een kalf is een natuurlijke vrucht en de huur van een huis een burgerlijke; een zaak is nooit de vrucht van een recht.** Wat volgens verkeersopvatting geen vrucht is, is het niet, behalve de termijn van een lijfrente. -/
theorem art3_9_kalfEnHuur (b : Bool) (v : Vorderingsvorm) : art3_9_vrucht (.zaak { dier := true } false) (.zaak { dier := true } false) true = some .natuurlijk ∧
    art3_9_vrucht (.vordering .opNaam) voorbeeldGrond true = some .burgerlijk ∧ art3_9_vrucht (.vordering .opNaam) (.vordering v) true = some .burgerlijk ∧ art3_9_vrucht voorbeeldFiets (.vordering v) b = none ∧
    art3_9_vrucht voorbeeldFiets voorbeeldGrond false = none ∧ art3_9_vrucht (.vordering .opNaam) voorbeeldGrond false = none ∧ art3_9_vrucht (.vordering .opNaam) (.vordering v) b true = some .lijfrentetermijn :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:9 lid 4: een natuurlijke vrucht wordt zelfstandig door afscheiding, een burgerlijke door opeisbaar te worden. Een lijfrentetermijn is een recht en volgt de burgerlijke vruchten. -/
@[artikel "3:9" 3, artikel "3:9" 4]
def Vruchtsoort.zelfstandig (v : Vruchtsoort) (afgescheiden opeisbaar : Bool) : Bool := match v with
  | .natuurlijk => afgescheiden
  | .burgerlijk | .lijfrentetermijn => opeisbaar

/-! ## Afhankelijke rechten (art. 3:7) -/

/-- Art. 3:7: een recht dat niet zonder een ander recht kan bestaan. Pand en hypotheek hangen altijd aan de vordering, een erfdienstbaarheid aan het heersende erf. Opstal is het alleen als het afhankelijk van een ander recht is
verleend (art. 5:101 lid 2, `Opstalrecht.afhankelijkVan`): dat recht staat in `afhankelijkVan`. Voor erfpacht zegt de wet zoiets niet; is het toch zo verleend, dan geldt hier hetzelfde. De andere rechten staan op zichzelf: eigendom,
appartementsrecht, vruchtgebruik, gebruik en bewoning, en huur, pacht en bruikleen. Art. 3:8 staat in `Boek5/Rechten.lean` (`art3_8_beperkt`). -/
@[artikel "3:7"]
def art3_7_afhankelijk (r : Recht) (afhankelijkVan : Option Recht := none) : Bool := match r with
  | .pand | .hypotheek | .erfdienstbaarheid => true
  | .opstal | .erfpacht => afhankelijkVan.isSome
  | .eigendom | .appartementsrecht | .vruchtgebruik | .gebruikOfBewoning | .huur | .pacht | .bruikleen => false

/-- Elk afhankelijk recht uit deze lijst is ook een beperkt recht, maar niet omgekeerd: vruchtgebruik is beperkt en staat op zichzelf. -/
theorem art3_7_ookBeperkt (r : Recht) (van : Option Recht) (h : art3_7_afhankelijk r van = true) : art3_8_beperkt r = true ∧ art3_8_beperkt .vruchtgebruik = true ∧ art3_7_afhankelijk .vruchtgebruik van = false := by
  cases r <;> simp_all [art3_7_afhankelijk, art3_8_beperkt]

/-- **Hetzelfde opstalrecht kan zelfstandig of afhankelijk zijn**: voor de schuur van een huurder hangt het aan de huur, los verleend staat het op zichzelf. Een pandrecht heeft die keuze niet. Van welke rechten opstal afhankelijk kan zijn, zoals huur en pacht maar niet bruikleen, toetst `Opstalrecht.mogelijk` (art. 5:101 lid 2). -/
theorem art3_7_opstal : art3_7_afhankelijk .opstal (some .huur) = true ∧ art3_7_afhankelijk .opstal (some .pacht) = true ∧ art3_7_afhankelijk .opstal = false ∧ art3_7_afhankelijk .pand = true ∧ art3_7_afhankelijk .huur = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Goede trouw, redelijkheid en misbruik (art. 3:11–3:15) -/

/-- Wat iemand wist of behoorde te weten (art. 3:11). -/
@[artikel "3:11"]
structure Wetenschap where
  /-- Hij kende de feiten of het recht. -/
  kende : Bool := false
  /-- Hij behoorde ze in de omstandigheden te kennen. -/
  behoordeTeKennen : Bool := false
  /-- Hij had goede reden tot twijfel. -/
  redenTotTwijfel : Bool := false
  /-- Onderzoek was onmogelijk. -/
  onderzoekOnmogelijk : Bool := false
  /-- Hij heeft de twijfel voldoende onderzocht en mocht daarna gerustgesteld zijn. -/
  twijfelWeggenomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:11: goede trouw ontbreekt bij wie het wist, bij wie het behoorde te weten, en bij wie goede reden tot twijfel had en die niet heeft weggenomen. Gekozen lezing: wie twijfelde maar voldoende onderzocht en gerustgesteld mocht zijn, behoorde
het niet te kennen. Onmogelijkheid van onderzoek "belet niet" dat de twijfelaar geldt als iemand die het behoorde te kennen: zij telt dus niet als onderzoek. Andere lezing: goede reden tot twijfel sluit goede trouw altijd uit. -/
@[artikel "3:11"]
def Wetenschap.teGoederTrouw (w : Wetenschap) : Bool := !(w.kende || w.behoordeTeKennen || (w.redenTotTwijfel && !(w.twijfelWeggenomen && !w.onderzoekOnmogelijk)))

/-- **Niet kunnen uitzoeken is geen excuus, wel uitzoeken helpt**: wie twijfelde en geen onderzoek kon doen, is niet te goeder trouw, en wie niets onderzocht ook niet. Wie na onderzoek gerustgesteld mocht zijn, is het wel. -/
theorem art3_11_onderzoekOnmogelijk (w : Wetenschap) (h : w.redenTotTwijfel = true) : { w with onderzoekOnmogelijk := true }.teGoederTrouw = false ∧ { w with twijfelWeggenomen := false }.teGoederTrouw = false ∧
    Wetenschap.teGoederTrouw { redenTotTwijfel := true, twijfelWeggenomen := true } = true := by
  simp [Wetenschap.teGoederTrouw, h]

/-- Art. 3:12: waarmee rekening wordt gehouden bij wat redelijkheid en billijkheid eisen. De weging is aan de rechter. -/
@[artikel "3:12"]
inductive RedelijkheidEnBillijkheid where
  | erkendeRechtsbeginselen
  | levendeRechtsovertuigingen
  /-- De maatschappelijke en persoonlijke belangen die bij het geval zijn betrokken. -/
  | maatschappelijkeEnPersoonlijkeBelangen
  deriving DecidableEq, Repr

/-- Art. 3:12: is bij de vaststelling met alles rekening gehouden waarmee dat moet? -/
@[artikel "3:12"]
def art3_12_volledigGewogen (gewogen : List RedelijkheidEnBillijkheid) : Bool :=
  [RedelijkheidEnBillijkheid.erkendeRechtsbeginselen, .levendeRechtsovertuigingen, .maatschappelijkeEnPersoonlijkeBelangen].all gewogen.contains

/-- **Alleen de belangen afwegen is niet genoeg**: de drie gezichtspunten moeten er alle zijn. -/
theorem art3_12_alleDrie (gewogen : List RedelijkheidEnBillijkheid) : (art3_12_volledigGewogen gewogen = true ↔ ∀ r, r ∈ gewogen) ∧ art3_12_volledigGewogen [.maatschappelijkeEnPersoonlijkeBelangen] = false := by
  refine ⟨⟨fun h r => ?_, fun h => ?_⟩, rfl⟩
  · simp [art3_12_volledigGewogen] at h
    cases r <;> simp [h]
  · simp [art3_12_volledigGewogen, h]

/-- Art. 3:13 lid 2: drie voorbeelden van misbruik van bevoegdheid; "onder meer" laat andere toe. -/
@[artikel "3:13" 2]
inductive Misbruikgrond where
  | alleenOmTeSchaden
  | anderDoelDanVerleend
  /-- Bij afweging had men in redelijkheid niet tot uitoefening kunnen komen. -/
  | onevenredig
  | anders
  deriving DecidableEq, Repr

/-- Hoe iemand zijn bevoegdheid uitoefent (art. 3:13 lid 2). -/
@[artikel "3:13" 2]
structure Uitoefening where
  /-- Er is geen ander doel dan een ander te schaden. -/
  alleenOmTeSchaden : Bool := false
  /-- Het doel is een ander dan waarvoor de bevoegdheid is verleend. -/
  anderDoelDanVerleend : Bool := false
  /-- Het belang bij de uitoefening en het belang dat wordt geschaad, zijn onevenredig. -/
  belangenOnevenredig : Bool := false
  /-- Gelet op die onevenredigheid had men naar redelijkheid niet tot de uitoefening kunnen komen. -/
  redelijkerwijsUitgesloten : Bool := false
  /-- Misbruik op een grond die lid 2 niet noemt. -/
  andereGrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:13 lid 2: de grond waarop de uitoefening misbruik is; `none`: geen misbruik. Zijn er meer gronden, dan is dit de eerste. -/
@[artikel "3:13" 2]
def Uitoefening.misbruik (u : Uitoefening) : Option Misbruikgrond :=
  if u.alleenOmTeSchaden then some .alleenOmTeSchaden else if u.anderDoelDanVerleend then some .anderDoelDanVerleend
  else if u.belangenOnevenredig && u.redelijkerwijsUitgesloten then some .onevenredig else if u.andereGrond then some .anders else none

/-- Art. 3:13 lid 1 en 3: een bevoegdheid kan niet worden ingeroepen "voor zover" zij wordt misbruikt, tenzij zij naar haar aard niet kan worden misbruikt. Is alleen een deel van de uitoefening misbruik, pas de regel dan per deel toe: voor de rest
blijft de bevoegdheid inroepbaar. -/
@[artikel "3:13" 1, artikel "3:13" 3]
def art3_13_inroepbaar (u : Uitoefening) (aardSluitMisbruikUit : Bool) : Bool := u.misbruik.isNone || aardSluitMisbruikUit

/-- **Een nadeel voor de buurman dat groter is dan het eigen voordeel, is nog geen misbruik**: men moet ook in redelijkheid niet tot de uitoefening hebben kunnen komen. Pesten, een vreemd doel en een grond buiten de lijst zijn elk genoeg. -/
theorem art3_13_onevenredig : art3_13_inroepbaar { belangenOnevenredig := true } false = true ∧ art3_13_inroepbaar { belangenOnevenredig := true, redelijkerwijsUitgesloten := true } false = false ∧
    art3_13_inroepbaar { alleenOmTeSchaden := true } false = false ∧ art3_13_inroepbaar { anderDoelDanVerleend := true } false = false ∧ art3_13_inroepbaar { andereGrond := true } false = false ∧
    (∀ u, art3_13_inroepbaar u true = true) := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => by simp [art3_13_inroepbaar]⟩

/-- Art. 3:14: mag de bevoegdheid worden uitgeoefend? Een bevoegdheid krachtens het burgerlijk recht niet in strijd met geschreven of ongeschreven regels van publiekrecht. Over andere bevoegdheden zegt het artikel niets. -/
@[artikel "3:14"]
def art3_14_magUitoefenen (krachtensBurgerlijkRecht strijdGeschrevenPubliekrecht strijdOngeschrevenPubliekrecht : Bool) : Bool :=
  !(krachtensBurgerlijkRecht && (strijdGeschrevenPubliekrecht || strijdOngeschrevenPubliekrecht))

/-- **Ook een bevoegdheid die niet kan worden misbruikt, wijkt voor het publiekrecht**: art. 3:14 kent geen uitzondering naar de aard van de bevoegdheid. Het geldt alleen voor bevoegdheden krachtens burgerlijk recht. -/
theorem art3_14_publiekrecht (u : Uitoefening) (b : Bool) : art3_13_inroepbaar u true = true ∧ art3_14_magUitoefenen true true b = false ∧ art3_14_magUitoefenen true b true = false ∧
    art3_14_magUitoefenen true false false = true ∧ art3_14_magUitoefenen false true b = true := by
  cases b <;> simp [art3_13_inroepbaar, art3_14_magUitoefenen]

/-! ## Buiten het vermogensrecht (art. 3:15, 3:15c, 3:59, 3:79 en 3:326) -/

/-- Vijf artikelen verklaren een deel van Boek 3 "van (overeenkomstige) toepassing" buiten het vermogensrecht, zoals in het familierecht. -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
inductive Schakelbepaling where
  /-- Art. 3:15: art. 3:11–3:14. -/
  | begrippen
  /-- Art. 3:15c: art. 3:15a. -/
  | elektronischeHandtekening
  /-- Art. 3:59: titel 2. -/
  | rechtshandelingen
  /-- Art. 3:79: titel 3. -/
  | volmacht
  /-- Art. 3:326: titel 11. -/
  | rechtsvorderingen
  deriving DecidableEq, Repr

/-- Welke schakel dit artikel van Boek 3 buiten het vermogensrecht brengt; `none`: geen. `letter`: "a" bij art. 3:15a. Titel 2 is art. 3:32–3:59, titel 3 art. 3:60–3:79 en titel 11 art. 3:296–3:326. -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
def Schakelbepaling.voor (nummer : Nat) (letter : String := "") : Option Schakelbepaling :=
  if 11 ≤ nummer ∧ nummer ≤ 14 then some .begrippen else if nummer = 15 ∧ letter = "a" then some .elektronischeHandtekening
  else if 32 ≤ nummer ∧ nummer ≤ 59 then some .rechtshandelingen else if 60 ≤ nummer ∧ nummer ≤ 79 then some .volmacht
  else if 296 ≤ nummer ∧ nummer ≤ 326 then some .rechtsvorderingen else none

/-- **Elke schakel begint en eindigt bij het juiste artikel**: het eerste en laatste artikel van elke titel vallen eronder, het artikel ervoor en erna niet of onder een andere. Art. 3:15 zelf heeft geen schakel, en de letter a telt alleen bij 3:15. -/
theorem Schakelbepaling.voor_grenzen : [10, 11, 14, 15, 31, 32, 59, 60, 79, 80, 295, 296, 326, 327].map (Schakelbepaling.voor ·) =
      [none, some .begrippen, some .begrippen, none, none, some .rechtshandelingen, some .rechtshandelingen, some .volmacht, some .volmacht, none, none, some .rechtsvorderingen, some .rechtsvorderingen, none] ∧
    Schakelbepaling.voor 15 "a" = some .elektronischeHandtekening ∧ Schakelbepaling.voor 15 "d" = none ∧ Schakelbepaling.voor 86 "a" = none := by decide

/-- Waar die schakels naar kijken. De tekst noemt niet steeds hetzelfde: art. 3:15 en 3:326 alleen de rechtsbetrekking of rechtsverhouding, de andere drie ook de rechtshandeling. -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
def Schakelbepaling.geldtBuitenVermogensrecht (s : Schakelbepaling) (aardRechtsbetrekkingVerzet aardRechtshandelingVerzet : Bool) : Bool := match s with
  | .begrippen | .rechtsvorderingen => !aardRechtsbetrekkingVerzet
  | .elektronischeHandtekening | .rechtshandelingen | .volmacht => !(aardRechtsbetrekkingVerzet || aardRechtshandelingVerzet)

/-- Geldt dit artikel van Boek 3 door een schakelbepaling ook buiten het vermogensrecht? -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
def geldtBuitenVermogensrecht (nummer : Nat) (letter : String) (aardRechtsbetrekkingVerzet aardRechtshandelingVerzet : Bool) : Bool :=
  (Schakelbepaling.voor nummer letter).any (·.geldtBuitenVermogensrecht aardRechtsbetrekkingVerzet aardRechtshandelingVerzet)

/-- **Verzet alleen de aard van de rechtshandeling zich, dan gelden goede trouw (3:11) en verjaring (3:310) toch, maar bedrog (3:44), volmacht (3:60) en de elektronische handtekening (3:15a) niet.** Verzet de rechtsbetrekking zich, dan geldt niets.
Het begrip registergoed (3:10) heeft geen schakel. -/
theorem art3_15_rechtshandelingOfBetrekking (b : Bool) (n : Nat) (l : String) : geldtBuitenVermogensrecht 11 "" false true = true ∧ geldtBuitenVermogensrecht 14 "" false true = true ∧ geldtBuitenVermogensrecht 310 "" false true = true ∧
    geldtBuitenVermogensrecht 44 "" false true = false ∧ geldtBuitenVermogensrecht 60 "" false true = false ∧ geldtBuitenVermogensrecht 15 "a" false true = false ∧
    geldtBuitenVermogensrecht 44 "" false false = true ∧ geldtBuitenVermogensrecht 60 "" false false = true ∧ geldtBuitenVermogensrecht 15 "a" false false = true ∧
    geldtBuitenVermogensrecht 10 "" false false = false ∧ geldtBuitenVermogensrecht n l true b = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold geldtBuitenVermogensrecht
  cases Schakelbepaling.voor n l with
  | none => rfl
  | some s => cases s <;> rfl

end Wetgeving.BurgerlijkWetboek
