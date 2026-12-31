import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.CollectieveActie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AlgemeneVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Dienstverrichters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangSchulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 6: algemene voorwaarden toetsen (art. 6:231 onder b en c en 6:232–6:247)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Wat een algemene voorwaarde is en hoe twijfel wordt uitgelegd, staat in `AlgemeneVoorwaarden.lean`. `Voorwaardengeval.vernietigbaar` zegt of de wederpartij een beding kan vernietigen: op de zwarte lijst (art. 6:236), de grijze lijst (art. 6:237), de open norm
of omdat zij de voorwaarden niet kon lezen.
-/

namespace Wetgeving.BurgerlijkWetboek


/-! ## Abonnementen (art. 6:236 onder j, p, q en s en 6:237 onder k en o) -/

/-- Wat er na de afgesproken duur met een doorlopend contract gebeurt. Termijnen in maanden. -/
@[artikel "6:236"]
inductive Vervolg where
  | eindigt
  /-- Stilzwijgende verlenging of vernieuwing voor een bepaalde duur. `opzegtermijn`: tegen het einde daarvan; `none`: opzeggen kan dan niet. -/
  | bepaaldeDuur (maanden : Nat) (opzegtermijn : Option Nat)
  /-- Stilzwijgende voortzetting voor onbepaalde duur. `opzegtermijn`: te allen tijde; `none`: dat kan niet. -/
  | onbepaaldeDuur (opzegtermijn : Option Nat)
  deriving DecidableEq, Repr

/-- Het soort abonnement. -/
@[artikel "6:236"]
inductive Abonnement where
  /-- Onder j: zaken (ook elektriciteit en warmte) of verrichtingen, zoals een sportschool. -/
  | geregeld
  /-- Onder p en q: kranten en tijdschriften. `minderDanMaandelijks`: zij verschijnen minder dan eens per maand. -/
  | krant (minderDanMaandelijks : Bool)
  /-- Onder s: een krant of tijdschrift ter kennismaking, voor beperkte duur. -/
  | proefkrant
  deriving DecidableEq, Repr

/-- Art. 6:236 onder j, p, q en s: staat dit vervolg op de zwarte lijst? -/
@[artikel "6:236"]
def Vervolg.verboden (v : Vervolg) (a : Abonnement) : Bool := match a, v with
  | _, .eindigt => false
  | .proefkrant, _ | .geregeld, .bepaaldeDuur .. => true
  | .geregeld, .onbepaaldeDuur o => !o.any (· ≤ 1)
  | .krant _, .bepaaldeDuur m o => decide (3 < m) || !o.any (· ≤ 1)
  | .krant zelden, .onbepaaldeDuur o => !o.any (· ≤ if zelden then 3 else 1)

/-- **De sportschool mag je na een jaar niet nog een jaar vasthouden; je kunt dan elke maand weg.** Een krant mag wel telkens drie maanden doorgaan, een proefabonnement nooit. -/
theorem art6_236_sportschool : (Vervolg.bepaaldeDuur 12 (some 1)).verboden .geregeld = true ∧ (Vervolg.onbepaaldeDuur (some 1)).verboden .geregeld = false ∧ (Vervolg.onbepaaldeDuur (some 2)).verboden .geregeld = true ∧ (Vervolg.bepaaldeDuur 3 (some 1)).verboden (.krant false) = false ∧
    (Vervolg.onbepaaldeDuur (some 1)).verboden .proefkrant = true := by decide

/-! ## De zwarte lijst (art. 6:236) -/

/-- Bedingen die tegenover een consument altijd onredelijk bezwarend zijn. -/
@[artikel "6:236"]
inductive ZwartBeding where
  /-- a: ontneemt geheel en onvoorwaardelijk het recht de prestatie op te eisen. -/ | a_geenRechtOpPrestatie
  /-- b: beperkt de ontbinding van afdeling 5 van titel 5. -/ | b_ontbinding
  /-- c: beperkt de opschorting door de consument, of verruimt die van de gebruiker. -/ | c_opschorting
  /-- d: de gebruiker beoordeelt zelf of hij tekortschoot, of de consument moet eerst een derde aanspreken. -/ | d_eigenRechter
  /-- e: toestemming bij voorbaat om zijn plichten op een ander te laten overgaan (titel 2, afdeling 3). -/
  | e_overname (magAltijdOntbinden gebruikerBlijftAansprakelijk metOnderneming : Bool)
  /-- f: beperkt verweren tegen een derde die de rechten van de gebruiker krijgt. -/ | f_verweerTegenDerde
  /-- g: verkort een wettelijke verjarings- of vervaltermijn tot dit aantal maanden. -/ | g_verjaring (maanden : Nat)
  /-- h: laat de consument (meer dan de wet zegt) opdraaien voor schade van een derde. -/ | h_schadeDerde
  /-- i: prijsverhoging binnen dit aantal maanden na het sluiten. -/ | i_prijsverhoging (naMaanden : Nat) (magOntbinden : Bool)
  /-- j, p, q en s: stilzwijgend doorgaan. -/ | jpqs_doorgaan (abonnement : Abonnement) (vervolg : Vervolg)
  /-- k: beperkt het bewijs of legt de bewijslast bij de consument. -/ | k_bewijs
  /-- l: wijkt nadelig af van art. 3:37. `alleenVormOfAdres`: het gaat om de vorm van zijn verklaringen of om het laatst opgegeven adres. -/ | l_verklaringen (alleenVormOfAdres : Bool)
  /-- m: een gekozen woonplaats voor wie in Nederland woont. `alsWoonplaatsOnbekend`: alleen voor als hij geen bekende woonplaats meer heeft; `notarisRegistergoed`. -/ | m_woonplaats (alsWoonplaatsOnbekend notarisRegistergoed : Bool)
  /-- n: een ander dan de bevoegde rechter beslist. `keuzetermijnMaanden`: zo lang kan de consument na een schriftelijk beroep op het beding toch voor de rechter kiezen; `none`: niet. -/ | n_arbitrage (keuzetermijnMaanden : Option Nat)
  /-- o: opzeggen moeilijker maken dan sluiten, bijvoorbeeld alleen per brief na een aankoop op internet. -/ | o_opzegwijze
  /-- r: alleen op een bepaald moment kunnen opzeggen. -/ | r_opzegmoment
  /-- t: een cadeaubon die dit aantal maanden geldig is. -/ | t_cadeaubon (maanden : Nat)
  deriving DecidableEq, Repr

/-- Art. 6:236: valt het beding onder de lijst? -/
@[artikel "6:236"]
def ZwartBeding.onredelijkBezwarend : ZwartBeding → Bool
  | .e_overname a b c => !(a || b || c)
  | .g_verjaring m => decide (m < 12)
  | .i_prijsverhoging m o => decide (m < 3) && !o
  | .jpqs_doorgaan a v => v.verboden a
  | .l_verklaringen a => !a
  | .m_woonplaats a b => !(a || b)
  | .n_arbitrage t => !t.any (1 ≤ ·)
  | .t_cadeaubon m => decide (m < 24)
  | _ => true

/-- **Een cadeaubon is minstens twee jaar geldig, klagen kan minstens een jaar, en van arbitrage kun je een maand lang afzien.** -/
theorem art6_236_termijnen : (ZwartBeding.t_cadeaubon 23).onredelijkBezwarend = true ∧ (ZwartBeding.t_cadeaubon 24).onredelijkBezwarend = false ∧ (ZwartBeding.g_verjaring 11).onredelijkBezwarend = true ∧ (ZwartBeding.g_verjaring 12).onredelijkBezwarend = false ∧
    (ZwartBeding.n_arbitrage none).onredelijkBezwarend = true ∧ (ZwartBeding.n_arbitrage (some 1)).onredelijkBezwarend = false := by decide

/-! ## De grijze lijst (art. 6:237) -/

/-- Bedingen die tegenover een consument vermoed worden onredelijk bezwarend te zijn. De gebruiker kan dat weerleggen. -/
@[artikel "6:237"]
inductive GrijsBeding where
  /-- a -/ | a_langeReactietermijn
  /-- b: beperkt zijn plichten wezenlijk ten opzichte van wat de consument mocht verwachten. -/ | b_mindereInhoud
  /-- c -/ | c_anderePrestatie (magOntbinden : Bool)
  /-- d: kan zonder goede, vermelde grond van het contract af. -/ | d_gebruikerKanWeg
  /-- e -/ | e_langeNakoming
  /-- f: bevrijdt de gebruiker of een derde van een wettelijke plicht tot schadevergoeding. -/ | f_exoneratie
  /-- g -/ | g_verrekening
  /-- h: verval van rechten als sanctie. `gerechtvaardigd`: het gedrag rechtvaardigt dat. -/ | h_verval (gerechtvaardigd : Bool)
  /-- i: betalen bij een beëindiging die geen gevolg is van een tekortkoming. -/ | i_afkoopsom (redelijkeVergoeding : Bool)
  /-- j -/ | j_koppelverkoop (redelijk : Bool)
  /-- k: een abonnement met een duur van dit aantal maanden. `opzegbaarNaJaar`: na een jaar te allen tijde, met ten hoogste een maand. -/ | k_langeDuur (maanden : Nat) (opzegbaarNaJaar : Bool)
  /-- l en o: de opzegtermijnen van de consument en de gebruiker, in maanden. `verlengd`: het gaat om een verlengd of voortgezet abonnement (daarvoor geldt art. 6:236 onder j, p en q). -/ | lo_opzegtermijn (consument gebruiker : Nat) (verlengd : Bool)
  /-- m: een strengere vorm dan een onderhandse akte. -/ | m_vorm
  /-- n -/ | n_volmacht (leveringRegistergoed : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:237: geldt het vermoeden? -/
@[artikel "6:237"]
def GrijsBeding.vermoeden : GrijsBeding → Bool
  | .c_anderePrestatie b | .h_verval b | .i_afkoopsom b | .j_koppelverkoop b | .n_volmacht b => !b
  | .k_langeDuur m o => decide (12 < m) && !o
  | .lo_opzegtermijn c g v => decide (g < c) || (decide (1 < c) && !v)
  | _ => true

/-- **"Wij zijn nergens voor aansprakelijk" is verdacht maar niet altijd ongeldig**: de ondernemer mag uitleggen waarom het redelijk is. Een contract van twee jaar ook, tenzij je na een jaar weg kunt. -/
theorem art6_237_exoneratie : GrijsBeding.f_exoneratie.vermoeden = true ∧ (GrijsBeding.k_langeDuur 24 false).vermoeden = true ∧ (GrijsBeding.k_langeDuur 24 true).vermoeden = false ∧ (GrijsBeding.k_langeDuur 12 false).vermoeden = false ∧
    (GrijsBeding.lo_opzegtermijn 1 1 false).vermoeden = false ∧ (GrijsBeding.lo_opzegtermijn 2 2 false).vermoeden = true := by decide

/-! ## Kon de wederpartij de voorwaarden lezen? (art. 6:234) -/

/-- Hoe de voorwaarden zijn aangeboden (art. 6:234 lid 1–3). -/
@[artikel "6:234" 1, artikel "6:234" 2, artikel "6:234" 3]
inductive Voorwaardenaanbod where
  /-- Lid 1: voor of bij het sluiten ter hand gesteld. -/
  | terHand
  /-- Lid 1: op een wijze van art. 6:230c, door een dienstverrichter. -/
  | volgensDienstenregels (wijze : Verstrekkingswijze)
  /-- Lid 2: elektronisch, op te slaan en later toegankelijk. `elektronischContract`: het contract kwam langs elektronische weg tot stand; anders is uitdrukkelijke instemming nodig (lid 3). -/
  | elektronisch (opTeSlaanEnToegankelijk elektronischContract uitdrukkelijkIngestemd : Bool)
  /-- Lid 1 en 2: geven kon redelijkerwijs niet; vooraf is gezegd waar zij te lezen zijn en dat zij op verzoek worden toegezonden. -/
  | verwezen (gevenOnmogelijk plaatsEnToezendingGemeld : Bool)
  | niets
  deriving DecidableEq, Repr

/-- Art. 6:234: is een redelijke mogelijkheid geboden om van de voorwaarden kennis te nemen? -/
@[artikel "6:234" 1, artikel "6:234" 2, artikel "6:234" 3, artikel "6:233"]
def Voorwaardenaanbod.redelijkeMogelijkheid : Voorwaardenaanbod → Bool
  | .terHand => true
  | .volgensDienstenregels w => w.voldoet
  | .elektronisch o e i => o && (e || i)
  | .verwezen o g => o && g
  | .niets => false

/-- Een verzoek om toezending (art. 6:234 lid 1 en 2, slot). -/
@[artikel "6:234" 1, artikel "6:234" 2]
structure Toezendverzoek where
  onverwijldKosteloosToegezonden : Bool
  /-- Alleen lid 1: toezending kan redelijkerwijs niet van de gebruiker worden gevergd. -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Zijn de bedingen vernietigbaar omdat de voorwaarden niet te lezen waren? Ook als een verzoek om toezending is genegeerd, tenzij de voorwaarden bij het sluiten al waren gegeven. -/
@[artikel "6:233", artikel "6:234" 1, artikel "6:234" 2]
def Voorwaardenaanbod.gebrek (a : Voorwaardenaanbod) (verzoek : Option Toezendverzoek) : Bool :=
  !a.redelijkeMogelijkheid || (match a with
    | .terHand | .elektronisch .. => false
    | _ => verzoek.any fun v => !v.onverwijldKosteloosToegezonden && !v.nietTeVergen)

/-- **"Onze voorwaarden liggen ter inzage bij de rechtbank" is niet genoeg als de winkel ze gewoon had kunnen meegeven.** Een downloadlink bij een aankoop op internet wel; bij een aankoop in de winkel alleen als de klant dat goedvindt. -/
theorem art6_234_terInzage : (Voorwaardenaanbod.verwezen false true).redelijkeMogelijkheid = false ∧ (Voorwaardenaanbod.elektronisch true true false).redelijkeMogelijkheid = true ∧ (Voorwaardenaanbod.elektronisch true false false).redelijkeMogelijkheid = false ∧
    (Voorwaardenaanbod.verwezen true true).gebrek (some { onverwijldKosteloosToegezonden := false }) = true ∧ (Voorwaardenaanbod.verwezen true true).gebrek none = false := by decide

/-- **Een dienstverrichter mag kiezen**: een kapper die zijn voorwaarden zichtbaar ophangt, voldoet zowel aan art. 6:230c als aan art. 6:234. Een winkel die alleen zaken verkoopt, heeft die weg niet. -/
theorem art6_234_kapper (g : Bool) : (Voorwaardenaanbod.volgensDienstenregels (.opDePlaats g)).redelijkeMogelijkheid = (Verstrekkingswijze.opDePlaats g).voldoet ∧ Voorwaardenaanbod.niets.redelijkeMogelijkheid = false := ⟨rfl, rfl⟩

/-! ## Wie geen beroep kan doen (art. 6:231, 6:232 en 6:235) -/

/-- De wederpartij: wie de gelding van de voorwaarden aanvaardde (art. 6:231 onder c), ten tijde van het sluiten. -/
@[artikel "6:231", artikel "6:235" 1, artikel "6:235" 3]
structure Voorwaardenpartij where
  partij : Partij
  /-- Art. 6:231 onder c en 6:232: zij aanvaardde de gelding, door ondertekening of anders. Of zij de inhoud kende, doet er niet toe. -/
  aanvaard : Bool := true
  /-- Art. 6:235 lid 1 onder a: een rechtspersoon van art. 2:360 die laatstelijk haar jaarrekening openbaar maakte, of op wie laatstelijk art. 2:403 lid 1 is toegepast. -/
  publiceertJaarrekening : Bool := false
  /-- Lid 1 onder b: het aantal personen dat bij haar werkt, feitelijk of volgens het handelsregister (het hoogste telt). -/
  werkzamePersonen : Nat := 0
  /-- Lid 3: zij gebruikt zelf meermalen (nagenoeg) dezelfde voorwaarden. -/
  gebruiktZeZelf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:232: is zij gebonden, ook als de gebruiker begreep dat zij de inhoud niet kende? -/
@[artikel "6:232", artikel "6:231"]
def Voorwaardenpartij.gebonden (w : Voorwaardenpartij) (_gebruikerWistOnbekend : Bool) : Bool := w.aanvaard

/-- Art. 6:235 lid 1 en 3: kan zij een beroep doen op art. 6:233 en 6:234? -/
@[artikel "6:235" 1, artikel "6:235" 3]
def Voorwaardenpartij.beschermd (w : Voorwaardenpartij) : Bool := !w.publiceertJaarrekening && decide (w.werkzamePersonen < 50) && !w.gebruiktZeZelf

vereist Handelsregisterwet2007 art "17" lid 1 voor Voorwaardenpartij.beschermd omdat "art. 6:235 lid 1 onder b: het aantal werkzame personen; een algemene maatregel van bestuur bepaalt welke gegevens verder in het register staan"

/-- Art. 6:235 lid 2: ook wie zijn voorwaarden door een gevolmachtigde liet gebruiken, kan zich op de open norm beroepen, als de wederpartij meermalen contracten met (nagenoeg) die voorwaarden sluit. -/
@[artikel "6:235" 2]
def art6_235_lid2_beroep (doorGevolmachtigdeGebruikt wederpartijSluitMeermalen : Bool) : Bool := doorGevolmachtigdeGebruikt && wederpartijSluitMeermalen

/-- **Ongelezen tekenen bindt, en wie dat weet mag er toch op vertrouwen.** Een groot bedrijf kan daarna ook niet klagen dat het de voorwaarden nooit kreeg; een zzp'er wel. -/
theorem art6_235_groot : let zzp : Voorwaardenpartij := { partij := ⟨true, true⟩, werkzamePersonen := 1 }
    zzp.gebonden true = true ∧ zzp.beschermd = true ∧ ({ zzp with werkzamePersonen := 50 } : Voorwaardenpartij).beschermd = false ∧ ({ zzp with gebruiktZeZelf := true } : Voorwaardenpartij).beschermd = false ∧ art6_235_lid2_beroep true false = false := by decide

/-! ## Een beding vernietigen (art. 6:233 en 6:243–6:247) -/

/-- Waarom een beding onredelijk bezwarend kan zijn. -/
@[artikel "6:233", artikel "6:236", artikel "6:237"]
inductive Bedingtoets where
  /-- De open norm, gelet op aard, inhoud, totstandkoming, belangen en omstandigheden (oordeel). -/
  | openNorm (bezwarend : Bool)
  | zwart (b : ZwartBeding)
  /-- `weerlegd`: de gebruiker toont aan dat het beding hier niet onredelijk is. -/
  | grijs (b : GrijsBeding) (weerlegd : Bool)
  deriving DecidableEq, Repr

/-- De lijsten gelden alleen tegenover een consument. Tegenover een ander kan de open norm hetzelfde beding treffen: dan is die invoer. -/
@[artikel "6:233", artikel "6:236", artikel "6:237"]
def Bedingtoets.bezwarend (t : Bedingtoets) (consument : Bool) : Bool := match t with
  | .openNorm b => b
  | .zwart b => consument && b.onredelijkBezwarend
  | .grijs b w => consument && b.vermoeden && !w

/-- Waar de partijen zitten en welk contract het is (art. 6:245 en 6:247). -/
@[artikel "6:245", artikel "6:247" 1, artikel "6:247" 2, artikel "6:247" 3, artikel "6:247" 4]
structure Voorwaardenbereik where
  /-- Lid 3: de hoofdvestiging, of de vestiging die moet presteren, ligt in Nederland. -/
  gebruikerInNederland : Bool := true
  wederpartijInNederland : Bool := true
  /-- Het contract wordt door Nederlands recht beheerst. -/
  nederlandsRecht : Bool := true
  arbeidsovereenkomst : Bool := false
  cao : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:245 en 6:247: geldt de afdeling? Tussen bedrijven als beide hier zitten, wat zij ook als recht kozen, en anders nooit. Voor een consument die hier gewoonlijk verblijft altijd; voor een andere consument beslist het gekozen recht. -/
@[artikel "6:245", artikel "6:247" 1, artikel "6:247" 2, artikel "6:247" 4]
def Voorwaardenbereik.geldt (b : Voorwaardenbereik) (wederpartijConsument : Bool) : Bool :=
  !b.arbeidsovereenkomst && !b.cao && if wederpartijConsument then b.wederpartijInNederland || b.nederlandsRecht else b.gebruikerInNederland && b.wederpartijInNederland

/-- **Duits recht kiezen helpt een Nederlandse winkel niet, en Nederlands recht kiezen helpt een Duitse zakelijke klant niet.** -/
theorem art6_247_rechtskeuze (r : Bool) : ({ nederlandsRecht := r } : Voorwaardenbereik).geldt true = true ∧ ({ nederlandsRecht := r } : Voorwaardenbereik).geldt false = true ∧ ({ wederpartijInNederland := false, nederlandsRecht := r } : Voorwaardenbereik).geldt false = false ∧
    ({ wederpartijInNederland := false, nederlandsRecht := false } : Voorwaardenbereik).geldt true = false := by cases r <;> decide

/-- **Een arbeidscontract met standaardbepalingen valt erbuiten** (art. 6:245), een contract met een zzp'er niet. -/
theorem art6_245_zzp (c : Contract) (w : Bool) (h : art7_400_opdracht c = true) : ({ arbeidsovereenkomst := art7_610_arbeidsovereenkomst c } : Voorwaardenbereik).geldt w = true ∧ ({ arbeidsovereenkomst := true } : Voorwaardenbereik).geldt w = false := by
  have ha : art7_610_arbeidsovereenkomst c = false := by
    obtain ⟨p, t⟩ := c
    cases p with
    | werk s d z => cases s <;> cases d <;> cases z <;> cases t <;> simp_all [art7_400_opdracht, art7_610_arbeidsovereenkomst]
    | _ => rfl
  cases w <;> simp [Voorwaardenbereik.geldt, ha]

/-- Een beding in een contract met alles wat voor vernietiging telt. -/
@[artikel "6:233", artikel "6:243"]
structure Voorwaardengeval where
  beding : Voorwaardenbeding
  wederpartij : Voorwaardenpartij
  aanbieding : Voorwaardenaanbod := .terHand
  verzoek : Option Toezendverzoek := none
  toets : Bedingtoets := .openNorm false
  bereik : Voorwaardenbereik := {}
  /-- Art. 6:243: de rechter had de gebruiker dit beding verboden (art. 6:241 lid 3 onder a). -/
  inStrijdMetVerbod : Bool := false
  /-- Art. 6:246: het contract sluit de bescherming of de buitengerechtelijke vernietiging uit. -/
  beschermingUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:246: werkt een afwijking van de afdeling? Nooit. -/
@[artikel "6:246"]
def art6_246_afwijkingWerkt (_ : Voorwaardengeval) : Bool := false

/-- Art. 6:233 en 6:243: kan de wederpartij het beding vernietigen? -/
@[artikel "6:233", artikel "6:235" 1, artikel "6:235" 3, artikel "6:243", artikel "6:246"]
def Voorwaardengeval.vernietigbaar (v : Voorwaardengeval) : Bool :=
  let consument := v.wederpartij.partij.consument
  v.bereik.geldt consument && art6_231_a_algemeneVoorwaarde v.beding && v.wederpartij.aanvaard && v.wederpartij.beschermd && !(v.beschermingUitgesloten && art6_246_afwijkingWerkt v) &&
    (v.toets.bezwarend consument || v.aanbieding.gebrek v.verzoek || v.inStrijdMetVerbod)

/-- **Dezelfde kleine letters binden een groot bedrijf en een consument niet gelijk.** Een klaagtermijn van zes maanden kan de consument vernietigen; een bedrijf met vijftig man niet, ook niet als het de voorwaarden nooit kreeg. -/
theorem art6_233_klaagtermijn : let v : Voorwaardengeval := { beding := ⟨true, false, true⟩, wederpartij := { partij := ⟨true, false⟩ }, toets := .zwart (.g_verjaring 6) }
    v.vernietigbaar = true ∧ ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 50 }, aanbieding := .niets } : Voorwaardengeval).vernietigbaar = false ∧
    ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 3 }, aanbieding := .niets } : Voorwaardengeval).vernietigbaar = true ∧ ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 3 } } : Voorwaardengeval).vernietigbaar = false := by decide

/-- **"U doet afstand van uw rechten uit afdeling 6.5.3" helpt de gebruiker niet.** -/
theorem art6_246_afstand (v : Voorwaardengeval) : ({ v with beschermingUitgesloten := true } : Voorwaardengeval).vernietigbaar = ({ v with beschermingUitgesloten := false } : Voorwaardengeval).vernietigbaar := by
  simp [Voorwaardengeval.vernietigbaar, art6_246_afwijkingWerkt]

/-- **Over een duidelijke prijs valt niet te twisten**: een kernbeding is geen algemene voorwaarde, hoe bezwarend ook. -/
theorem art6_233_kern (v : Voorwaardengeval) (h : v.beding = ⟨true, true, true⟩) : v.vernietigbaar = false := by simp [Voorwaardengeval.vernietigbaar, h, art6_231_a_algemeneVoorwaarde]

/-- Art. 6:235 lid 4: de drie jaar om te vernietigen beginnen pas de dag nadat de gebruiker een beroep op het beding deed. -/
@[artikel "6:235" 4]
def art6_235_lid4_grond (beroepOpBeding : Option Dag) : Vernietigingsgrond := .andere beroepOpBeding

/-- **Een beding dat jaren sluimerde, is nog te vernietigen als de ondernemer het voor het eerst gebruikt.** Daarna is er drie jaar tijd. -/
theorem art6_235_lid4_sluimerend (d op : Dag) : Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := art6_235_lid4_grond none, op := op } = true ∧ (art6_235_lid4_grond (some d)).laatsteDag = some (termijnEinde d 3) := by
  refine ⟨by simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Vernietigingspoging.laatsteDag_gewoon, Partijkring.volledig, Zijdigheid.medePartij, art6_235_lid4_grond, Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, isVerjaard], rfl⟩

/-- **Toestemming vooraf in de kleine letters bindt een consument niet zonder meer.** Volgens art. 6:156 kan een schuldeiser zo'n toestemming niet herroepen, maar staat zij in algemene voorwaarden, dan kan de consument haar vernietigen, tenzij hij altijd
weg kan, de oude partij aansprakelijk blijft of de hele onderneming overgaat. -/
theorem art6_236_e_metArt6_156 (d : Dag) : ({ op := d } : ToestemmingVooraf).geldt d = true ∧ (ZwartBeding.e_overname false false false).onredelijkBezwarend = true ∧ (ZwartBeding.e_overname false false true).onredelijkBezwarend = false := by
  simp [ToestemmingVooraf.geldt, ZwartBeding.onredelijkBezwarend]

/-- Beroepen die de gebruiker tegenover een consument niet op zijn voorwaarden kan bouwen (art. 6:238 lid 1). -/
@[artikel "6:238" 1]
inductive Verrassingsbeding where
  /-- a: dat het contract namens een derde is gesloten. `alleenInVoorwaarden`: dat staat nergens anders. -/
  | namensDerde (alleenInVoorwaarden : Bool)
  /-- b: een ongebruikelijke beperking van de bevoegdheid van zijn gevolmachtigde. -/
  | beperkteVolmacht (ongebruikelijk consumentKendeHaar : Bool)
  deriving DecidableEq, Repr

@[artikel "6:238" 1]
def Verrassingsbeding.beroepMogelijk (b : Verrassingsbeding) (consument : Bool) : Bool := !consument || match b with
  | .namensDerde a => !a
  | .beperkteVolmacht o k => !o || k

/-- **De verkoper zegt ja, de kleine letters zeggen dat hij dat niet mag: de consument mag op de verkoper vertrouwen.** -/
theorem art6_238_verkoper : (Verrassingsbeding.beperkteVolmacht true false).beroepMogelijk true = false ∧ (Verrassingsbeding.beperkteVolmacht true true).beroepMogelijk true = true ∧ (Verrassingsbeding.namensDerde true).beroepMogelijk true = false ∧ (Verrassingsbeding.namensDerde true).beroepMogelijk false = true := by decide

/-! ## Bij het gerechtshof Den Haag (art. 6:239–6:243) -/

/-- Art. 6:239 lid 1: een algemene maatregel van bestuur kan alleen de onderdelen a tot en met n van art. 6:237 wijzigen of beperken; o en de zwarte lijst niet. -/
@[artikel "6:239" 1]
def art6_239_lid1_wijzigbaar (artikel : Nat) (onderdeel : Char) : Bool := artikel == 237 && decide ('a' ≤ onderdeel) && decide (onderdeel ≤ 'n')

/-- Art. 6:239 lid 3: het besluit werkt niet eerder dan twee maanden na de uitgifte van het Staatsblad; het gaat meteen naar beide Kamers. Lid 2: de minister kan de organisaties van gebruikers en wederpartijen horen. -/
@[artikel "6:239" 2, artikel "6:239" 3]
def art6_239_lid3_vroegsteDag (uitgifteStaatsblad : Dag) : Dag := Kalender.maandenLater uitgifteStaatsblad 2 + 1

/-- **De regering kan de grijze lijst aanpassen, maar de zwarte alleen met een wet.** -/
theorem art6_239_grijs : art6_239_lid1_wijzigbaar 237 'n' = true ∧ art6_239_lid1_wijzigbaar 237 'o' = false ∧ art6_239_lid1_wijzigbaar 236 'a' = false ∧ art6_239_lid3_vroegsteDag (Datum.nr ⟨2026, 3, 10⟩) = Datum.nr ⟨2026, 5, 11⟩ := by decide +kernel

/-- Wie een beding in het algemeen kan aanvechten (art. 6:240). -/
@[artikel "6:240" 1, artikel "6:240" 2, artikel "6:240" 3, artikel "6:240" 4, artikel "6:240" 5, artikel "6:240" 6]
structure Verbandsactie where
  /-- Lid 3: een rechtspersoon met volledige rechtsbevoegdheid die opkomt voor ondernemers of voor eindgebruikers van niet-zakelijke goederen of diensten. -/
  belangenorganisatie : Bool := true
  /-- Lid 6: een organisatie van de Europese lijst (Richtlijn (EU) 2020/1828, art. 5 lid 1), voor mensen in haar eigen land. -/
  opEuropeseLijst : Bool := false
  /-- Lid 3 en 6: de voorwaarden zijn bestemd voor contracten met mensen voor wie zij opkomt. -/
  voorEigenAchterban : Bool := true
  /-- Lid 2: tegen de gebruiker, of tegen een organisatie van ondernemers die het gebruik bevordert. -/
  tegenGebruikerOfBevorderaar : Bool := true
  /-- Lid 5: zij heeft zelf met het beding ingestemd. -/
  steldeErMeeIn : Bool := false
  /-- Lid 4: de dag waarop de ander het verzoek om overleg kreeg, en de dag van de vordering. -/
  verzoekOntvangen : Option Dag
  vordering : Dag
  /-- Lid 4: het verzoek vermeldt de bezwaren. -/
  bezwarenVermeld : Bool := true
  /-- Lid 4: de rechter vindt een kortere wachttijd ook genoeg. -/
  korterGenoeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:240 lid 2–6: is zij ontvankelijk? Zonder verzoek om overleg nooit; zijn twee weken na de ontvangst van een verzoek met de bezwaren om, dan is er in elk geval genoeg gelegenheid geboden. Dat is dezelfde termijn als bij een collectieve actie (`Overlegverzoek.inElkGevalGenoeg`). -/
@[artikel "6:240" 2, artikel "6:240" 3, artikel "6:240" 4, artikel "6:240" 5, artikel "6:240" 6]
def Verbandsactie.ontvankelijk (a : Verbandsactie) : Bool :=
  (a.belangenorganisatie || a.opEuropeseLijst) && a.voorEigenAchterban && a.tegenGebruikerOfBevorderaar && !a.steldeErMeeIn && a.verzoekOntvangen.any fun v => a.korterGenoeg || ({ ontvangen := v, ingesteld := a.vordering, gevorderdeVermeld := a.bezwarenVermeld } : Overlegverzoek).inElkGevalGenoeg

/-- Art. 6:240 lid 1: is het beding in het algemeen onredelijk bezwarend? Ook elk beding in strijd met dwingend recht. De gunstigste uitleg van art. 6:238 lid 2 telt hier niet. -/
@[artikel "6:240" 1]
def art6_240_lid1_bezwarend (t : Bedingtoets) (bedoeldVoorConsumenten strijdMetDwingendRecht : Bool) : Bool := strijdMetDwingendRecht || t.bezwarend bedoeldVoorConsumenten

/-- **De Consumentenbond hoeft geen klant te hebben die schade leed, maar moet eerst twee weken praten**, net als bij een massaclaim (art. 3:305a lid 3). Bezorgd op maandag 2 maart 2026, dan kan zij op 17 maart naar het hof, niet al op de 16e. Een brief zonder bezwaren geeft die zekerheid niet. Anders dan bij een massaclaim gelden geen eisen aan toezicht of financiering. -/
theorem art6_240_overleg (v d : Dag) : ({ verzoekOntvangen := some v, vordering := d } : Verbandsactie).ontvankelijk = ({ verzoek := some { ontvangen := v, ingesteld := d } } : Overleg).genoeg ∧
    (let maart (dag : Nat) := Datum.nr ⟨2026, 3, dag⟩; let a : Verbandsactie := { verzoekOntvangen := some (maart 2), vordering := maart 17 }; a.ontvankelijk = true ∧ { a with vordering := maart 16 }.ontvankelijk = false ∧ { a with bezwarenVermeld := false }.ontvankelijk = false ∧ { a with vordering := maart 3, korterGenoeg := true }.ontvankelijk = true) ∧ ({ verzoekOntvangen := none, vordering := d, korterGenoeg := true } : Verbandsactie).ontvankelijk = false ∧
    ({ verzoekOntvangen := some v, vordering := d, steldeErMeeIn := true } : Verbandsactie).ontvankelijk = false := by
  refine ⟨by simp [Verbandsactie.ontvankelijk, Overleg.genoeg], by decide +kernel, by simp [Verbandsactie.ontvankelijk], by simp [Verbandsactie.ontvankelijk]⟩

/-- De rechter die over algemene voorwaarden in het algemeen beslist (art. 6:241 lid 1, 5 en 6). -/
@[artikel "6:241" 1, artikel "6:241" 5, artikel "6:241" 6]
inductive Voorwaardenrechter where
  | gerechtshofDenHaag
  | voorzieningenrechterDenHaag
  /-- De gewone rechter, in een zaak tussen gebruiker en wederpartij. -/
  | gewoneRechter
  deriving DecidableEq, Repr

/-- Art. 6:241 lid 1, 5 en 6: wie beslist? Een geschil over de tenuitvoerlegging of dwangsom gaat ook in kort geding naar het hof (lid 5). -/
@[artikel "6:241" 1, artikel "6:241" 5, artikel "6:241" 6]
def art6_241_rechter (verbandsactie kortGeding overTenuitvoerlegging : Bool) : Voorwaardenrechter :=
  if !verbandsactie then .gewoneRechter else if kortGeding && !overTenuitvoerlegging then .voorzieningenrechterDenHaag else .gerechtshofDenHaag

/-- Wat aan de uitspraak kan worden verbonden, op vordering van de eiser (art. 6:241 lid 3). -/
@[artikel "6:241" 3, artikel "6:241" 4]
inductive Voorwaardenmaatregel where
  /-- a -/ | verbodGebruikOfBevordering
  /-- b -/ | aanbevelingHerroepen
  /-- c -/ | openbaarmaking
  /-- Lid 4: aangeven hoe het bezwaar kan worden weggenomen; dat kan de rechter uit zichzelf. -/ | aanwijzingVerbetering
  deriving DecidableEq, Repr

@[artikel "6:241" 3, artikel "6:241" 4]
def Voorwaardenmaatregel.mogelijk (m : Voorwaardenmaatregel) (bezwarendVerklaard gevorderd : Bool) : Bool := bezwarendVerklaard && (gevorderd || m == .aanwijzingVerbetering)

/-- Art. 6:241 lid 3 onder c: kan de rechter de maatregel zo opleggen? Bij openbaarmaking bepaalt hij de wijze en welke partijen de kosten dragen, met dezelfde woorden als bij een collectieve actie (art. 3:305a lid 4). -/
@[artikel "6:241" 3]
def Voorwaardenmaatregel.oplegbaar (m : Voorwaardenmaatregel) (bezwarendVerklaard gevorderd : Bool) (p : Option Uitspraakpublicatie) (partijen : List String) : Bool := m.mogelijk bezwarendVerklaard gevorderd && (m != .openbaarmaking || p.any (·.volledig partijen))

/-- **De rechter kan de winkel het vonnis in de krant laten zetten, op kosten van een of meer partijen, maar niet van een buitenstaander**, en hij moet zeggen hoe. Voor een verbod is dat niet nodig. Ook hier gaat een geschil over de tenuitvoerlegging naar het hof in Den Haag, zelfs in kort geding (lid 5 en 6), zoals bij art. 3:305d lid 4. -/
theorem art6_241_openbaarmaking (k : Bool) : let partijen := ["bond", "winkel"]; let krant (wie : List String) : Option Uitspraakpublicatie := some { wijze := some "advertentie", kostenVoor := wie }; let kan (p : Option Uitspraakpublicatie) := Voorwaardenmaatregel.openbaarmaking.oplegbaar true true p partijen
    kan (krant ["winkel"]) = true ∧ kan (krant ["bond", "winkel"]) = true ∧ kan (krant ["drukker"]) = false ∧ kan (krant []) = false ∧ kan none = false ∧ Voorwaardenmaatregel.openbaarmaking.oplegbaar true false (krant ["winkel"]) partijen = false ∧ Voorwaardenmaatregel.verbodGebruikOfBevordering.oplegbaar true true none partijen = true ∧
    art6_241_rechter true k true = .gerechtshofDenHaag ∧ Collectiefgeschil.tenuitvoerlegging.hofDenHaag = true := by cases k <;> decide

/-- Hoe een belangenorganisatie zich in een zaak van een ander kan mengen (art. 6:241 lid 2). -/
@[artikel "6:241" 2]
inductive Tussenkomst where
  /-- Art. 217 Rv: voegen of tussenkomen in een lopend geding. -/ | voegingOfTussenkomst
  /-- Art. 376 Rv: als derde verzet doen tegen een uitspraak. -/ | derdenverzet
  /-- Art. 379 Rv: dat artikel is niet van toepassing. -/ | volgensArt379
  deriving DecidableEq, Repr

/-- Art. 6:241 lid 2: heeft een organisatie van art. 6:240 deze bevoegdheid? -/
@[artikel "6:241" 2]
def Tussenkomst.mogelijk (t : Tussenkomst) (organisatieArt240 : Bool) : Bool := organisatieArt240 && t != .volgensArt379

/-- **Beslist het hof over voorwaarden die ook haar leden raken, dan kan een andere belangenorganisatie zich in de zaak mengen of achteraf verzet doen.** Een losse klant kan dat op grond van dit artikel niet. -/
theorem art6_241_lid2_andereBond : Tussenkomst.voegingOfTussenkomst.mogelijk true = true ∧ Tussenkomst.derdenverzet.mogelijk true = true ∧ Tussenkomst.volgensArt379.mogelijk true = false ∧ Tussenkomst.derdenverzet.mogelijk false = false := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "1003" voor Verbandsactie omdat "art. 6:240 lid 4: de vereniging die mee is gedagvaard"
vereist WetboekVanBurgerlijkeRechtsvordering art "217" voor Tussenkomst.mogelijk omdat "art. 6:241 lid 2: voeging en tussenkomst"
vereist WetboekVanBurgerlijkeRechtsvordering art "376" voor Tussenkomst.mogelijk omdat "art. 6:241 lid 2: verzet door derden"

/-- **Het verbod werkt door in elk later contract.** Heeft het hof een beding verboden, dan kan iedere beschermde wederpartij het vernietigen, zonder te bewijzen dat het voor haar bezwarend is (art. 6:243). -/
theorem art6_243_doorwerking (v : Voorwaardengeval) (h1 : v.beding = ⟨true, false, true⟩) (h2 : v.wederpartij = { partij := ⟨false, true⟩ }) (h3 : v.bereik = {}) : ({ v with inStrijdMetVerbod := true } : Voorwaardengeval).vernietigbaar = true ∧
    Voorwaardenmaatregel.verbodGebruikOfBevordering.mogelijk true true = true ∧ Voorwaardenmaatregel.verbodGebruikOfBevordering.mogelijk true false = false ∧ art6_241_rechter true false false = .gerechtshofDenHaag ∧ art6_241_rechter true true false = .voorzieningenrechterDenHaag := by
  refine ⟨?_, by decide, by decide, rfl, rfl⟩
  simp [Voorwaardengeval.vernietigbaar, h1, h2, h3, Voorwaardenbereik.geldt, art6_231_a_algemeneVoorwaarde, Voorwaardenpartij.beschermd, art6_246_afwijkingWerkt]

/-- Art. 6:240 lid 1 naast de lijsten: **een onduidelijk beding wordt in een algemene procedure niet gered door een vriendelijke uitleg**, en strijd met dwingend recht is altijd genoeg. -/
theorem art6_240_lid1_dwingend (t : Bedingtoets) (c : Bool) : art6_240_lid1_bezwarend t c true = true ∧ art6_240_lid1_bezwarend (.zwart .b_ontbinding) true false = true ∧ art6_240_lid1_bezwarend (.zwart .b_ontbinding) false false = false := by
  simp [art6_240_lid1_bezwarend, Bedingtoets.bezwarend, ZwartBeding.onredelijkBezwarend]

/-- Art. 6:242: kan de uitspraak worden gewijzigd of opgeheven? Op vordering van een veroordeelde, wegens gewijzigde omstandigheden, en niet als het beding door de wet zelf als onredelijk bezwarend wordt aangemerkt (lid 4). Bestaat de eiser niet meer, dan met
een verzoekschrift (lid 2). -/
@[artikel "6:242" 1, artikel "6:242" 2, artikel "6:242" 3, artikel "6:242" 4]
def art6_242_wijzigen (vanVeroordeelde omstandighedenGewijzigd : Bool) (toets : Bedingtoets) : Bool := vanVeroordeelde && omstandighedenGewijzigd && match toets with
  | .zwart b => !b.onredelijkBezwarend
  | _ => true

/-- **Een verbod op een beding van de zwarte lijst is voorgoed.** Zolang de wet niet verandert, helpen nieuwe omstandigheden niet. -/
theorem art6_242_zwart (w : Bool) : art6_242_wijzigen true true (.zwart .a_geenRechtOpPrestatie) = false ∧ art6_242_wijzigen true true (.grijs .f_exoneratie w) = true := by cases w <;> decide

/-! ## Doorwerking bij de leverancier (art. 6:244) -/

/-- De verhouding tussen de gebruiker en zijn eigen leverancier (art. 6:244). -/
@[artikel "6:244" 1, artikel "6:244" 4]
structure Ketenbeding where
  /-- Hij handelt in beroep of bedrijf. -/
  leverancierInBedrijf : Bool := true
  /-- De ander sloot over deze goederen of diensten met haar afnemers contracten met algemene voorwaarden. -/
  overDezelfdeGoederen : Bool := true
  /-- Een beding daarin is vernietigd volgens deze afdeling, of getroffen door een uitspraak van art. 6:240. -/
  doorverkoopbedingGetroffen : Bool
  /-- Een beroep op het eigen beding is onredelijk, omdat het nauw samenhangt met dat beding (oordeel). -/
  nauweSamenhang : Bool
  deriving DecidableEq, Repr

/-- Art. 6:244 lid 1 en 4: kan de leverancier geen beroep doen op zijn beding? Ook bij een eerder contract over deze goederen, dus verder terug in de keten. -/
@[artikel "6:244" 1, artikel "6:244" 4]
def Ketenbeding.geblokkeerd (k : Ketenbeding) : Bool := k.leverancierInBedrijf && k.overDezelfdeGoederen && k.doorverkoopbedingGetroffen && k.nauweSamenhang

/-- Art. 6:244 lid 2 en 3: mag de gebruiker de leverancier in het geding roepen om dat vast te laten stellen? Alleen als tegen hem een vordering van art. 6:240 lid 1 loopt. Op die uitspraak is art. 6:242 van overeenkomstige toepassing. -/
@[artikel "6:244" 2, artikel "6:244" 3]
def art6_244_lid2_oproepen (vorderingArt240Loopt : Bool) : Bool := vorderingArt240Loopt

vereist WetboekVanBurgerlijkeRechtsvordering art "210" voor art6_244_lid2_oproepen omdat "art. 6:244 lid 2: vrijwaring en oproeping van derden"

/-- **De winkel zit niet klem tussen klant en fabriek.** Verliest hij zijn aansprakelijkheidsbeperking tegenover de klant, dan kan de groothandel zich niet meer op dezelfde beperking tegenover hem beroepen. -/
theorem art6_244_winkel (s : Bool) : (Ketenbeding.mk true true true s).geblokkeerd = s ∧ (Ketenbeding.mk true true false s).geblokkeerd = false ∧ art6_244_lid2_oproepen false = false := by cases s <;> decide

/-! ## Grenzen van de lijsten -/

/-- **De krant mag drie maanden doorgaan maar geen vier, en de lezer moet per maand weg kunnen; bij een kwartaalblad is drie maanden genoeg.** -/
theorem art6_236_krant : (Vervolg.bepaaldeDuur 4 (some 1)).verboden (.krant false) = true ∧ (Vervolg.bepaaldeDuur 3 (some 2)).verboden (.krant false) = true ∧ (Vervolg.bepaaldeDuur 3 none).verboden (.krant false) = true ∧
    ([1, 2, 3, 4].map fun o => (Vervolg.onbepaaldeDuur (some o)).verboden (.krant true)) = [false, false, false, true] ∧ ([1, 2].map fun o => (Vervolg.onbepaaldeDuur (some o)).verboden (.krant false)) = [false, true] := by decide

/-- **Elke uitzondering in de zwarte lijst werkt op zichzelf.** Een overname mag als de klant weg kan, de oude partij instaat of de onderneming overgaat; een prijsverhoging binnen drie maanden als de klant mag ontbinden. -/
theorem art6_236_uitzonderingen (a b c : Bool) : ((ZwartBeding.e_overname a b c).onredelijkBezwarend = true ↔ a = false ∧ b = false ∧ c = false) ∧ (ZwartBeding.i_prijsverhoging 2 a).onredelijkBezwarend = !a ∧ (ZwartBeding.i_prijsverhoging 3 a).onredelijkBezwarend = false ∧
    (ZwartBeding.l_verklaringen a).onredelijkBezwarend = !a ∧ ((ZwartBeding.m_woonplaats a b).onredelijkBezwarend = true ↔ a = false ∧ b = false) := by cases a <;> cases b <;> cases c <;> decide

/-- **Bij de grijze lijst neemt een goede reden het vermoeden weg**, en een contract van dertien maanden is al te lang als de klant na een jaar niet weg kan. -/
theorem art6_237_uitzonderingen (r : Bool) : (GrijsBeding.c_anderePrestatie r).vermoeden = !r ∧ (GrijsBeding.h_verval r).vermoeden = !r ∧ (GrijsBeding.i_afkoopsom r).vermoeden = !r ∧ (GrijsBeding.j_koppelverkoop r).vermoeden = !r ∧ (GrijsBeding.n_volmacht r).vermoeden = !r ∧
    (GrijsBeding.k_langeDuur 13 r).vermoeden = !r := by cases r <;> decide

/-- **Een beding van de grijze lijst valt alleen tegenover een consument, en alleen als de ondernemer het niet kan rechtvaardigen.** -/
theorem art6_237_toets (c w : Bool) : ((Bedingtoets.grijs .f_exoneratie w).bezwarend c = true ↔ c = true ∧ w = false) ∧ (Bedingtoets.grijs (.h_verval true) false).bezwarend true = false := by cases c <;> cases w <;> decide

/-- **Een verzoek om toezending negeren kost de gebruiker zijn beding, tenzij toezenden niet van hem te vergen was; wie toezendt, houdt het.** -/
theorem art6_234_verzoek (t n : Bool) : ((Voorwaardenaanbod.verwezen true true).gebrek (some ⟨t, n⟩) = true ↔ t = false ∧ n = false) ∧ (art6_239_lid1_wijzigbaar 237 'a' = true) := by cases t <;> cases n <;> decide

end Wetgeving.BurgerlijkWetboek
