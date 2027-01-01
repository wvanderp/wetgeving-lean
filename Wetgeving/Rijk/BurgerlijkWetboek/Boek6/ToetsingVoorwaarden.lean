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

/-- **Doorgaan zonder dat de klant kan opzeggen, is altijd verboden; gewoon eindigen nooit.** Dat geldt voor elk soort abonnement, en bij elke duur van de verlenging. -/
theorem art6_236_nietOpzegbaar (a : Abonnement) (m : Nat) : Vervolg.eindigt.verboden a = false ∧ (Vervolg.onbepaaldeDuur none).verboden a = true ∧ (Vervolg.bepaaldeDuur m none).verboden a = true := by
  cases a <;> simp [Vervolg.verboden]

/-! ## De zwarte lijst (art. 6:236) -/

/-- Wat een beding met het bewijs doet (art. 6:236 onder k). -/
@[artikel "6:236"]
inductive Bewijsbeding where
  /-- Het sluit de bevoegdheid van de consument om bewijs te leveren uit of beperkt haar. -/
  | beperktBewijslevering
  /-- Het wijzigt de bewijslast doordat het een verklaring van hem bevat over de deugdelijkheid van de prestatie. -/
  | verklaringOverDeugdelijkheid
  /-- Het wijzigt de bewijslast doordat hij moet bewijzen dat een tekortkoming aan de gebruiker kan worden toegerekend. -/
  | toerekeningBewijzen
  /-- Het wijzigt de bewijslast op een andere manier. Die noemt onder k niet; dan blijft de open norm. -/
  | andereBewijslast
  deriving DecidableEq, Repr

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
  /-- i: de gebruiker mag zijn prijs verhogen zodra er dit aantal volle maanden na het sluiten voorbij is; 0: meteen. -/ | i_prijsverhoging (vanafMaanden : Nat) (magOntbinden : Bool)
  /-- j, p, q en s: stilzwijgend doorgaan. -/ | jpqs_doorgaan (abonnement : Abonnement) (vervolg : Vervolg)
  /-- k: beperkt het leveren van bewijs, of wijzigt de bewijslast op een van de twee genoemde manieren. -/ | k_bewijs (b : Bewijsbeding)
  /-- l: wijkt nadelig af van art. 3:37. `alleenVormOfAdres`: het gaat om de vorm van zijn verklaringen of om het laatst opgegeven adres. -/ | l_verklaringen (alleenVormOfAdres : Bool)
  /-- m: een gekozen woonplaats voor wie bij het sluiten in een gemeente in Nederland woont. `alsOnbekendInGemeente`: alleen voor als hij in die gemeente geen bekende werkelijke woonplaats meer heeft; `notarisRegistergoed`: het contract gaat over een registergoed en de gekozen woonplaats is het kantoor van een notaris. -/ | m_woonplaats (alsOnbekendInGemeente notarisRegistergoed : Bool)
  /-- n: een ander dan de bevoegde rechter beslist. `keuzetermijnMaanden`: zo lang kan de consument na een schriftelijk beroep op het beding toch voor de rechter kiezen; `none`: niet. -/ | n_arbitrage (keuzetermijnMaanden : Option Nat)
  /-- o: opzeggen moeilijker maken dan sluiten, bijvoorbeeld alleen per brief na een aankoop op internet. -/ | o_opzegwijze
  /-- r: een contract "als bedoeld onder j of p respectievelijk q" alleen op een bepaald moment kunnen opzeggen. `none`: een ander contract. Leeskeuze: ook een proefabonnement valt eronder. Onder p en q gaat het om "een overeenkomst tot het geregeld afleveren van dag-, nieuws- en weekbladen en tijdschriften", en dat is ook een contract "tot het geregeld ter kennismaking afleveren" daarvan (onder s). Andere lezing: onder r noemt s niet, dus een proefabonnement valt erbuiten. -/ | r_opzegmoment (abonnement : Option Abonnement)
  /-- t: een cadeaubon die dit aantal maanden geldig is. -/ | t_cadeaubon (maanden : Nat)
  deriving DecidableEq, Repr

/-- Art. 6:236: valt het beding onder de lijst? -/
@[artikel "6:236"]
def ZwartBeding.onredelijkBezwarend : ZwartBeding → Bool
  | .e_overname a b c => !(a || b || c)
  | .g_verjaring m => decide (m < 12)
  | .i_prijsverhoging m o => decide (m < 3) && !o
  | .jpqs_doorgaan a v => v.verboden a
  | .k_bewijs b => b != .andereBewijslast
  | .l_verklaringen a => !a
  | .m_woonplaats a b => !(a || b)
  | .n_arbitrage t => !t.any (1 ≤ ·)
  | .r_opzegmoment a => a.isSome
  | .t_cadeaubon m => decide (m < 24)
  | _ => true

/-- **Een cadeaubon is minstens twee jaar geldig, een wettelijke verjarings- of vervaltermijn is niet te verkorten tot minder dan een jaar, en van arbitrage kun je een maand lang afzien.** -/
theorem art6_236_termijnen : (ZwartBeding.t_cadeaubon 23).onredelijkBezwarend = true ∧ (ZwartBeding.t_cadeaubon 24).onredelijkBezwarend = false ∧ (ZwartBeding.g_verjaring 11).onredelijkBezwarend = true ∧ (ZwartBeding.g_verjaring 12).onredelijkBezwarend = false ∧
    (ZwartBeding.n_arbitrage none).onredelijkBezwarend = true ∧ (ZwartBeding.n_arbitrage (some 1)).onredelijkBezwarend = false := by decide

/-- **"Opzeggen kan alleen op de eerste van de maand" mag niet bij een sportschool of krant, ook niet bij een proefabonnement; bij de huur van een auto staat het niet op de lijst** (onder r). -/
theorem art6_236_r_opzegmoment (z : Bool) : (ZwartBeding.r_opzegmoment (some .geregeld)).onredelijkBezwarend = true ∧ (ZwartBeding.r_opzegmoment (some (.krant z))).onredelijkBezwarend = true ∧ (ZwartBeding.r_opzegmoment (some .proefkrant)).onredelijkBezwarend = true ∧
    (ZwartBeding.r_opzegmoment none).onredelijkBezwarend = false := by cases z <;> decide

/-- **Wie zijn prijs meteen na het sluiten mag verhogen, moet de klant laten gaan; mag hij het pas na drie maanden, dan niet** (onder i). -/
theorem art6_236_i_meteen (m : Nat) : (ZwartBeding.i_prijsverhoging 0 false).onredelijkBezwarend = true ∧ ((ZwartBeding.i_prijsverhoging m false).onredelijkBezwarend = true ↔ m < 3) ∧ (ZwartBeding.i_prijsverhoging m true).onredelijkBezwarend = false := by
  simp [ZwartBeding.onredelijkBezwarend]

/-- **De lijst verbiedt niet elke verschuiving van de bewijslast** (onder k). Moet de klant bewijzen dat hij de huurfiets op tijd terugbracht, dan beslist de open norm. -/
theorem art6_236_k_bewijs (b : Bewijsbeding) : (ZwartBeding.k_bewijs b).onredelijkBezwarend = false ↔ b = .andereBewijslast := by cases b <;> decide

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
  /-- i: betalen bij een beëindiging op een andere grond dan een tekortkoming van de consument zelf; ook als juist de gebruiker tekortschoot. `redelijkeVergoeding`: alleen voor zijn verlies of gederfde winst. -/ | i_afkoopsom (redelijkeVergoeding : Bool)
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

/-- **De klant hoeft nooit langer op te zeggen dan de ondernemer zelf** (onder l), ook niet bij een verlengd abonnement. Een opzegtermijn van meer dan een maand is bij een verlengd abonnement op grond van onder o niet verdacht; daar geldt de zwarte lijst. -/
theorem art6_237_opzegtermijnen (c g : Nat) (v : Bool) (h : g < c) : (GrijsBeding.lo_opzegtermijn c g v).vermoeden = true ∧ (GrijsBeding.lo_opzegtermijn 1 0 true).vermoeden = true ∧ (GrijsBeding.lo_opzegtermijn 2 2 true).vermoeden = false ∧ (GrijsBeding.lo_opzegtermijn 2 2 false).vermoeden = true ∧
    (GrijsBeding.lo_opzegtermijn 1 1 v).vermoeden = false := by
  refine ⟨by simp [GrijsBeding.vermoeden, h], by decide, by decide, by decide, by cases v <;> decide⟩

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
  /-- Lid 1: geven kon redelijkerwijs niet; vooraf is gezegd dat zij bij hem ter inzage liggen of bij een Kamer van Koophandel of griffie zijn gedeponeerd, en dat zij op verzoek worden toegezonden. -/
  | verwezen (gevenOnmogelijk plaatsEnToezendingGemeld : Bool)
  /-- Lid 2: elektronisch geven kon redelijkerwijs niet; vooraf is gezegd waar zij elektronisch te lezen zijn, en dat zij op verzoek worden toegezonden. Ook hier geldt lid 3. -/
  | elektronischVerwezen (gevenOnmogelijk plaatsEnToezendingGemeld elektronischContract uitdrukkelijkIngestemd : Bool)
  | niets
  deriving DecidableEq, Repr

/-- Art. 6:234: is een redelijke mogelijkheid geboden om van de voorwaarden kennis te nemen? -/
@[artikel "6:234" 1, artikel "6:234" 2, artikel "6:234" 3, artikel "6:233"]
def Voorwaardenaanbod.redelijkeMogelijkheid : Voorwaardenaanbod → Bool
  | .terHand => true
  | .volgensDienstenregels w => w.voldoet
  | .elektronisch o e i => o && (e || i)
  | .verwezen o g => o && g
  | .elektronischVerwezen o g e i => o && g && (e || i)
  | .niets => false

/-- Een verzoek om toezending (art. 6:234 lid 1 en 2, slot). -/
@[artikel "6:234" 1, artikel "6:234" 2]
structure Toezendverzoek where
  onverwijldKosteloosToegezonden : Bool
  /-- Lid 1, slot: toezending kan redelijkerwijs niet van de gebruiker worden gevergd. Lid 2 kent die uitzondering niet. -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Zijn de bedingen vernietigbaar omdat de voorwaarden niet te lezen waren? Ook als een verzoek om toezending is genegeerd, tenzij de voorwaarden bij het sluiten al waren gegeven. -/
@[artikel "6:233", artikel "6:234" 1, artikel "6:234" 2]
def Voorwaardenaanbod.gebrek (a : Voorwaardenaanbod) (verzoek : Option Toezendverzoek) : Bool :=
  !a.redelijkeMogelijkheid || (match a with
    | .terHand | .elektronisch .. => false
    | .elektronischVerwezen .. => verzoek.any fun v => !v.onverwijldKosteloosToegezonden
    | _ => verzoek.any fun v => !v.onverwijldKosteloosToegezonden && !v.nietTeVergen)

/-- **"Onze voorwaarden liggen ter inzage bij de rechtbank" is niet genoeg als de winkel ze gewoon had kunnen meegeven.** Een downloadlink bij een aankoop op internet wel; bij een aankoop in de winkel alleen als de klant dat goedvindt. -/
theorem art6_234_terInzage : (Voorwaardenaanbod.verwezen false true).redelijkeMogelijkheid = false ∧ (Voorwaardenaanbod.elektronisch true true false).redelijkeMogelijkheid = true ∧ (Voorwaardenaanbod.elektronisch true false false).redelijkeMogelijkheid = false ∧
    (Voorwaardenaanbod.verwezen true true).gebrek (some { onverwijldKosteloosToegezonden := false }) = true ∧ (Voorwaardenaanbod.verwezen true true).gebrek none = false := by decide

/-- **Naar een website verwijzen in een papieren contract kan alleen als de klant dat uitdrukkelijk goedvindt** (lid 3), en wie dat doet, moet op verzoek altijd toezenden: "dat was te veel moeite" helpt alleen bij voorwaarden die ter inzage liggen (lid 1, slot). -/
theorem art6_234_website (e i t n : Bool) : (Voorwaardenaanbod.elektronischVerwezen true true e i).redelijkeMogelijkheid = (e || i) ∧ (Voorwaardenaanbod.elektronischVerwezen false true true true).redelijkeMogelijkheid = false ∧ (Voorwaardenaanbod.elektronischVerwezen true false true true).redelijkeMogelijkheid = false ∧
    (Voorwaardenaanbod.elektronischVerwezen true true true i).gebrek (some ⟨t, n⟩) = !t ∧ (Voorwaardenaanbod.elektronischVerwezen true true true i).gebrek none = false ∧ (Voorwaardenaanbod.verwezen true true).gebrek (some ⟨false, true⟩) = false := by cases e <;> cases i <;> cases t <;> cases n <;> decide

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

/-- De vernietigingsgronden van art. 6:233. -/
@[artikel "6:233", artikel "6:235" 2]
inductive Voorwaardengrond where
  /-- Onder a. -/ | onredelijkBezwarend
  /-- Onder b, uitgewerkt in art. 6:234. -/ | geenKennisneming
  deriving DecidableEq, Repr

/-- Art. 6:235 lid 2: ook een `partij` voor wie de voorwaarden door een gevolmachtigde zijn gebruikt, kan zich beroepen op art. 6:233 onder a, en niet op onder b, als de wederpartij meermalen contracten met (nagenoeg) die voorwaarden sluit. Lid 1 en 3 gelden ook voor haar: die sluiten "een partij" uit, in welke rol ook. Zij is niet de wederpartij, dus `Voorwaardengeval.vernietigbaar` gaat niet over haar. -/
@[artikel "6:235" 1, artikel "6:235" 2, artikel "6:235" 3]
def art6_235_lid2_beroep (grond : Voorwaardengrond) (partij : Voorwaardenpartij) (doorGevolmachtigdeGebruikt wederpartijSluitMeermalen : Bool) : Bool := grond == .onredelijkBezwarend && partij.beschermd && doorGevolmachtigdeGebruikt && wederpartijSluitMeermalen

/-- **Ongelezen tekenen bindt, en wie dat weet mag er toch op vertrouwen.** Een groot bedrijf kan daarna ook niet klagen dat het de voorwaarden nooit kreeg; een zzp'er wel. -/
theorem art6_235_groot : let zzp : Voorwaardenpartij := { partij := ⟨true, true⟩, werkzamePersonen := 1 }
    zzp.gebonden true = true ∧ zzp.beschermd = true ∧ ({ zzp with werkzamePersonen := 50 } : Voorwaardenpartij).beschermd = false ∧ ({ zzp with gebruiktZeZelf := true } : Voorwaardenpartij).beschermd = false := by decide

/-- **Wie zijn huis verkoopt met de voorwaarden van zijn makelaar, kan die voorwaarden zelf ook aanvechten**, als de koper vaker op die voorwaarden koopt. Dat hij ze zelf nooit te lezen kreeg, helpt hem niet: lid 2 noemt alleen onder a. Een bedrijf met vijftig man of wie zulke voorwaarden meermalen gebruikt, kan dat niet. -/
theorem art6_235_lid2_makelaar (r : Voorwaardengrond) (p : Voorwaardenpartij) (g m : Bool) : let verkoper : Voorwaardenpartij := { partij := ⟨true, false⟩ }
    art6_235_lid2_beroep .onredelijkBezwarend verkoper true true = true ∧ art6_235_lid2_beroep .onredelijkBezwarend verkoper true false = false ∧ art6_235_lid2_beroep .onredelijkBezwarend verkoper false true = false ∧ art6_235_lid2_beroep .geenKennisneming p g m = false ∧ (50 ≤ p.werkzamePersonen → art6_235_lid2_beroep r p g m = false) ∧
    (p.publiceertJaarrekening = true → art6_235_lid2_beroep r p g m = false) ∧ (p.gebruiktZeZelf = true → art6_235_lid2_beroep r p g m = false) := by
  refine ⟨by decide, by decide, by decide, rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [art6_235_lid2_beroep, Voorwaardenpartij.beschermd, Nat.not_lt.2 h]
  · simp [art6_235_lid2_beroep, Voorwaardenpartij.beschermd, h]
  · simp [art6_235_lid2_beroep, Voorwaardenpartij.beschermd, h]

/-! ## Een beding vernietigen (art. 6:233 en 6:243–6:247) -/

/-- Waarom een beding onredelijk bezwarend kan zijn. -/
@[artikel "6:233", artikel "6:236", artikel "6:237"]
inductive Bedingtoets where
  /-- De open norm, gelet op aard, inhoud, totstandkoming, belangen en omstandigheden (oordeel). -/
  | openNorm (bezwarend : Bool)
  | zwart (b : ZwartBeding)
  /-- `weerlegd`: de gebruiker toont aan dat het beding hier niet onredelijk is. -/
  | grijs (b : GrijsBeding) (weerlegd : Bool)
  /-- Een andere wet merkt het beding als onredelijk bezwarend aan, zoals art. 7:6 lid 2 bij een consumentenkoop. -/
  | andereWet
  deriving DecidableEq, Repr

/-- De lijsten gelden alleen tegenover een consument. Tegenover een ander kan de open norm hetzelfde beding treffen: dan is die invoer. -/
@[artikel "6:233", artikel "6:236", artikel "6:237"]
def Bedingtoets.bezwarend (t : Bedingtoets) (consument : Bool) : Bool := match t with
  | .openNorm b => b
  | .zwart b => consument && b.onredelijkBezwarend
  | .grijs b w => consument && b.vermoeden && !w
  | .andereWet => true

/-- De vestigingen van een partij (art. 6:247 lid 3). -/
@[artikel "6:247" 3]
structure Vestigingen where
  hoofdvestigingInNederland : Bool := true
  /-- Moet volgens het contract een andere vestiging dan de hoofdvestiging presteren? Dan of die in Nederland ligt; `none`: nee. -/
  anderePresteert : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 6:247 lid 3: is zij in Nederland gevestigd? Moet een andere vestiging presteren, dan telt alleen die. -/
@[artikel "6:247" 3]
def Vestigingen.inNederland (v : Vestigingen) : Bool := v.anderePresteert.getD v.hoofdvestigingInNederland

/-- Waar de partijen zitten en welk contract het is (art. 6:245 en 6:247). -/
@[artikel "6:245", artikel "6:247" 1, artikel "6:247" 2, artikel "6:247" 3, artikel "6:247" 4]
structure Voorwaardenbereik where
  /-- Lid 1 en 2: de gebruiker handelt in de uitoefening van een beroep of bedrijf. -/
  gebruikerInBedrijf : Bool := true
  gebruiker : Vestigingen := {}
  wederpartij : Vestigingen := {}
  /-- Lid 4: de wederpartij heeft haar gewone verblijfplaats in Nederland. Telt alleen bij een consument. -/
  verblijftInNederland : Bool := true
  /-- Het contract wordt door Nederlands recht beheerst. -/
  nederlandsRecht : Bool := true
  arbeidsovereenkomst : Bool := false
  cao : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:245 en 6:247: geldt de afdeling? Handelen beide partijen in beroep of bedrijf, dan als beide hier zijn gevestigd, wat zij ook als recht kozen, en anders nooit (lid 1 en 2). Voor een consument die hier gewoonlijk verblijft altijd (lid 4). In alle andere gevallen, zoals een vereniging die niet in bedrijf handelt, zegt het artikel niets en beslist het toepasselijke recht. -/
@[artikel "6:245", artikel "6:247" 1, artikel "6:247" 2, artikel "6:247" 4]
def Voorwaardenbereik.geldt (b : Voorwaardenbereik) (wederpartij : Partij) : Bool :=
  !b.arbeidsovereenkomst && !b.cao && if b.gebruikerInBedrijf && wederpartij.inBeroepOfBedrijf then b.gebruiker.inNederland && b.wederpartij.inNederland else wederpartij.consument && b.verblijftInNederland || b.nederlandsRecht

/-- **Duits recht kiezen helpt een Nederlandse winkel niet, en Nederlands recht kiezen helpt een Duitse zakelijke klant niet.** Een consument uit Duitsland is met Nederlands recht wel beschermd. -/
theorem art6_247_rechtskeuze (r n : Bool) : let consument : Partij := ⟨true, false⟩; let bedrijf : Partij := ⟨n, true⟩; let duits : Vestigingen := { hoofdvestigingInNederland := false }
    ({ nederlandsRecht := r } : Voorwaardenbereik).geldt consument = true ∧ ({ nederlandsRecht := r } : Voorwaardenbereik).geldt bedrijf = true ∧ ({ wederpartij := duits, nederlandsRecht := r } : Voorwaardenbereik).geldt bedrijf = false ∧ ({ gebruiker := duits, nederlandsRecht := r } : Voorwaardenbereik).geldt bedrijf = false ∧
    ({ verblijftInNederland := false, nederlandsRecht := r } : Voorwaardenbereik).geldt consument = r ∧ ({ cao := true, nederlandsRecht := r } : Voorwaardenbereik).geldt consument = false := by cases r <;> cases n <;> decide

/-- **Een hobbyclub die niet in bedrijf handelt, volgt gewoon het recht dat op het contract van toepassing is**, waar zij ook zit: lid 1 en 2 gaan alleen over twee partijen in bedrijf, en lid 4 over een natuurlijk persoon. Zo ook als de gebruiker zelf niet in bedrijf handelt en de wederpartij wel. Een consument die hier woont, houdt ook dan de bescherming van lid 4. -/
theorem art6_247_hobbyclub (g w : Vestigingen) (v r n : Bool) : ({ gebruiker := g, wederpartij := w, verblijftInNederland := v, nederlandsRecht := r } : Voorwaardenbereik).geldt ⟨false, false⟩ = r ∧
    ({ gebruikerInBedrijf := false, gebruiker := g, wederpartij := w, verblijftInNederland := v, nederlandsRecht := r } : Voorwaardenbereik).geldt ⟨n, true⟩ = r ∧
    ({ gebruikerInBedrijf := false, gebruiker := g, wederpartij := w, verblijftInNederland := v, nederlandsRecht := r } : Voorwaardenbereik).geldt ⟨true, false⟩ = (v || r) := by
  simp [Voorwaardenbereik.geldt, Partij.consument]

/-- **Moet de vestiging in Keulen presteren, dan helpt een hoofdkantoor in Utrecht niet**, en omgekeerd (lid 3). -/
theorem art6_247_lid3_keulen (h r : Bool) : let keulen : Vestigingen := { anderePresteert := some false }; let utrecht : Vestigingen := { hoofdvestigingInNederland := false, anderePresteert := some true }
    keulen.inNederland = false ∧ utrecht.inNederland = true ∧ ({ hoofdvestigingInNederland := h } : Vestigingen).inNederland = h ∧ ({ gebruiker := keulen, nederlandsRecht := r } : Voorwaardenbereik).geldt ⟨false, true⟩ = false ∧ ({ gebruiker := utrecht, nederlandsRecht := r } : Voorwaardenbereik).geldt ⟨false, true⟩ = true := by
  cases h <;> cases r <;> decide

/-- **Een arbeidscontract met standaardbepalingen valt erbuiten** (art. 6:245), een contract met een zzp'er niet. -/
theorem art6_245_zzp (c : Contract) (w : Partij) (h : art7_400_opdracht c = true) : ({ arbeidsovereenkomst := art7_610_arbeidsovereenkomst c } : Voorwaardenbereik).geldt w = true ∧ ({ arbeidsovereenkomst := true } : Voorwaardenbereik).geldt w = false := by
  have ha : art7_610_arbeidsovereenkomst c = false := by
    obtain ⟨p, t⟩ := c
    cases p with
    | werk s d z => cases s <;> cases d <;> cases z <;> cases t <;> simp_all [art7_400_opdracht, art7_610_arbeidsovereenkomst]
    | _ => rfl
  simp [Voorwaardenbereik.geldt, ha, Vestigingen.inNederland]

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

/-- Waar een contract van probeert af te wijken (art. 6:246). -/
@[artikel "6:246"]
inductive Voorwaardenafwijking where
  /-- Van dit artikel van Boek 6. -/
  | artikel (nummer : Nat)
  /-- Van een algemene maatregel van bestuur die de grijze lijst wijzigt of beperkt (art. 6:239 lid 1). -/
  | maatregelArt239
  /-- Tweede zin: de bevoegdheid om met een buitengerechtelijke verklaring te vernietigen. -/
  | buitengerechtelijkeVernietiging
  deriving DecidableEq, Repr

/-- Art. 6:246: laat dit artikel de afwijking toe? Van art. 6:231 tot en met 6:244 niet; art. 6:245 en 6:247 noemt het niet. -/
@[artikel "6:246"]
def art6_246_staatToe : Voorwaardenafwijking → Bool
  | .artikel n => !(decide (231 ≤ n) && decide (n ≤ 244))
  | .maatregelArt239 | .buitengerechtelijkeVernietiging => false

/-- **Van de hele bescherming valt niets af te dingen, ook niet van een besluit dat de grijze lijst aanpast.** Van art. 6:231 tot en met 6:247 noemt art. 6:246 alleen art. 6:245, zichzelf en art. 6:247 niet. -/
theorem art6_246_dwingend : ((List.range 17).map (231 + ·)).filter (fun n => art6_246_staatToe (.artikel n)) = [245, 246, 247] ∧ art6_246_staatToe (.artikel 230) = true ∧ art6_246_staatToe .maatregelArt239 = false ∧ art6_246_staatToe .buitengerechtelijkeVernietiging = false := by decide

/-- De regels waarop `Voorwaardengeval.vernietigbaar` steunt. Wie de bescherming wil uitsluiten, moet van een daarvan afwijken. -/
@[artikel "6:246"]
def vernietigingsregels : List Voorwaardenafwijking := [.artikel 233, .artikel 234, .artikel 235, .artikel 236, .artikel 237, .artikel 243, .buitengerechtelijkeVernietiging]

/-- Art. 6:233 en 6:243: kan de wederpartij het beding vernietigen? -/
@[artikel "6:233", artikel "6:235" 1, artikel "6:235" 3, artikel "6:243", artikel "6:246"]
def Voorwaardengeval.vernietigbaar (v : Voorwaardengeval) : Bool :=
  let consument := v.wederpartij.partij.consument
  v.bereik.geldt v.wederpartij.partij && art6_231_a_algemeneVoorwaarde v.beding && v.wederpartij.aanvaard && v.wederpartij.beschermd && !(v.beschermingUitgesloten && vernietigingsregels.any art6_246_staatToe) &&
    (v.toets.bezwarend consument || v.aanbieding.gebrek v.verzoek || v.inStrijdMetVerbod)

/-- **Dezelfde kleine letters binden een groot bedrijf en een consument niet gelijk.** Een beding dat een wettelijke verjaringstermijn tot zes maanden verkort, kan de consument vernietigen; een bedrijf met vijftig man niet, ook niet als het de voorwaarden nooit kreeg. -/
theorem art6_233_verjaringstermijn : let v : Voorwaardengeval := { beding := ⟨true, false, true⟩, wederpartij := { partij := ⟨true, false⟩ }, toets := .zwart (.g_verjaring 6) }
    v.vernietigbaar = true ∧ ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 50 }, aanbieding := .niets } : Voorwaardengeval).vernietigbaar = false ∧
    ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 3 }, aanbieding := .niets } : Voorwaardengeval).vernietigbaar = true ∧ ({ v with wederpartij := { partij := ⟨false, true⟩, werkzamePersonen := 3 } } : Voorwaardengeval).vernietigbaar = false := by decide

/-- **Vernietigen kan alleen wie de voorwaarden aanvaardde, beschermd is en onder de afdeling valt**, en alleen als het beding een algemene voorwaarde is. Wie de gelding nooit aanvaardde, is niet gebonden en heeft geen vernietiging nodig (art. 6:231 onder c en 6:232). -/
theorem art6_233_wieEnWat (v : Voorwaardengeval) (h : v.vernietigbaar = true) : v.bereik.geldt v.wederpartij.partij = true ∧ art6_231_a_algemeneVoorwaarde v.beding = true ∧ v.wederpartij.gebonden true = true ∧ v.wederpartij.beschermd = true := by
  simp only [Voorwaardengeval.vernietigbaar, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- **"U doet afstand van uw rechten uit afdeling 6.5.3" helpt de gebruiker niet.** -/
theorem art6_246_afstand (v : Voorwaardengeval) : ({ v with beschermingUitgesloten := true } : Voorwaardengeval).vernietigbaar = ({ v with beschermingUitgesloten := false } : Voorwaardengeval).vernietigbaar := by
  have h : vernietigingsregels.any art6_246_staatToe = false := by decide
  simp [Voorwaardengeval.vernietigbaar, h]

/-- **Over een duidelijke prijs valt niet te twisten**: een kernbeding is geen algemene voorwaarde, hoe bezwarend ook. -/
theorem art6_233_kern (v : Voorwaardengeval) (h : v.beding = ⟨true, true, true⟩) : v.vernietigbaar = false := by simp [Voorwaardengeval.vernietigbaar, h, art6_231_a_algemeneVoorwaarde]

/-- Art. 6:235 lid 4: de drie jaar om te vernietigen beginnen pas de dag nadat de gebruiker een beroep op het beding deed. -/
@[artikel "6:235" 4]
def art6_235_lid4_grond (beroepOpBeding : Option Dag) : Vernietigingsgrond := .andereNaBeroep beroepOpBeding

/-- **Een beding dat jaren sluimerde, is nog te vernietigen als de ondernemer het voor het eerst gebruikt.** Daarna is er drie jaar tijd. -/
theorem art6_235_lid4_sluimerend (d op : Dag) : Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := art6_235_lid4_grond none, op := op } = true ∧ (art6_235_lid4_grond (some d)).laatsteDag = some (termijnEinde d 3) := by
  refine ⟨by simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Vernietigingspoging.laatsteDag_gewoon, Partijkring.volledig, Zijdigheid.medePartij, art6_235_lid4_grond, Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, isVerjaard], rfl⟩

/-- **Toestemming vooraf in de kleine letters bindt een consument niet zonder meer.** Volgens art. 6:156 kan een schuldeiser zo'n toestemming zonder voorbehoud niet herroepen. Staat zij in algemene voorwaarden, dan kan de consument haar vernietigen, tenzij hij altijd
weg kan, de oude partij aansprakelijk blijft of de hele onderneming overgaat. -/
theorem art6_236_e_metArt6_156 (h d : Dag) (a b c : Bool) : ({ op := d, herroepenOp := some h } : ToestemmingVooraf).geldt (max d h) = true ∧
    (({ beding := ⟨true, false, true⟩, wederpartij := { partij := ⟨true, false⟩ }, toets := .zwart (.e_overname a b c) } : Voorwaardengeval).vernietigbaar = true ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by simp [ToestemmingVooraf.geldt, Nat.le_max_left], by cases a <;> cases b <;> cases c <;> decide⟩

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

/-- Art. 6:238 lid 2, eerste zin: zijn alle bedingen "duidelijk en begrijpelijk" opgesteld, zoals bij een consument moet? De wet noemt hier geen gevolg; bij twijfel over de betekenis helpt de tweede zin (`art6_238_lid2_prevaleert`). -/
@[artikel "6:238" 2]
def art6_238_lid2_opgesteld (consument : Bool) (bedingen : List Voorwaardenbeding) : Bool := !consument || bedingen.all (·.duidelijk)

/-- **Onduidelijke kleine letters mogen niet, maar zijn daarom nog niet vernietigbaar.** De plicht geldt voor elk beding tegenover een consument. Wie haar schendt, krijgt bij twijfel de uitleg tegen die voor de consument het gunstigst is; of het beding vernietigbaar is, hangt er niet van af zolang het geen kernbeding is. -/
theorem art6_238_lid2_onduidelijk (v : Voorwaardengeval) (m d : Bool) (l : List Voorwaardenbeding) (u : Nat) : (⟨m, false, false⟩ ∈ l → art6_238_lid2_opgesteld true l = false) ∧ art6_238_lid2_opgesteld false l = true ∧ art6_238_lid2_opgesteld true [⟨true, false, true⟩, ⟨true, true, true⟩] = true ∧
    ({ v with beding := ⟨true, false, d⟩ } : Voorwaardengeval).vernietigbaar = ({ v with beding := ⟨true, false, false⟩ } : Voorwaardengeval).vernietigbaar ∧ art6_238_lid2_prevaleert true ⟨true, false, false⟩ [u, u + 1] id u = true := by
  refine ⟨fun h => ?_, rfl, by decide, by cases d <;> rfl, by simp [art6_238_lid2_prevaleert, art6_231_a_algemeneVoorwaarde]⟩
  simp only [art6_238_lid2_opgesteld, Bool.not_true, Bool.false_or, List.all_eq_false]
  exact ⟨_, h, by simp⟩

/-! ## Bij het gerechtshof Den Haag (art. 6:239–6:243) -/

/-- Art. 6:239 lid 1: een algemene maatregel van bestuur kan alleen de onderdelen a tot en met n van art. 6:237 wijzigen of beperken; o en de zwarte lijst niet. -/
@[artikel "6:239" 1]
def art6_239_lid1_wijzigbaar (artikel : Nat) (onderdeel : Char) : Bool := artikel == 237 && decide ('a' ≤ onderdeel) && decide (onderdeel ≤ 'n')

/-- Van wie een organisatie de belangen behartigt bij de contracten waarover het besluit gaat (art. 6:239 lid 2). -/
@[artikel "6:239" 2]
inductive Hoororganisatie where
  /-- Van hen die bij die contracten algemene voorwaarden plegen te gebruiken. -/ | vanGebruikers
  /-- Van hen die daarbij als hun wederpartij plegen op te treden. -/ | vanWederpartijen
  | vanAnderen
  deriving DecidableEq, Repr

/-- Art. 6:239 lid 2: noemt de wet deze organisatie bij hen die de minister kan horen voordat hij een besluit voordraagt? Hij hoeft het niet. `representatief`: naar zijn oordeel. -/
@[artikel "6:239" 2]
def Hoororganisatie.kanWordenGehoord (o : Hoororganisatie) (representatief : Bool) : Bool := representatief && o != .vanAnderen

/-- De Kamers van de Staten-Generaal, aan wier voorzitter het besluit wordt gezonden (art. 6:239 lid 3). -/
@[artikel "6:239" 3]
inductive Kamervoorzitter where
  | eersteKamer | tweedeKamer
  deriving DecidableEq, Repr

/-- Art. 6:239 lid 3, eerste zin: aan welke voorzitters moet het besluit nog worden gezonden? Aan beiden, zodra het is vastgesteld. -/
@[artikel "6:239" 3]
def art6_239_lid3_nogToezenden (vastgesteld : Bool) (toegezonden : List Kamervoorzitter) : List Kamervoorzitter := if vastgesteld then [.eersteKamer, .tweedeKamer].filter (!toegezonden.contains ·) else []

/-- Art. 6:239 lid 3, tweede zin: het besluit werkt niet eerder dan nadat twee maanden zijn verstreken sinds de uitgifte van het Staatsblad. -/
@[artikel "6:239" 3]
def art6_239_lid3_vroegsteDag (uitgifteStaatsblad : Dag) : Dag := Kalender.maandenLater uitgifteStaatsblad 2 + 1

/-- **De regering kan de grijze lijst aanpassen, maar de zwarte alleen met een wet.** -/
theorem art6_239_grijs : art6_239_lid1_wijzigbaar 237 'n' = true ∧ art6_239_lid1_wijzigbaar 237 'o' = false ∧ art6_239_lid1_wijzigbaar 236 'a' = false ∧ art6_239_lid3_vroegsteDag (Datum.nr ⟨2026, 3, 10⟩) = Datum.nr ⟨2026, 5, 11⟩ := by decide +kernel

/-- **Voor een nieuwe grijze lijst kan de minister ondernemers en consumenten horen, en het besluit moet naar beide Kamers.** Zolang het niet is vastgesteld, hoeft dat niet. -/
theorem art6_239_voorbereiding (r : Bool) : Hoororganisatie.vanGebruikers.kanWordenGehoord true = true ∧ Hoororganisatie.vanWederpartijen.kanWordenGehoord true = true ∧ Hoororganisatie.vanAnderen.kanWordenGehoord r = false ∧ Hoororganisatie.vanGebruikers.kanWordenGehoord false = false ∧
    art6_239_lid3_nogToezenden true [] = [.eersteKamer, .tweedeKamer] ∧ art6_239_lid3_nogToezenden true [.tweedeKamer] = [.eersteKamer] ∧ art6_239_lid3_nogToezenden true [.tweedeKamer, .eersteKamer] = [] ∧ art6_239_lid3_nogToezenden false [] = [] := by cases r <;> decide

/-- Wie een beding in het algemeen aanvecht (art. 6:240 lid 3 en 6). -/
@[artikel "6:240" 3, artikel "6:240" 6]
inductive Voorwaardeneiser where
  /-- Lid 3: een rechtspersoon. `voorOndernemers` en `voorEindgebruikers`: zijn doel is de belangen te behartigen van wie een beroep of bedrijf uitoefent, of van eindgebruikers van goederen of diensten die niet voor een beroep of bedrijf zijn bestemd. -/
  | rechtspersoon (volledigRechtsbevoegd voorOndernemers voorEindgebruikers : Bool)
  /-- Lid 6: een organisatie of openbaar lichaam. `opEuropeseLijst`: de lijst van Richtlijn (EU) 2020/1828, art. 5 lid 1. -/
  | buitenlands (zetelBuitenNederland opEuropeseLijst : Bool)
  /-- Iemand anders, zoals een losse klant. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:240 lid 3 en 6: is dit een rechtspersoon als bedoeld in lid 3, of wordt hij daarmee gelijkgesteld? -/
@[artikel "6:240" 3, artikel "6:240" 6]
def Voorwaardeneiser.bevoegd : Voorwaardeneiser → Bool
  | .rechtspersoon v o e => v && (o || e)
  | .buitenlands z l => z && l
  | .ander => false

/-- Tegen wie de vordering is ingesteld (art. 6:240 lid 2). -/
@[artikel "6:240" 2]
inductive Voorwaardengedaagde where
  | gebruiker
  /-- Een rechtspersoon. `voorOndernemers`: zijn doel is de belangen te behartigen van wie een beroep of bedrijf uitoefent; `bevordertGebruik`: hij bevordert dat zij deze voorwaarden gebruiken. -/
  | rechtspersoon (volledigRechtsbevoegd voorOndernemers bevordertGebruik : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:240 lid 2: kan de vordering tegen hem worden ingesteld? -/
@[artikel "6:240" 2]
def Voorwaardengedaagde.aanspreekbaar : Voorwaardengedaagde → Bool
  | .gebruiker => true
  | .rechtspersoon v o b => v && o && b
  | .ander => false

/-- Een vordering om een beding in het algemeen aan te vechten (art. 6:240). -/
@[artikel "6:240" 1, artikel "6:240" 2, artikel "6:240" 3, artikel "6:240" 4, artikel "6:240" 5, artikel "6:240" 6]
structure Verbandsactie where
  eiser : Voorwaardeneiser := .rechtspersoon true false true
  /-- Lid 3 en 6: de voorwaarden worden gebruikt of zijn bestemd voor contracten met personen wier belangen zij behartigt. -/
  voorEigenAchterban : Bool := true
  /-- Lid 6: die personen hebben hun gewone verblijfplaats in het land waar zij haar zetel heeft. Telt alleen bij een eiser uit het buitenland. -/
  verblijfInZetelland : Bool := true
  gedaagde : Voorwaardengedaagde := .gebruiker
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
  a.eiser.bevoegd && a.voorEigenAchterban && (a.verblijfInZetelland || !a.eiser matches .buitenlands ..) && a.gedaagde.aanspreekbaar && !a.steldeErMeeIn && a.verzoekOntvangen.any fun v => a.korterGenoeg || ({ ontvangen := v, ingesteld := a.vordering, gevorderdeVermeld := a.bezwarenVermeld } : Overlegverzoek).inElkGevalGenoeg

/-- Art. 6:240 lid 1, eerste en tweede zin: is het beding in het algemeen onredelijk bezwarend? Het moet een algemene voorwaarde zijn (art. 6:231 onder a). Ook elk beding in strijd met een dwingende wetsbepaling wordt zo aangemerkt. -/
@[artikel "6:240" 1]
def art6_240_lid1_bezwarend (b : Voorwaardenbeding) (t : Bedingtoets) (bedoeldVoorConsumenten strijdMetDwingendRecht : Bool) : Bool := art6_231_a_algemeneVoorwaarde b && (strijdMetDwingendRecht || t.bezwarend bedoeldVoorConsumenten)

/-- Art. 6:240 lid 1, derde zin: prevaleert deze uitleg omdat zij voor de wederpartij het gunstigst is? In een zaak van art. 6:240 blijft die uitlegregel van art. 6:238 lid 2 buiten toepassing. Welke uitleg daar dan geldt, zegt de wet niet. -/
@[artikel "6:240" 1]
def art6_240_lid1_uitlegPrevaleert {α : Type} [BEq α] (verbandsactie consument : Bool) (b : Voorwaardenbeding) (uitleggen : List α) (last : α → Nat) (u : α) : Bool := !verbandsactie && art6_238_lid2_prevaleert consument b uitleggen last u

/-- **Alleen een echte belangenorganisatie kan naar het hof, en alleen tegen wie de voorwaarden gebruikt of het gebruik ervan bevordert.** Een losse klant kan dat niet. Een buitenlandse organisatie moet op de Europese lijst staan en opkomen voor mensen in haar eigen land. -/
theorem art6_240_partijen (v : Dag) (v1 o e b : Bool) : let a : Verbandsactie := { verzoekOntvangen := some v, vordering := v, korterGenoeg := true }
    { a with eiser := .rechtspersoon v1 o e }.ontvankelijk = (v1 && (o || e)) ∧ { a with eiser := .ander }.ontvankelijk = false ∧ { a with eiser := .buitenlands v1 o }.ontvankelijk = (v1 && o) ∧ { a with eiser := .buitenlands true true, verblijfInZetelland := false }.ontvankelijk = false ∧ { a with verblijfInZetelland := false }.ontvankelijk = true ∧
    { a with voorEigenAchterban := false }.ontvankelijk = false ∧ { a with gedaagde := .rechtspersoon v1 o b }.ontvankelijk = (v1 && o && b) ∧ { a with gedaagde := .ander }.ontvankelijk = false := by
  cases v1 <;> cases o <;> cases e <;> cases b <;> simp [Verbandsactie.ontvankelijk, Voorwaardeneiser.bevoegd, Voorwaardengedaagde.aanspreekbaar]

/-- **De Consumentenbond hoeft geen klant te hebben die schade leed, maar moet eerst twee weken praten**, net als bij een massaclaim (art. 3:305a lid 3). Bezorgd op maandag 2 maart 2026, dan kan zij op 17 maart naar het hof, niet al op de 16e. Een brief zonder bezwaren geeft die zekerheid niet. Anders dan bij een massaclaim gelden geen eisen aan toezicht of financiering. -/
theorem art6_240_overleg (v d : Dag) : ({ verzoekOntvangen := some v, vordering := d } : Verbandsactie).ontvankelijk = ({ verzoek := some { ontvangen := v, ingesteld := d } } : Overleg).genoeg ∧
    (let maart (dag : Nat) := Datum.nr ⟨2026, 3, dag⟩; let a : Verbandsactie := { verzoekOntvangen := some (maart 2), vordering := maart 17 }; a.ontvankelijk = true ∧ { a with vordering := maart 16 }.ontvankelijk = false ∧ { a with bezwarenVermeld := false }.ontvankelijk = false ∧ { a with vordering := maart 3, korterGenoeg := true }.ontvankelijk = true) ∧ ({ verzoekOntvangen := none, vordering := d, korterGenoeg := true } : Verbandsactie).ontvankelijk = false ∧
    ({ verzoekOntvangen := some v, vordering := d, steldeErMeeIn := true } : Verbandsactie).ontvankelijk = false := by
  refine ⟨by simp [Verbandsactie.ontvankelijk, Overleg.genoeg, Voorwaardeneiser.bevoegd, Voorwaardengedaagde.aanspreekbaar], by decide +kernel, by simp [Verbandsactie.ontvankelijk], by simp [Verbandsactie.ontvankelijk]⟩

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

/-- Art. 6:241 lid 2: heeft deze organisatie, als zij onder art. 6:240 lid 3 of 6 valt, deze bevoegdheid? -/
@[artikel "6:241" 2]
def Tussenkomst.mogelijk (t : Tussenkomst) (organisatie : Voorwaardeneiser) : Bool := organisatie.bevoegd && t != .volgensArt379

/-- **Beslist het hof over voorwaarden die ook haar leden raken, dan kan een andere belangenorganisatie zich in de zaak mengen of achteraf verzet doen.** Een losse klant kan dat op grond van dit artikel niet. -/
theorem art6_241_lid2_andereBond : let bond : Voorwaardeneiser := .rechtspersoon true false true
    Tussenkomst.voegingOfTussenkomst.mogelijk bond = true ∧ Tussenkomst.derdenverzet.mogelijk bond = true ∧ Tussenkomst.volgensArt379.mogelijk bond = false ∧ Tussenkomst.derdenverzet.mogelijk .ander = false := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "1003" voor Verbandsactie omdat "art. 6:240 lid 4: de vereniging die mee is gedagvaard"
vereist WetboekVanBurgerlijkeRechtsvordering art "217" voor Tussenkomst.mogelijk omdat "art. 6:241 lid 2: voeging en tussenkomst"
vereist WetboekVanBurgerlijkeRechtsvordering art "376" voor Tussenkomst.mogelijk omdat "art. 6:241 lid 2: verzet door derden"
vereist WetboekVanBurgerlijkeRechtsvordering art "62" voor art6_241_rechter omdat "art. 6:241 lid 6: van overeenkomstige toepassing in kort geding; betekening aan leden die niet bij naam zijn genoemd"
vereist WetboekVanBurgerlijkeRechtsvordering art "116" lid 2 voor art6_241_rechter omdat "art. 6:241 lid 6: van overeenkomstige toepassing in kort geding; de termijn van dagvaarding is dan vier weken"
vereist WetboekVanBurgerlijkeRechtsvordering art "1003" voor art6_241_rechter omdat "art. 6:241 lid 6: van overeenkomstige toepassing in kort geding; een exploot zonder de namen van de leden"
vereist WetboekVanBurgerlijkeRechtsvordering art "1005" voor art6_241_rechter omdat "art. 6:241 lid 6: van overeenkomstige toepassing in kort geding; wie cassatie kan instellen"
vereist WetboekVanBurgerlijkeRechtsvordering art "1006" voor art6_241_rechter omdat "art. 6:241 lid 6: van overeenkomstige toepassing in kort geding; proceskosten en zekerheid"

/-- **Het verbod werkt door in elk later contract.** Heeft het hof een beding verboden, dan kan iedere beschermde wederpartij voor wie de afdeling geldt het vernietigen, zonder te bewijzen dat het voor haar bezwarend is (art. 6:243). Een groot bedrijf kan dat niet, want art. 6:235 geldt ook hier. -/
theorem art6_243_doorwerking (v : Voorwaardengeval) (hv : v.inStrijdMetVerbod = true) (h1 : art6_231_a_algemeneVoorwaarde v.beding = true) (h2 : v.wederpartij.aanvaard = true) (h3 : v.bereik.geldt v.wederpartij.partij = true) : v.vernietigbaar = v.wederpartij.beschermd ∧
    Voorwaardenmaatregel.verbodGebruikOfBevordering.mogelijk true true = true ∧ Voorwaardenmaatregel.verbodGebruikOfBevordering.mogelijk true false = false ∧ art6_241_rechter true false false = .gerechtshofDenHaag ∧ art6_241_rechter true true false = .voorzieningenrechterDenHaag := by
  have h : vernietigingsregels.any art6_246_staatToe = false := by decide
  refine ⟨?_, by decide, by decide, rfl, rfl⟩
  simp [Voorwaardengeval.vernietigbaar, hv, h1, h2, h3, h]

/-- Art. 6:240 lid 1 naast de lijsten: **strijd met dwingend recht is bij een algemene voorwaarde altijd genoeg**, en de zwarte lijst telt alleen bij voorwaarden voor consumenten. Een duidelijk kernbeding is geen algemene voorwaarde en valt erbuiten. -/
theorem art6_240_lid1_dwingend (t : Bedingtoets) (c s m : Bool) : art6_240_lid1_bezwarend ⟨true, false, m⟩ t c true = true ∧ art6_240_lid1_bezwarend ⟨true, false, m⟩ (.zwart .b_ontbinding) true false = true ∧ art6_240_lid1_bezwarend ⟨true, false, m⟩ (.zwart .b_ontbinding) false false = false ∧
    art6_240_lid1_bezwarend ⟨m, true, true⟩ t c s = false := by
  simp [art6_240_lid1_bezwarend, Bedingtoets.bezwarend, ZwartBeding.onredelijkBezwarend, art6_231_a_algemeneVoorwaarde]

/-- **Een onduidelijk beding wordt bij het hof niet gered door een vriendelijke uitleg** (art. 6:240 lid 1, derde zin). In een zaak van een klant gaat de gunstigste uitleg voor; in een zaak van een belangenorganisatie geeft die regel geen enkele uitleg voorrang. -/
theorem art6_240_lid1_uitleg {α : Type} [BEq α] (c : Bool) (b : Voorwaardenbeding) (l : List α) (last : α → Nat) (u : α) (n : Nat) : art6_240_lid1_uitlegPrevaleert true c b l last u = false ∧ art6_240_lid1_uitlegPrevaleert false c b l last u = art6_238_lid2_prevaleert c b l last u ∧
    art6_240_lid1_uitlegPrevaleert false true ⟨true, false, false⟩ [n, n + 1] id n = true := by
  simp [art6_240_lid1_uitlegPrevaleert, art6_238_lid2_prevaleert, art6_231_a_algemeneVoorwaarde]

/-- Merkt de wet zelf het beding als onredelijk bezwarend aan? Dat doen de zwarte lijst (art. 6:236), art. 6:240 lid 1, tweede zin, voor strijd met een dwingende wetsbepaling, en een andere wet met dezelfde woorden, zoals art. 7:6 lid 2. De grijze lijst geeft alleen een vermoeden, en bij de open norm oordeelt de rechter. Het gaat om de wet van nu ("wordt aangemerkt"): is de dwingende bepaling vervallen, dan telt zij niet meer. Leeskeuze: al deze teksten zeggen "als onredelijk bezwarend aangemerkt", net als art. 6:242 lid 4. Andere lezing: lid 4 bedoelt alleen de zwarte lijst. -/
@[artikel "6:242" 4, artikel "6:236", artikel "6:240" 1]
def Bedingtoets.doorWetAangemerkt (t : Bedingtoets) (bedoeldVoorConsumenten strijdMetDwingendRecht : Bool) : Bool := strijdMetDwingendRecht || match t with
  | .zwart b => bedoeldVoorConsumenten && b.onredelijkBezwarend
  | .andereWet => true
  | .openNorm _ | .grijs .. => false

/-- Een verzoek om een uitspraak van art. 6:240 te wijzigen of op te heffen (art. 6:242 lid 1 en 4). Trof de uitspraak meer bedingen, beoordeel dan elk beding apart ("voor zover"). -/
@[artikel "6:242" 1, artikel "6:242" 4]
structure Uitspraakherziening where
  /-- Lid 1: van een of meer van degenen tegen wie de uitspraak is gedaan. -/
  doorVeroordeelde : Bool := true
  omstandighedenGewijzigd : Bool
  /-- Lid 1: ten gevolge van die wijziging is de uitspraak niet langer gerechtvaardigd (oordeel). -/
  daardoorNietMeerGerechtvaardigd : Bool
  /-- Lid 4: hoe het beding volgens de wet van nu wordt getoetst. -/
  toets : Bedingtoets
  bedoeldVoorConsumenten : Bool := true
  /-- Lid 4 met art. 6:240 lid 1: het beding is in strijd met een dwingende wetsbepaling die nu geldt. -/
  strijdMetDwingendRecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:242 lid 1 en 4: kan de rechter de uitspraak voor dit beding wijzigen of opheffen? Alleen als zij door gewijzigde omstandigheden niet langer gerechtvaardigd is, en nooit als de wet zelf het beding als onredelijk bezwarend aanmerkt. -/
@[artikel "6:242" 1, artikel "6:242" 4]
def art6_242_wijzigen (u : Uitspraakherziening) : Bool := u.doorVeroordeelde && u.omstandighedenGewijzigd && u.daardoorNietMeerGerechtvaardigd && !u.toets.doorWetAangemerkt u.bedoeldVoorConsumenten u.strijdMetDwingendRecht

/-- **Een verbod op een beding dat de wet zelf afkeurt, is voorgoed.** Dat geldt voor de zwarte lijst, voor strijd met dwingend recht en voor een beding dat een andere wet zo aanmerkt (voor de consumentenkoop: `art7_6_verbodBlijft`). Zolang de wet niet verandert, helpen nieuwe omstandigheden niet. Bij de grijze lijst en de open norm wel. -/
theorem art6_242_zwart (w c : Bool) (t : Bedingtoets) : let u (t : Bedingtoets) : Uitspraakherziening := { omstandighedenGewijzigd := true, daardoorNietMeerGerechtvaardigd := true, toets := t }
    art6_242_wijzigen (u (.zwart .a_geenRechtOpPrestatie)) = false ∧ art6_242_wijzigen (u .andereWet) = false ∧ art6_242_wijzigen { u t with strijdMetDwingendRecht := true } = false ∧ art6_242_wijzigen (u (.grijs .f_exoneratie w)) = true ∧ art6_242_wijzigen (u (.openNorm w)) = true ∧
    art6_242_wijzigen { u (.zwart .a_geenRechtOpPrestatie) with bedoeldVoorConsumenten := c } = !c := by
  cases w <;> cases c <;> simp [art6_242_wijzigen, Bedingtoets.doorWetAangemerkt, ZwartBeding.onredelijkBezwarend]

/-- **Verhuizen alleen is niet genoeg.** De omstandigheden moeten zijn veranderd, de uitspraak moet daardoor niet langer gerechtvaardigd zijn, en het verzoek moet van een veroordeelde komen. -/
theorem art6_242_nietLangerGerechtvaardigd (u : Uitspraakherziening) (h : u.toets.doorWetAangemerkt u.bedoeldVoorConsumenten u.strijdMetDwingendRecht = false) : art6_242_wijzigen u = true ↔ u.doorVeroordeelde = true ∧ u.omstandighedenGewijzigd = true ∧ u.daardoorNietMeerGerechtvaardigd = true := by
  simp [art6_242_wijzigen, h, and_assoc]

/-- **Wat de wet zelf aanmerkt, is ook in de zaak van art. 6:240 altijd onredelijk bezwarend**, zodra het een algemene voorwaarde is. -/
theorem art6_242_lid4_metArt6_240 (b : Voorwaardenbeding) (t : Bedingtoets) (c s : Bool) (hb : art6_231_a_algemeneVoorwaarde b = true) (h : t.doorWetAangemerkt c s = true) : art6_240_lid1_bezwarend b t c s = true := by
  cases t <;> simp_all [Bedingtoets.doorWetAangemerkt, art6_240_lid1_bezwarend, Bedingtoets.bezwarend]

/-- Hoe de zaak over wijziging of opheffing begint (art. 6:242 lid 1, tweede zin, en lid 2). -/
@[artikel "6:242" 1, artikel "6:242" 2]
inductive Herzieningsinleiding where
  /-- Een vordering tegen de rechtspersoon op wiens vordering de uitspraak was gedaan. -/ | vorderingTegenEiser
  | verzoekschrift
  deriving DecidableEq, Repr

/-- Art. 6:242 lid 1, tweede zin, en lid 2: hoe begint de zaak? Bestaat de rechtspersoon die de uitspraak kreeg niet meer, dan met een verzoekschrift. -/
@[artikel "6:242" 1, artikel "6:242" 2]
def art6_242_inleiding (eiserOntbonden : Bool) : Herzieningsinleiding := if eiserOntbonden then .verzoekschrift else .vorderingTegenEiser

/-- Art. 6:242 lid 2, tweede zin: is deze organisatie belanghebbende voor de oproeping in de verzoekschriftprocedure? -/
@[artikel "6:242" 2]
def art6_242_lid2_belanghebbende (eiserOntbonden : Bool) (organisatie : Voorwaardeneiser) : Bool := art6_242_inleiding eiserOntbonden == .verzoekschrift && organisatie.bevoegd

vereist WetboekVanBurgerlijkeRechtsvordering art "279" lid 1 voor art6_242_lid2_belanghebbende omdat "art. 6:242 lid 2: de rechter roept belanghebbenden op"

/-- Art. 6:242 lid 3 met art. 6:241 lid 1 en 5: welke rechter beslist? Ook over de tenuitvoerlegging het gerechtshof Den Haag. Lid 6 van art. 6:241, over kort geding, noemt art. 6:242 niet. -/
@[artikel "6:242" 3]
def art6_242_lid3_rechter (overTenuitvoerlegging : Bool) : Voorwaardenrechter := art6_241_rechter true false overTenuitvoerlegging

/-- Art. 6:242 lid 3 met art. 6:241 lid 3 onder c: wat kan aan de wijziging of opheffing worden verbonden? Alleen openbaarmaking; onder a en b en lid 4 noemt art. 6:242 niet. -/
@[artikel "6:242" 3]
def art6_242_lid3_oplegbaar (m : Voorwaardenmaatregel) (gewijzigdOfOpgeheven gevorderd : Bool) (p : Option Uitspraakpublicatie) (partijen : List String) : Bool := m == .openbaarmaking && m.oplegbaar gewijzigdOfOpgeheven gevorderd p partijen

-- Art. 6:242 lid 3 en 6:244 lid 2 verklaren art. 6:241 lid 2 van overeenkomstige toepassing.
attribute [artikel "6:242" 3, artikel "6:244" 2] Tussenkomst.mogelijk

/-- **Wie van een verbod af wil, moet terug naar het hof en naar de bond die het kreeg.** Bestaat die bond niet meer, dan begint hij met een verzoekschrift, en zijn andere bonden belanghebbende. Het hof kan de nieuwe uitspraak laten publiceren, maar geen nieuw verbod geven. -/
theorem art6_242_terugNaarHetHof (t g : Bool) (p : Option Uitspraakpublicatie) : let bond : Voorwaardeneiser := .rechtspersoon true false true; let krant : Option Uitspraakpublicatie := some { wijze := some "advertentie", kostenVoor := ["bond"] }; let partijen := ["bond", "winkel"]
    art6_242_inleiding false = .vorderingTegenEiser ∧ art6_242_inleiding true = .verzoekschrift ∧ art6_242_lid2_belanghebbende true bond = true ∧ art6_242_lid2_belanghebbende false bond = false ∧ art6_242_lid2_belanghebbende true .ander = false ∧ art6_242_lid3_rechter t = .gerechtshofDenHaag ∧
    art6_242_lid3_oplegbaar .openbaarmaking true true krant partijen = true ∧ art6_242_lid3_oplegbaar .openbaarmaking false true krant partijen = false ∧ art6_242_lid3_oplegbaar .openbaarmaking true false krant partijen = false ∧ art6_242_lid3_oplegbaar .openbaarmaking true true none partijen = false ∧
    art6_242_lid3_oplegbaar .verbodGebruikOfBevordering true g p partijen = false ∧ art6_242_lid3_oplegbaar .aanbevelingHerroepen true g p partijen = false ∧ art6_242_lid3_oplegbaar .aanwijzingVerbetering true g p partijen = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by cases t <;> rfl, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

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

/-- Art. 6:244 lid 2: mag de gebruiker de leverancier in het geding roepen om dat vast te laten stellen? Alleen als tegen hem een vordering van art. 6:240 lid 1 loopt. -/
@[artikel "6:244" 2]
def art6_244_lid2_oproepen (vorderingArt240Loopt : Bool) : Bool := vorderingArt240Loopt

vereist WetboekVanBurgerlijkeRechtsvordering art "210" voor art6_244_lid2_oproepen omdat "art. 6:244 lid 2: vrijwaring en oproeping van derden"

vereist WetboekVanBurgerlijkeRechtsvordering art "211" voor art6_244_lid2_oproepen omdat "art. 6:244 lid 2: van overeenkomstige toepassing"
vereist WetboekVanBurgerlijkeRechtsvordering art "215" voor art6_244_lid2_oproepen omdat "art. 6:244 lid 2: van overeenkomstige toepassing"

/-- Art. 6:244 lid 2 met art. 6:241 lid 3 onder c en lid 4: wat kan de rechter aan de verklaring voor recht tegen de leverancier verbinden? Alleen openbaarmaking en een aanwijzing hoe het bezwaar is weg te nemen; onder a en b van lid 3 noemt art. 6:244 niet. Ook art. 6:241 lid 2 (`Tussenkomst.mogelijk`) en lid 5 (`art6_241_rechter`) gelden. -/
@[artikel "6:244" 2]
def art6_244_lid2_oplegbaar (m : Voorwaardenmaatregel) (verklaardVoorRecht gevorderd : Bool) (p : Option Uitspraakpublicatie) (partijen : List String) : Bool :=
  (m == .openbaarmaking || m == .aanwijzingVerbetering) && m.oplegbaar verklaardVoorRecht gevorderd p partijen

/-- Art. 6:244 lid 3 met art. 6:242: kan de uitspraak tussen de gebruiker en zijn leverancier worden gewijzigd of opgeheven? `doorVeroordeelde` is hier de partij tegen wie die uitspraak is gedaan, en `toets` gaat over het beding in de algemene voorwaarden waar het beroep van de leverancier mee samenhangt. Leeskeuze: merkt de wet dat beding zelf als onredelijk bezwarend aan, dan is herziening uitgesloten (art. 6:242 lid 4). Andere lezing: lid 4 ziet op het beding van de leverancier zelf, dat als beding tussen bedrijven niet op de zwarte lijst kan staan; dan is herziening alleen uitgesloten als dat beding zelf in strijd is met dwingend recht. De eisen van art. 6:242 lid 1 gelden in beide lezingen. -/
@[artikel "6:244" 3]
def art6_244_lid3_wijzigen (u : Uitspraakherziening) : Bool := art6_242_wijzigen u

/-- **De winkel kan het vonnis tegen zijn leverancier laten publiceren, maar de leverancier geen gebruik van algemene voorwaarden laten verbieden.** Veranderen de omstandigheden, dan kan het vonnis worden herzien als het daardoor niet langer gerechtvaardigd is, behalve als de wet zelf het beding tegenover de klant afkeurt. -/
theorem art6_244_schakel (g w : Bool) : let herzien (o n : Bool) (t : Bedingtoets) := art6_244_lid3_wijzigen { omstandighedenGewijzigd := o, daardoorNietMeerGerechtvaardigd := n, toets := t }; let krant : Option Uitspraakpublicatie := some { wijze := some "advertentie", kostenVoor := ["leverancier"] }; let kan (m : Voorwaardenmaatregel) (verklaard gevorderd : Bool) := art6_244_lid2_oplegbaar m verklaard gevorderd krant ["winkel", "leverancier"]
    kan .openbaarmaking true true = true ∧ kan .openbaarmaking true false = false ∧ kan .openbaarmaking false true = false ∧ kan .aanwijzingVerbetering true g = true ∧ kan .verbodGebruikOfBevordering true g = false ∧ kan .aanbevelingHerroepen true g = false ∧
    herzien true true (.grijs .f_exoneratie w) = true ∧ herzien false true (.grijs .f_exoneratie w) = false ∧ herzien true false (.grijs .f_exoneratie w) = false ∧ herzien true true (.zwart .a_geenRechtOpPrestatie) = false := by cases g <;> cases w <;> decide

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
