import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 2: kopen van iemand die niet mocht verkopen (art. 3:86–3:88)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Art. 3:86 beschermt de koper van roerende zaken en toonderpapier, art. 3:88 die van al het andere, maar veel beperkter. `Overdracht.verkrijgt` telt de gewone overdracht (`Overdracht.geldig`) en beide beschermingen bij elkaar op en kijkt of de voorwaarde van art. 3:84 lid 4 al is vervuld.
Leeskeuze bij art. 3:96 en 3:98: voor een aandeel in een goed en voor een beperkt recht daarop beslist het onderliggende goed (`Goed.kern`), behalve bij pand op een zaak of papier, waarvoor art. 3:238 een eigen regel geeft. Andere lezing: art. 3:96 gaat alleen over de levering, zodat voor een
aandeel art. 3:88 geldt. Voor registergoederen beschermen ook de openbare
registers (art. 3:24–3:26, `OpenbareRegisters.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bescherming tegen onbevoegdheid (art. 3:86 en 3:88) -/

/-- Waarom de vervreemder onbevoegd was (art. 3:88 lid 1). -/
@[artikel "3:88" 1]
inductive OorzaakOnbevoegdheid where
  /-- Een vroegere overdracht was ongeldig, maar niet doordat de toenmalige vervreemder onbevoegd was: een gebrek in titel of levering. -/
  | gebrekInVroegereTitelOfLevering
  /-- De vroegere vervreemder was zelf onbevoegd. -/
  | vroegereVervreemderOnbevoegd
  /-- Er was geen vroegere overdracht: hij deed zich alleen voor als rechthebbende, of was failliet. -/
  | anders
  deriving DecidableEq, Repr

/-- De vraag aan de verkrijger van wie hij het goed kreeg, en zijn antwoord (art. 3:87). -/
@[artikel "3:87" 1, artikel "3:87" 2]
structure Wegwijzersvraag where
  verkregenOp : Dag
  gevraagdOp : Dag
  /-- Hij antwoordde onverwijld. -/
  onverwijld : Bool := false
  /-- Hij gaf de gegevens die nodig zijn om de vervreemder terug te vinden. -/
  nodigeGegevens : Bool := false
  /-- Hij gaf de gegevens die hij bij de verkrijging daarvoor voldoende mocht achten. -/
  destijdsVoldoende : Bool := false
  /-- Lid 2: het gaat om geld. -/
  geld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:87: schendt de verkrijger zijn plicht? Vraagt iemand binnen drie jaar na de verkrijging van wie het goed kwam, dan moet hij onverwijld de nodige gegevens geven, of die hij destijds voldoende mocht achten. Niet voor geld. De drie jaar worden geteld zoals bij art. 3:86 lid 3 (`termijnEinde`). -/
@[artikel "3:87" 1, artikel "3:87" 2]
def Wegwijzersvraag.geschonden (w : Wegwijzersvraag) : Bool := decide (w.gevraagdOp ≤ termijnEinde w.verkregenOp 3) && !(w.onverwijld && (w.nodigeGegevens || w.destijdsVoldoende)) && !w.geld

/-- De positie van de verkrijger. -/
@[artikel "3:86" 1, artikel "3:88" 1]
structure Verkrijgerspositie where
  /-- Wat hij bij de levering van de onbevoegdheid wist. -/
  wetenschap : Wetenschap := {}
  /-- Art. 3:94 lid 3: wat hij bij een stille cessie wist op het tijdstip van de mededeling aan de schuldenaar; `none`: er is nog niet (geldig) meegedeeld. -/
  bijMededeling : Option Wetenschap := none
  /-- Verkregen "om niet", dus gekregen. -/
  omNiet : Bool := false
  oorzaak : OorzaakOnbevoegdheid := .anders
  /-- Art. 3:87: hem is gevraagd van wie hij het goed kreeg. -/
  wegwijzer : Option Wegwijzersvraag := none
  deriving DecidableEq, Repr

/-- Art. 3:87 lid 1: hij kan de bescherming van art. 3:86, 3:86a en 3:86b niet inroepen. -/
@[artikel "3:87" 1]
def Verkrijgerspositie.wegwijzersplichtGeschonden (v : Verkrijgerspositie) : Bool := v.wegwijzer.any (·.geschonden)

/-- De goederen van art. 3:236 lid 1: ook een vruchtgebruik van zo'n zaak of papier, en een aandeel erin (art. 3:240). -/
@[artikel "3:236" 1, artikel "3:240"]
def Goed.pandAlsZaak : Goed → Bool
  | .beperktRecht .vruchtgebruik g | .aandeel g => g.pandAlsZaak
  | g => g.roerendOfToonder

/-- Pand op een roerende zaak, op toonder- of orderpapier of op een vruchtgebruik daarvan: daarvoor "bepaalt de wet anders" (art. 3:98), want art. 3:238 geeft eigen regels over onbevoegdheid. -/
@[artikel "3:98"]
def Goed.pandVolgensArt3_238 : Goed → Bool
  | .beperktRecht .pand g => g.pandAlsZaak
  | .aandeel g => g.pandVolgensArt3_238
  | _ => false

/-- Valt deze overdracht onder art. 3:86: een roerende zaak, niet-registergoed, of een recht aan toonder of order (of een aandeel in of beperkt recht op zo'n goed), geleverd volgens art. 3:90, 3:91 of 3:93? -/
@[artikel "3:86" 1, artikel "3:96", artikel "3:98"]
def Overdracht.valtOnderArt86 (o : Overdracht) : Bool := o.goed.kern.roerendOfToonder && !o.goed.pandVolgensArt3_238 && o.levering.alsZaakOfPapier

/-- Art. 3:86 lid 1 (met 3:87 lid 1): tegen een tegenprestatie en te goeder trouw. Titel, levering en overdraagbaarheid moeten verder kloppen: alleen de onbevoegdheid wordt gedekt. Blijft de zaak bij de vervreemder, dan werkt de levering nog niet tegen de eigenaar met het oudere recht (art. 3:90 lid 2). -/
@[artikel "3:86" 1, artikel "3:87" 1, artikel "3:90" 2]
def Overdracht.beschermd86 (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand := {}) : Bool :=
  o.valtOnderArt86 && o.inOrdeBuitenBevoegdheid s.titelVernietigd && !v.omNiet && v.wetenschap.teGoederTrouw && !v.wegwijzersplichtGeschonden && o.werktTegenOudere s

/-- Welke goede trouw voor art. 3:88 telt. Altijd die bij de levering; bij een stille cessie ook die op het tijdstip van de mededeling (art. 3:94 lid 3, laatste zin), zodat er zonder mededeling nog geen beroep op art. 3:88 is. Leeskeuze: "geldt artikel 88 lid 1 slechts, indien" voegt een eis toe aan
die van art. 3:88 zelf, net als bij stil pand (`art3_239_lid4_beschermd`). Wil de wet het tijdstip vervangen, dan zegt zij dat, zoals in art. 7:111. Andere lezing: het tijdstip van de mededeling komt in de plaats van dat van de levering. -/
@[artikel "3:88" 1, artikel "3:94" 3]
def art3_94_goedeTrouwBeslissend (l : Levering) (bijLevering : Wetenschap) (bijMededeling : Option Wetenschap) : Bool :=
  bijLevering.teGoederTrouw && (l != .authentiekeOfGeregistreerdeAkte || bijMededeling.any (·.teGoederTrouw))

/-- Art. 3:88 lid 1: registergoederen, rechten op naam en andere goederen "waarop artikel 86 niet van toepassing is". "Anders dan om niet" staat hier niet. Leeskeuze: art. 3:86 geldt ook niet voor een roerende zaak die met een akte wordt geleverd omdat zij niet in de macht van de vervreemder is
(art. 3:95); dan kan art. 3:88 gelden. Andere lezing: beslissend is alleen het soort goed. -/
@[artikel "3:88" 1]
def Overdracht.beschermd88 (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand := {}) : Bool :=
  !o.valtOnderArt86 && !o.goed.pandVolgensArt3_238 && o.inOrdeBuitenBevoegdheid s.titelVernietigd && art3_94_goedeTrouwBeslissend o.levering v.wetenschap v.bijMededeling && v.oorzaak == .gebrekInVroegereTitelOfLevering

/-- Is de verkrijger op dag `s.op` rechthebbende, bevoegd geleverd of beschermd? Bij een voorwaardelijke verbintenis hangt dat van de voorwaarde af (art. 3:84 lid 4). Niet voor pand op een zaak of papier van een onbevoegde: of dat geldig is, zegt `art3_238_beschermd`. -/
@[artikel "3:84" 1, artikel "3:84" 4, artikel "3:86" 1, artikel "3:88" 1]
def Overdracht.verkrijgt (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand := {}) : Bool := (o.geldig s.titelVernietigd || o.beschermd86 v s || o.beschermd88 v s) && o.voorwaardeLaatToe s

/-- **Derdenbescherming herstelt alleen de onbevoegdheid.** Is de koop nietig of vernietigd, is er niet goed geleverd of is het goed niet overdraagbaar, dan helpt goede trouw niet. -/
theorem art3_86_titelNodig (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand) (h : o.titel.geldig s.titelVernietigd o.handeling = false ∨ o.geleverd = false ∨ o.overdraagbaar = false) : o.verkrijgt v s = false := by
  have h' : o.inOrdeBuitenBevoegdheid s.titelVernietigd = false := by rcases h with h | h | h <;> simp [Overdracht.inOrdeBuitenBevoegdheid, h]
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, h']

/-- **Wie door bedrog verkocht en de koop vernietigt, is weer eigenaar**, ook tegenover een koper die alles goed deed; tot de vernietiging is de koper dat. -/
theorem art3_84_vernietigd : let o : Overdracht := { goed := voorbeeldFiets, titel := { geldigheid := .vernietigbaar }, levering := .bezitsverschaffing }
    o.verkrijgt {} = true ∧ o.verkrijgt {} { titelVernietigd := true } = false ∧ Overdracht.verkrijgt { o with bevoegd := false } {} = true ∧ Overdracht.verkrijgt { o with bevoegd := false } {} { titelVernietigd := true } = false := by decide

/-- **De keuken op afbetaling is pas van de koper als hij heeft betaald** (art. 3:84 lid 4, 3:91 en 3:92): tot en met de dag voor de betaling niet, vanaf die dag wel. Zonder vermoeden van een voorwaarde wordt hij meteen eigenaar. Bij een ontbindende voorwaarde is het omgekeerd. -/
theorem art3_84_keuken : let keuken (tegenbewijs : Bool) (l : Levering) : Overdracht := { goed := voorbeeldFiets, levering := l, omstandigheden := { voorwaarde := art3_92_vermoedeVoorwaarde true true tegenbewijs } }
    let ontbindend : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing, omstandigheden := { voorwaarde := some .ontbindend } }
    (keuken false .machtsverschaffing).geldig = true ∧ (keuken false .machtsverschaffing).verkrijgt {} { op := 9, voorwaardeVervuldOp := some 10 } = false ∧ (keuken false .machtsverschaffing).verkrijgt {} { op := 10, voorwaardeVervuldOp := some 10 } = true ∧
    (keuken false .machtsverschaffing).verkrijgt {} = false ∧ (keuken true .bezitsverschaffing).verkrijgt {} = true ∧ ontbindend.verkrijgt {} { op := 9, voorwaardeVervuldOp := some 10 } = true ∧ ontbindend.verkrijgt {} { op := 10, voorwaardeVervuldOp := some 10 } = false := by decide

/-- **Wie te goeder trouw een geleende fiets koopt, wordt eigenaar; wie hem cadeau krijgt niet.** -/
theorem art3_86_geleendeFiets : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } {} = true ∧
    Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } { omNiet := true } = false := by decide

/-- **Alle voorwaarden van art. 3:86 lid 1 op een rij**, bij een fiets uit handen van iemand die haar niet mocht verkopen: een tegenprestatie, goede trouw, en geen geschonden wegwijzersplicht. Waarom de verkoper onbevoegd was, maakt niet uit. -/
theorem art3_86_voorwaarden (v : Verkrijgerspositie) : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } v = true ↔ v.omNiet = false ∧ v.wetenschap.teGoederTrouw = true ∧ v.wegwijzersplichtGeschonden = false := by
  have h1 : Overdracht.valtOnderArt86 { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } = true := by decide
  have h2 : Overdracht.inOrdeBuitenBevoegdheid { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } false = true := by decide
  have h3 : Overdracht.werktTegenOudere { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } {} = true := by decide
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende, h1, h2, h3, and_assoc]

/-- **Verkoopt de lener de fiets maar houdt hij haar zelf, dan blijft zij van de uitlener**, tot zij in handen van de koper komt (art. 3:90 lid 2). Voor toonderpapier geldt hetzelfde (art. 3:93). Kocht hij van de eigenaar zelf, dan is hij wel meteen eigenaar. -/
theorem art3_90_lid2_lener : let bij (g : Goed) (l : Levering) (b : Bool) : Overdracht := { goed := g, bevoegd := b, levering := l, blijftBijVervreemder := true }
    (bij voorbeeldFiets .bezitsverschaffing false).verkrijgt {} = false ∧ (bij voorbeeldFiets .bezitsverschaffing false).verkrijgt {} { inHandenVerkrijger := true } = true ∧ (bij voorbeeldFiets .bezitsverschaffing false).verkrijgt {} { oudereStemdeIn := true } = true ∧
    (bij (.vordering .aanToonder) .papier false).verkrijgt {} = false ∧ (bij voorbeeldFiets .bezitsverschaffing true).verkrijgt {} = true ∧ (bij (.vordering .opNaam) .akteEnMededeling true).werktTegenOudere {} = true := by decide

/-- **Wie te goeder trouw tegen betaling vruchtgebruik op een geleende boot krijgt, of een aandeel daarin koopt, is beschermd als een koper van die boot** (art. 3:96 en 3:98). Een pandhouder niet: voor hem geldt art. 3:238. Voor vruchtgebruik van een vordering op naam en voor de huur van een fiets geldt art. 3:86 niet. -/
theorem art3_98_vruchtgebruikBoot : let o (g : Goed) (l : Levering) (h : Goederenhandeling := .vestiging) : Overdracht := { goed := g, handeling := h, bevoegd := false, levering := l }; let gebrek : Verkrijgerspositie := { oorzaak := .gebrekInVroegereTitelOfLevering }
    (o (.beperktRecht .vruchtgebruik voorbeeldFiets) .bezitsverschaffing).verkrijgt {} = true ∧ (o (.aandeel voorbeeldFiets) .bezitsverschaffing .overdracht).verkrijgt {} = true ∧
    (o (.beperktRecht .pand voorbeeldFiets) .bezitsverschaffing).verkrijgt gebrek = false ∧ (Goed.aandeel (.beperktRecht .pand voorbeeldFiets)).pandVolgensArt3_238 = true ∧
    (o (.beperktRecht .vruchtgebruik (.vordering .opNaam)) .akteEnMededeling).verkrijgt {} = false ∧ (o (.beperktRecht .vruchtgebruik (.vordering .opNaam)) .akteEnMededeling).verkrijgt gebrek = true ∧ (o (.beperktRecht .pand (.vordering .opNaam)) .akteEnMededeling).verkrijgt gebrek = true ∧
    (o (.beperktRecht .huur voorbeeldFiets) .akteEnMededeling .overdracht).verkrijgt {} = false ∧ (o (.beperktRecht .huur voorbeeldFiets) .akteEnMededeling .overdracht).verkrijgt gebrek = true := by decide

/-- **Bij een huis is het omgekeerd: ook een geschonken huis kan beschermd zijn, maar een koper van een oplichter niet.** Beslissend is waar de fout zat: in een vroegere koop, of in wie er verkocht. -/
theorem art3_88_huis : let o : Overdracht := { goed := voorbeeldGrond, bevoegd := false, levering := .akteEnInschrijving }
    o.verkrijgt { omNiet := true, oorzaak := .gebrekInVroegereTitelOfLevering } = true ∧ o.verkrijgt { oorzaak := .anders } = false ∧ o.verkrijgt { oorzaak := .vroegereVervreemderOnbevoegd } = false ∧
    o.verkrijgt { wetenschap := { kende := true }, oorzaak := .gebrekInVroegereTitelOfLevering } = false := by decide

/-- **De beschermingen overlappen nooit.** -/
theorem art3_88_naast86 (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand) : (o.beschermd86 v s && o.beschermd88 v s) = false := by
  cases h : o.valtOnderArt86 <;> simp [Overdracht.beschermd86, Overdracht.beschermd88, h]

/-- **Bij een cessie, een gewone akte of een notariële akte volgt nooit bescherming uit art. 3:86**, wat het goed ook is: art. 3:86 vraagt een levering volgens art. 3:90, 3:91 of 3:93. De koper van een vordering op naam moet het altijd met art. 3:88 doen. -/
theorem art3_86_opNaam (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand) (h : o.levering ∈ [Levering.akteEnInschrijving, .akteEnMededeling, .authentiekeOfGeregistreerdeAkte, .akte] ∨ o.goed = .vordering .opNaam) : o.beschermd86 v s = false := by
  rcases h with h | h
  · simp at h
    rcases h with h | h | h | h <;> simp [Overdracht.beschermd86, Overdracht.valtOnderArt86, Levering.alsZaakOfPapier, h]
  · simp [Overdracht.beschermd86, Overdracht.valtOnderArt86, h, Goed.kern, Goed.roerendOfToonder]

/-- **Wordt een fiets die elders staat met een akte geleverd, dan geldt art. 3:86 niet en kan art. 3:88 gelden** (leeskeuze bij `Overdracht.beschermd88`): alleen bij een gebrek in een vroegere overdracht. Een fiets die gewoon wordt afgegeven, valt nooit onder art. 3:88. -/
theorem art3_88_fietsPerAkte : let perAkte : Overdracht := { goed := voorbeeldFiets, bevoegd := false, levering := .akte, omstandigheden := { inMachtVervreemder := false } }; let gebrek : Verkrijgerspositie := { oorzaak := .gebrekInVroegereTitelOfLevering }
    perAkte.verkrijgt gebrek = true ∧ perAkte.verkrijgt {} = false ∧ Overdracht.beschermd88 { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } gebrek = false := by decide

/-- **Bij een stille cessie moet de koper twee keer te goeder trouw zijn: bij de akte en toen de schuldenaar het hoorde.** Kende hij het gebrek bij de akte, dan helpt het niet dat hij later van niets lijkt te weten. Zolang niemand het de schuldenaar vertelde, is de koper niet beschermd; bij een openbare cessie telt alleen de levering. -/
theorem art3_94_lid3_goedeTrouw : let o (l : Levering) : Overdracht := { goed := .vordering .opNaam, bevoegd := false, levering := l }; let v (bij : Wetenschap) (later : Option Wetenschap) : Verkrijgerspositie := { wetenschap := bij, bijMededeling := later, oorzaak := .gebrekInVroegereTitelOfLevering }
    (o .authentiekeOfGeregistreerdeAkte).verkrijgt (v {} none) = false ∧ (o .authentiekeOfGeregistreerdeAkte).verkrijgt (v {} (some {})) = true ∧ (o .authentiekeOfGeregistreerdeAkte).verkrijgt (v {} (some { kende := true })) = false ∧ (o .authentiekeOfGeregistreerdeAkte).verkrijgt (v { kende := true } (some {})) = false ∧
    (o .akteEnMededeling).verkrijgt (v {} (some { kende := true })) = true ∧
    (o .akteEnMededeling).verkrijgt (v {} none) = true ∧ (o .akteEnMededeling).verkrijgt (v { kende := true } (some {})) = false ∧ (o .authentiekeOfGeregistreerdeAkte).verkrijgt { bijMededeling := some {} } = false := by decide

/-- Art. 3:86 lid 2: vervalt een beperkt recht van een ander bij deze overdracht? Als de verkrijger het "kent noch behoort te kennen" (`wetenschapRecht`; art. 3:11) en de overdracht aan lid 1 voldoet: een geldige titel, een tegenprestatie, levering volgens art. 3:90, 3:91 of 3:93, en een vervreemder die
bevoegd is of wiens onbevoegdheid lid 1 dekt. Wie zijn wegwijzersplicht schendt, kan zich er niet op beroepen (art. 3:87), en zolang de zaak bij de vervreemder blijft, werkt de levering niet tegen het oudere recht (art. 3:90 lid 2). Bij een opschortende voorwaarde vervalt het recht pas als die is vervuld, ook
bij papier (art. 3:93). Leeskeuze: het lid geldt alleen bij overdracht, van het goed zelf of van een aandeel of beperkt recht dat al bestaat. Wordt een beperkt recht gevestigd, dan vervalt het oudere recht hierdoor niet; bij pand zakt het in rang (art. 3:238 lid 2). Andere lezing: via art. 3:98 vervalt het
ook bij vestiging. `rustOpOvergedragenGoed`: het oude recht rust op het goed "dat wordt overgedragen". Wie een aandeel in een fiets of een bestaand vruchtgebruik daarop koopt, doet dus niets af aan een pandrecht op de hele fiets. -/
@[artikel "3:86" 2, artikel "3:87" 1, artikel "3:90" 2, artikel "3:93"]
def art3_86_lid2_vervalt (o : Overdracht) (v : Verkrijgerspositie) (wetenschapRecht : Wetenschap) (s : Overdrachtsstand := {}) (rustOpOvergedragenGoed : Bool := true) : Bool :=
  rustOpOvergedragenGoed && o.handeling == .overdracht && o.beschermd86 { v with wetenschap := wetenschapRecht } s && (o.bevoegd || o.beschermd86 v s) && (o.omstandigheden.voorwaarde != some .opschortend || o.voorwaardeLaatToe s)

/-- **Wie goede reden had om een pandrecht te vermoeden en niets onderzocht, koopt de machine met het pandrecht erop**, ook als onderzoek onmogelijk was (art. 3:11). Wie van niets wist of na onderzoek gerust mocht zijn, krijgt haar vrij; wie haar cadeau kreeg niet. -/
theorem art3_86_lid2_twijfel (o : Overdracht) (v : Verkrijgerspositie) (s : Overdrachtsstand) (w : Wetenschap) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art3_86_lid2_vervalt o v w s = false ∧
    (let koop : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing };
      art3_86_lid2_vervalt koop {} {} = true ∧ art3_86_lid2_vervalt koop {} { redenTotTwijfel := true, twijfelWeggenomen := true } = true ∧ art3_86_lid2_vervalt koop { omNiet := true } {} = false) := by
  refine ⟨?_, by decide⟩
  rcases hn with hn | hn <;> simp [art3_86_lid2_vervalt, Overdracht.beschermd86, Wetenschap.teGoederTrouw, h, hn]

/-- **Zonder overdracht blijft het pandrecht op de machine rusten**: bij een nietige koop, bij een koper die wist dat de verkoper onbevoegd was al wist hij niets van het pand, en bij een koper die niet vertelt van wie hij kocht. Wist hij niets van beide, dan krijgt hij haar vrij, ook van een onbevoegde. -/
theorem art3_86_lid2_geldigeOverdracht (v : Verkrijgerspositie) : let koop (b : Bool) (t : Geldigheid) : Overdracht := { goed := voorbeeldFiets, titel := { geldigheid := t }, bevoegd := b, levering := .bezitsverschaffing }
    art3_86_lid2_vervalt (koop true .nietig) v {} = false ∧ art3_86_lid2_vervalt (koop false .geldig) { wetenschap := { kende := true } } {} = false ∧ art3_86_lid2_vervalt (koop true .geldig) { wetenschap := { kende := true } } {} = true ∧
    art3_86_lid2_vervalt (koop false .geldig) {} {} = true ∧ art3_86_lid2_vervalt (koop true .geldig) { wegwijzer := some { verkregenOp := 0, gevraagdOp := 0 } } {} = false ∧
    art3_86_lid2_vervalt (koop true .vernietigbaar) {} {} { titelVernietigd := true } = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [art3_86_lid2_vervalt, Overdracht.beschermd86, Overdracht.inOrdeBuitenBevoegdheid, Overdrachtstitel.geldig]

/-- **Wie een fiets koopt, krijgt haar vrij van een onbekend pandrecht; wie er alleen vruchtgebruik op krijgt, laat het pandrecht bestaan.** Wie een bestaand vruchtgebruik of een aandeel koopt, is wel als een koper beschermd, maar alleen tegen een pandrecht op dat vruchtgebruik of aandeel zelf, niet tegen een pandrecht op de fiets. -/
theorem art3_86_lid2_vestiging : let o (g : Goed) (h : Goederenhandeling) : Overdracht := { goed := g, handeling := h, levering := .bezitsverschaffing }; let recht : Goed := .beperktRecht .vruchtgebruik voorbeeldFiets
    art3_86_lid2_vervalt (o voorbeeldFiets .overdracht) {} {} = true ∧ art3_86_lid2_vervalt (o recht .vestiging) {} {} = false ∧ (o recht .vestiging).verkrijgt {} = true ∧ art3_86_lid2_vervalt (o recht .overdracht) {} {} = true ∧ art3_86_lid2_vervalt (o (.aandeel voorbeeldFiets) .overdracht) {} {} = true ∧
    [recht, .aandeel voorbeeldFiets].all (fun g => !art3_86_lid2_vervalt (o g .overdracht) {} {} (rustOpOvergedragenGoed := false)) = true := by decide

/-- **Wie op afbetaling koopt, krijgt de machine pas na de laatste betaling vrij van pand, en wie haar bij de verkoper laat staan pas als hij haar ophaalt.** Voor toonderpapier geldt hetzelfde. Een ontbindende voorwaarde stelt het verval niet uit. -/
theorem art3_86_lid2_voorwaarde : let o (g : Goed) (l : Levering) (vw : Option Voorwaarde) (blijft : Bool) : Overdracht := { goed := g, levering := l, omstandigheden := { voorwaarde := vw }, blijftBijVervreemder := blijft }; let vervalt (o : Overdracht) (s : Overdrachtsstand) := art3_86_lid2_vervalt o {} {} s
    vervalt (o voorbeeldFiets .machtsverschaffing (some .opschortend) false) { op := 9, voorwaardeVervuldOp := some 10 } = false ∧ vervalt (o voorbeeldFiets .machtsverschaffing (some .opschortend) false) { op := 10, voorwaardeVervuldOp := some 10 } = true ∧
    vervalt (o (.vordering .aanToonder) .papier (some .opschortend) false) { op := 9, voorwaardeVervuldOp := some 10 } = false ∧ vervalt (o (.vordering .aanToonder) .papier (some .opschortend) false) { op := 10, voorwaardeVervuldOp := some 10 } = true ∧
    vervalt (o voorbeeldFiets .bezitsverschaffing none true) {} = false ∧ vervalt (o voorbeeldFiets .bezitsverschaffing none true) { inHandenVerkrijger := true } = true ∧ vervalt (o voorbeeldFiets .bezitsverschaffing (some .ontbindend) false) {} = true ∧
    vervalt (o voorbeeldFiets .bezitsverschaffing (some .ontbindend) false) { op := 10, voorwaardeVervuldOp := some 10 } = true := by decide

/-! ## Gestolen zaken (art. 3:86 lid 3 en 4) -/

/-- Art. 3:86 lid 4: welke handelingen de termijn van lid 3 stuiten: die van art. 3:316 en 3:318. Art. 3:317 (aanmaning en voorbehoud) noemt het lid niet. -/
@[artikel "3:86" 4]
def art3_86_lid4_stuit : Stuitingshandeling → Bool
  | .vervolging _ | .erkenning _ => true
  | .aanmaning .. | .voorbehoud .. => false

/-- Hoe de eigenaar het bezit van zijn zaak kwijtraakte (art. 3:86 lid 3). -/
@[artikel "3:86" 3]
inductive Bezitsverliesoorzaak where
  | diefstal
  /-- Hij gaf haar zelf af aan iemand die haar hield of verkocht, zoals een lener. -/
  | verduistering
  /-- Hij gaf haar zelf af omdat hij werd opgelicht. -/
  | oplichting
  deriving DecidableEq, Repr

/-- De koop bij een winkel (art. 3:86 lid 3 onder a). De standaard is een consument in een gewone winkel. -/
@[artikel "3:86" 3]
structure Winkelkoop where
  koperNatuurlijkPersoon : Bool := true
  koperInBeroepOfBedrijf : Bool := false
  /-- De vervreemder maakt zijn bedrijf van het verhandelen aan het publiek van soortgelijke zaken. -/
  handeltInSoortgelijkeZaken : Bool := true
  alsVeilinghouder : Bool := false
  /-- In een daartoe bestemde bedrijfsruimte: een gebouwde onroerende zaak of een deel daarvan, met de grond die erbij hoort. -/
  gebouwdeBedrijfsruimte : Bool := true
  /-- Hij handelde in de normale uitoefening van dat bedrijf. -/
  normaleUitoefening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:86 lid 3 onder a: is deze koop ook tegen de bestolen eigenaar veilig? -/
@[artikel "3:86" 3]
def Winkelkoop.veilig (w : Winkelkoop) : Bool :=
  w.koperNatuurlijkPersoon && !w.koperInBeroepOfBedrijf && w.handeltInSoortgelijkeZaken && !w.alsVeilinghouder && w.gebouwdeBedrijfsruimte && w.normaleUitoefening

/-- Een diefstal en hoe de zaak daarna is verkregen. -/
@[artikel "3:86" 3, artikel "3:86" 4]
structure Diefstal where
  gestolenOp : Dag
  /-- Lid 3 geldt alleen bij diefstal; bij een andere oorzaak is `gestolenOp` de dag van het verlies. -/
  oorzaak : Bezitsverliesoorzaak := .diefstal
  /-- Onder a: de koop bij een winkel; `none`: anders verkregen. -/
  winkelkoop : Option Winkelkoop := none
  /-- Onder b: geld, toonder- of orderpapier. -/
  geldOfPapier : Bool := false
  /-- Lid 4: wat de eigenaar of de bezitter deed om de termijn te stuiten. -/
  stuitingen : List (Dag × Stuitingshandeling) := []
  deriving DecidableEq, Repr

/-- Art. 3:86 lid 4 met 3:316, 3:318 en 3:319: de stuitingen die voor deze termijn meetellen. Een aanmaning telt niet, de eis of het beslag dat erop volgt wel, vanaf zijn eigen dag. -/
@[artikel "3:86" 4]
def Diefstal.geldigeStuitingen (d : Diefstal) : List Stuiting := stuitingenVan false d.stuitingen art3_86_lid4_stuit

/-- Art. 3:86 lid 3 en 4: kan de bestolen eigenaar de zaak op dag `op` opeisen bij een koper die lid 1 beschermt? Drie jaar, "te rekenen van de dag van de diefstal af". Leeskeuze: de dag van de diefstal zelf telt niet mee, zoals in titel 11 (`termijnEinde`); telt hij wel mee, dan valt er een dag af. -/
@[artikel "3:86" 3, artikel "3:86" 4]
def Diefstal.opeisbaar (d : Diefstal) (op : Dag) : Bool := d.oorzaak == .diefstal && !d.winkelkoop.any (·.veilig) && !d.geldOfPapier && !isVerjaard (verjaringMet (termijnEinde d.gestolenOp 3) 3 d.geldigeStuitingen) op

/-- **Een gestolen fiets uit de fietsenwinkel mag de consument houden, van de markt of de veiling niet.** De marktkoopman heeft geen gebouwde bedrijfsruimte. Een handelaar die bij dezelfde winkel koopt, is ook niet veilig, en een rechtspersoon evenmin. -/
theorem art3_86_markt (d : Dag) (op : Dag) (h : op ≤ termijnEinde d 3) : let bij (w : Option Winkelkoop) := Diefstal.opeisbaar { gestolenOp := d, winkelkoop := w } op
    bij (some {}) = false ∧ bij none = true ∧ bij (some { gebouwdeBedrijfsruimte := false }) = true ∧ bij (some { alsVeilinghouder := true }) = true ∧ bij (some { koperInBeroepOfBedrijf := true }) = true ∧ bij (some { koperNatuurlijkPersoon := false }) = true ∧
      bij (some { handeltInSoortgelijkeZaken := false }) = true ∧ bij (some { normaleUitoefening := false }) = true := by
  simp [Diefstal.opeisbaar, Winkelkoop.veilig, Diefstal.geldigeStuitingen, stuitingenVan, isVerjaard, verjaringMet, verlengMet, Nat.not_lt.2 h]

/-- **De drie jaar lopen vanaf de diefstal, niet vanaf de koop**: wie na drie jaar en een dag koopt, is meteen veilig. -/
theorem art3_86_naDrieJaar : Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 9⟩ } (Datum.nr ⟨2024, 2, 9⟩) = true ∧ Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 8⟩ } (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- **Alleen diefstal telt**: wie zijn fiets uitleent of door oplichting afstaat, kan hem bij een beschermde koper nooit terughalen, ook niet de dag erna. -/
theorem art3_86_uitgeleend (d : Diefstal) (op : Dag) (h : d.oorzaak ≠ .diefstal) : d.opeisbaar op = false := by simp [Diefstal.opeisbaar, h]

/-- **Ook hier telt de schrikkeldag mee.** Gestolen op 28 februari 2025: opeisen kan tot en met 29 februari 2028. -/
theorem art3_86_schrikkeldag : Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2025, 2, 28⟩ } (Datum.nr ⟨2028, 2, 29⟩) = true ∧ Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2025, 2, 28⟩ } (Datum.nr ⟨2028, 3, 1⟩) = false := by decide +kernel

/-- **Een brief is hier niet genoeg.** De eigenaar moet binnen de drie jaar procederen of beslag leggen, of een erkenning krijgen; dan heeft hij weer drie jaar. Gestolen op 1 maart 2021, gehandeld op 1 februari 2024. Volgt op de brief een beslag, dan telt dat beslag zelf: op dezelfde dag geeft het tijd tot en met 1 februari 2027, maar op 2 maart 2024 is het te laat, ook al is dat binnen zes maanden na de brief. -/
theorem art3_86_lid4_brief : let op := Datum.nr ⟨2024, 2, 1⟩; let tot (h : Stuitingshandeling) (dag : Datum) := Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 3, 1⟩, stuitingen := [(op, h)] } dag.nr
    tot (.aanmaning true none) ⟨2024, 3, 2⟩ = false ∧ tot (.aanmaning true (some (op, .rechtsvervolging true false))) ⟨2027, 2, 1⟩ = true ∧ tot (.aanmaning true (some (op, .rechtsvervolging true false))) ⟨2027, 2, 2⟩ = false ∧
    tot (.aanmaning true (some (Datum.nr ⟨2024, 3, 2⟩, .rechtsvervolging true false))) ⟨2024, 3, 2⟩ = false ∧ tot (.voorbehoud true true) ⟨2024, 3, 2⟩ = false ∧
    tot (.rechtsvervolging true false) ⟨2027, 2, 1⟩ = true ∧ tot (.rechtsvervolging true false) ⟨2027, 2, 2⟩ = false ∧ tot .erkenning ⟨2027, 2, 1⟩ = true ∧ tot (.eis .mislukt) ⟨2024, 3, 2⟩ = false := by decide +kernel

/-- **Gestolen geld is nooit terug te halen bij wie het te goeder trouw kreeg** (art. 3:86 lid 3 onder b). -/
theorem art3_86_lid3_geld (d : Diefstal) (op : Dag) (h : d.geldOfPapier = true) : d.opeisbaar op = false := by simp [Diefstal.opeisbaar, h]

/-! ## Wegwijzersplicht (art. 3:87) -/

/-- **Zwijgen kost de koper zijn eigendom**, ook al kocht hij volkomen te goeder trouw. -/
theorem art3_87_zwijgen (v : Verkrijgerspositie) (w : Wegwijzersvraag) (hv : v.wegwijzer = some w) (h : w.geschonden = true) : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } v = false := by
  have h' : v.wegwijzersplichtGeschonden = true := by simp [Verkrijgerspositie.wegwijzersplichtGeschonden, hv, h]
  cases hw : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } v with
  | false => rfl
  | true => simpa [h'] using ((art3_86_voorwaarden v).1 hw).2.2

/-- **Een snel antwoord met wat nodig is, of met wat destijds genoeg leek, redt de koper.** Een laat antwoord niet, en een snel antwoord zonder bruikbare gegevens ook niet. Na drie jaar hoeft hij niets meer te vertellen, en over geld nooit. Verkregen op 9 februari 2021. De schrikkeldag telt mee zoals bij diefstal (`art3_86_schrikkeldag`). -/
theorem art3_87_antwoord : let w (gevraagd : Datum) (snel nodig destijds geld : Bool) : Bool := Wegwijzersvraag.geschonden ⟨Datum.nr ⟨2021, 2, 9⟩, gevraagd.nr, snel, nodig, destijds, geld⟩
    w ⟨2024, 2, 9⟩ false false false false = true ∧ w ⟨2024, 2, 10⟩ false false false false = false ∧ w ⟨2024, 2, 9⟩ true true false false = false ∧ w ⟨2024, 2, 9⟩ true false true false = false ∧ w ⟨2024, 2, 9⟩ true false false false = true ∧
    w ⟨2024, 2, 9⟩ false true true false = true ∧ w ⟨2024, 2, 9⟩ false false false true = false ∧
    Wegwijzersvraag.geschonden { verkregenOp := Datum.nr ⟨2025, 2, 28⟩, gevraagdOp := Datum.nr ⟨2028, 2, 29⟩ } = true ∧ Wegwijzersvraag.geschonden { verkregenOp := Datum.nr ⟨2025, 2, 28⟩, gevraagdOp := Datum.nr ⟨2028, 3, 1⟩ } = false := by decide +kernel

/-! ## Cultuurgoederen (art. 3:86a, 3:86b, 3:87a en 3:88 lid 2) -/

/-- Wie een cultuurgoed opeist, en waarop hij dat grondt. -/
@[artikel "3:86a" 1, artikel "3:86a" 2, artikel "3:86b" 1, artikel "3:88" 2]
inductive Cultuurgoedeiser where
  /-- Art. 3:86a lid 1: een EU- of EER-staat, voor een cultuurgoed volgens zijn eigen wet dat onrechtmatig buiten zijn grondgebied is gebracht. -/
  | eerStaat (cultuurgoed onrechtmatigBuitengebracht : Bool)
  /-- Art. 3:86a lid 2: de eigenaar van een goed dat bij het bezitsverlies beschermd was onder de Erfgoedwet, of dat niet zonder toestemming het land uit mocht. -/
  | eigenaarErfgoedwet (beschermdOfUitvoerverbod : Bool)
  /-- Art. 3:86b lid 1: een verdragsstaat of rechthebbende onder het Unesco-verdrag van 1970, via art. 6.7 Erfgoedwet. -/
  | unesco (grondArt6_7 : Bool)
  deriving DecidableEq, Repr

/-- De bescherming van art. 3:86 en 3:88 kan niet aan deze eiser worden tegengeworpen. -/
@[artikel "3:86a" 1, artikel "3:86a" 2, artikel "3:86b" 1, artikel "3:88" 2]
def Cultuurgoedeiser.doorbreektBescherming : Cultuurgoedeiser → Bool
  | .eerStaat a b => a && b
  | .eigenaarErfgoedwet b | .unesco b => b

/-- Art. 3:86a, 3:86b lid 1 en 3:88 lid 2: kan de verkrijger zijn bescherming tegen onbevoegdheid (art. 3:86 of 3:88 lid 1) aan deze eiser tegenwerpen? -/
@[artikel "3:86a" 1, artikel "3:86a" 2, artikel "3:86b" 1, artikel "3:88" 2]
def Overdracht.beschermingTegenwerpbaar (o : Overdracht) (v : Verkrijgerspositie) (e : Cultuurgoedeiser) (s : Overdrachtsstand := {}) : Bool := (o.beschermd86 v s || o.beschermd88 v s) && !e.doorbreektBescherming

/-- **Tegen Frankrijk, de eigenaar van beschermd erfgoed of Peru helpt goede trouw de koper niet**, of hij het beeld nu in handen kreeg (art. 3:86) of met een akte geleverd kreeg terwijl het elders stond (art. 3:88 lid 2). Voldoet de eiser niet aan zijn eigen eisen, dan houdt de koper zijn bescherming. -/
theorem art3_88_lid2_cultuurgoed : let inHanden : Overdracht := { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing }; let perAkte : Overdracht := { inHanden with levering := .akte, omstandigheden := { inMachtVervreemder := false } }; let gebrek : Verkrijgerspositie := { oorzaak := .gebrekInVroegereTitelOfLevering }
    [inHanden, perAkte].all (fun o => [Cultuurgoedeiser.eerStaat true true, .eigenaarErfgoedwet true, .unesco true].all fun e => !o.beschermingTegenwerpbaar gebrek e) = true ∧
    [inHanden, perAkte].all (fun o => [Cultuurgoedeiser.eerStaat true false, .eigenaarErfgoedwet false, .unesco false].all fun e => o.beschermingTegenwerpbaar gebrek e) = true ∧
    inHanden.beschermingTegenwerpbaar { omNiet := true } (.unesco false) = false := by decide

/-- Art. 3:86a lid 2, tweede zin: wie in het register of op de inventarislijst als eigenaar stond, wordt vermoed dat toen te zijn geweest. -/
@[artikel "3:86a" 2]
def art3_86a_vermoedEigenaar (vermeld tegenbewijs : Bool) : Bool := vermeld && !tegenbewijs

/-- **Elke eiser moet aan de eisen van zijn eigen grond voldoen**: een EER-staat aan twee, de andere aan een. -/
theorem art3_86a_doorbreekt (a b : Bool) : ((Cultuurgoedeiser.eerStaat a b).doorbreektBescherming = true ↔ a = true ∧ b = true) ∧ (Cultuurgoedeiser.eigenaarErfgoedwet a).doorbreektBescherming = a ∧ (Cultuurgoedeiser.unesco a).doorbreektBescherming = a := by
  cases a <;> cases b <;> decide

/-- **Wie als eigenaar geregistreerd stond, hoeft zijn eigendom niet te bewijzen**, maar de bezitter mag het tegendeel aantonen. -/
theorem art3_86a_register (v t : Bool) : art3_86a_vermoedEigenaar v t = true ↔ v = true ∧ t = false := by cases v <;> cases t <;> decide

/-- De omstandigheden die bij de zorgvuldigheid meetellen (art. 3:87a lid 1). De weging is aan de rechter. -/
@[artikel "3:87a" 1]
inductive Zorgvuldigheidsomstandigheid where
  /-- a -/
  | documentatieHerkomst
  /-- b -/
  | uitvoervergunningen
  /-- c -/
  | hoedanigheidPartijen
  /-- d -/
  | prijs
  /-- e -/
  | registersEnInstantiesGeraadpleegd
  /-- f -/
  | overigeRedelijkeStappen
  deriving DecidableEq, Repr

/-- Wat een handelaar minstens moet doen (art. 3:87a lid 2). -/
@[artikel "3:87a" 2]
structure Handelaarscontrole where
  /-- a -/
  identiteitVerkoper : Bool
  /-- b -/
  schriftelijkeVerklaringBevoegdheid : Bool
  /-- c -/
  registerBijgehouden : Bool
  /-- d -/
  diefstalregistersGeraadpleegd : Bool
  deriving DecidableEq, Repr

/-- Hoe is beoordeeld of de bezitter zorgvuldig was (art. 3:87a lid 1 en 2). -/
@[artikel "3:87a" 1, artikel "3:87a" 2]
structure Zorgvuldigheidstoets where
  /-- De uitkomst van de weging door de rechter. -/
  oordeelRechter : Bool
  /-- De omstandigheden die daarbij zijn meegewogen. -/
  gewogen : List Zorgvuldigheidsomstandigheid := [.documentatieHerkomst, .uitvoervergunningen, .hoedanigheidPartijen, .prijs, .registersEnInstantiesGeraadpleegd, .overigeRedelijkeStappen]
  /-- Lid 2: de bezitter is een handelaar als bedoeld in art. 437 van het Wetboek van Strafrecht. -/
  handelaar : Option Handelaarscontrole := none
  deriving DecidableEq, Repr

/-- Art. 3:87a lid 1: is met alle omstandigheden die het lid noemt rekening gehouden? -/
@[artikel "3:87a" 1]
def art3_87a_volledigGewogen (gewogen : List Zorgvuldigheidsomstandigheid) : Bool :=
  [Zorgvuldigheidsomstandigheid.documentatieHerkomst, .uitvoervergunningen, .hoedanigheidPartijen, .prijs, .registersEnInstantiesGeraadpleegd, .overigeRedelijkeStappen].all gewogen.contains

/-- Art. 3:87a lid 2: heeft de handelaar niets nagelaten? -/
@[artikel "3:87a" 2]
def Handelaarscontrole.volledig (c : Handelaarscontrole) : Bool := c.identiteitVerkoper && c.schriftelijkeVerklaringBevoegdheid && c.registerBijgehouden && c.diefstalregistersGeraadpleegd

/-- Art. 3:87a lid 1 en 2: staat tegenover deze eiser vast dat de bezitter zorgvuldig was? Lid 1 geldt voor de cultuurgoederen van art. 3:86a lid 1 en die van art. 6.1 onder c van de Erfgoedwet (art. 3:86b), niet voor die van art. 3:86a lid 2: daar is de rechter niet aan de lijst gebonden.
Bij een handelaar is elk verzuim van lid 2 beslissend; dat geldt alleen voor vorderingen van art. 3:86b, omdat lid 2 alleen "artikel 86b lid 2" noemt. -/
@[artikel "3:87a" 1, artikel "3:87a" 2]
def art3_87a_zorgvuldig (z : Zorgvuldigheidstoets) (e : Cultuurgoedeiser) : Bool := z.oordeelRechter && match e with
  | .eerStaat .. => art3_87a_volledigGewogen z.gewogen
  | .eigenaarErfgoedwet _ => true
  | .unesco _ => art3_87a_volledigGewogen z.gewogen && z.handelaar.all (·.volledig)

/-- **Dezelfde slordige handelaar kan tegenover Peru onzorgvuldig zijn en tegenover Frankrijk niet.** De harde eisen gelden alleen bij het Unesco-verdrag, en elk verzuim is daar genoeg. -/
theorem art3_87a_lid2_alleen86b (c : Handelaarscontrole) : (art3_87a_zorgvuldig { oordeelRechter := true, handelaar := some c } (.unesco true) = true ↔ c = ⟨true, true, true, true⟩) ∧ art3_87a_zorgvuldig { oordeelRechter := true, handelaar := some c } (.eerStaat true true) = true ∧
    art3_87a_zorgvuldig { oordeelRechter := true } (.unesco true) = true ∧ ∀ e, art3_87a_zorgvuldig { oordeelRechter := false } e = false := by
  obtain ⟨a, b, r, d⟩ := c
  refine ⟨?_, rfl, rfl, fun _ => rfl⟩
  cases a <;> cases b <;> cases r <;> cases d <;> decide

/-- **De rechter mag geen omstandigheid overslaan**: alle zes moeten zijn gewogen, zoals ook de prijs. Bij een vordering van de eigenaar volgens art. 3:86a lid 2 geldt de lijst niet. -/
theorem art3_87a_lid1_alle (gewogen : List Zorgvuldigheidsomstandigheid) : (art3_87a_volledigGewogen gewogen = true ↔ ∀ z, z ∈ gewogen) ∧ (art3_87a_zorgvuldig { oordeelRechter := true, gewogen := gewogen } (.eerStaat true true) = true ↔ ∀ z, z ∈ gewogen) ∧
    (art3_87a_zorgvuldig { oordeelRechter := true, gewogen := gewogen } (.unesco true) = true ↔ ∀ z, z ∈ gewogen) ∧ art3_87a_zorgvuldig { oordeelRechter := true, gewogen := gewogen } (.eigenaarErfgoedwet true) = true := by
  have h : art3_87a_volledigGewogen gewogen = true ↔ ∀ z, z ∈ gewogen := by
    refine ⟨fun h z => ?_, fun h => by simp [art3_87a_volledigGewogen, h]⟩
    simp [art3_87a_volledigGewogen] at h
    cases z <;> simp [h]
  exact ⟨h, by simpa [art3_87a_zorgvuldig] using h, by simpa [art3_87a_zorgvuldig] using h, rfl⟩

/-- Een zaak waarin een cultuurgoed bij de bezitter wordt opgeëist (art. 3:86a en 3:86b). Bedragen in centen. -/
@[artikel "3:86a" 3, artikel "3:86a" 4, artikel "3:86b" 2, artikel "3:86b" 3]
structure Cultuurgoedzaak where
  eiser : Cultuurgoedeiser
  /-- De rechter wijst de vordering toe. -/
  toegewezen : Bool := true
  zorgvuldigheid : Zorgvuldigheidstoets
  /-- Art. 3:87: aan de bezitter is gevraagd van wie hij het goed kreeg. -/
  wegwijzer : Option Wegwijzersvraag := none
  /-- Het goed was gestolen; met de dag waarop het wordt opgeëist. -/
  diefstal : Option (Diefstal × Dag) := none
  /-- Wat de rechter naar de omstandigheden billijk vindt. -/
  billijk : Nat
  /-- Wat de bezitter volgens art. 3:120 en 3:121 toekomt. -/
  minimum : Nat
  deriving DecidableEq, Repr

/-- Art. 3:86a lid 3 en 4 en 3:86b lid 2 en 3: de vergoeding die de rechter toekent als hij de vordering toewijst: wat billijk is, maar minstens wat art. 3:120 en 3:121 geven. Niets zonder zorgvuldigheid, niets voor wie zijn wegwijzersplicht schond (art. 3:87 lid 1), en bij een eigenaar of verdragsstaat ook
niets als het goed volgens art. 3:86 lid 3 al zonder vergoeding kon worden opgeëist. Bij een EER-staat (art. 3:86a lid 1) geldt die laatste uitzondering niet. -/
@[artikel "3:86a" 3, artikel "3:86a" 4, artikel "3:86b" 2, artikel "3:86b" 3, artikel "3:87" 1]
def Cultuurgoedzaak.vergoeding (z : Cultuurgoedzaak) : Nat :=
  let zonderVergoeding := match z.eiser with | .eerStaat .. => false | _ => z.diefstal.any fun (d, op) => d.opeisbaar op
  if z.toegewezen && z.eiser.doorbreektBescherming && art3_87a_zorgvuldig z.zorgvuldigheid z.eiser && !z.wegwijzer.any (·.geschonden) && !zonderVergoeding then max z.billijk z.minimum else 0

/-- Art. 3:86a lid 4 en 3:86b lid 3, tweede zin: de vergoeding wordt "bij afgifte van de zaak uitgekeerd". Wat moet er nu worden betaald? -/
@[artikel "3:86a" 4, artikel "3:86b" 3]
def Cultuurgoedzaak.uitTeKeren (z : Cultuurgoedzaak) (afgegeven : Bool) : Nat := if afgegeven then z.vergoeding else 0

/-- **Voor een gestolen schilderij betaalt een andere lidstaat de zorgvuldige koper, een Nederlandse eigenaar of een verdragsstaat niet**, zolang de drie jaar van art. 3:86 lid 3 lopen. Daarna betalen zij allemaal. -/
theorem art3_86a_verschil (b m : Nat) : let z (e : Cultuurgoedeiser) (op : Datum) : Cultuurgoedzaak := { eiser := e, zorgvuldigheid := { oordeelRechter := true }, diefstal := some ({ gestolenOp := Datum.nr ⟨2021, 2, 9⟩ }, op.nr), billijk := b, minimum := m }
    (z (.eerStaat true true) ⟨2024, 2, 9⟩).vergoeding = max b m ∧ (z (.eigenaarErfgoedwet true) ⟨2024, 2, 9⟩).vergoeding = 0 ∧ (z (.unesco true) ⟨2024, 2, 9⟩).vergoeding = 0 ∧ (z (.eigenaarErfgoedwet true) ⟨2024, 2, 10⟩).vergoeding = max b m ∧ (z (.unesco true) ⟨2024, 2, 10⟩).vergoeding = max b m := by
  have h1 : Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 9⟩ } (Datum.nr ⟨2024, 2, 9⟩) = true := by decide +kernel
  have h2 : Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 9⟩ } (Datum.nr ⟨2024, 2, 10⟩) = false := by decide +kernel
  have h3 : art3_87a_volledigGewogen [.documentatieHerkomst, .uitvoervergunningen, .hoedanigheidPartijen, .prijs, .registersEnInstantiesGeraadpleegd, .overigeRedelijkeStappen] = true := by decide
  simp [Cultuurgoedzaak.vergoeding, Cultuurgoedeiser.doorbreektBescherming, art3_87a_zorgvuldig, h1, h2, h3]

/-- **Een zorgvuldige koper die niet zegt van wie hij het beeld kocht, krijgt van Frankrijk niets** (art. 3:87 lid 1). Ook niets als de vordering wordt afgewezen, niet op art. 3:86a berust, of hij onzorgvuldig was. Het bedrag is nooit lager dan het minimum en wordt pas bij de afgifte betaald. Was het goed niet gestolen, dan betalen ook een Nederlandse eigenaar en Peru. -/
theorem art3_86a_vergoeding : let z : Cultuurgoedzaak := { eiser := .eerStaat true true, zorgvuldigheid := { oordeelRechter := true }, billijk := 700, minimum := 500 }
    z.vergoeding = 700 ∧ { z with billijk := 300 }.vergoeding = 500 ∧ { z with wegwijzer := some { verkregenOp := 0, gevraagdOp := 0 } }.vergoeding = 0 ∧ { z with wegwijzer := some { verkregenOp := 0, gevraagdOp := 0, onverwijld := true, nodigeGegevens := true } }.vergoeding = 700 ∧
    { z with toegewezen := false }.vergoeding = 0 ∧ { z with eiser := .eerStaat true false }.vergoeding = 0 ∧ { z with zorgvuldigheid := { oordeelRechter := false } }.vergoeding = 0 ∧ z.uitTeKeren false = 0 ∧ z.uitTeKeren true = 700 ∧
    { z with eiser := .eigenaarErfgoedwet true }.vergoeding = 700 ∧ { z with eiser := .unesco true }.vergoeding = 700 := by decide +kernel

/-- Art. 3:87a lid 3: een veilinghouder die een cultuurgoed ter veiling aanneemt of het aan de aanbieder teruggeeft zonder aan de eisen van lid 1 en 2 te voldoen, handelt onrechtmatig "jegens degenen die een vordering tot teruggave als bedoeld in artikel 86b kunnen instellen", en dus niet tegenover een
ander. De eisen van lid 2 gelden voor hem altijd, ook als hij geen handelaar is. -/
@[artikel "3:87a" 3]
def art3_87a_lid3_onrechtmatig (jegens : Cultuurgoedeiser) (aangenomen teruggegeven : Bool) (z : Zorgvuldigheidstoets) (c : Handelaarscontrole) : Bool := match jegens with
  | .unesco grond => grond && (aangenomen || teruggegeven) && !art3_87a_zorgvuldig { z with handelaar := some c } jegens
  | _ => false

/-- **Een veilinghuis dat een beeld zonder vragen aanneemt, of het na twijfel stil teruggeeft, is aansprakelijk tegenover Peru, maar op grond van dit lid niet tegenover Frankrijk of de Nederlandse eigenaar.** Deed het alles wat moest, dan is het dat ook tegenover Peru niet. -/
theorem art3_87a_lid3_veiling (a b : Bool) (z : Zorgvuldigheidstoets) (c : Handelaarscontrole) : let slordig : Handelaarscontrole := ⟨false, true, true, true⟩; let goed : Handelaarscontrole := ⟨true, true, true, true⟩; let t (o : Bool) : Zorgvuldigheidstoets := { oordeelRechter := o }
    art3_87a_lid3_onrechtmatig (.unesco true) true false (t true) slordig = true ∧ art3_87a_lid3_onrechtmatig (.unesco true) false true (t true) slordig = true ∧ art3_87a_lid3_onrechtmatig (.unesco true) true false (t false) goed = true ∧
    art3_87a_lid3_onrechtmatig (.unesco true) a b (t true) goed = false ∧ art3_87a_lid3_onrechtmatig (.unesco true) false false z c = false ∧ art3_87a_lid3_onrechtmatig (.unesco false) a b z c = false ∧
    art3_87a_lid3_onrechtmatig (.eerStaat true true) a b z c = false ∧ art3_87a_lid3_onrechtmatig (.eigenaarErfgoedwet true) a b z c = false := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  cases a <;> cases b <;> decide

vereist RichtlijnCultuurgoederen art "2" lid 1 voor Cultuurgoedeiser omdat "art. 3:86a lid 1: het begrip cultuurgoed en de teruggave"
vereist Erfgoedwet art "3.11" voor art3_86a_vermoedEigenaar omdat "art. 3:86a lid 2: het register van beschermde cultuurgoederen"
vereist Erfgoedwet art "4.22" voor Cultuurgoedeiser omdat "art. 3:86a lid 2: verbod om buiten Nederland te brengen"
vereist Erfgoedwet art "6.7" voor Cultuurgoedeiser omdat "art. 3:86b lid 1: de vordering tot teruggave"
vereist WetboekVanBurgerlijkeRechtsvordering art "1011a" voor Cultuurgoedeiser omdat "art. 3:86b lid 1: de vordering tot teruggave"
vereist WetboekVanStrafrecht art "437" voor Handelaarscontrole omdat "art. 3:87a lid 2: wie een handelaar is"

end Wetgeving.BurgerlijkWetboek
