import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Geldschulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: vorm, hoogte en voldoening van loon (art. 7:616 en 7:617–7:622)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer het loon moet worden betaald (art. 7:623 en 7:624), de verhoging (7:625) en de loonstrook (7:626) staan in `ArbeidLoonbetaling.lean`, de ketenaansprakelijkheid in `ArbeidKetenloon.lean`. Bedragen in centen.

**Lezingen.**
1. *Verlichting en verwarming (7:617 lid 1 onder c).* Alleen die van de woning die als loon wordt gebruikt ("daarvan").
2. *Te hoge waarde (7:617 lid 2).* Dit maakt de vorm niet verboden, zodat art. 7:621 er niet door geldt; die bepaling noemt alleen een andere vorm en een andere wijze van voldoen. De wet noemt geen ander gevolg.
3. *Tweede komende betaaldag (7:620 lid 2).* De tweede betaaldag na de dag waarop de werknemer het verlangt; een betaaldag op die dag zelf telt niet mee.
4. *Girale betaling van het minimumloon (7:620 lid 1).* Art. 7a van de Wet minimumloon en minimumvakantiebijslag eist die "in afwijking van artikel 620". Contant betalen geldt dan als betalen "anders dan bij artikel 620 is bepaald" (7:621). Andere lezing: dan is
   alleen die wet overtreden en bevrijdt de betaling wel.
5. *Plaats (7:622).* Betalen op een verkeerde plaats valt niet onder 7:621, want dat noemt alleen 7:617 en 7:620. De drie plaatsen zijn een gesloten lijst, zodat de werknemer geen andere plaats kan aanwijzen (art. 6:116 lid 2). Een andere plaats die is overeengekomen, blijft gelden, want de
   wet verbiedt afwijken van 7:622 niet. Andere lezing: ook dat kan niet.
6. *Grens voor de rechter (7:621 lid 2).* De rechter gaat niet onder de schade van de werknemer, en ook niet boven de vordering.
7. *Vernietigbaar (7:619 lid 3).* Een beding dat de boekhouder van de werkgever aanwijst, geldt tot de werknemer het vernietigt, hoewel lid 2 zegt dat hij niet "kan" worden aangewezen. Andere lezing: de aanwijzing heeft geen gevolg, ook zonder vernietiging.

**Invoer.** Gewoonte, wat wenselijk of schadelijk is, wat gebruikelijk of billijk is, en welke bewijsstukken de werknemer nodig heeft.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Toegestane vormen (art. 7:617) -/

/-- Art. 7:617 lid 1 onder d: wat de werkgever doet of laat doen; "onderricht, kost en inwoning daaronder begrepen". -/
@[artikel "7:617" 1]
inductive Loondienst where
  | dienst | voorziening | werkzaamheid | onderricht | kost | inwoning
  deriving DecidableEq, Repr

/-- Art. 7:617 lid 1 onder e. -/
@[artikel "7:617" 1]
inductive Loonpapier where
  | effect | vordering | andereAanspraak | bewijsstuk | bon
  deriving DecidableEq, Repr

/-- De vorm van (een deel van) het loon. -/
@[artikel "7:617" 1]
inductive Loonvorm where
  /-- a. -/
  | geld
  /-- b: zaken. `gewoonte`, `wenselijk`: de vorm is gewoonte, of wenselijk wegens de aard van de onderneming. `geschikt`: voor het persoonlijk gebruik van de werknemer en zijn huisgenoten. -/
  | zaken (gewoonte wenselijk geschikt alcohol anderSchadelijkGenotmiddel : Bool)
  /-- c: het gebruik van een woning. -/
  | woning
  /-- c: verlichting en verwarming; `vanDieWoning`: van de woning die hij als loon gebruikt. -/
  | verlichtingOfVerwarming (vanDieWoning : Bool)
  /-- d; `doorOfVoorWerkgever`: "door of voor rekening van de werkgever te verrichten". -/
  | diensten (soort : Loondienst) (doorOfVoorWerkgever : Bool)
  /-- e. -/
  | papier (soort : Loonpapier)
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:617 lid 1: mag het loon in deze vorm worden vastgesteld? -/
@[artikel "7:617" 1]
def Loonvorm.toegestaan : Loonvorm → Bool
  | .geld | .woning | .papier _ => true
  | .zaken gewoonte wenselijk geschikt alcohol schadelijk => (gewoonte || wenselijk) && geschikt && !alcohol && !schadelijk
  | .verlichtingOfVerwarming vanDieWoning => vanDieWoning
  | .diensten _ doorOfVoorWerkgever => doorOfVoorWerkgever
  | .ander => false

/-- Art. 7:617 lid 2: geldt de grens aan de waarde? Alleen "de in lid 1 onder b, c en d bedoelde zaken, diensten en voorzieningen". -/
@[artikel "7:617" 2]
def Loonvorm.waardeBegrensd : Loonvorm → Bool
  | .zaken .. | .woning | .verlichtingOfVerwarming _ | .diensten .. => true
  | .geld | .papier _ | .ander => false

/-- Art. 7:617 lid 2: mag aan dit loon de waarde `toegekend` worden toegekend? -/
@[artikel "7:617" 2]
def Loonvorm.waardeToegestaan (v : Loonvorm) (toegekend werkelijk : Nat) : Bool := !v.waardeBegrensd || decide (toegekend ≤ werkelijk)

/-- **Een vleespakket van de slager mag, een krat bier nooit**, ook niet als dat in de brouwerij gewoonte is. Sigaretten en een machine waar de werknemer thuis niets aan heeft, mogen ook niet, en zaken zonder gewoonte of goede reden evenmin. -/
theorem art7_617_lid1_zaken : (Loonvorm.zaken false true true false false).toegestaan = true ∧ (Loonvorm.zaken true false true false false).toegestaan = true ∧ (Loonvorm.zaken false false true false false).toegestaan = false ∧
    (Loonvorm.zaken true true false false false).toegestaan = false ∧ (Loonvorm.zaken true true true true false).toegestaan = false ∧ (Loonvorm.zaken true true true false true).toegestaan = false := by decide

/-- **Kost en inwoning mogen loon zijn, als zij door of voor rekening van de werkgever worden verstrekt.** Een bon of een aandeel mag ook, een vorm die niet in de lijst staat niet, en de stroom van een andere woning evenmin. -/
theorem art7_617_lid1_lijst (d : Loondienst) (p : Loonpapier) : (Loonvorm.diensten d true).toegestaan = true ∧ (Loonvorm.diensten d false).toegestaan = false ∧ (Loonvorm.papier p).toegestaan = true ∧ Loonvorm.ander.toegestaan = false ∧
    Loonvorm.woning.toegestaan = true ∧ (Loonvorm.verlichtingOfVerwarming true).toegestaan = true ∧ (Loonvorm.verlichtingOfVerwarming false).toegestaan = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een kamer van € 400 telt niet voor € 401 mee.** Voor effecten en bonnen stelt lid 2 die grens niet. -/
theorem art7_617_lid2_waarde (d : Loondienst) (p : Loonpapier) (b : Bool) : [Loonvorm.woning, .verlichtingOfVerwarming b, .diensten d b, .zaken b b b b b].map (fun v => (v.waardeToegestaan 40000 40000, v.waardeToegestaan 40001 40000)) = List.replicate 4 (true, false) ∧
    (Loonvorm.papier p).waardeToegestaan 40001 40000 = true := ⟨rfl, rfl⟩

/-- **Werk tegen kost en inwoning kan een arbeidsovereenkomst zijn** (art. 7:610 lid 1): loon hoeft geen geld te zijn. -/
theorem art7_617_inNatura (s : Werksoort) : art7_610_arbeidsovereenkomst ⟨.werk s true .onbepaald, .anders⟩ = true ∧ (Loonvorm.diensten .kost true).toegestaan = true ∧ (Loonvorm.diensten .inwoning true).toegestaan = true := by cases s <;> decide

/-! ## Geen loon afgesproken (art. 7:618) -/

/-- Art. 7:618: het loon. Is het niet vastgesteld, dan geldt wat "ten tijde van het sluiten van de overeenkomst" gebruikelijk was voor zulke arbeid (`gebruikelijk`, per dag), en alleen als die maatstaf ontbreekt, wat billijk is. -/
@[artikel "7:618"]
def art7_618_loon (vastgesteld : Option Nat) (gebruikelijk : Dag → Option Nat) (gesloten : Dag) (billijk : Nat) : Nat := vastgesteld.getD ((gebruikelijk gesloten).getD billijk)

/-- **Wie vergeet over loon te praten, krijgt het gebruikelijke loon van de dag van het contract, niet dat van later.** Pas als er geen gebruikelijk loon is, telt de billijkheid. Een afgesproken loon geldt, ook als het lager is. -/
theorem art7_618_trappen : let g (d : Dag) : Option Nat := if d ≤ 10 then some 250000 else some 270000
    art7_618_loon none g 10 300000 = 250000 ∧ art7_618_loon none g 11 300000 = 270000 ∧ art7_618_loon none (fun _ => none) 10 300000 = 300000 ∧ art7_618_loon (some 240000) g 10 300000 = 240000 := by decide

/-! ## Vernietigen van bedingen over loon (art. 7:619 lid 3, 7:623 lid 3 en 7:624 lid 5) -/

/-- Een bepaling waarvan elke afwijking vernietigbaar is, maar alleen door de werknemer. -/
@[artikel "7:619" 3, artikel "7:623" 3, artikel "7:624" 5]
def Arbeidsdwang.werknemerVernietigt : Arbeidsdwang := .dwingend (some .vernietigbaar)

/-- "Slechts aan de werknemer komt de bevoegdheid toe om ter vernietiging … een beroep op de vernietigingsgrond te doen": slaagt deze poging van `door`? De termijn volgt uit art. 7:614 en 3:52. -/
@[artikel "7:619" 3, artikel "7:623" 3, artikel "7:624" 5, artikel "7:614"]
def loonbedingVernietigd (bron : Afspraakbron) (door : Arbeidspartij) (beroepOpBeding : Option Dag) (weg : Vernietigingsweg) (op : Dag) : Bool :=
  (art7_614_grond .werknemerVernietigt bron true beroepOpBeding).any fun g => Vernietigingspoging.slaagt { weg := weg, grond := g, op := op, doorBeschermde := door == .werknemer }

/-- **De werkgever zit vast aan zijn eigen ongeldige beding, de werknemer niet.** Hij heeft drie jaar nadat de werkgever er een beroep op deed; als verweer kan het altijd. -/
theorem loonbeding_alleenWerknemer (bron : Afspraakbron) : let brief : Vernietigingsweg := .verklaring { partijen := true }; let beroep := Datum.nr ⟨2026, 3, 1⟩
    loonbedingVernietigd bron .werknemer (some beroep) brief (Datum.nr ⟨2029, 3, 1⟩) = true ∧ loonbedingVernietigd bron .werknemer (some beroep) brief (Datum.nr ⟨2029, 3, 2⟩) = false ∧
    loonbedingVernietigd bron .werkgever (some beroep) brief (Datum.nr ⟨2026, 3, 2⟩) = false ∧ loonbedingVernietigd bron .werknemer (some beroep) .verweer (Datum.nr ⟨2035, 1, 1⟩) = true ∧
    loonbedingVernietigd bron .werkgever (some beroep) .verweer (Datum.nr ⟨2026, 3, 2⟩) = false := by cases bron <;> decide +kernel

/-! ## Inzage in de administratie (art. 7:619) -/

/-- Loon dat afhangt van een gegeven, zoals de omzet of de winst. -/
@[artikel "7:619" 1, artikel "7:624" 4]
structure Gegevensloon where
  /-- Het loon bestaat geheel of voor een deel in een bedrag dat van enig gegeven afhangt. -/
  afhankelijk : Bool := true
  /-- Dat gegeven moet uit de boeken, bescheiden of andere gegevensdragers van de werkgever kunnen blijken. -/
  uitAdministratie : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:619 lid 1 en 7:624 lid 4: valt dit loon onder de regels voor loon dat van de administratie afhangt? -/
@[artikel "7:619" 1, artikel "7:624" 4]
def Gegevensloon.valtEronder (l : Gegevensloon) : Bool := l.afhankelijk && l.uitAdministratie

/-- Art. 7:619 lid 1: van welke stukken kan overlegging worden verlangd? Die welke nodig zijn om het gegeven vast te stellen (`nodig`). -/
@[artikel "7:619" 1]
def art7_619_lid1_stukken {α : Type} (l : Gegevensloon) (nodig : α → Bool) (stukken : List α) : List α := if l.valtEronder then stukken.filter nodig else []

/-- Een beding over de overlegging (art. 7:619 lid 2 en 3). -/
@[artikel "7:619" 2, artikel "7:619" 3]
structure Inzagebeding where
  bron : Afspraakbron := .schriftelijk
  /-- Wie in plaats van de werknemer de stukken krijgt; `true`: een werknemer "die in dienst van de werkgever met de boekhouding [is] belast". `none`: niemand krijgt ze. -/
  aangewezene : Option Bool
  deriving DecidableEq, Repr

/-- Art. 7:619 lid 2 en 3: mag dit beding? Schriftelijk een ander aanwijzen mag, behalve de boekhouder van de werkgever; elk ander beding wijkt af van lid 1 of lid 2, tweede zin. -/
@[artikel "7:619" 2, artikel "7:619" 3]
def Inzagebeding.geldigheid (b : Inzagebeding) : Geldigheid := if b.bron == .schriftelijk && b.aangewezene == some false then .geldig else Arbeidsdwang.werknemerVernietigt.beding b.bron true

/-- Wie de bewijsstukken krijgt. -/
@[artikel "7:619" 1, artikel "7:619" 2]
inductive Inzagepersoon where
  | werknemer
  /-- "degene die hem overeenkomstig lid 2 vervangt" -/
  | vervanger
  deriving DecidableEq, Repr

/-- Art. 7:619 lid 1 tot en met 3: aan wie moet de werkgever de stukken overleggen? Een vernietigbaar beding geldt tot de werknemer het vernietigt. -/
@[artikel "7:619" 1, artikel "7:619" 2, artikel "7:619" 3]
def art7_619_ontvanger (beding : Option Inzagebeding) (vernietigd : Bool) : Option Inzagepersoon := match beding with
  | none => some .werknemer
  | some b => if b.geldigheid == .vernietigbaar && vernietigd then some .werknemer else b.aangewezene.map fun _ => .vervanger

/-- **Een accountant kan in de boeken kijken in plaats van de werknemer, de boekhouder van de baas niet.** Een mondelinge afspraak, of een beding dat niemand iets laat zien, kan de werknemer vernietigen; dan krijgt hij de stukken zelf. Aan een geldige aanwijzing verandert zijn vernietiging niets. -/
theorem art7_619_lid2_lid3 : ({ aangewezene := some false } : Inzagebeding).geldigheid = .geldig ∧ ({ aangewezene := some true } : Inzagebeding).geldigheid = .vernietigbaar ∧
    ({ bron := .mondeling, aangewezene := some false } : Inzagebeding).geldigheid = .vernietigbaar ∧ ({ bron := .cao, aangewezene := some false } : Inzagebeding).geldigheid = .vernietigbaar ∧ ({ aangewezene := none } : Inzagebeding).geldigheid = .vernietigbaar ∧
    art7_619_ontvanger none false = some .werknemer ∧ art7_619_ontvanger (some { aangewezene := none }) false = none ∧ art7_619_ontvanger (some { aangewezene := none }) true = some .werknemer ∧
    art7_619_ontvanger (some { aangewezene := some true }) false = some .vervanger ∧ art7_619_ontvanger (some { aangewezene := some true }) true = some .werknemer ∧ art7_619_ontvanger (some { aangewezene := some false }) true = some .vervanger := by decide

/-- **Alleen de stukken die nodig zijn**: wie een deel van de winst krijgt, kan de jaarrekening zien, niet de personeelsdossiers. Wie een vast loon heeft, ziet niets. -/
theorem art7_619_lid1_nodig : let nodig (s : String) := s == "jaarrekening"
    art7_619_lid1_stukken {} nodig ["jaarrekening", "personeelsdossier"] = ["jaarrekening"] ∧ art7_619_lid1_stukken { afhankelijk := false } nodig ["jaarrekening"] = [] ∧
    art7_619_lid1_stukken { uitAdministratie := false } nodig ["jaarrekening"] = [] := by decide

/-- Art. 7:619 lid 4: moet degene die de stukken krijgt, zwijgen? `verlangd`: de werkgever verlangde uitdrukkelijk geheimhouding. `tegenoverWerknemer`: het gaat om wat de vervanger aan de werknemer vertelt. `overWinst`: het betreft de winst in de onderneming of in een deel daarvan. -/
@[artikel "7:619" 4]
def art7_619_lid4_geheim (wie : Inzagepersoon) (verlangd tegenoverWerknemer overWinst : Bool) : Bool := verlangd && match wie with
  | .werknemer => !tegenoverWerknemer
  | .vervanger => !tegenoverWerknemer || overWinst

/-- **De accountant mag de werknemer alles vertellen behalve de winst.** Tegen anderen zwijgen zij allebei, als de werkgever dat verlangt. -/
theorem art7_619_lid4_winst : art7_619_lid4_geheim .vervanger true true false = false ∧ art7_619_lid4_geheim .vervanger true true true = true ∧ (∀ w, art7_619_lid4_geheim .vervanger true false w = true) ∧
    (∀ w, art7_619_lid4_geheim .werknemer true false w = true) ∧ ∀ p t w, art7_619_lid4_geheim p false t w = false := by
  refine ⟨rfl, rfl, by decide, by decide, fun _ _ _ => rfl⟩

/-! ## Hoe het loon wordt voldaan (art. 7:620) -/

/-- Art. 7:620 lid 2: "met ingang van de tweede komende betaaldag" na dag `verlangdOp`. De betaaldagen staan op volgorde. -/
@[artikel "7:620" 2]
def tweedeKomendeBetaaldag (betaaldagen : List Dag) (verlangdOp : Dag) : Option Dag := (betaaldagen.filter (verlangdOp < ·))[1]?

/-- Wat over de munt en de wijze van betaling geldt. -/
@[artikel "7:620" 1, artikel "7:620" 2]
structure Loonmunt where
  /-- Voldoening in buitenlands geld is overeengekomen. -/
  buitenlandsOvereengekomen : Bool := false
  /-- De dag waarop de werknemer Nederlands geld verlangde. -/
  nederlandsVerlangdOp : Option Dag := none
  betaaldagen : List Dag := []
  /-- Het gaat om minimumloon dat giraal moet worden voldaan (art. 7a Wet minimumloon en minimumvakantiebijslag; niet bij wie voor een natuurlijke persoon doorgaans op minder dan vier dagen per week in de huishouding werkt). -/
  alleenGiraal : Bool := false
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "7a" voor Loonmunt omdat "het minimumloon wordt in afwijking van art. 7:620 giraal voldaan"

/-- Art. 7:620 lid 2: kan het loon op dag `op` in buitenlands geld worden voldaan? -/
@[artikel "7:620" 2]
def Loonmunt.buitenlandsMag (m : Loonmunt) (op : Dag) : Bool := m.buitenlandsOvereengekomen && m.nederlandsVerlangdOp.all fun v => (tweedeKomendeBetaaldag m.betaaldagen v).all (op < ·)

/-- Een voldoening van loon. -/
@[artikel "7:620" 1, artikel "7:620" 2, artikel "7:620" 3]
inductive Loonvoldoening where
  /-- Geld: contant of giraal (art. 6:112 en 6:114). Bij Nederlands contant geld zegt `gangbaar` of het wettig betaalmiddel is. -/
  | inGeld (betaling : Geldbetaling) (nederlands : Bool)
  /-- Iets anders dan geld, op de wijze `uitgevoerd`. -/
  | inNatura (op : Dag) (uitgevoerd : String)
  deriving DecidableEq, Repr

/-- Art. 7:620 lid 3: hoe ander loon dan geld wordt voldaan: volgens afspraak, en anders volgens het gebruik. -/
@[artikel "7:620" 3]
def art7_620_lid3_wijze (overeengekomen : Option String) (gebruik : String) : String := overeengekomen.getD gebruik

/-- Art. 7:620: de dag waarop het loon volgens dit artikel is voldaan; `none`: niet volgens dit artikel. `wijze`: wat volgens lid 3 geldt. -/
@[artikel "7:620" 1, artikel "7:620" 2, artikel "7:620" 3, artikel "6:114" 1, artikel "6:114" 2]
def Loonvoldoening.volgens620 (v : Loonvoldoening) (m : Loonmunt) (wijze : String) : Option Dag := match v with
  | .inGeld b nederlands =>
    let contant := match b with | .contant .. => true | .giraal .. => false
    if contant && m.alleenGiraal then none else b.betaaldOp.filter fun d => nederlands || m.buitenlandsMag d
  | .inNatura op uitgevoerd => if uitgevoerd == wijze then some op else none

/-- **Betaald in zloty's zolang dat is afgesproken, tot de tweede betaaldag nadat de werknemer euro's vroeg.** Vraagt hij op 26 januari, een betaaldag, dan telt die dag niet mee: februari mag nog in zloty's, maart niet meer. Zolang de tweede betaaldag er niet is, mag het nog. De dagen zijn geteld vanaf 1 januari. -/
theorem art7_620_lid2_tweedeBetaaldag : let d (m : Nat) : Dag := [0, 26, 57, 85, 116].getD m 0
    let m : Loonmunt := { buitenlandsOvereengekomen := true, nederlandsVerlangdOp := some (d 1), betaaldagen := [d 1, d 2, d 3, d 4] }
    [d 1, d 2, d 3 - 1, d 3].map m.buitenlandsMag = [true, true, true, false] ∧ ({ m with nederlandsVerlangdOp := none } : Loonmunt).buitenlandsMag (d 4) = true ∧
    ({ m with nederlandsVerlangdOp := some (d 1 - 1) } : Loonmunt).buitenlandsMag (d 2) = false ∧ ({} : Loonmunt).buitenlandsMag (d 1) = false ∧
    ({ m with betaaldagen := [d 1, d 2] } : Loonmunt).buitenlandsMag (d 3) = true := by decide

/-- Art. 7:620 lid 2 met 6:124 en 6:126: het bedrag na omrekening, naar de koers van de dag van betaling. -/
@[artikel "7:620" 2, artikel "6:124", artikel "6:126"]
def art7_620_lid2_omgerekend (k : Koersbron) (loon : Nat) (betaaldag : Dag) : Nat := k.omgerekend loon betaaldag

/-- **De koers van de dag van betaling telt, niet die van de dag waarop het loon verschuldigd werd.** Een andere afgesproken koers gaat voor (art. 6:126). -/
theorem art7_620_lid2_koers (v : Dag) : let k : Koersbron := { verschaffing := fun d => if d ≤ v then 2300 else 2500 }
    art7_620_lid2_omgerekend k 100000 v = 23000 ∧ art7_620_lid2_omgerekend k 100000 (v + 1) = 25000 ∧ art7_620_lid2_omgerekend { k with anders := some fun _ => 2400 } 100000 v = 24000 := by
  have h : ¬ v + 1 ≤ v := Nat.not_succ_le_self v
  refine ⟨?_, ?_, ?_⟩ <;> simp only [art7_620_lid2_omgerekend, Koersbron.omgerekend, Koersbron.koers, Option.getD_none, Option.getD_some, h, Nat.le_refl, ite_true, ite_false]

/-- **Overmaken telt op de dag van bijschrijven, en contant betalen van loon dat giraal moet, telt niet.** Dollars zonder afspraak zijn geen voldoening. Loon in natura volgt de afspraak, en zonder afspraak het gebruik. -/
theorem art7_620_wijzen (d : Dag) (w : String) : (Loonvoldoening.inGeld (.giraal d (some (d + 2)) true false) true).volgens620 {} w = some (d + 2) ∧ (Loonvoldoening.inGeld (.contant d true) true).volgens620 {} w = some d ∧
    (Loonvoldoening.inGeld (.contant d true) true).volgens620 { alleenGiraal := true } w = none ∧ (Loonvoldoening.inGeld (.giraal d (some d) true false) true).volgens620 { alleenGiraal := true } w = some d ∧
    (Loonvoldoening.inGeld (.contant d true) false).volgens620 {} w = none ∧ (Loonvoldoening.inGeld (.contant d true) false).volgens620 { buitenlandsOvereengekomen := true } w = some d ∧
    (Loonvoldoening.inGeld (.giraal d (some d) true true) true).volgens620 {} w = none ∧ (Loonvoldoening.inNatura d "per week").volgens620 {} (art7_620_lid3_wijze (some "per maand") "per week") = none ∧
    (Loonvoldoening.inNatura d "per week").volgens620 {} (art7_620_lid3_wijze none "per week") = some d := by
  simp [Loonvoldoening.volgens620, Geldbetaling.betaaldOp, Loonmunt.buitenlandsMag, art7_620_lid3_wijze]

/-! ## Voldoening die niet bevrijdt (art. 7:621) -/

/-- Art. 7:621 lid 1: de dag waarop de werkgever door deze voldoening is bevrijd. `none`: niet, omdat de vorm niet mag (art. 7:617) of omdat anders is betaald dan art. 7:620 zegt, zoals met spullen in plaats van geld. -/
@[artikel "7:621" 1, artikel "7:617" 1, artikel "7:620" 1]
def art7_621_bevrijdendOp (vorm : Loonvorm) (v : Loonvoldoening) (m : Loonmunt) (wijze : String) : Option Dag :=
  let inGeld := match v with | .inGeld .. => true | .inNatura .. => false
  if vorm.toegestaan && (vorm == .geld) == inGeld then v.volgens620 m wijze else none

/-- Art. 7:621 lid 1, tweede zin: wat de werknemer nog kan vorderen: het verschuldigde loon, of bij een andere vorm dan geld de waarde van de prestatie (`verschuldigd`). Wat hij ontving, hoeft hij niet terug te geven; het gaat er dus niet af. -/
@[artikel "7:621" 1]
def art7_621_lid1_vordering (bevrijdendOp : Option Dag) (verschuldigd : Nat) : Nat := if bevrijdendOp.isSome then 0 else verschuldigd

/-- Art. 7:621 lid 2: wat de rechter toewijst. Hij kan beperken tot wat hem billijk voorkomt (`billijk`; `none`: hij beperkt niet), "maar uiterlijk tot" de schade van de werknemer. -/
@[artikel "7:621" 2]
def art7_621_lid2_toewijzing (vordering : Nat) (billijk : Option Nat) (schade : Nat) : Nat := billijk.elim vordering fun b => min vordering (max b schade)

/-- Art. 7:621 lid 3: de laatste dag van de vordering: "zes maanden na de dag waarop de niet-bevrijdende voldoening plaatsvindt", zonder stuiting of verlenging. -/
@[artikel "7:621" 3]
def art7_621_lid3_laatsteDag (voldoeningOp : Dag) : Dag := termijnEindeMaanden voldoeningOp 6

/-- **Wie loon uitbetaalt in bier, betaalt twee keer.** De werknemer houdt het bier en krijgt het hele loon. Ook geld vervangen door spullen bevrijdt niet, ook niet als die spullen als loonvorm hadden gemogen. -/
theorem art7_621_lid1_dubbel (d : Dag) (loon : Nat) : let bier : Loonvorm := .zaken true true true true false; let vlees : Loonvorm := .zaken true true true false false
    let vordering (vorm : Loonvorm) (v : Loonvoldoening) := art7_621_lid1_vordering (art7_621_bevrijdendOp vorm v {} "per week") loon
    vordering bier (.inNatura d "per week") = loon ∧ vordering vlees (.inNatura d "per week") = 0 ∧ vordering .geld (.inNatura d "per week") = loon ∧ vordering .geld (.inGeld (.contant d true) true) = 0 ∧ vordering .geld (.inGeld (.contant d true) false) = loon ∧
    vordering vlees (.inGeld (.contant d true) true) = loon := by
  simp [art7_621_lid1_vordering, art7_621_bevrijdendOp, Loonvorm.toegestaan, Loonvoldoening.volgens620, Geldbetaling.betaaldOp, Loonmunt.buitenlandsMag]

/-- **De rechter kan matigen, maar niet onder de schade.** Bij een vordering van € 2.000 en een schade van € 500 kan hij tot € 500 zakken, en niet tot € 100. Hij kan ook alles toewijzen, maar nooit meer dan is gevorderd. -/
theorem art7_621_lid2_bodem (v s b : Nat) : art7_621_lid2_toewijzing 200000 (some 10000) 50000 = 50000 ∧ art7_621_lid2_toewijzing 200000 (some 80000) 50000 = 80000 ∧ art7_621_lid2_toewijzing v none s = v ∧
    art7_621_lid2_toewijzing v (some b) s ≤ v ∧ (s ≤ v → s ≤ art7_621_lid2_toewijzing v (some b) s) := by
  refine ⟨by decide, by decide, rfl, Nat.min_le_left _ _, fun h => Nat.le_min.2 ⟨h, Nat.le_max_right _ _⟩⟩

/-- **De werknemer heeft zes maanden.** Voldoening op 31 augustus 2026: tot en met 28 februari 2027. Voldoening op 29 februari 2028: tot en met 31 augustus 2028, want de termijn begint op 1 maart. -/
theorem art7_621_lid3_grensdagen : let verjaard (v op : Datum) := isVerjaard (some (art7_621_lid3_laatsteDag v.nr)) op.nr
    verjaard ⟨2026, 8, 31⟩ ⟨2027, 2, 28⟩ = false ∧ verjaard ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = true ∧ verjaard ⟨2028, 2, 29⟩ ⟨2028, 8, 31⟩ = false ∧ verjaard ⟨2028, 2, 29⟩ ⟨2028, 9, 1⟩ = true ∧
    verjaard ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ = false ∧ verjaard ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ = true := by decide +kernel

/-! ## Waar contant loon wordt betaald (art. 7:622) -/

/-- De plaatsen waar contant loon kan worden voldaan. -/
@[artikel "7:622"]
inductive Loonplaats where
  /-- "ter plaatse waar de arbeid in de regel wordt verricht" -/
  | werkplek
  | kantoorWerkgever
  | woningWerknemer
  deriving DecidableEq, Repr

/-- Art. 7:622: waaruit kan de werkgever kiezen? Het kantoor mag alleen als het ligt in de gemeente waar de meerderheid van de werknemers woont. Bij girale betaling (`giraal`) geldt dit artikel niet. -/
@[artikel "7:622"]
def art7_622_keuze (giraal : Bool) (gemeenteKantoor : String) (woongemeenten : List String) : List Loonplaats := if giraal then [] else
  [.werkplek] ++ (if woongemeenten.length < 2 * woongemeenten.count gemeenteKantoor then [.kantoorWerkgever] else []) ++ [.woningWerknemer]

/-- **Precies de helft is geen meerderheid.** -/
theorem art7_622_meerderheid : art7_622_keuze false "Breda" ["Breda", "Breda", "Tilburg"] = [.werkplek, .kantoorWerkgever, .woningWerknemer] ∧ art7_622_keuze false "Breda" ["Breda", "Tilburg"] = [.werkplek, .woningWerknemer] ∧
    art7_622_keuze true "Breda" ["Breda"] = [] := by decide

/-- De plaats van betaling volgens Boek 6, met art. 7:622. De wet wijst zo zelf de plaatsen aan waar moet worden betaald (art. 6:115), en dan geldt de plaats van art. 6:116 niet, ook niet als de werknemer haar aanwees. De werkgever kiest: hij kan op elke plaats van `keuze` betalen. Wat al anders was overeengekomen
(`andersBepaald`, `ookToegestaan`), blijft staan; volgens art. 6:115 kan een andere plaats ook uit de wet of een gewoonte volgen. `waar`: waar elke plaats ligt. Bij girale betaling is `keuze` leeg en verandert er niets. -/
@[artikel "7:622", artikel "6:115"]
def art7_622_geldschuldplaats (b : Geldschuldplaats) (keuze : List Loonplaats) (waar : Loonplaats → Betaalplek) : Geldschuldplaats :=
  if b.andersBepaald.isSome then b else { b with andersBepaald := keuze.head?.map waar, ookToegestaan := b.ookToegestaan ++ keuze.map waar }

/-- Waar de werkplek, het kantoor en de woning in de voorbeelden liggen. -/
def voorbeeldplaats : Loonplaats → Betaalplek
  | .werkplek => ⟨"NL", "Tilburg, fabriek"⟩
  | .kantoorWerkgever => ⟨"NL", "Breda, kantoor"⟩
  | .woningWerknemer => ⟨"NL", "Tilburg, thuis"⟩

/-- **Zonder 7:622 zou de werkgever contant loon bij de werknemer thuis moeten brengen** (art. 6:116). Nu kan hij het ook op het werk uitbetalen, maar niet op een kantoor in een andere gemeente. -/
theorem art7_622_ophalen : let thuis := voorbeeldplaats .woningWerknemer; let b : Geldschuldplaats := { woonplaatsBijOntstaan := thuis, woonplaatsNu := thuis }
    let met := art7_622_geldschuldplaats b (art7_622_keuze false "Breda" ["Tilburg", "Tilburg", "Breda"]) voorbeeldplaats
    [Loonplaats.werkplek, .kantoorWerkgever, .woningWerknemer].map (fun p => (b.magBetalenOp (voorbeeldplaats p), met.magBetalenOp (voorbeeldplaats p))) = [(false, true), (false, false), (true, true)] := by decide

/-- **De werknemer kan niet eisen dat zijn loon contant in een café wordt betaald.** Volgens art. 6:116 lid 2 zou hij dat kunnen aanwijzen, maar 7:622 laat alleen de werkgever kiezen, en alleen uit de lijst. Is het café samen afgesproken, dan kan het wel, en bij girale betaling verandert 7:622 niets. -/
theorem art7_622_geslotenLijst : let cafe : Betaalplek := ⟨"NL", "Tilburg, café"⟩; let thuis := voorbeeldplaats .woningWerknemer
    let b : Geldschuldplaats := { woonplaatsBijOntstaan := thuis, woonplaatsNu := thuis, aangewezen := some cafe }
    let keuze (giraal : Bool) := art7_622_keuze giraal "Breda" ["Breda"]; let met (b : Geldschuldplaats) := art7_622_geldschuldplaats b (keuze false) voorbeeldplaats
    b.magBetalenOp cafe = true ∧ (met b).magBetalenOp cafe = false ∧ [Loonplaats.werkplek, .kantoorWerkgever, .woningWerknemer].map (fun p => (met b).magBetalenOp (voorbeeldplaats p)) = [true, true, true] ∧
    (met { b with ookToegestaan := [cafe] }).magBetalenOp cafe = true ∧ (met { b with andersBepaald := some cafe }).plaats = cafe ∧ (met { b with andersBepaald := some cafe }).magBetalenOp thuis = false ∧
    art7_622_geldschuldplaats b (keuze true) voorbeeldplaats = b := by decide

/-! ## Op tijd (art. 7:616) -/

/-- Art. 7:616: heeft de werkgever "zijn loon op de bepaalde tijd" voldaan? Alleen een bevrijdende voldoening telt (art. 7:621). De dag volgt uit art. 7:623 en 7:624. -/
@[artikel "7:616"]
def art7_616_nagekomen (bepaaldeDag : Dag) (bevrijdendOp : Option Dag) : Bool := bevrijdendOp.any fun d => decide (d ≤ bepaaldeDag)

/-- **Een overboeking op de betaaldag die een dag later aankomt, is te laat, en betalen in spullen is helemaal niet betalen.** -/
theorem art7_616_opTijd (d : Dag) : let dag (v : Loonvoldoening) := art7_621_bevrijdendOp .geld v {} ""
    art7_616_nagekomen d (dag (.inGeld (.giraal d (some d) true false) true)) = true ∧ art7_616_nagekomen d (dag (.inGeld (.giraal d (some (d + 1)) true false) true)) = false ∧ art7_616_nagekomen d (dag (.inNatura d "")) = false := by
  simp [art7_616_nagekomen, art7_621_bevrijdendOp, Loonvorm.toegestaan, Loonvoldoening.volgens620, Geldbetaling.betaaldOp]

end Wetgeving.BurgerlijkWetboek
