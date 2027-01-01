import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidBedingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OpzegverbodZiekte

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: wanneer de werkgever mag opzeggen (art. 7:669)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De namen van de gronden staan in `OntslagBegrippen.lean` (`RedelijkeOntslaggrond`); hier staan hun voorwaarden. Of er toestemming of instemming nodig is, zegt art. 7:671 (`OpzeggingMetInstemming.lean`).

**Lezingen.**
1. *Herplaatsing bij verwijtbaar handelen (lid 1).* Zij vervalt alleen als aan onderdeel e zelf is voldaan. Is verwijtbaar gedrag één deel van een combinatie (onderdeel i), dan moet de werkgever herplaatsing gewoon nagaan. Andere lezing: ook dan ligt zij niet in de rede.
2. *26 weken bezien (lid 3 onder a).* Die eis hoort bij maatregelen voor een doelmatige bedrijfsvoering. Stopt de onderneming, dan geldt zij niet.
3. *Binnen die periode niet in aangepaste vorm (lid 3 onder b en c).* Dezelfde 26 of 6 weken. Onderdeel f kent geen periode.
4. *De AOW-leeftijd (lid 3 onder b en c).* Beslissend is of de werknemer haar heeft bereikt op de dag van opzegging.
5. *Onvoldoende zorg (lid 3 onder c en d).* De opzegging strandt alleen als het uitvallen of de ongeschiktheid daarvan het gevolg is.
6. *Combinatie (lid 3 onder i).* Voor elk onderdeel zijn omstandigheden nodig, maar er hoeft niet aan het hele onderdeel te zijn voldaan. Een omstandigheid uit onderdeel a, b of f telt niet mee en staat de combinatie ook niet in de weg.
7. *Een leeftijd (lid 4).* Hebben partijen een leeftijd afgesproken waarop de overeenkomst eindigt, dan geldt die in plaats van de AOW-leeftijd, zowel voor de ingang als voor de opzegging. De overeenkomst is ervoor ingegaan als haar eerste dag eerder ligt dan de dag waarop hij die leeftijd bereikt. Opzeggen vóór die dag kan alleen in verband daarmee.
8. *Naast een redelijke grond (lid 4).* "eveneens": lid 4 vraagt geen redelijke grond en geen herplaatsing.
9. *Tijdens de proeftijd (lid 7).* Ook een opzegging voor de eerste werkdag valt eronder, zodra een proeftijd is bedongen: art. 7:676 lid 1 geeft de bevoegdheid "zolang die tijd niet is verstreken". Andere lezing: de proeftijd begint pas met het werk, en daarvoor gelden de gewone regels.

**Invoer.** De oordelen die de wet vraagt, zoals wat redelijkerwijs van de werkgever is te vergen. De redelijke termijn voor herplaatsing en de volgorde van opzegging (lid 5): de Ontslagregeling staat niet in Lean. Of een functie "passend" is, hoort daar ook bij.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De redelijke gronden (art. 7:669 lid 3) -/

/-- Waarom arbeidsplaatsen vervallen (art. 7:669 lid 3 onder a). -/
@[artikel "7:669" 3]
inductive Vervaloorzaak where
  /-- "als gevolg van de beëindiging van de werkzaamheden van de onderneming" -/
  | eindeOnderneming
  /-- "als gevolg van het wegens bedrijfseconomische omstandigheden treffen van maatregelen voor een doelmatige bedrijfsvoering". `wekenBezien`: over hoeveel toekomstige weken is bekeken of zij "noodzakelijkerwijs" vervallen (`noodzakelijk`). -/
  | maatregelen (bedrijfseconomisch doelmatig noodzakelijk : Bool) (wekenBezien : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 3 onder a: is dit vervallen van arbeidsplaatsen een redelijke grond? -/
@[artikel "7:669" 3]
def Vervaloorzaak.voldoet : Vervaloorzaak → Bool
  | .eindeOnderneming => true
  | .maatregelen bedrijfseconomisch doelmatig noodzakelijk weken => bedrijfseconomisch && doelmatig && noodzakelijk && decide (26 ≤ weken)

/-- Wat er van een zieke werknemer is te verwachten (art. 7:669 lid 3 onder b en c). -/
@[artikel "7:669" 3]
structure Herstelvooruitzicht where
  /-- Over hoeveel weken vanaf nu aannemelijk is dat er "geen herstel zal optreden". -/
  wekenGeenHerstel : Nat
  /-- Over hoeveel weken vanaf nu aannemelijk is dat de bedongen arbeid "niet in aangepaste vorm kan worden verricht". -/
  wekenNietAangepast : Nat
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 3 onder b en c: over hoeveel weken wordt vooruitgekeken? -/
@[artikel "7:669" 3]
def herstelperiodeInWeken (aow : Bool) : Nat := if aow then 6 else 26

/-- Art. 7:669 lid 3 onder b en c: geen herstel en geen aangepaste arbeid binnen de periode. -/
@[artikel "7:669" 3]
def Herstelvooruitzicht.zonderUitzicht (h : Herstelvooruitzicht) (aow : Bool) : Bool :=
  decide (herstelperiodeInWeken aow ≤ h.wekenGeenHerstel) && decide (herstelperiodeInWeken aow ≤ h.wekenNietAangepast)

/-- De feiten en oordelen bij een grond van art. 7:669 lid 3. `nietTeVergen`: "van de werkgever in redelijkheid niet kan worden gevergd de arbeidsovereenkomst te laten voortduren". -/
@[artikel "7:669" 3]
inductive Ontslagomstandigheden where
  /-- a -/
  | vervallen (oorzaak : Vervaloorzaak)
  /-- b: `nietInStaat`: door ziekte of gebreken "niet meer in staat … de bedongen arbeid te verrichten". -/
  | langdurigZiek (nietInStaat : Bool) (vooruitzicht : Herstelvooruitzicht)
  /-- c: bij regelmaat uitvallen door ziekte of gebreken. `onaanvaardbareGevolgen`: voor de bedrijfsvoering; `doorArbeidsomstandigheden`: het gevolg van onvoldoende zorg van de werkgever daarvoor. -/
  | regelmatigZiek (bijRegelmaat onaanvaardbareGevolgen doorArbeidsomstandigheden : Bool) (vooruitzicht : Herstelvooruitzicht)
  /-- d: `doorZiekte`: de ongeschiktheid komt door ziekte of gebreken; `tijdigGemeld`: de werkgever stelde hem "hiervan tijdig in kennis"; `konVerbeteren`: hij kreeg "in voldoende mate" de gelegenheid; `doorScholing` en `doorArbeidsomstandigheden`: het gevolg van onvoldoende zorg van de werkgever daarvoor. -/
  | ongeschikt (isOngeschikt doorZiekte tijdigGemeld konVerbeteren doorScholing doorArbeidsomstandigheden : Bool)
  /-- e: "verwijtbaar handelen of nalaten van de werknemer". -/
  | verwijtbaar (isVerwijtbaar nietTeVergen : Bool)
  /-- f: hij weigert de bedongen arbeid "wegens een ernstig gewetensbezwaar". `nietAangepast`: aannemelijk is dat zij niet in aangepaste vorm kan worden verricht. -/
  | gewetensbezwaar (weigert ernstig nietAangepast : Bool)
  /-- g: "een verstoorde arbeidsverhouding". -/
  | verstoord (isVerstoord nietTeVergen : Bool)
  /-- h: `andereDanGenoemd`: andere omstandigheden dan in a tot en met g. -/
  | overig (andereDanGenoemd nietTeVergen : Bool)
  /-- i: omstandigheden uit de genoemde gronden. -/
  | combinatie (uit : List RedelijkeOntslaggrond) (nietTeVergen : Bool)
  deriving DecidableEq, Repr

/-- Bij welke grond van art. 7:669 lid 3 dit hoort. -/
@[artikel "7:669" 3]
def Ontslagomstandigheden.grond : Ontslagomstandigheden → RedelijkeOntslaggrond
  | .vervallen .. => .a | .langdurigZiek .. => .b | .regelmatigZiek .. => .c | .ongeschikt .. => .d | .verwijtbaar .. => .e
  | .gewetensbezwaar .. => .f | .verstoord .. => .g | .overig .. => .h | .combinatie .. => .i

/-- Art. 7:669 lid 3: is er op dag `op` een redelijke grond? `ziekte`: het ziekteverloop, voor de periode van art. 7:670 lid 1 en 11 en de AOW-leeftijd. -/
@[artikel "7:669" 3]
def Ontslagomstandigheden.redelijk (o : Ontslagomstandigheden) (ziekte : Ziekteverloop) (op : Dag) : Bool :=
  let aow := ziekte.aow.any (· ≤ op)
  match o with
  | .vervallen oorzaak => oorzaak.voldoet
  | .langdurigZiek nietInStaat v => nietInStaat && ziekte.termijnVerstreken op && v.zonderUitzicht aow
  | .regelmatigZiek regelmaat gevolgen arbo v => regelmaat && gevolgen && !arbo && v.zonderUitzicht aow
  | .ongeschikt is doorZiekte gemeld verbeteren scholing arbo => is && !doorZiekte && gemeld && verbeteren && !scholing && !arbo
  | .verwijtbaar is nietTeVergen | .verstoord is nietTeVergen | .overig is nietTeVergen => is && nietTeVergen
  | .gewetensbezwaar weigert ernstig nietAangepast => weigert && ernstig && nietAangepast
  | .combinatie uit nietTeVergen => decide (2 ≤ (uit.filter (·.combineerbaar)).eraseDups.length) && nietTeVergen

/-- **Een reorganisatie moet over ten minste 26 weken noodzakelijk blijken**; wie zijn bedrijf sluit, hoeft dat niet te laten zien. -/
theorem art7_669_lid3_a (z : Ziekteverloop) (op : Dag) (n : Nat) : let r (b d k : Bool) (n : Nat) := (Ontslagomstandigheden.vervallen (.maatregelen b d k n)).redelijk z op
    (r true true true n = true ↔ 26 ≤ n) ∧ r false true true n = false ∧ r true false true n = false ∧ r true true false n = false ∧ (Ontslagomstandigheden.vervallen .eindeOnderneming).redelijk z op = true := by
  simp [Ontslagomstandigheden.redelijk, Vervaloorzaak.voldoet]

/-- **Ontslag wegens langdurige ziekte kan pas na twee jaar, en alleen als herstel binnen 26 weken niet is te verwachten.** Kan hij binnen die tijd aangepast werk doen, dan ook niet. Legde het UWV de werkgever een verlenging op, dan moet hij die eerst uitzitten. Na de AOW-leeftijd is het zes weken ziek en zes weken vooruitkijken. -/
theorem art7_669_lid3_b : let z := voorbeeldZiek ⟨2024, 1, 1⟩
    let r (z : Ziekteverloop) (op : Datum) (h a : Nat) := (Ontslagomstandigheden.langdurigZiek true ⟨h, a⟩).redelijk z op.nr
    r z ⟨2025, 12, 31⟩ 26 26 = false ∧ r z ⟨2026, 1, 1⟩ 26 26 = true ∧ r z ⟨2026, 1, 1⟩ 25 26 = false ∧ r z ⟨2026, 1, 1⟩ 26 25 = false ∧ r { z with verlengingen := [{ eersteDag := Datum.nr ⟨2024, 1, 1⟩, wiaTekortWerkgever := 364 }] } ⟨2026, 1, 1⟩ 26 26 = false ∧
    (Ontslagomstandigheden.langdurigZiek false ⟨26, 26⟩).redelijk z (Datum.nr ⟨2026, 1, 1⟩) = false ∧
    (let z := { voorbeeldZiek ⟨2026, 3, 1⟩ with aow := some (Datum.nr ⟨2026, 3, 1⟩) }; r z ⟨2026, 4, 11⟩ 6 6 = false ∧ r z ⟨2026, 4, 12⟩ 6 6 = true ∧ r z ⟨2026, 4, 12⟩ 5 6 = false ∧ r z ⟨2026, 4, 12⟩ 6 5 = false) := by decide +kernel

/-- **Wie steeds kort ziek is, kan om die reden worden ontslagen, maar niet als het werk zelf hem ziek maakt.** De twee jaren hoeven niet voorbij te zijn. Ook hier moet herstel binnen 26 weken, of na de AOW-leeftijd binnen zes, niet te verwachten zijn. -/
theorem art7_669_lid3_c (op : Dag) : let r (b g a : Bool) (aow : Option Dag) (h k : Nat) := (Ontslagomstandigheden.regelmatigZiek b g a ⟨h, k⟩).redelijk { aow := aow } op
    r true true false none 26 26 = true ∧ r false true false none 26 26 = false ∧ r true false false none 26 26 = false ∧ r true true true none 26 26 = false ∧
    r true true false none 25 26 = false ∧ r true true false none 26 25 = false ∧ r true true false (some op) 6 6 = true ∧ r true true false (some op) 5 6 = false ∧ r true true false (some (op + 1)) 6 6 = false := by
  have h : ¬ op + 1 ≤ op := Nat.not_succ_le_self op
  simp [Ontslagomstandigheden.redelijk, Herstelvooruitzicht.zonderUitzicht, herstelperiodeInWeken, h]

/-- **Slecht functioneren is pas een grond als de werknemer het op tijd hoorde en zich kon verbeteren.** Komt het door ziekte, door te weinig scholing of door slechte arbeidsomstandigheden, dan is het geen grond. Alle zes de eisen tellen. -/
theorem art7_669_lid3_d (z : Ziekteverloop) (op : Dag) (is ziek gemeld verbeteren scholing arbo : Bool) :
    (Ontslagomstandigheden.ongeschikt is ziek gemeld verbeteren scholing arbo).redelijk z op = true ↔ is = true ∧ ziek = false ∧ gemeld = true ∧ verbeteren = true ∧ scholing = false ∧ arbo = false := by
  cases is <;> cases ziek <;> cases gemeld <;> cases verbeteren <;> cases scholing <;> cases arbo <;> simp [Ontslagomstandigheden.redelijk]

/-- **Een gewetensbezwaar moet ernstig zijn, en aangepast werk gaat voor.** Bij verwijtbaar gedrag, een verstoorde verhouding en andere omstandigheden is de vraag steeds of de werkgever nog verder moet. -/
theorem art7_669_lid3_efgh (z : Ziekteverloop) (op : Dag) (w e n : Bool) :
    ((Ontslagomstandigheden.gewetensbezwaar w e n).redelijk z op = true ↔ w = true ∧ e = true ∧ n = true) ∧
    ([Ontslagomstandigheden.verwijtbaar w n, .verstoord w n, .overig w n].map (·.redelijk z op) = List.replicate 3 (w && n)) := by
  cases w <;> cases e <;> cases n <;> simp [Ontslagomstandigheden.redelijk]

/-- **Twee halve gronden kunnen samen een hele zijn, maar niet met een reorganisatie, langdurige ziekte of een gewetensbezwaar.** Twee keer dezelfde grond is geen combinatie. -/
theorem art7_669_lid3_i (z : Ziekteverloop) (op : Dag) (grond : RedelijkeOntslaggrond) (h : grond.combineerbaar = false) : let r (l : List RedelijkeOntslaggrond) (n : Bool) := (Ontslagomstandigheden.combinatie l n).redelijk z op
    r [.d, .g] true = true ∧ r [.c, .e, .h] true = true ∧ r [.d, .g] false = false ∧ r [.d] true = false ∧ r [.d, .d] true = false ∧ r [.d, grond] true = false ∧ r [grond, .d, .e] true = true := by
  cases grond <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Elke grond van de wet heeft zijn eigen omstandigheden.** -/
theorem Ontslagomstandigheden.gronden (v : Vervaloorzaak) (h : Herstelvooruitzicht) (l : List RedelijkeOntslaggrond) (b : Bool) :
    ([.vervallen v, .langdurigZiek b h, .regelmatigZiek b b b h, .ongeschikt b b b b b b, .verwijtbaar b b, .gewetensbezwaar b b b, .verstoord b b, .overig b b, .combinatie l b] : List Ontslagomstandigheden).map (·.grond) =
      [.a, .b, .c, .d, .e, .f, .g, .h, .i] := rfl

/-! ## Herplaatsen en opzeggen (art. 7:669 lid 1, 2 en 7) -/

/-- Of de werknemer "in een andere passende functie" kan worden herplaatst (art. 7:669 lid 1). Termijnen in dagen. -/
@[artikel "7:669" 1, artikel "7:669" 5]
structure Herplaatsing where
  /-- Over hoeveel dagen er een passende functie is die hij zonder scholing kan doen; `none`: die is er niet. -/
  zonderScholing : Option Nat := none
  /-- Over hoeveel dagen er een is die hij "met behulp van scholing" kan doen. -/
  metScholing : Option Nat := none
  /-- De "redelijke termijn" volgens de regels van de Minister (lid 5 onder a). -/
  redelijkeTermijn : Nat
  /-- Herplaatsing ligt om een andere reden niet in de rede (oordeel). -/
  nietInDeRede : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 1: is herplaatsing binnen de redelijke termijn mogelijk, "al dan niet met behulp van scholing"? -/
@[artikel "7:669" 1]
def Herplaatsing.mogelijk (h : Herplaatsing) : Bool := h.zonderScholing.any (· ≤ h.redelijkeTermijn) || h.metScholing.any (· ≤ h.redelijkeTermijn)

/-- Een werknemer die de werkgever wil ontslaan om een redelijke grond. -/
@[artikel "7:669" 1, artikel "7:669" 2]
structure Grondgeval where
  omstandigheden : Ontslagomstandigheden
  ziekte : Ziekteverloop := {}
  herplaatsing : Herplaatsing
  /-- Lid 2: hij "een geestelijk ambt bekleedt". -/
  geestelijkAmbt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 1, tweede zin, en lid 2: staat herplaatsing op dag `op` niet in de weg? -/
@[artikel "7:669" 1, artikel "7:669" 2]
def Grondgeval.herplaatsingGeenBeletsel (g : Grondgeval) (op : Dag) : Bool :=
  g.geestelijkAmbt || (g.omstandigheden.grond == .e && g.omstandigheden.redelijk g.ziekte op) || !g.herplaatsing.mogelijk || g.herplaatsing.nietInDeRede

/-- Art. 7:669 lid 1 tot en met 3: kan de werkgever op dag `op` opzeggen om een redelijke grond? -/
@[artikel "7:669" 1, artikel "7:669" 2, artikel "7:669" 3]
def Grondgeval.opzegbaar (g : Grondgeval) (op : Dag) : Bool := g.omstandigheden.redelijk g.ziekte op && g.herplaatsingGeenBeletsel op

/-- **Is er over een maand een passende functie vrij, dan gaat die voor ontslag**, ook als daar een cursus voor nodig is. Duurt het langer dan de redelijke termijn of ligt het niet in de rede, dan niet. -/
theorem art7_669_lid1_herplaatsing (op : Dag) : let g (h : Herplaatsing) : Grondgeval := { omstandigheden := .vervallen .eindeOnderneming, herplaatsing := h }
    (g { redelijkeTermijn := 30 }).opzegbaar op = true ∧ (g { redelijkeTermijn := 30, zonderScholing := some 30 }).opzegbaar op = false ∧ (g { redelijkeTermijn := 30, metScholing := some 30 }).opzegbaar op = false ∧
    (g { redelijkeTermijn := 30, zonderScholing := some 31, metScholing := some 31 }).opzegbaar op = true ∧ (g { redelijkeTermijn := 30, zonderScholing := some 1, nietInDeRede := true }).opzegbaar op = true := by
  simp [Grondgeval.opzegbaar, Grondgeval.herplaatsingGeenBeletsel, Ontslagomstandigheden.redelijk, Ontslagomstandigheden.grond, Vervaloorzaak.voldoet, Herplaatsing.mogelijk]

/-- **Wie steelt, hoeft niet te worden herplaatst, en een geestelijke ook niet.** Is verwijtbaar gedrag maar een deel van een combinatie, dan blijft herplaatsing nodig. Zonder redelijke grond helpt geen van beide. -/
theorem art7_669_lid1_lid2_geenHerplaatsing (op : Dag) : let h : Herplaatsing := { redelijkeTermijn := 30, zonderScholing := some 1 }
    let g (o : Ontslagomstandigheden) (ambt : Bool) := ({ omstandigheden := o, herplaatsing := h, geestelijkAmbt := ambt } : Grondgeval).opzegbaar op
    g (.verwijtbaar true true) false = true ∧ g (.verwijtbaar true false) false = false ∧ g (.verstoord true true) false = false ∧ g (.verstoord true true) true = true ∧ g (.verstoord true false) true = false ∧
    g (.combinatie [.e, .g] true) false = false := by
  simp [Grondgeval.opzegbaar, Grondgeval.herplaatsingGeenBeletsel, Ontslagomstandigheden.redelijk, Ontslagomstandigheden.grond, Herplaatsing.mogelijk]

/-! ## Opzeggen wegens de leeftijd (art. 7:669 lid 4) -/

/-- Een opzegging in verband met de leeftijd van de werknemer (art. 7:669 lid 4). -/
@[artikel "7:669" 4]
structure Leeftijdsontslag where
  /-- De dag waarop de arbeidsovereenkomst is ingegaan. -/
  ingang : Dag
  /-- De dag waarop hij de AOW-leeftijd bereikt. -/
  aow : Dag
  /-- De dag waarop hij de "tussen partijen overeengekomen leeftijd waarop de arbeidsovereenkomst eindigt" bereikt; `none`: er is geen andere leeftijd overeengekomen. -/
  overeengekomen : Option Dag := none
  /-- "schriftelijk anders is overeengekomen" -/
  schriftelijkAnders : Bool := false
  /-- De opzegging geschiedt "in verband met" het bereiken van de leeftijd. -/
  inVerband : Bool := true
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Leeftijdsontslag omdat "art. 7:669 lid 4: de pensioengerechtigde leeftijd"

/-- Art. 7:669 lid 4: de dag waarop hij de leeftijd bereikt waar het om gaat. -/
@[artikel "7:669" 4]
def Leeftijdsontslag.grens (l : Leeftijdsontslag) : Dag := l.overeengekomen.getD l.aow

/-- Art. 7:669 lid 4: kan de werkgever op dag `op` om de leeftijd opzeggen? -/
@[artikel "7:669" 4]
def Leeftijdsontslag.opzegbaar (l : Leeftijdsontslag) (op : Dag) : Bool := !l.schriftelijkAnders && decide (l.ingang < l.grens) && (decide (l.grens ≤ op) || l.inVerband)

/-- **Wie na zijn AOW-leeftijd is aangenomen, kan niet om zijn leeftijd worden ontslagen**, en wie op die dag zelf begon ook niet. Spraken partijen 70 jaar af, dan telt die leeftijd. Is op papier iets anders afgesproken, dan vervalt deze mogelijkheid. -/
theorem art7_669_lid4_leeftijd : let l (ingang : Datum) : Leeftijdsontslag := { ingang := ingang.nr, aow := Datum.nr ⟨2026, 6, 1⟩, inVerband := false }; let o (l : Leeftijdsontslag) (op : Datum) := l.opzegbaar op.nr
    o (l ⟨2026, 5, 31⟩) ⟨2026, 6, 1⟩ = true ∧ o (l ⟨2026, 6, 1⟩) ⟨2026, 9, 1⟩ = false ∧ o (l ⟨2010, 1, 1⟩) ⟨2026, 5, 31⟩ = false ∧ o { l ⟨2010, 1, 1⟩ with inVerband := true } ⟨2026, 3, 1⟩ = true ∧
    o { l ⟨2010, 1, 1⟩ with schriftelijkAnders := true } ⟨2026, 9, 1⟩ = false ∧ o { l ⟨2010, 1, 1⟩ with overeengekomen := some (Datum.nr ⟨2029, 6, 1⟩) } ⟨2029, 5, 31⟩ = false ∧
    o { l ⟨2027, 1, 1⟩ with overeengekomen := some (Datum.nr ⟨2029, 6, 1⟩) } ⟨2029, 6, 1⟩ = true ∧ o { l ⟨2025, 1, 1⟩ with overeengekomen := some (Datum.nr ⟨2024, 6, 1⟩) } ⟨2026, 9, 1⟩ = false := by decide +kernel

/-! ## Het hele artikel -/

/-- Valt dag `op` in de proeftijd? `laatste`: de laatste dag van een geldig bedongen proeftijd; art. 7:652 geeft die met `Proeftijdbeding.overgebleven`. `none`: er is geen proeftijd. Ook een dag voor de eerste werkdag telt (lezing 9). -/
@[artikel "7:669" 7, artikel "7:670a" 2, artikel "7:671" 1]
def tijdensProeftijd (laatste : Option Dag) (op : Dag) : Bool := laatste.any (op ≤ ·)

/-- Art. 7:669: staat dit artikel de opzegging op dag `op` toe? Om een redelijke grond, of "eveneens" om de leeftijd; tijdens de proeftijd is het artikel "niet van toepassing". -/
@[artikel "7:669" 1, artikel "7:669" 4, artikel "7:669" 7]
def art7_669_toegestaan (grond : Option Grondgeval) (leeftijd : Option Leeftijdsontslag) (proeftijdTot : Option Dag) (op : Dag) : Bool :=
  tijdensProeftijd proeftijdTot op || grond.any (·.opzegbaar op) || leeftijd.any (·.opzegbaar op)

/-- **In de proeftijd is geen reden nodig, tot en met de laatste dag.** Daarna wel: een redelijke grond, of de leeftijd. Om de leeftijd kan de werkgever opzeggen zonder redelijke grond en zonder herplaatsing. -/
theorem art7_669_heleArtikel (g : Grondgeval) (l : Leeftijdsontslag) (op : Dag) (hg : g.opzegbaar op = false) (hl : l.opzegbaar op = true) :
    art7_669_toegestaan none none (some op) op = true ∧ art7_669_toegestaan none none (some op) (op + 1) = false ∧ art7_669_toegestaan (some g) none none op = false ∧ art7_669_toegestaan (some g) (some l) none op = true := by
  simp [art7_669_toegestaan, tijdensProeftijd, hg, hl]

/-- **Wie nog niet is begonnen, kan al worden opgezegd alsof hij in zijn proeftijd zit.** De proeftijd is dan nog niet verstreken. Zonder proeftijd kan dat niet. -/
theorem art7_669_lid7_voorEersteWerkdag (d : Arbeidscontract) (laatste op : Dag) (h : op < d.ingang) (k : d.ingang ≤ laatste) : d.loopt op = false ∧ art7_669_toegestaan none none (some laatste) op = true ∧ art7_669_toegestaan none none none op = false := by
  have a : op ≤ laatste := Nat.le_of_lt (Nat.lt_of_lt_of_le h k)
  have b : ¬ d.ingang ≤ op := Nat.not_le.2 h
  simp [Arbeidscontract.loopt, art7_669_toegestaan, tijdensProeftijd, a, b]

/-- **Een proeftijd die een dag te lang is, geeft de werkgever helemaal geen vrije hand.** Zij is volgens art. 7:652 lid 8 nietig, en dan heeft hij vanaf de eerste dag een redelijke grond nodig. Een geldige proeftijd telt vanaf de eerste werkdag op dezelfde dagen als bij art. 7:652, en daarvoor ook al (lezing 9). -/
theorem art7_669_lid7_en_7_652 (p : Proeftijdbeding) (op : Dag) : (p.contract.van ≤ op → tijdensProeftijd p.overgebleven op = p.loopt op) ∧ (p.geldigheid = .nietig → art7_669_toegestaan none none p.overgebleven op = false) ∧
    (op < p.contract.van → tijdensProeftijd p.overgebleven op = p.overgebleven.isSome) := by
  refine ⟨fun h => by simp [tijdensProeftijd, Proeftijdbeding.loopt, h], fun h => ?_, fun h => ?_⟩
  · have n : p.overgebleven = none := by simp [Proeftijdbeding.overgebleven, h]
    simp [art7_669_toegestaan, tijdensProeftijd, n]
  · by_cases k : p.geldigheid = .geldig ∧ p.contract.van ≤ p.totEnMet .werknemer
    · simp [tijdensProeftijd, Proeftijdbeding.overgebleven, k, Nat.le_trans (Nat.le_of_lt h) k.2]
    · simp [tijdensProeftijd, Proeftijdbeding.overgebleven, k]

/-! ## De volgorde van opzegging (art. 7:669 lid 5 en 6) -/

/-- Welke regels de volgorde van opzegging bepalen als arbeidsplaatsen vervallen. -/
@[artikel "7:669" 5, artikel "7:669" 6]
inductive Ontslagvolgorde where
  /-- De ministeriële regeling (lid 5 onder b). -/
  | ministerieel
  /-- De andere regels uit de cao of de regeling (lid 6). -/
  | eigen
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 5 en 6: welke regels gelden voor de volgorde? `andereRegels`: waar andere regels staan; `commissie`: daarin is ook een onafhankelijke commissie als bedoeld in art. 7:671a lid 2 aangewezen; dat rekent `Ontslagcommissie.aangewezen` uit (`Ontslagtoestemming.lean`, dat op dit bestand steunt), en `art7_671a_lid2_en_7_669` vult het hier in. `none`: bij een andere grond dan het vervallen van arbeidsplaatsen is er geen volgorde. -/
@[artikel "7:669" 5, artikel "7:669" 6]
def art7_669_lid6_volgorde (grond : RedelijkeOntslaggrond) (andereRegels : Option Afspraakbron) (commissie : Bool) : Option Ontslagvolgorde :=
  if grond != .a then none else if andereRegels.any collectieveBronnen.contains && commissie then some .eigen else some .ministerieel

/-- **Een cao kan zelf bepalen wie het eerst weg moet, maar alleen als zij ook een ontslagcommissie aanwijst.** Een afspraak met de werknemer zelf kan dat niet. -/
theorem art7_669_lid6_cao (grond : RedelijkeOntslaggrond) (b : Option Afspraakbron) (c : Bool) : art7_669_lid6_volgorde .a (some .cao) true = some .eigen ∧ art7_669_lid6_volgorde .a (some .bestuursorgaan) true = some .eigen ∧
    art7_669_lid6_volgorde .a (some .cao) false = some .ministerieel ∧ art7_669_lid6_volgorde .a (some .schriftelijk) true = some .ministerieel ∧ art7_669_lid6_volgorde .a none true = some .ministerieel ∧
    (grond ≠ .a → art7_669_lid6_volgorde grond b c = none) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun h => by simp [art7_669_lid6_volgorde, h]⟩

/-- Waarover de Minister van Sociale Zaken en Werkgelegenheid bij art. 7:669 regels stelt. -/
@[artikel "7:669" 5]
inductive Ontslaggrondregel where
  /-- a: "een redelijke grond voor opzegging". -/
  | redelijkeGrond
  /-- a: "de herplaatsing van de werknemer". -/
  | herplaatsing
  /-- a: "de redelijke termijn, bedoeld in lid 1". -/
  | redelijkeTermijn
  /-- b: "de volgorde van opzegging bij het vervallen van arbeidsplaatsen". -/
  | volgorde
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 5: waarover moet de Minister nog regels stellen, als hij dat over `gesteld` al deed? Alle vier "worden" gesteld. -/
@[artikel "7:669" 5]
def art7_669_lid5_teRegelen (gesteld : List Ontslaggrondregel) : List Ontslaggrondregel := [Ontslaggrondregel.redelijkeGrond, .herplaatsing, .redelijkeTermijn, .volgorde].filter fun r => !gesteld.contains r

/-- Art. 7:669 lid 5 onder a: kan bij deze regels "onderscheid … worden gemaakt naar categorieën van werknemers"? Onderdeel b zegt dat niet. -/
@[artikel "7:669" 5]
def Ontslaggrondregel.perCategorie (r : Ontslaggrondregel) : Bool := r != .volgorde

/-- Art. 7:669 lid 5 en 6: gelden de regels van de Minister over dit onderwerp bij deze grond? Alleen die over de volgorde wijken voor een cao of regeling. -/
@[artikel "7:669" 5, artikel "7:669" 6]
def Ontslaggrondregel.geldt (r : Ontslaggrondregel) (grond : RedelijkeOntslaggrond) (andereRegels : Option Afspraakbron) (commissie : Bool) : Bool :=
  r != .volgorde || art7_669_lid6_volgorde grond andereRegels commissie == some .ministerieel

/-- **De Minister moet over vier onderwerpen regels geven, en een cao kan alleen die over de volgorde vervangen.** Wat een redelijke termijn voor herplaatsing is, bepaalt ook bij een cao met een eigen ontslagcommissie de Minister. Alleen bij de volgorde zegt de wet niet dat hij groepen werknemers verschillend mag behandelen. -/
theorem art7_669_lid5_regels (r : Ontslaggrondregel) : art7_669_lid5_teRegelen [] = [.redelijkeGrond, .herplaatsing, .redelijkeTermijn, .volgorde] ∧ r ∉ art7_669_lid5_teRegelen [r] ∧ (r.geldt .a (some .cao) true = true ↔ r ≠ .volgorde) ∧ r.geldt .a none false = true ∧
    (r.perCategorie = false ↔ r = .volgorde) ∧ (r.geldt .b none false = true ↔ r ≠ .volgorde) := by cases r <;> decide

end Wetgeving.BurgerlijkWetboek
