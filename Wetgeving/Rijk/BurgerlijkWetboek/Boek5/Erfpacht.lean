import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Erfdienstbaarheden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Verhuurobject

/-!
# Burgerlijk Wetboek Boek 5, titel 7: erfpacht (art. 5:85–5:100)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

De canon zelf (art. 5:85 lid 2) is een `Grondrente` en de aansprakelijkheid na overdracht (art. 5:92) staat bij art. 5:77, in `Erfdienstbaarheden.lean`. Verzuim met de canon is verzuim van Boek 6 (`Tekortkoming`). De meeste regels gelden via art. 5:104 ook
voor opstal.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-- Een machtiging van de kantonrechter in plaats van toestemming (art. 5:91 lid 4, 5:106 lid 7, 5:121 lid 1, 5:140 lid 1 en 5:140a lid 1): bij weigering zonder redelijke grond, of als de ander zich niet verklaart. -/
@[artikel "5:91" 4, artikel "5:106" 7, artikel "5:121" 1, artikel "5:140" 1]
inductive Toestemming where
  | gegeven
  | geweigerd (zonderRedelijkeGrond : Bool)
  | geenVerklaring
  deriving DecidableEq, Repr

/-- Kan de kantonrechter de toestemming vervangen? -/
@[artikel "5:91" 4, artikel "5:106" 7, artikel "5:121" 1, artikel "5:140" 1]
def Toestemming.vervangbaar : Toestemming → Bool
  | .gegeven => false
  | .geweigerd zonderGrond => zonderGrond
  | .geenVerklaring => true

/-- Is er toestemming, of een machtiging die ervoor in de plaats komt? -/
@[artikel "5:91" 4, artikel "5:106" 7, artikel "5:121" 1, artikel "5:140" 1]
def Toestemming.voldoende (t : Toestemming) (machtigingVerleend : Bool) : Bool := t == .gegeven || (t.vervangbaar && machtigingVerleend)

/-- **Zwijgen helpt de eigenaar niet, een goede reden wel.** -/
theorem toestemming_zwijgen (m : Bool) : Toestemming.geenVerklaring.voldoende true = true ∧ (Toestemming.geweigerd false).voldoende m = false ∧ (Toestemming.geweigerd true).voldoende false = false := by cases m <;> decide

/-! ## Duur en opzegging (art. 5:86–5:88 en 5:98) -/

/-- Eén jaartermijn van de canon met wat er met de betaling gebeurde. -/
structure Canontermijn where
  jaar : Nat
  betaling : Tekortkoming
  deriving DecidableEq, Repr

/-- Art. 5:87 lid 2: is de erfpachter op dag `op` in verzuim (art. 6:81) met de canon over twee achtereenvolgende jaren? -/
@[artikel "5:87" 2]
def verzuimTweeJaren (ts : List Canontermijn) (op : Dag) : Bool :=
  let jaren := (ts.filter (·.betaling.inVerzuim op)).map (·.jaar)
  jaren.any fun j => jaren.contains (j + 1)

/-- Wie opzegt en waarom (art. 5:87). -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3]
inductive Opzeggingsgrond where
  /-- Lid 1: de erfpachter, tenzij de akte dat uitsluit. -/
  | doorErfpachter (akteSluitUit : Bool)
  /-- Lid 2: de eigenaar, wegens de canon of ernstig tekortschieten in iets anders. -/
  | tekortkoming (canon : List Canontermijn) (ernstigAnders : Bool)
  /-- Lid 3: de eigenaar, op een grond uit de akte; `wegensTekortkoming`: de grond is toch tekortschieten van de erfpachter, en dan is zij nietig. -/
  | volgensAkte (toegekend wegensTekortkoming : Bool)
  deriving DecidableEq, Repr

@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3]
def Opzeggingsgrond.bevoegd (g : Opzeggingsgrond) (op : Dag) : Bool := match g with
  | .doorErfpachter uit => !uit
  | .tekortkoming canon ernstig => verzuimTweeJaren canon op || ernstig
  | .volgensAkte toegekend wegens => toegekend && !wegens

def Opzeggingsgrond.isTekortkoming : Opzeggingsgrond → Bool
  | .tekortkoming .. => true
  | _ => false

/-- Een opzegging (art. 5:87 lid 2 en 5:88). -/
@[artikel "5:87" 2, artikel "5:88" 1]
structure Erfpachtopzegging where
  grond : Opzeggingsgrond
  op : Dag
  /-- Het tijdstip waartegen wordt opgezegd. -/
  tegen : Dag
  exploot : Bool := true
  /-- De dagen van betekening aan ieder die als beperkt gerechtigde of beslaglegger op de erfpacht staat ingeschreven; `none`: niet betekend. -/
  betekendAanIngeschrevenen : List (Option Dag) := []
  deriving DecidableEq, Repr

/-- Art. 5:88 lid 1: ten minste een jaar van tevoren, of een maand bij tekortschieten. -/
@[artikel "5:88" 1]
def Erfpachtopzegging.termijnGehaald (o : Erfpachtopzegging) : Bool := decide ((if o.grond.isTekortkoming then maandenLater o.op 1 else jarenLater o.op 1) ≤ o.tegen)

/-- Art. 5:87 lid 2: binnen acht dagen betekend aan alle ingeschrevenen, op straffe van nietigheid. Alleen nodig bij tekortschieten. -/
@[artikel "5:87" 2]
def Erfpachtopzegging.betekendAanAllen (o : Erfpachtopzegging) : Bool := !o.grond.isTekortkoming ||
  o.betekendAanIngeschrevenen.all fun b => b.any fun d => (AlgemeneTermijnenwet.einddag o.op (.dagen 8)).any (d ≤ ·)

/-- Art. 5:87 en 5:88 lid 1: is de opzegging geldig? -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3, artikel "5:88" 1]
def Erfpachtopzegging.geldig (o : Erfpachtopzegging) : Bool := o.grond.bevoegd o.op && o.exploot && o.termijnGehaald && o.betekendAanAllen

/-- Wie met deze grond opzegt. -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3]
def Opzeggingsgrond.door : Opzeggingsgrond → OpzeggerBeperktRecht
  | .doorErfpachter _ => .beperktGerechtigde
  | .tekortkoming .. | .volgensAkte .. => .hoofdgerechtigde

/-- Art. 5:87 met 3:81 lid 2 onder d: de opzegging als einde van het recht. De wet of de akte geeft de bevoegdheid (`Opzeggingsgrond.bevoegd`). `none`: er is niet rechtsgeldig opgezegd, omdat het exploot, de termijn of de betekening ontbreekt (art. 5:87 lid 2 en 5:88 lid 1). -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3, artikel "5:88" 1, artikel "3:81" 2]
def Erfpachtopzegging.alsTenietgaan (o : Erfpachtopzegging) : Option Tenietgaan :=
  if o.exploot && o.termijnGehaald && o.betekendAanAllen then some (.opzegging o.grond.door (if o.grond.bevoegd o.op then [o.grond.door] else [])) else none

/-- **De erfpacht eindigt door opzegging alleen als die geldig is** (art. 3:81 lid 2 onder d en 5:87), wie er ook opzegt. Een erfpachter die een dag te laat opzegt, is wel bevoegd maar beëindigt niets; sluit de akte zijn opzegging uit, dan mist hij de bevoegdheid. -/
theorem art5_87_als3_81 (o : Erfpachtopzegging) : o.alsTenietgaan.any (·.voltooid) = o.geldig ∧ (Opzeggingsgrond.doorErfpachter false).door = .beperktGerechtigde ∧ (Opzeggingsgrond.volgensAkte true false).door = .hoofdgerechtigde ∧
    (let z (uitgesloten : Bool) (tegen : Datum) : Erfpachtopzegging := { grond := .doorErfpachter uitgesloten, op := Datum.nr ⟨2026, 3, 2⟩, tegen := tegen.nr };
      (z false ⟨2027, 3, 1⟩).alsTenietgaan = none ∧ (z false ⟨2027, 3, 1⟩).grond.bevoegd 0 = true ∧ (z false ⟨2027, 3, 2⟩).alsTenietgaan = some (.opzegging .beperktGerechtigde [.beperktGerechtigde]) ∧ (z true ⟨2027, 3, 2⟩).alsTenietgaan = some (.opzegging .beperktGerechtigde [])) := by
  refine ⟨?_, rfl, rfl, by decide +kernel⟩
  cases hb : o.grond.bevoegd o.op <;> cases he : o.exploot <;> cases ht : o.termijnGehaald <;> cases ha : o.betekendAanAllen <;>
    simp [Erfpachtopzegging.alsTenietgaan, Erfpachtopzegging.geldig, Tenietgaan.voltooid, hb, he, ht, ha]

/-- Art. 5:88 lid 2: de bewaarder weigert de inschrijving als bij tekortschieten de betekeningen niet zijn overgelegd: dan ontbreekt een nodig stuk (art. 3:19 lid 1). De opzegging zelf moet een exploot zijn (lid 1). -/
@[artikel "5:88" 2]
def Erfpachtopzegging.aanbieding (o : Erfpachtopzegging) (betekeningenOvergelegd : Bool) (dag : Dag) (minuut : Nat) : Aanbieding :=
  { dag, minuut, nodigeStukkenAangeboden := !o.grond.isTekortkoming || o.betekendAanIngeschrevenen.isEmpty || betekeningenOvergelegd, stukkenVoldoen := o.exploot, andereVereistenVervuld := true }

/-- Een canontermijn die op 1 januari van het jaar betaald had moeten zijn en niet is betaald. -/
def onbetaaldeCanon (jaar : Nat) : Canontermijn := { jaar, betaling := { opeisbaar := Datum.nr ⟨jaar, 1, 1⟩, oorzaak := { schuld := true }, gronden := [.termijn (Datum.nr ⟨jaar, 1, 1⟩)] } }

/-- **Een jaar niet betalen kost de erfpacht niet, en twee losse jaren ook niet.** Alleen verzuim over twee jaren achter elkaar telt. -/
theorem art5_87_tweeJaar : let op := Datum.nr ⟨2026, 3, 2⟩
    verzuimTweeJaren [onbetaaldeCanon 2026] op = false ∧ verzuimTweeJaren [onbetaaldeCanon 2023, onbetaaldeCanon 2026] op = false ∧ verzuimTweeJaren [onbetaaldeCanon 2025, onbetaaldeCanon 2026] op = true := by decide +kernel

/-- **Vergeet de eigenaar de bank, dan is de opzegging nietig.** Opgezegd op 2 maart 2026 wegens twee jaar achterstand tegen 2 april: de betekening aan de hypotheekhouder moet er uiterlijk 10 maart zijn. De bewaarder let daarop. -/
theorem art5_87_bank : let o : Erfpachtopzegging := { grond := .tekortkoming [onbetaaldeCanon 2025, onbetaaldeCanon 2026] false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩ }
    Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 10⟩)] } = true ∧ Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 11⟩)] } = false ∧
    Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [none] } = false ∧ Erfpachtopzegging.geldig { o with tegen := Datum.nr ⟨2026, 4, 1⟩ } = false ∧
    (Erfpachtopzegging.aanbieding { o with betekendAanIngeschrevenen := [none] } false o.op 0).inschrijven = false := by decide +kernel

/-- **Heeft de bank de opzegging gekregen en ligt het bewijs daarvan erbij, dan schrijft de bewaarder haar in**; staat er niemand ingeschreven, dan hoeft er niets bij (art. 5:88 lid 2). -/
theorem art5_88_inschrijven : let o : Erfpachtopzegging := { grond := .tekortkoming [onbetaaldeCanon 2025, onbetaaldeCanon 2026] false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩ }
    (Erfpachtopzegging.aanbieding { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 10⟩)] } true o.op 0).inschrijven = true ∧ (o.aanbieding false o.op 0).inschrijven = true := by decide +kernel

/-- **Waarom de bank het moet weten: met de erfpacht verdwijnt haar hypotheek** (art. 3:81 lid 3). Zegt de erfpachter zelf op, dan verdwijnt die ook, en dan hoeft niemand de bank in te lichten. -/
theorem art5_87_bankOngeweten (op tegen : Dag) (h : jarenLater op 1 ≤ tegen) : let o : Erfpachtopzegging := { grond := .doorErfpachter false, op, tegen, betekendAanIngeschrevenen := [none] }
    o.geldig = true ∧ o.alsTenietgaan.any (·.werktTegenover .rechtOpBeperktRecht) = true := by
  simp [Erfpachtopzegging.alsTenietgaan, Tenietgaan.voltooid, Erfpachtopzegging.geldig, Erfpachtopzegging.termijnGehaald, Erfpachtopzegging.betekendAanAllen, Opzeggingsgrond.bevoegd, Opzeggingsgrond.isTekortkoming, Tenietgaan.werktTegenover, h]

/-- **Een beding dat de eigenaar sneller laat opzeggen bij wanbetaling is nietig**, ook als het in de akte staat. Voor een andere reden, zoals een bouwplan, kan de akte het wel toestaan, met een jaar opzegtermijn. -/
theorem art5_87_beding (op tegen : Dag) (t : Bool) : ({ grond := .volgensAkte t true, op, tegen } : Erfpachtopzegging).geldig = false ∧ (Opzeggingsgrond.volgensAkte true false).bevoegd op = true := by
  simp [Erfpachtopzegging.geldig, Opzeggingsgrond.bevoegd]

/-- Art. 5:87 lid 2, slot, en 5:116 lid 5: wat de eigenaar na opzegging wegens tekortschieten betaalt: de waarde van het recht op dat moment, min wat hij uit hoofde van de erfpacht te vorderen heeft, met de kosten. -/
@[artikel "5:87" 2, artikel "5:116" 5]
def waardevergoeding (waarde vorderingMetKosten : Nat) : Nat := waarde - vorderingMetKosten

/-- **Wanbetaling maakt de eigenaar niet rijk**: hij houdt samen met de vergoeding precies de waarde over als die de schuld dekt. Is de schuld hoger, dan betaalt hij niets en houdt hij een vordering. -/
theorem art5_87_nietRijk (w v : Nat) : (v ≤ w → waardevergoeding w v + v = w) ∧ (w ≤ v → waardevergoeding w v = 0) := by
  constructor <;> intro h <;> simp only [waardevergoeding] <;> omega

/-- Art. 5:86 en 5:98 lid 1: de duur uit de akte, en wat er na afloop gebeurt. -/
@[artikel "5:86", artikel "5:98" 1]
structure Erfpachtduur where
  gevestigd : Dag
  /-- In jaren; `none`: geen duur geregeld. -/
  jaren : Option Nat := none
  /-- Op de einddag ontruimd. -/
  ontruimd : Bool := false
  /-- De dag waarop de eigenaar liet blijken dat hij de erfpacht als geëindigd beschouwt. -/
  eigenaarSprakZichUitOp : Option Dag := none
  deriving DecidableEq, Repr

@[artikel "5:86"]
def Erfpachtduur.verstreken (e : Erfpachtduur) : Option Dag := e.jaren.map (jarenLater e.gevestigd ·)

/-- Art. 5:98 lid 1: loopt de erfpacht op dag `op` nog? Na de afgesproken tijd loopt zij door, tenzij is ontruimd of de eigenaar uiterlijk zes maanden later laat blijken dat het voorbij is. `opgezegd`: een geldige opzegging tegen deze dag (art. 5:88).
`_beding`: een beding ten nadele van de erfpachter is nietig (lid 2) en doet dus niet mee. -/
@[artikel "5:86", artikel "5:98" 1, artikel "5:98" 2]
def Erfpachtduur.loopt (e : Erfpachtduur) (op : Dag) (opgezegd : Option Erfpachtopzegging := none) (_beding : Bool := false) : Bool :=
  !opgezegd.any (fun o => o.geldig && decide (o.tegen ≤ op)) &&
    e.verstreken.all fun d => decide (op < d) || (!e.ontruimd && !e.eigenaarSprakZichUitOp.any fun u => decide (u ≤ maandenLater d 6))

/-- **Zwijgt de eigenaar een half jaar, dan loopt de erfpacht door voor onbepaalde tijd**, ook als de akte zegt dat zij vanzelf eindigt. Afgelopen op 1 maart 2026: zijn brief moet er uiterlijk op 1 september zijn. -/
theorem art5_98_halfJaar (b : Bool) : let e : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50 }; let later := Datum.nr ⟨2027, 1, 1⟩
    e.loopt later none b = true ∧ Erfpachtduur.loopt { e with eigenaarSprakZichUitOp := some (Datum.nr ⟨2026, 9, 1⟩) } later = false ∧
    Erfpachtduur.loopt { e with eigenaarSprakZichUitOp := some (Datum.nr ⟨2026, 9, 2⟩) } later = true ∧ Erfpachtduur.loopt { e with ontruimd := true } later = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h : Erfpachtduur.loopt { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50 } (Datum.nr ⟨2027, 1, 1⟩) none false = true := by decide +kernel
  exact h

/-- **Een erfpacht zonder einddatum loopt door tot iemand geldig opzegt**: op de dag waartegen is opgezegd is zij voorbij, en een opzegging met te weinig tijd doet niets. Ontruimt de erfpachter op de einddag, dan eindigt zij die dag. -/
theorem art5_98_opgezegd : let e : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩ }; let o : Erfpachtopzegging := { grond := .doorErfpachter false, op := Datum.nr ⟨2026, 3, 1⟩, tegen := Datum.nr ⟨2027, 3, 1⟩ }
    e.loopt (Datum.nr ⟨2126, 3, 1⟩) = true ∧ e.loopt (Datum.nr ⟨2027, 2, 28⟩) (some o) = true ∧ e.loopt (Datum.nr ⟨2027, 3, 1⟩) (some o) = false ∧ e.loopt (Datum.nr ⟨2027, 3, 1⟩) (some { o with op := Datum.nr ⟨2026, 3, 2⟩ }) = true ∧
    Erfpachtduur.loopt { e with jaren := some 50, ontruimd := true } (Datum.nr ⟨2026, 3, 1⟩) = false ∧ Erfpachtduur.loopt { e with jaren := some 50, ontruimd := true } (Datum.nr ⟨2026, 2, 28⟩) = true := by decide +kernel

/-! ## Genot, bestemming en vruchten (art. 5:85 lid 1, 5:89 en 5:90) -/

/-- Art. 5:89 lid 3 en 5:105 lid 2: gebouwen, werken en beplantingen wegnemen, tijdens en na het recht. Alleen wat onverplicht is aangebracht of tegen vergoeding van de eigenaar is overgenomen, en met herstel van de oude toestand. De akte kan anders bepalen. -/
@[artikel "5:89" 3, artikel "5:105" 2]
def magWegnemen (akte : Option Bool) (onverplichtAangebracht overgenomenTegenVergoeding oudeToestandHersteld : Bool) : Bool :=
  akte.getD ((onverplichtAangebracht || overgenomenTegenVergoeding) && oudeToestandHersteld)

/-- Wat de erfpachter met de zaak wil doen (art. 5:89 lid 1 en 2). -/
@[artikel "5:85" 1, artikel "5:89" 1, artikel "5:89" 2]
inductive Erfpachtgebruik where
  /-- Houden en gebruiken zoals een eigenaar dat zou doen. -/
  | alsEigenaar (g : Eigenaarsgebruik)
  /-- Een andere bestemming geven, of handelen in strijd met de bestemming. -/
  | andereBestemming
  deriving DecidableEq, Repr

/-- Art. 5:89 lid 1 en 2: mag de erfpachter dit? `akte`: een afwijkend beding; lid 2 noemt die mogelijkheid niet. -/
@[artikel "5:85" 1, artikel "5:89" 1, artikel "5:89" 2]
def Erfpachtgebruik.mag (e : Erfpachtgebruik) (akte : Option Bool) (toestemmingEigenaar : Bool) : Bool := match e with
  | .alsEigenaar g => akte.getD true && g.vrij
  | .andereBestemming => toestemmingEigenaar

/-- **Een erfpachter mag bijna alles, maar van zijn winkel geen woning maken.** Daarvoor is toestemming nodig, wat er verder ook in de akte staat. Een vruchtgebruiker heeft voor hetzelfde ook toestemming of een ruimere bevoegdheid nodig (art. 3:208). -/
theorem art5_89_winkel (a : Option Bool) : Erfpachtgebruik.andereBestemming.mag a false = false ∧ (Erfpachtgebruik.alsEigenaar {}).mag none false = true ∧ (Erfpachtgebruik.alsEigenaar { strijdMetRechtVanAnder := true }).mag a true = false ∧
    Vruchtgebruikhandeling.bestemmingWijzigen.bevoegd = false := by
  refine ⟨rfl, rfl, by simp [Erfpachtgebruik.mag, Eigenaarsgebruik.vrij], rfl⟩

/-- **Wat de erfpachter moest bouwen, mag hij niet meenemen; wat hij uit zichzelf bouwde wel**, als hij de grond in de oude toestand terugbrengt. Zo'n regel heeft de vruchtgebruiker ook, maar zonder de eis dat het onverplicht was (art. 3:208 lid 2). -/
theorem art5_89_schuur : magWegnemen none false false true = false ∧ magWegnemen none true false true = true ∧ magWegnemen none true false false = false ∧ art3_208_wegnemen false true = true := by decide

/-- Wat de zaak oplevert (art. 5:90). -/
@[artikel "5:90" 1, artikel "5:90" 2]
inductive Erfpachtopbrengst where
  | vrucht (soort : Vruchtsoort) (afgescheiden opeisbaar : Bool)
  /-- Lid 1: een voordeel van roerende aard dat geen vrucht is. -/
  | roerendVoordeel
  /-- Lid 2: een voordeel van onroerende aard, zoals aangroei van de grond. -/
  | onroerendVoordeel
  deriving DecidableEq, Repr

/-- Art. 5:90: is de opbrengst van de erfpachter? Een onroerend voordeel is van de eigenaar; wel valt het onder de erfpacht. Lid 2 laat de akte alleen over dat laatste anders bepalen. -/
@[artikel "5:90" 1, artikel "5:90" 2]
def Erfpachtopbrengst.vanErfpachter (o : Erfpachtopbrengst) (akte : Option Bool := none) : Bool := match o with
  | .vrucht s a p => akte.getD (s.zelfstandig a p)
  | .roerendVoordeel => akte.getD true
  | .onroerendVoordeel => false

/-- Art. 5:90 lid 2: valt een onroerend voordeel onder de erfpacht, zodat de erfpachter het mag gebruiken? -/
@[artikel "5:90" 2]
def art5_90_onderErfpacht (akte : Option Bool) : Bool := akte.getD true

/-- **Slibt er grond aan, dan mag de erfpachter die gebruiken maar is zij van de eigenaar.** Een roerend voordeel is van de erfpachter zelf; een vruchtgebruiker krijgt dat juist niet (art. 3:213 lid 2). -/
theorem art5_90_aanslibbing (a : Option Bool) : Erfpachtopbrengst.onroerendVoordeel.vanErfpachter a = false ∧ art5_90_onderErfpacht none = true ∧ Erfpachtopbrengst.roerendVoordeel.vanErfpachter = true ∧
    (Ontvangst.voordeelGeenVrucht 0).toekomt 0 = .hoofdgerechtigdeBelast ∧ grensVerplaatst none .natuurlijk 0 = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:96: wie draagt lasten en herstellingen. -/
@[artikel "5:96" 1, artikel "5:96" 2]
inductive Erfpachtlast where
  | gewoneLast | gewoneHerstelling | buitengewoneLast | buitengewoneHerstelling
  deriving DecidableEq, Repr

/-- Art. 5:96: moet de erfpachter dit dragen of doen? Buitengewone herstellingen hoeft hij alleen te melden. `akte`: een afwijkende regeling (lid 3). -/
@[artikel "5:96" 1, artikel "5:96" 2, artikel "5:96" 3]
def Erfpachtlast.voorErfpachter (l : Erfpachtlast) (akte : Option Bool := none) : Bool := akte.getD (l != .buitengewoneHerstelling)

/-- Art. 5:96 lid 1: de eigenaar hoeft niets te herstellen, tenzij de akte dat zegt. -/
@[artikel "5:96" 1, artikel "5:96" 3]
def Erfpachtlast.eigenaarMoetHerstellen (_l : Erfpachtlast) (akte : Option Bool := none) : Bool := akte.getD false

/-- **Stort de fundering in, dan hoeft de wet niemand te laten herstellen**, net als bij vruchtgebruik. Voor een buitengewone belasting draait de erfpachter wel zelf op. -/
theorem art5_96_fundering : let l := Erfpachtlast.buitengewoneHerstelling
    l.voorErfpachter = false ∧ l.eigenaarMoetHerstellen = false ∧ l.eigenaarMoetHerstellen (some true) = true ∧ Last.buitengewoneHerstelling.hoofdgerechtigdeVerplicht = false ∧ Erfpachtlast.buitengewoneLast.voorErfpachter = true := by decide

/-! ## Overdragen, splitsen, ondererfpacht en verhuur (art. 5:91, 5:93 en 5:94) -/

/-- Wat de erfpachter met zijn recht wil doen (art. 5:91). -/
@[artikel "5:91" 1, artikel "5:91" 2, artikel "5:91" 3]
inductive Erfpachtbeschikking where
  /-- Lid 1: overdragen of toedelen. -/
  | overdracht
  /-- Lid 2: splitsen door een deel over te dragen. -/
  | splitsing
  /-- Lid 3: een appartementsrecht overdragen, toedelen of zelf weer splitsen, waarin hij het gebouw splitste; `inSplitsingsakte`: het beding is in de akte van splitsing omschreven; `tegenBijzondereVerkrijger`: het wordt tegengeworpen aan wie onder bijzondere titel een recht op het appartementsrecht kreeg, zoals een koper, en niet
  aan de erfpachter zelf of zijn erfgenaam. -/
  | appartementsrecht (inSplitsingsakte : Bool) (tegenBijzondereVerkrijger : Bool := true)
  /-- Lid 1, tweede zin: executie door schuldeisers. -/
  | executie
  deriving DecidableEq, Repr

/-- Art. 5:91 lid 1–3: staat een toestemmingsbeding in de akte aan deze verkrijging in de weg? -/
@[artikel "5:91" 1, artikel "5:91" 2, artikel "5:91" 3]
def Erfpachtbeschikking.bedingWerkt (b : Erfpachtbeschikking) (bedingInVestigingsakte : Bool) : Bool := bedingInVestigingsakte && match b with
  | .overdracht | .splitsing => true
  | .appartementsrecht inAkte bijzondere => inAkte || !bijzondere
  | .executie => false

/-- **Staat het beding niet in de splitsingsakte, dan is een koper van een appartement er niet aan gebonden, maar de erfgenaam van de erfpachter wel** (lid 3, tweede zin). -/
theorem art5_91_lid3_erfgenaam (b : Bool) : (Erfpachtbeschikking.appartementsrecht false true).bedingWerkt true = false ∧ (Erfpachtbeschikking.appartementsrecht false false).bedingWerkt true = true ∧ (Erfpachtbeschikking.appartementsrecht true b).bedingWerkt true = true ∧ (Erfpachtbeschikking.appartementsrecht b b).bedingWerkt false = false := by
  cases b <;> decide

/-- Art. 5:91 met 3:83 lid 1: de overdraagbaarheid van de erfpacht. Het beding is een verzet dat de wet toelaat. Bij de vestiging van een hypotheek op de erfpacht hoort `.executie`: het beding "staat aan executie door schuldeisers niet in de weg", dus voor de hypotheekhouder blijft de erfpacht vatbaar voor overdracht (art. 3:228).
Leeskeuze; andere lezing: zonder toestemming is de erfpacht niet overdraagbaar en kan er ook geen hypotheek op. -/
@[artikel "5:91" 1, artikel "5:91" 4]
def Erfpachtbeschikking.overdraagbaarheid (b : Erfpachtbeschikking) (bedingInVestigingsakte : Bool) (t : Toestemming) (machtigingVerleend : Bool) : Overdraagbaarheid :=
  .eigendomOfBeperktRecht (b.bedingWerkt bedingInVestigingsakte && !t.voldoende machtigingVerleend)

/-- **Een erfpacht kan bij akte minder overdraagbaar zijn dan een huis.** Zonder toestemming gaat er niets over; bij de eigendom zou zo'n beding alleen de koper zelf binden (art. 3:83). De bank die executeert heeft er geen last van. -/
theorem art5_91_beding (op : Dag) (t : Toestemming) (m : Bool) : (Erfpachtbeschikking.overdracht.overdraagbaarheid true (.geweigerd false) m).overdraagbaar op = false ∧
    (Erfpachtbeschikking.overdracht.overdraagbaarheid true .geenVerklaring true).overdraagbaar op = true ∧ (Erfpachtbeschikking.executie.overdraagbaarheid true t m).overdraagbaar op = true ∧
    ((Erfpachtbeschikking.appartementsrecht false).overdraagbaarheid true t m).overdraagbaar op = true ∧ (Overdraagbaarheid.eigendomOfBeperktRecht false).overdraagbaar op = true := by
  refine ⟨by cases m <;> rfl, rfl, rfl, rfl, rfl⟩

/-- **Mag de erfpacht niet zonder toestemming worden overgedragen, dan kan de erfpachter haar toch verhypothekeren**, want bij executie werkt het beding niet (art. 5:91 lid 1, tweede zin, en 3:228). Verkopen kan hij zonder toestemming niet. -/
theorem art5_91_hypotheek (op : Dag) : let erfpacht := Goed.beperktRecht .erfpacht voorbeeldGrond; let x (b : Erfpachtbeschikking) := b.overdraagbaarheid true (.geweigerd true) false
    Overdracht.geldig { goed := .beperktRecht .hypotheek erfpacht, handeling := .vestiging, levering := .akteEnInschrijving, overdraagbaarheid := some (x .executie, op) } = true ∧
    Overdracht.geldig { goed := erfpacht, levering := .akteEnInschrijving, overdraagbaarheid := some (x .overdracht, op) } = false := ⟨rfl, rfl⟩

/-- Art. 5:93 lid 1: mag een ondererfpachter iets? Alleen wat de erfpachter zelf tegenover de eigenaar mag en wat hij op zijn beurt mag volgens de onderakte. -/
@[artikel "5:93" 1, artikel "5:93" 3]
def art5_93_ondererfpachterMag (toegestaanInAkte : Bool) (gebruik : Erfpachtgebruik) (akte onderakte : Option Bool) (toestemmingEigenaar toestemmingErfpachter : Bool) : Bool :=
  toegestaanInAkte && gebruik.mag akte toestemmingEigenaar && gebruik.mag onderakte toestemmingErfpachter

/-- Art. 5:93 lid 2: kan de eigenaar de erfpacht voor de canon vrij van ondererfpacht uitwinnen? Niet als hij bij ingeschreven notariële akte met de ondererfpacht instemde. -/
@[artikel "5:93" 2]
def art5_93_vrijUitwinnen (eigenaarStemdeIn : Bool) : Bool := !eigenaarStemdeIn

/-- **Een ondererfpachter krijgt nooit meer dan de erfpachter had, en zonder de handtekening van de eigenaar is zijn recht zo sterk als dat van de erfpachter.** Eindigt de erfpacht door tijdsverloop, dan is hij ook weg; geeft de erfpachter zijn
recht zelf op, dan niet. -/
theorem art5_93_onder (t : Bool) (a o : Option Bool) : art5_93_ondererfpachterMag t .andereBestemming a o false true = false ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde false = true ∧ onderrechtVervalt (.afstand voorbeeldAfstand) false = false ∧
    art5_93_vrijUitwinnen true = false ∧ onderrechtVervalt (.opzegging .hoofdgerechtigde [.hoofdgerechtigde]) true = false := by
  refine ⟨by simp [art5_93_ondererfpachterMag, Erfpachtgebruik.mag], rfl, rfl, rfl, rfl⟩

/-- **Ondererfpacht tot 2060 op erfpacht tot 2050 eindigt in 2050, maar loopt door tot 2060 als de eigenaar bij notariële akte instemde** (art. 5:93 lid 2 tegenover 3:81 lid 2 onder a). Voor een hypotheek of vruchtgebruik op die erfpacht helpt zijn instemming niet, en voor onderopstal wel (art. 5:104 lid 2). -/
theorem art5_93_einddag (e n : Dag) (h : e < n) (i : Bool) : art3_81_laatsteDag (some e) (some n) (if i then some (.erfpacht, .erfpacht) else none) = some (if onderrechtVervalt .tijdOfOntbindendeVoorwaarde i then e else n) ∧
    [Recht.hypotheek, .vruchtgebruik, .pand, .opstal].map (fun r => art3_81_laatsteDag (some e) (some n) (some (.erfpacht, r))) = List.replicate 4 (some e) ∧ art3_81_laatsteDag (some e) (some n) (some (.opstal, .opstal)) = some n := by
  have : min e n = e := Nat.min_eq_left (Nat.le_of_lt h)
  cases i <;> simp [art3_81_laatsteDag, instemmingEigenaarHelpt, onderrechtVervalt, eerste, this, List.replicate]

/-- Art. 5:94 lid 2: de soort huur, met de zesde afdeling van titel 4 van Boek 7 voor bedrijfsruimte (art. 7:290). -/
@[artikel "5:94" 2]
def huursoortVan (v : Verhuurobject) (tijd : Huurtijd) (langerDanPlaatselijkGebruik : Bool) : Huursoort := if v.bedrijfsruimte then .bedrijfsruimte tijd else .gewoon langerDanPlaatselijkGebruik

/-- Art. 5:94 lid 1–4: moet de eigenaar na de erfpacht een huur of pacht voortzetten? Dezelfde regel als bij vruchtgebruik (art. 3:217), en ook hier gaat woonruimte met hoofdverblijf voor alles. `hoofdverblijfWoonruimte`: woonruimte waarin de huurder bij het einde
zijn hoofdverblijf heeft en waarop art. 7:271–7:277 van toepassing zijn; de huur gaat dan verder volgens art. 7:269 lid 2. Of dat zo is, volgt uit `Woonhuur.beschermdHoofdverblijf` in `Samenhang/HuurNaErfpacht.lean`. `akteSluitUit`: de vestigingsakte verbiedt verhuur. Een uitzondering voor wie
over de zaak mag beschikken, zoals art. 3:212 lid 2 die bij vruchtgebruik maakt, kent de erfpacht niet. -/
@[artikel "5:94" 1, artikel "5:94" 2, artikel "5:94" 3, artikel "5:94" 4]
def art5_94_gestandDoen (akteSluitUit toegestemd ongewoneBezwarendeVoorwaarden termijnVerstreken hoofdverblijfWoonruimte : Bool) (h : Huursoort) : Bool :=
  art3_217_gestandDoen (!akteSluitUit) false toegestemd ongewoneBezwarendeVoorwaarden termijnVerstreken hoofdverblijfWoonruimte h

/-- **De winkelier met een huur van tien jaar staat na de erfpacht op straat, de bewoner niet.** Stelde de winkelier de eigenaar een redelijke termijn en zweeg die, dan zit de eigenaar toch aan hem vast. -/
theorem art5_94_winkelier (a t o v : Bool) (h : Huursoort) : let tijd (jaar dag : Nat) : Huurtijd := { van := Datum.nr ⟨2020, 1, 1⟩, tot := Datum.nr ⟨jaar, 1, dag⟩ }; let winkel := huursoortVan (.zaak voorbeeldWoning .kleinhandel true) (tijd 2030 1) false
    art5_94_gestandDoen false false false false false winkel = false ∧ art5_94_gestandDoen false false false true false winkel = true ∧ art5_94_gestandDoen a t o v true h = true ∧
    art5_94_gestandDoen false false false false false (.hoeve (tijd 2032 1)) = true ∧ art5_94_gestandDoen false false false false false (.losLand (tijd 2026 2)) = false ∧
    art5_94_gestandDoen true t o v false h = false ∧ art5_94_gestandDoen false true true false false winkel = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-! ## De rechter (art. 5:95 en 5:97) -/

/-- Art. 5:95: ieder van beiden mag procederen over het recht van de eigenaar en de erfpachter samen, als hij de ander tijdig laat oproepen. -/
@[artikel "5:95"]
def art5_95_magProcederen (betreftBeideRechten anderTijdigGeroepen : Bool) : Bool := !betreftBeideRechten || anderTijdigGeroepen

/-- **De erfpachter mag ook voor de eigenaar procederen, maar niet achter zijn rug om.** Gaat het alleen om zijn eigen recht, dan hoeft hij niemand te roepen. -/
theorem art5_95_roepen : art5_95_magProcederen true false = false ∧ art5_95_magProcederen true true = true ∧ art5_95_magProcederen false false = true := by decide

/-- Een vordering tot wijziging of opheffing van de erfpacht (art. 5:97). -/
@[artikel "5:97" 1, artikel "5:97" 2, artikel "5:97" 3]
structure Erfpachtwijziging where
  gevestigd : Dag
  /-- Onvoorziene omstandigheden, waardoor ongewijzigde instandhouding niet van de eiser is te vergen. -/
  nietTeVergen : Bool
  /-- Wie een beperkt recht op de erfpacht of de zaak heeft: is hij geroepen, en is ook voor hem aan de maatstaf voldaan? -/
  beperktGerechtigden : List (Bool × Bool) := []
  deriving DecidableEq, Repr

/-- Art. 5:97: toewijsbaar, zo nodig onder voorwaarden, vanaf vijfentwintig jaar na de vestiging. -/
@[artikel "5:97" 1, artikel "5:97" 2, artikel "5:97" 3]
def Erfpachtwijziging.toewijsbaar (e : Erfpachtwijziging) (op : Dag) : Bool :=
  decide (jarenLater e.gevestigd 25 ≤ op) && e.nietTeVergen && e.beperktGerechtigden.all fun (geroepen, maatstaf) => geroepen && maatstaf

/-- **Een erfpachter moet vijfentwintig jaar wachten voor de rechter zijn canon aanpast, de eigenaar van een dienend erf kan meteen terecht** (art. 5:78). Ook de bank moet zijn geroepen, en anders dan bij art. 5:81 moet voor haar zelf aan de maatstaf
zijn voldaan. -/
theorem art5_97_wachten : let e : Erfpachtwijziging := { gevestigd := Datum.nr ⟨2001, 6, 1⟩, nietTeVergen := true }
    e.toewijsbaar (Datum.nr ⟨2026, 5, 31⟩) = false ∧ e.toewijsbaar (Datum.nr ⟨2026, 6, 1⟩) = true ∧ Erfpachtwijziging.toewijsbaar { e with beperktGerechtigden := [(true, false)] } (Datum.nr ⟨2026, 6, 1⟩) = false ∧
    (Wijzigingsgrond.onvoorzienDienend true).toewijsbaar .dienend (Datum.nr ⟨2001, 6, 1⟩) (some true) = true ∧ art5_95_magProcederen true false = false := by decide +kernel

/-! ## Afrekenen (art. 5:99 en 5:100) -/

/-- Gebouwen, werken en beplantingen aan het einde van de erfpacht (art. 5:99). -/
@[artikel "5:99" 1, artikel "5:99" 2]
structure Achterlating where
  waarde : Nat
  /-- Lid 1: nog aanwezig, en door hem of een voorganger aangebracht of tegen vergoeding overgenomen. -/
  aangebrachtOfOvergenomen : Bool := true
  /-- Lid 2, aanhef: de akte sluit de vergoeding uit. -/
  akteSluitUit : Bool := false
  /-- Lid 2 onder a: de grond was bestemd voor woningbouw. -/
  voorWoningbouw : Bool
  /-- Onder b: de erfpachter bekostigde het zelf. -/
  zelfBekostigd : Bool := true
  /-- Onder c: de erfpachter zegde zelf op. -/
  erfpachterZegdeOp : Bool := false
  /-- Onder d: onverplicht aangebracht, en hij mocht het wegnemen. -/
  onverplichtEnWegneembaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:99 lid 2: werkt het beding dat er geen vergoeding is? Alleen in de vier genoemde gevallen. -/
@[artikel "5:99" 2]
def Achterlating.uitsluitingWerkt (a : Achterlating) : Bool := a.akteSluitUit && (!a.voorWoningbouw || !a.zelfBekostigd || a.erfpachterZegdeOp || a.onverplichtEnWegneembaar)

/-- Art. 5:99 lid 1–3: wat de eigenaar betaalt, na aftrek van wat hij uit de erfpacht te vorderen heeft. -/
@[artikel "5:99" 1, artikel "5:99" 2, artikel "5:99" 3]
def Achterlating.vergoeding (a : Achterlating) (vorderingEigenaar : Nat) : Nat := if a.aangebrachtOfOvergenomen && !a.uitsluitingWerkt then a.waarde - vorderingEigenaar else 0

/-- Art. 5:100 lid 1 en 2 en 5:105 lid 3: de voormalige gerechtigde houdt de zaak vast tot de vergoeding is betaald; een beding daartegen is nietig (`_beding`). -/
@[artikel "5:100" 1, artikel "5:100" 2, artikel "5:105" 3]
def Achterlating.retentie (a : Achterlating) (vorderingEigenaar betaald : Nat) (sinds einde : Dag) (_beding : Bool := false) : Retentie :=
  { openstaand := a.vergoeding vorderingEigenaar - betaald, vorderingOntstaan := einde, inMachtSinds := sinds }

/-- Art. 5:100 lid 3: de eigenaar houdt vast wat de erfpachter heeft afgebroken, tot zijn eigen vordering uit de erfpacht is voldaan. -/
@[artikel "5:100" 3]
def art5_100_retentieEigenaar (vorderingEigenaar betaald : Nat) (einde : Dag) : Retentie := { openstaand := vorderingEigenaar - betaald, vorderingOntstaan := einde, inMachtSinds := einde }

/-- Wie de zaak na de erfpacht opeist: de eigenaar bij het einde, die de vergoeding zelf schuldig is (art. 5:99 lid 1 en 3:290), of wie de grond pas daarna kreeg en dus een derde is (art. 3:291 lid 1). -/
@[artikel "5:100" 1]
def art5_100_opeiser (einde eigenaarSinds : Dag) : Afgifteiser := if eigenaarSinds ≤ einde then .schuldenaar else .rechthebbende eigenaarSinds

/-- **Wie op erfpachtgrond een woning liet bouwen en betaalde, krijgt haar waarde altijd vergoed, wat de akte ook zegt**, en mag blijven zitten tot het geld er is. Voor een bedrijfshal kan de akte de vergoeding wel uitsluiten, en zegt de bewoner
zelf op dan ook. Ook wie de grond kort na het einde koopt, moet wachten tot de vergoeding is betaald. -/
theorem art5_99_woning (w : Nat) (b : Bool) (s e d : Dag) (hs : s ≤ e) : let huis : Achterlating := { waarde := w + 1, akteSluitUit := true, voorWoningbouw := true }
    huis.vergoeding 0 = w + 1 ∧ art5_2_kanOpeisen true (.retentierecht (huis.retentie 0 0 s e b) (art5_100_opeiser e d)) = false ∧ Achterlating.vergoeding { huis with voorWoningbouw := false } 0 = 0 ∧ Achterlating.vergoeding { huis with erfpachterZegdeOp := true } 0 = 0 := by
  by_cases hd : d ≤ e
  · simp [Achterlating.vergoeding, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, hd]
  · simp [Achterlating.vergoeding, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, hd, Nat.not_le.1 hd, Nat.lt_of_le_of_lt hs (Nat.not_le.1 hd)]

/-- **De twee houden elkaar in evenwicht**: hoogstens een van beiden heeft nog iets te vorderen, omdat de eigenaar zijn canon eerst van de vergoeding aftrekt. -/
theorem art5_100_evenwicht (a : Achterlating) (v : Nat) (s e : Dag) (h : (a.retentie v 0 s e).magOpschorten = true) : v < a.waarde ∧ (art5_100_retentieEigenaar v a.waarde e).magOpschorten = false := by
  have hv : 0 < a.vergoeding v := of_decide_eq_true h
  have : v < a.waarde := by
    unfold Achterlating.vergoeding at hv; split at hv <;> omega
  refine ⟨this, ?_⟩
  simp [art5_100_retentieEigenaar, Retentie.magOpschorten, Nat.sub_eq_zero_of_le (Nat.le_of_lt this)]

/-- Is de toestemming er al, dan valt er niets te vervangen. -/
theorem art5_91_alGegeven : Toestemming.gegeven.vervangbaar = false ∧ Toestemming.geenVerklaring.vervangbaar = true := ⟨rfl, rfl⟩

/-- **Zijn er twee banken ingeschreven, dan moet de eigenaar aan allebei laten betekenen**; staat er niemand ingeschreven, dan hoeft er niets bij de inschrijving te worden overgelegd. -/
theorem art5_87_beideBanken : let o : Erfpachtopzegging := { grond := .doorErfpachter false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2027, 6, 1⟩ }
    { o with grond := .tekortkoming [] true, betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 3⟩), none] }.betekendAanAllen = false ∧ ({ o with grond := .tekortkoming [] true }.aanbieding false o.op 0).nodigeStukkenAangeboden = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
