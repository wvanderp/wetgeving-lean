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

/-- Een verzoek om zo'n machtiging bij de erfpacht (art. 5:91 lid 4). -/
@[artikel "5:91" 4]
structure Erfpachtmachtigingsverzoek where
  /-- De verzoeker is "degene die haar behoeft". -/
  verzoekerBehoeftToestemming : Bool
  /-- Het arrondissement van de rechtbank waarvan de kantonrechter is gevraagd. -/
  arrondissement : String
  deriving DecidableEq, Repr

/-- Art. 5:91 lid 4: "het arrondissement waarin de zaak of het grootste gedeelte daarvan is gelegen". `ligging`: per arrondissement de oppervlakte. Zijn twee gedeelten even groot, dan kan het in beide. -/
@[artikel "5:91" 4]
def grootsteGedeelteIn (ligging : List (String × Nat)) : List String := (ligging.filter fun x => ligging.all (·.2 ≤ x.2)).map (·.1)

/-- Art. 5:91 lid 4: kan deze kantonrechter op dit verzoek de toestemming vervangen? Of hij dat doet, beslist hij zelf. -/
@[artikel "5:91" 4]
def Toestemming.machtigingMogelijk (t : Toestemming) (v : Erfpachtmachtigingsverzoek) (ligging : List (String × Nat)) : Bool := t.vervangbaar && v.verzoekerBehoeftToestemming && (grootsteGedeelteIn ligging).contains v.arrondissement

/-- **Zwijgt de grondeigenaar, dan vraagt wie de toestemming nodig heeft een machtiging in het arrondissement waar het grootste deel van de grond ligt**, niet waar de eigenaar woont. Een ander kan het niet voor hem vragen, en na een weigering met een goede reden valt er niets te vervangen. -/
theorem art5_91_kantonrechter : let grond := [("Gelderland", 400), ("Overijssel", 600)]; let bij (a : String) : Erfpachtmachtigingsverzoek := ⟨true, a⟩
    Toestemming.geenVerklaring.machtigingMogelijk (bij "Overijssel") grond = true ∧ Toestemming.geenVerklaring.machtigingMogelijk (bij "Gelderland") grond = false ∧ Toestemming.geenVerklaring.machtigingMogelijk (bij "Amsterdam") grond = false ∧
    Toestemming.geenVerklaring.machtigingMogelijk ⟨false, "Overijssel"⟩ grond = false ∧ (Toestemming.geweigerd false).machtigingMogelijk (bij "Overijssel") grond = false ∧ (Toestemming.geweigerd true).machtigingMogelijk (bij "Overijssel") grond = true := by decide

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
  /-- Geen van deze gronden. Zo'n opzegging helpt alleen als de erfpacht na haar tijd is doorgelopen (art. 5:98 lid 1). -/
  | zonderGrond (door : OpzeggerBeperktRecht)
  deriving DecidableEq, Repr

/-- Art. 5:87: geeft deze grond de bevoegdheid om op te zeggen? -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3]
def Opzeggingsgrond.bevoegd (g : Opzeggingsgrond) (op : Dag) : Bool := match g with
  | .doorErfpachter uit => !uit
  | .tekortkoming canon ernstig => verzuimTweeJaren canon op || ernstig
  | .volgensAkte toegekend wegens => toegekend && !wegens
  | .zonderGrond _ => false

def Opzeggingsgrond.isTekortkoming : Opzeggingsgrond → Bool
  | .tekortkoming .. => true
  | _ => false

/-- Een beding in de akte over de betekening aan de ingeschrevenen (art. 5:87 lid 3, eerste zin). -/
@[artikel "5:87" 3]
inductive Betekeningsbeding where
  /-- Betekenen hoeft niet. -/
  | nietNodig
  /-- Betekenen binnen dit aantal dagen. -/
  | binnen (dagen : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:87 lid 3, eerste zin: "Een beding dat ten nadele van de erfpachter van het vorige lid afwijkt is nietig." Dat is een beding dat minder vraagt dan betekening binnen acht dagen. -/
@[artikel "5:87" 3]
def Betekeningsbeding.nietig : Betekeningsbeding → Bool
  | .nietNodig => true
  | .binnen dagen => decide (8 < dagen)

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
  betekeningsbeding : Option Betekeningsbeding := none
  deriving DecidableEq, Repr

/-- "In het geval van artikel 87 lid 2": de eigenaar zegt op wegens tekortschieten en de erfpachter schiet ook echt zo tekort. Leeskeuze: is het er niet, dan is dit geval er niet, ook al voert de eigenaar het aan; na verlenging (art. 5:98 lid 1) geldt de opzegging dan als een zonder grond, met een jaar en zonder betekening.
Andere lezing: de aangevoerde grond beslist, en dan moet ook in dat geval worden betekend. -/
@[artikel "5:87" 2, artikel "5:88" 1]
def Erfpachtopzegging.gevalArt87Lid2 (o : Erfpachtopzegging) : Bool := o.grond.isTekortkoming && o.grond.bevoegd o.op

/-- Art. 5:88 lid 1: ten minste een jaar van tevoren, of een maand in het geval van art. 5:87 lid 2. -/
@[artikel "5:88" 1]
def Erfpachtopzegging.termijnGehaald (o : Erfpachtopzegging) : Bool := decide ((if o.gevalArt87Lid2 then maandenLater o.op 1 else jarenLater o.op 1) ≤ o.tegen)

/-- Art. 5:87 lid 2 en 3: de laatste dag om te betekenen: acht dagen, of korter als de akte dat zegt. Een nietig beding telt niet mee. De Algemene termijnenwet verlengt alleen de termijn uit de wet. -/
@[artikel "5:87" 2, artikel "5:87" 3]
def Erfpachtopzegging.laatsteBetekendag (o : Erfpachtopzegging) : Option Dag := match o.betekeningsbeding with
  | some (.binnen dagen) => if (Betekeningsbeding.binnen dagen).nietig then AlgemeneTermijnenwet.einddag o.op (.dagen 8) else some (o.op + dagen)
  | _ => AlgemeneTermijnenwet.einddag o.op (.dagen 8)

/-- Art. 5:87 lid 2: binnen acht dagen na de opzegging betekend aan alle ingeschrevenen, op straffe van nietigheid. Alleen nodig in het geval van dat lid (`gevalArt87Lid2`). Een betekening van voor de opzegging telt niet: er is dan nog geen opzegging om te betekenen. -/
@[artikel "5:87" 2, artikel "5:87" 3]
def Erfpachtopzegging.betekendAanAllen (o : Erfpachtopzegging) : Bool := !o.gevalArt87Lid2 ||
  o.betekendAanIngeschrevenen.all fun b => b.any fun d => decide (o.op ≤ d) && o.laatsteBetekendag.any (d ≤ ·)

/-- Art. 5:87 en 5:88 lid 1: is de opzegging geldig? `naVerlenging`: de opzegger heeft de bevoegdheid van art. 5:98 lid 1 (`Erfpachtduur.opzegbaarNaVerlenging`) en heeft dan geen grond uit art. 5:87 nodig. -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3, artikel "5:88" 1, artikel "5:98" 1]
def Erfpachtopzegging.geldig (o : Erfpachtopzegging) (naVerlenging : Bool := false) : Bool := (naVerlenging || o.grond.bevoegd o.op) && o.exploot && o.termijnGehaald && o.betekendAanAllen

/-- Wie met deze grond opzegt. -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3]
def Opzeggingsgrond.door : Opzeggingsgrond → OpzeggerBeperktRecht
  | .doorErfpachter _ => .beperktGerechtigde
  | .tekortkoming .. | .volgensAkte .. => .hoofdgerechtigde
  | .zonderGrond door => door

/-- Art. 5:87 met 3:81 lid 2 onder d: de opzegging als einde van het recht. De wet of de akte geeft de bevoegdheid (`Opzeggingsgrond.bevoegd`, of `naVerlenging` bij art. 5:98 lid 1). `none`: er is niet rechtsgeldig opgezegd, omdat het exploot, de termijn of de betekening ontbreekt (art. 5:87 lid 2 en 5:88 lid 1). -/
@[artikel "5:87" 1, artikel "5:87" 2, artikel "5:87" 3, artikel "5:88" 1, artikel "5:98" 1, artikel "3:81" 2]
def Erfpachtopzegging.alsTenietgaan (o : Erfpachtopzegging) (naVerlenging : Bool := false) : Option Tenietgaan :=
  if o.exploot && o.termijnGehaald && o.betekendAanAllen then some (.opzegging o.grond.door (if naVerlenging || o.grond.bevoegd o.op then [o.grond.door] else [])) else none

/-- **De erfpacht eindigt door opzegging alleen als die geldig is** (art. 3:81 lid 2 onder d en 5:87), wie er ook opzegt. Een erfpachter die een dag te laat opzegt, is wel bevoegd maar beëindigt niets; sluit de akte zijn opzegging uit, dan mist hij de bevoegdheid. -/
theorem art5_87_als3_81 (o : Erfpachtopzegging) (v : Bool) : (o.alsTenietgaan v).any (·.voltooid) = o.geldig v ∧ (Opzeggingsgrond.doorErfpachter false).door = .beperktGerechtigde ∧ (Opzeggingsgrond.volgensAkte true false).door = .hoofdgerechtigde ∧
    (let z (uitgesloten : Bool) (tegen : Datum) : Erfpachtopzegging := { grond := .doorErfpachter uitgesloten, op := Datum.nr ⟨2026, 3, 2⟩, tegen := tegen.nr };
      (z false ⟨2027, 3, 1⟩).alsTenietgaan = none ∧ (z false ⟨2027, 3, 1⟩).grond.bevoegd 0 = true ∧ (z false ⟨2027, 3, 2⟩).alsTenietgaan = some (.opzegging .beperktGerechtigde [.beperktGerechtigde]) ∧ (z true ⟨2027, 3, 2⟩).alsTenietgaan = some (.opzegging .beperktGerechtigde [])) := by
  refine ⟨?_, rfl, rfl, by decide +kernel⟩
  cases v <;> cases hb : o.grond.bevoegd o.op <;> cases he : o.exploot <;> cases ht : o.termijnGehaald <;> cases ha : o.betekendAanAllen <;>
    simp [Erfpachtopzegging.alsTenietgaan, Erfpachtopzegging.geldig, Tenietgaan.voltooid, hb, he, ht, ha]

/-- Art. 5:88 lid 2: de bewaarder weigert de inschrijving als bij tekortschieten de betekeningen niet zijn overgelegd: dan ontbreekt een nodig stuk (art. 3:19 lid 1). Hij gaat af op de aangevoerde grond: of de erfpachter echt tekortschoot, kan hij niet nagaan. De opzegging zelf moet een exploot zijn (lid 1). -/
@[artikel "5:88" 2]
def Erfpachtopzegging.aanbieding (o : Erfpachtopzegging) (betekeningenOvergelegd : Bool) (dag : Dag) (minuut : Nat) : Aanbieding :=
  { dag, minuut, nodigeStukkenAangeboden := !o.grond.isTekortkoming || o.betekendAanIngeschrevenen.isEmpty || betekeningenOvergelegd, stukkenVoldoen := o.exploot, andereVereistenVervuld := true }

/-- Een canontermijn die op 1 januari van het jaar betaald had moeten zijn en niet is betaald. -/
def onbetaaldeCanon (jaar : Nat) : Canontermijn := { jaar, betaling := { opeisbaar := Datum.nr ⟨jaar, 1, 1⟩, oorzaak := { schuld := true }, gronden := [.termijn (Datum.nr ⟨jaar, 1, 1⟩)] } }

/-- **Een jaar niet betalen kost de erfpacht niet, en twee losse jaren ook niet.** Alleen verzuim over twee jaren achter elkaar telt. De canon van 2026 moet op 1 januari zijn betaald: op die dag is er nog geen verzuim, een dag later zijn de twee jaren vol. -/
theorem art5_87_tweeJaar : let op := Datum.nr ⟨2026, 3, 2⟩
    verzuimTweeJaren [onbetaaldeCanon 2026] op = false ∧ verzuimTweeJaren [onbetaaldeCanon 2023, onbetaaldeCanon 2026] op = false ∧ verzuimTweeJaren [onbetaaldeCanon 2025, onbetaaldeCanon 2026] op = true ∧
    [1, 2].map (fun dag => verzuimTweeJaren [onbetaaldeCanon 2025, onbetaaldeCanon 2026] (Datum.nr ⟨2026, 1, dag⟩)) = [false, true] := by decide +kernel

/-- **Vergeet de eigenaar de bank, dan is de opzegging nietig.** Opgezegd op 2 maart 2026 wegens twee jaar achterstand tegen 2 april: de betekening aan de hypotheekhouder moet er uiterlijk 10 maart zijn. De bewaarder let daarop. -/
theorem art5_87_bank : let o : Erfpachtopzegging := { grond := .tekortkoming [onbetaaldeCanon 2025, onbetaaldeCanon 2026] false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩ }
    Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 10⟩)] } = true ∧ Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 11⟩)] } = false ∧
    Erfpachtopzegging.geldig { o with betekendAanIngeschrevenen := [none] } = false ∧ Erfpachtopzegging.geldig { o with tegen := Datum.nr ⟨2026, 4, 1⟩ } = false ∧
    (Erfpachtopzegging.aanbieding { o with betekendAanIngeschrevenen := [none] } false o.op 0).inschrijven = false := by decide +kernel

/-- **Een brief aan de bank van een maand voor de opzegging telt niet**: "deze opzegging" moet worden betekend, dus op zijn vroegst op de dag van de opzegging zelf. -/
theorem art5_87_nietVooraf (o : Erfpachtopzegging) (d : Dag) (h : d < o.op) (ht : o.grond.isTekortkoming = true) (hb : some d ∈ o.betekendAanIngeschrevenen) : o.geldig = false ∧
    Erfpachtopzegging.betekendAanAllen { grond := .tekortkoming [] true, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩, betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 2⟩)] } = true := by
  refine ⟨?_, by decide +kernel⟩
  cases hg : o.grond.bevoegd o.op
  · simp [Erfpachtopzegging.geldig, hg]
  have : o.betekendAanAllen = false := by
    simp only [Erfpachtopzegging.betekendAanAllen, Erfpachtopzegging.gevalArt87Lid2, ht, hg, Bool.and_true, Bool.not_true, Bool.false_or, List.all_eq_false]
    exact ⟨some d, hb, by simp [Nat.not_le.2 h]⟩
  simp [Erfpachtopzegging.geldig, this]

/-- **Een akte die zegt dat de bank het niet hoeft te horen, of pas na een maand, verandert niets** (art. 5:87 lid 3): zo'n beding is nietig en de acht dagen blijven gelden. Een kortere tijd kan de akte wel voorschrijven. -/
theorem art5_87_betekeningsbeding : let o (b : Option Betekeningsbeding) (betekend : Option Nat) : Erfpachtopzegging := { grond := .tekortkoming [] true, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩, betekendAanIngeschrevenen := [betekend.map fun d => Datum.nr ⟨2026, 3, d⟩], betekeningsbeding := b }
    (o (some .nietNodig) none).geldig = false ∧ (o (some .nietNodig) (some 11)).geldig = false ∧ (o (some .nietNodig) (some 10)).geldig = true ∧ (o (some (.binnen 30)) (some 11)).geldig = false ∧ (o (some (.binnen 30)) (some 10)).geldig = true ∧
    (o (some (.binnen 3)) (some 6)).geldig = false ∧ (o (some (.binnen 3)) (some 5)).geldig = true ∧ (o none (some 10)).geldig = true ∧ Betekeningsbeding.nietNodig.nietig = true ∧ (Betekeningsbeding.binnen 8).nietig = false ∧ (Betekeningsbeding.binnen 9).nietig = true := by decide +kernel

/-- **Heeft de bank de opzegging gekregen en ligt het bewijs daarvan erbij, dan schrijft de bewaarder haar in**; staat er niemand ingeschreven, dan hoeft er niets bij (art. 5:88 lid 2). -/
theorem art5_88_inschrijven : let o : Erfpachtopzegging := { grond := .tekortkoming [onbetaaldeCanon 2025, onbetaaldeCanon 2026] false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2026, 4, 2⟩ }
    (Erfpachtopzegging.aanbieding { o with betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 10⟩)] } true o.op 0).inschrijven = true ∧ (o.aanbieding false o.op 0).inschrijven = true := by decide +kernel

/-- **Waarom de bank het moet weten: met de erfpacht verdwijnt haar hypotheek** (art. 3:81 lid 3). Zegt de erfpachter zelf op, dan verdwijnt die ook, en dan hoeft niemand de bank in te lichten. -/
theorem art5_87_bankOngeweten (op tegen : Dag) (h : jarenLater op 1 ≤ tegen) : let o : Erfpachtopzegging := { grond := .doorErfpachter false, op, tegen, betekendAanIngeschrevenen := [none] }
    o.geldig = true ∧ o.alsTenietgaan.any (·.werktTegenover .rechtOpBeperktRecht) = true := by
  simp [Erfpachtopzegging.alsTenietgaan, Tenietgaan.voltooid, Erfpachtopzegging.geldig, Erfpachtopzegging.termijnGehaald, Erfpachtopzegging.betekendAanAllen, Erfpachtopzegging.gevalArt87Lid2, Opzeggingsgrond.bevoegd, Opzeggingsgrond.isTekortkoming, Tenietgaan.werktTegenover, h]

/-- **Een beding dat de eigenaar sneller laat opzeggen bij wanbetaling is nietig**, ook als het in de akte staat. Voor een andere reden, zoals een bouwplan, kan de akte het wel toestaan, met een jaar opzegtermijn. -/
theorem art5_87_beding (op tegen : Dag) (t : Bool) : ({ grond := .volgensAkte t true, op, tegen } : Erfpachtopzegging).geldig = false ∧ (Opzeggingsgrond.volgensAkte true false).bevoegd op = true := by
  simp [Erfpachtopzegging.geldig, Opzeggingsgrond.bevoegd]

/-- Art. 5:87 lid 2, slot, en lid 3, en 5:116 lid 5: wat de eigenaar na opzegging wegens tekortschieten betaalt: de waarde van het recht op dat moment, min wat hij uit hoofde van de erfpacht te vorderen heeft, met de kosten. `volgensAkte`: het bedrag waarop een beding uitkomt; een lager bedrag is ten nadele van de erfpachter en dan is
het beding nietig. -/
@[artikel "5:87" 2, artikel "5:87" 3, artikel "5:116" 5]
def waardevergoeding (waarde vorderingMetKosten : Nat) (volgensAkte : Option Nat := none) : Nat := volgensAkte.elim (waarde - vorderingMetKosten) (max (waarde - vorderingMetKosten))

/-- **Wanbetaling maakt de eigenaar niet rijk**: hij houdt samen met de vergoeding precies de waarde over als die de schuld dekt. Is de schuld hoger, dan betaalt hij niets en houdt hij een vordering. Een akte die zegt dat de erfpachter niets krijgt, helpt de eigenaar niet; een ruimere regeling voor de erfpachter geldt wel. -/
theorem art5_87_nietRijk (w v : Nat) : (v ≤ w → waardevergoeding w v + v = w) ∧ (w ≤ v → waardevergoeding w v = 0) ∧ waardevergoeding w v (some 0) = waardevergoeding w v ∧ waardevergoeding w v (some (w + 1)) = w + 1 := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩ <;> simp only [waardevergoeding, Option.elim] <;> omega

/-- Een beding in de akte dat afwijkt van art. 5:98. -/
@[artikel "5:98" 2]
inductive Verlengingsbeding where
  /-- De erfpacht loopt na haar tijd nooit door. -/
  | looptNietDoor
  /-- De eigenaar heeft zoveel maanden om te laten blijken dat het voorbij is. -/
  | maandenVoorEigenaar (maanden : Nat)
  /-- Deze partij kan de verlengde erfpacht niet zonder grond opzeggen. -/
  | nietOpzeggen (partij : OpzeggerBeperktRecht)
  deriving DecidableEq, Repr

/-- Art. 5:98 lid 2: alleen een beding "ten nadele van de erfpachter" is nietig. -/
@[artikel "5:98" 2]
def Verlengingsbeding.geldt : Verlengingsbeding → Bool
  | .looptNietDoor => false
  | .maandenVoorEigenaar maanden => decide (maanden ≤ 6)
  | .nietOpzeggen partij => partij == .hoofdgerechtigde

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
  bedingen : List Verlengingsbeding := []
  deriving DecidableEq, Repr

@[artikel "5:86"]
def Erfpachtduur.verstreken (e : Erfpachtduur) : Option Dag := e.jaren.map (jarenLater e.gevestigd ·)

/-- Art. 5:98 lid 1 en 2: hoeveel maanden de eigenaar heeft: zes, of minder als de akte dat zegt. -/
@[artikel "5:98" 1, artikel "5:98" 2]
def Erfpachtduur.maandenEigenaar (e : Erfpachtduur) : Nat := (e.bedingen.filterMap fun b => match b with
  | .maandenVoorEigenaar m => if b.geldt then some m else none
  | _ => none).foldl min 6

/-- Art. 5:98 lid 1 en 2: loopt de erfpacht na haar tijd door? Niet als op de einddag is ontruimd, of als de eigenaar op tijd laat blijken dat het voorbij is. -/
@[artikel "5:98" 1, artikel "5:98" 2]
def Erfpachtduur.looptDoor (e : Erfpachtduur) (einddag : Dag) : Bool :=
  !e.ontruimd && !e.eigenaarSprakZichUitOp.any (fun u => decide (u ≤ maandenLater einddag e.maandenEigenaar)) && !e.bedingen.any fun b => b == .looptNietDoor && b.geldt

/-- Art. 5:98 lid 1, tweede zin: kan deze partij op dag `op` "de verlengde erfpacht" opzeggen? Daarvoor is geen grond uit art. 5:87 nodig; de tekst noemt alleen "de wijze" en "de termijn vermeld in artikel 88". Leeskeuze: dat kan pas als de afgesproken tijd om is; andere lezing: ook eerder, tegen een dag daarna.
Een beding dat de erfpachter dit ontneemt is nietig, een beding dat de eigenaar bindt niet (lid 2). -/
@[artikel "5:98" 1, artikel "5:98" 2]
def Erfpachtduur.opzegbaarNaVerlenging (e : Erfpachtduur) (partij : OpzeggerBeperktRecht) (op : Dag) : Bool :=
  e.verstreken.any (fun d => decide (d ≤ op) && e.looptDoor d) && !e.bedingen.any fun b => b == .nietOpzeggen partij && b.geldt

/-- Art. 5:86, 5:87 en 5:98: loopt de erfpacht op dag `op` nog? `opgezegd`: een opzegging, die alleen telt als zij geldig is, met een grond uit art. 5:87 of als opzegging van de verlengde erfpacht. -/
@[artikel "5:86", artikel "5:98" 1, artikel "5:98" 2]
def Erfpachtduur.loopt (e : Erfpachtduur) (op : Dag) (opgezegd : Option Erfpachtopzegging := none) : Bool :=
  !opgezegd.any (fun o => o.geldig (e.opzegbaarNaVerlenging o.grond.door o.op) && decide (o.tegen ≤ op)) && e.verstreken.all fun d => decide (op < d) || e.looptDoor d

/-- **Zwijgt de eigenaar een half jaar, dan loopt de erfpacht door voor onbepaalde tijd**, ook als de akte zegt dat zij vanzelf eindigt. Afgelopen op 1 maart 2026: zijn brief moet er uiterlijk op 1 september zijn. -/
theorem art5_98_halfJaar : let e : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50 }; let later := Datum.nr ⟨2027, 1, 1⟩
    e.loopt later = true ∧ Erfpachtduur.loopt { e with bedingen := [.looptNietDoor] } later = true ∧ Erfpachtduur.loopt { e with eigenaarSprakZichUitOp := some (Datum.nr ⟨2026, 9, 1⟩) } later = false ∧
    Erfpachtduur.loopt { e with eigenaarSprakZichUitOp := some (Datum.nr ⟨2026, 9, 2⟩) } later = true ∧ Erfpachtduur.loopt { e with ontruimd := true } later = false := by decide +kernel

/-- **Geeft de akte de eigenaar maar drie maanden, dan is hij na vijf maanden te laat; geeft zij hem een jaar, dan houdt hij er zes** (art. 5:98 lid 2: alleen een beding ten nadele van de erfpachter is nietig). -/
theorem art5_98_drieMaanden : let e (maanden : Nat) (maand : Nat) : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50, eigenaarSprakZichUitOp := some (Datum.nr ⟨2026, maand, 1⟩), bedingen := [.maandenVoorEigenaar maanden] }; let later := Datum.nr ⟨2027, 1, 1⟩
    (e 3 8).loopt later = true ∧ (e 3 6).loopt later = false ∧ (e 12 10).loopt later = true ∧ (e 12 9).loopt later = false ∧ (Verlengingsbeding.maandenVoorEigenaar 6).geldt = true ∧ (Verlengingsbeding.maandenVoorEigenaar 7).geldt = false := by decide +kernel

/-- **Is de erfpacht na vijftig jaar doorgelopen, dan kunnen beide partijen er zonder reden van af, met een jaar opzegtermijn en bij exploot** (art. 5:98 lid 1, tweede zin). De erfpachter kan dat ook als de akte zijn opzegging uitsluit, want zo'n beding is hier nietig (lid 2); de eigenaar kan zich wel laten binden.
Een dag te kort, zonder exploot of voordat de tijd om is, helpt het niet. Wie wanbetaling aanvoert die er niet is, kan niet met een maand volstaan. -/
theorem art5_98_verlengdOpzeggen : let e : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50 }; let z (g : Opzeggingsgrond) : Erfpachtopzegging := { grond := g, op := Datum.nr ⟨2026, 10, 1⟩, tegen := Datum.nr ⟨2027, 10, 1⟩ }; let dag := Datum.nr ⟨2027, 10, 2⟩
    let eigenaar := z (.zonderGrond .hoofdgerechtigde)
    e.loopt dag (some eigenaar) = false ∧ e.loopt dag (some (z (.zonderGrond .beperktGerechtigde))) = false ∧ e.loopt dag (some (z (.doorErfpachter true))) = false ∧ (z (.doorErfpachter true)).geldig = false ∧ eigenaar.geldig = false ∧
    e.loopt dag (some { eigenaar with tegen := Datum.nr ⟨2027, 9, 30⟩ }) = true ∧ e.loopt dag (some { eigenaar with exploot := false }) = true ∧ e.loopt dag (some { eigenaar with op := Datum.nr ⟨2026, 2, 28⟩ }) = true ∧ e.loopt dag (some { eigenaar with op := Datum.nr ⟨2026, 3, 1⟩ }) = false ∧
    Erfpachtduur.loopt { e with bedingen := [.nietOpzeggen .hoofdgerechtigde] } dag (some eigenaar) = true ∧ Erfpachtduur.loopt { e with bedingen := [.nietOpzeggen .hoofdgerechtigde] } dag (some (z (.zonderGrond .beperktGerechtigde))) = false ∧
    Erfpachtduur.loopt { e with bedingen := [.nietOpzeggen .beperktGerechtigde] } dag (some (z (.doorErfpachter true))) = false ∧ Erfpachtduur.loopt { e with jaren := none } dag (some eigenaar) = true ∧
    e.loopt dag (some { grond := .tekortkoming [] false, op := Datum.nr ⟨2026, 10, 1⟩, tegen := Datum.nr ⟨2026, 11, 1⟩ }) = true := by decide +kernel

/-- **Voert de eigenaar na de verlenging wanbetaling aan die er niet is, dan geldt zijn opzegging als een zonder reden**: een maand is te kort, met een jaar is zij geldig, en de bank hoeft het niet te horen (leeskeuze, zie `gevalArt87Lid2`). Schiet de erfpachter wel ernstig tekort, dan is een maand genoeg maar moet er
binnen acht dagen zijn betekend, ook na verlenging. Vóór het einde van de afgesproken tijd is de opzegging zonder echt tekortschieten nooit geldig. -/
theorem art5_98_aangevoerdTekort : let e : Erfpachtduur := { gevestigd := Datum.nr ⟨1976, 3, 1⟩, jaren := some 50 }; let dag := Datum.nr ⟨2027, 10, 2⟩
    let z (echt : Bool) (tegen : Datum) (bank : Option Dag) : Erfpachtopzegging := { grond := .tekortkoming [] echt, op := Datum.nr ⟨2026, 10, 1⟩, tegen := tegen.nr, betekendAanIngeschrevenen := [bank] }
    e.loopt dag (some (z false ⟨2027, 10, 1⟩ none)) = false ∧ e.loopt dag (some (z false ⟨2026, 11, 1⟩ none)) = true ∧ (z false ⟨2027, 10, 1⟩ none).geldig = false ∧
    e.loopt dag (some (z true ⟨2027, 10, 1⟩ none)) = true ∧ e.loopt dag (some (z true ⟨2026, 11, 1⟩ (some (Datum.nr ⟨2026, 10, 2⟩)))) = false := by decide +kernel

/-- **Ook na zo'n opzegging verdwijnt de hypotheek van de bank** (art. 3:81 lid 2 onder d en lid 3): art. 5:98 geeft de bevoegdheid, en zonder verlenging is dezelfde opzegging er een van een onbevoegde. -/
theorem art5_98_als3_81 (op tegen : Dag) (h : jarenLater op 1 ≤ tegen) (p : OpzeggerBeperktRecht) : let o : Erfpachtopzegging := { grond := .zonderGrond p, op, tegen }
    (o.alsTenietgaan true).any (·.werktTegenover .rechtOpBeperktRecht) = true ∧ o.alsTenietgaan.any (·.voltooid) = false := by
  cases p <;> simp [Erfpachtopzegging.alsTenietgaan, Tenietgaan.voltooid, Erfpachtopzegging.termijnGehaald, Erfpachtopzegging.betekendAanAllen, Erfpachtopzegging.gevalArt87Lid2, Opzeggingsgrond.bevoegd, Opzeggingsgrond.isTekortkoming, Opzeggingsgrond.door, Tenietgaan.werktTegenover, h]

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
  /-- Lid 1: een vrucht, met de dag waarop zij is afgescheiden en die waarop zij opeisbaar werd. -/
  | vrucht (soort : Vruchtsoort) (afgescheidenOp opeisbaarOp : Option Dag)
  /-- Lid 1: een voordeel van roerende aard dat geen vrucht is, op die dag. -/
  | roerendVoordeel (op : Dag)
  /-- Lid 2: een voordeel van onroerende aard, zoals aangroei van de grond. -/
  | onroerendVoordeel
  deriving DecidableEq, Repr

/-- Art. 5:90: is de opbrengst van de erfpachter? Vruchten alleen als zij "tijdens de duur der erfpacht" zijn afgescheiden (natuurlijke) of opeisbaar geworden (burgerlijke), gerekend zoals bij vruchtgebruik (art. 3:216). `gevestigd`: de eerste dag van de erfpacht; `laatsteDag`: de laatste dag waarop zij loopt (`none`: zij loopt nog), dus de dag vóór de einddag van `Erfpachtduur.verstreken` of vóór de dag waartegen is opgezegd. Bij een roerend voordeel noemt de tekst
de duur niet; leeskeuze: ook dat moet in die tijd vallen, want daarna is er geen erfpachter meer. Een onroerend voordeel is van de eigenaar; wel valt het onder de erfpacht. Lid 2 laat de akte alleen over dat laatste anders bepalen. -/
@[artikel "5:90" 1, artikel "5:90" 2]
def Erfpachtopbrengst.vanErfpachter (o : Erfpachtopbrengst) (gevestigd : Dag) (laatsteDag : Option Dag := none) (akte : Option Bool := none) : Bool := match o with
  | .vrucht s a p => akte.getD ((Ontvangst.vrucht s a p).toekomt gevestigd laatsteDag == .vruchtgebruiker)
  | .roerendVoordeel op => akte.getD (decide (gevestigd ≤ op) && laatsteDag.all (op ≤ ·))
  | .onroerendVoordeel => false

/-- Art. 5:90 lid 2: valt een onroerend voordeel onder de erfpacht, zodat de erfpachter het mag gebruiken? -/
@[artikel "5:90" 2]
def art5_90_onderErfpacht (akte : Option Bool) : Bool := akte.getD true

/-- **Slibt er grond aan, dan mag de erfpachter die gebruiken maar is zij van de eigenaar.** Een roerend voordeel is van de erfpachter zelf; een vruchtgebruiker krijgt dat juist niet (art. 3:213 lid 2). -/
theorem art5_90_aanslibbing (a : Option Bool) (g : Dag) (e : Option Dag) : Erfpachtopbrengst.onroerendVoordeel.vanErfpachter g e a = false ∧ art5_90_onderErfpacht none = true ∧ (Erfpachtopbrengst.roerendVoordeel 0).vanErfpachter 0 = true ∧
    (Ontvangst.voordeelGeenVrucht 0).toekomt 0 = .hoofdgerechtigdeBelast ∧ grensVerplaatst none .natuurlijk 0 = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- De laatste dag waarop de erfpacht zonder opzegging loopt: de dag voor de einddag. `none`: er is geen duur afgesproken of zij loopt daarna door (art. 5:98 lid 1). -/
@[artikel "5:86", artikel "5:98" 1]
def Erfpachtduur.laatsteDag (e : Erfpachtduur) : Option Dag := e.verstreken.bind fun d => if e.looptDoor d then none else some (d - 1)

/-- **Appels die na het einde van de erfpacht worden geplukt, zijn van de eigenaar**, ook als zij er al hingen. Een erfpacht van vijftig jaar vanaf 1 maart 1976 loopt tot en met 28 februari 2026: wat die dag is geplukt, is nog van de erfpachter, wat op 1 maart is geplukt niet meer. Bij huur telt wanneer zij opeisbaar werd.
De akte kan het anders regelen. -/
theorem art5_90_appels : let dag (m d : Nat) := Datum.nr ⟨2026, m, d⟩; let begin_ := Datum.nr ⟨1976, 3, 1⟩; let appels (d : Dag) := Erfpachtopbrengst.vrucht .natuurlijk (some d) none; let huur (d : Dag) := Erfpachtopbrengst.vrucht .burgerlijk none (some d)
    let laatste := Erfpachtduur.laatsteDag { gevestigd := begin_, jaren := some 50, ontruimd := true }
    laatste = some (dag 2 28) ∧ (appels (dag 2 28)).vanErfpachter begin_ laatste = true ∧ (appels (dag 3 1)).vanErfpachter begin_ laatste = false ∧ (appels begin_).vanErfpachter begin_ laatste = true ∧ (appels (begin_ - 1)).vanErfpachter begin_ laatste = false ∧ (Erfpachtopbrengst.vrucht .natuurlijk none none).vanErfpachter begin_ laatste = false ∧
    (huur (dag 2 28)).vanErfpachter begin_ laatste = true ∧ (huur (dag 3 1)).vanErfpachter begin_ laatste = false ∧ (appels (dag 9 15)).vanErfpachter begin_ = true ∧ (appels (dag 9 15)).vanErfpachter begin_ laatste (some true) = true ∧
    (Erfpachtopbrengst.roerendVoordeel (dag 3 1)).vanErfpachter begin_ laatste = false ∧ (Erfpachtopbrengst.roerendVoordeel (dag 2 28)).vanErfpachter begin_ laatste = true := by decide +kernel

/-- **De erfpachter krijgt de opbrengst op precies de dagen waarop zijn erfpacht loopt**, zolang er niet is opgezegd (art. 5:90 lid 1 naast 5:98): op de einddag zelf niet meer, en loopt de erfpacht na haar tijd door, dan ook daarna nog. -/
theorem art5_90_zolangErfpachtLoopt (e : Erfpachtduur) (op : Dag) (hg : e.gevestigd ≤ op) (hd : e.verstreken ≠ some 0) :
    (Erfpachtopbrengst.vrucht .natuurlijk (some op) none).vanErfpachter e.gevestigd e.laatsteDag = e.loopt op ∧ (Erfpachtopbrengst.vrucht .burgerlijk none (some op)).vanErfpachter e.gevestigd e.laatsteDag = e.loopt op ∧ (Erfpachtopbrengst.roerendVoordeel op).vanErfpachter e.gevestigd e.laatsteDag = e.loopt op := by
  have h : e.loopt op = e.laatsteDag.all (op ≤ ·) := by
    unfold Erfpachtduur.loopt Erfpachtduur.laatsteDag
    cases hv : e.verstreken with
    | none => simp
    | some d =>
      have : 0 < d := Nat.pos_of_ne_zero fun h0 => hd (by rw [hv, h0])
      cases hl : e.looptDoor d <;> simp [hl]
      exact ⟨Nat.le_sub_one_of_lt, fun h => Nat.lt_of_le_of_lt h (Nat.sub_lt this Nat.one_pos)⟩
  rw [h]
  refine ⟨?_, ?_, by simp [Erfpachtopbrengst.vanErfpachter, hg]⟩ <;> cases hx : e.laatsteDag.all (op ≤ ·) <;> simp [Erfpachtopbrengst.vanErfpachter, Ontvangst.toekomt, Vruchtsoort.zelfstandig, hg, hx]

/-- Art. 5:96: wie draagt lasten en herstellingen. -/
@[artikel "5:96" 1, artikel "5:96" 2]
inductive Erfpachtlast where
  | gewoneLast | gewoneHerstelling | buitengewoneLast | buitengewoneHerstelling
  deriving DecidableEq, Repr

/-- Art. 5:96: moet de erfpachter dit dragen of doen? Buitengewone herstellingen hoeft hij niet te doen, wel te melden (`meldplicht`). `akte`: een afwijkende regeling (lid 3). -/
@[artikel "5:96" 1, artikel "5:96" 2, artikel "5:96" 3]
def Erfpachtlast.voorErfpachter (l : Erfpachtlast) (akte : Option Bool := none) : Bool := akte.getD (l != .buitengewoneHerstelling)

/-- Art. 5:96 lid 1: de eigenaar hoeft niets te herstellen, tenzij de akte dat zegt. -/
@[artikel "5:96" 1, artikel "5:96" 3]
def Erfpachtlast.eigenaarMoetHerstellen (_l : Erfpachtlast) (akte : Option Bool := none) : Bool := akte.getD false

/-- Art. 5:96 lid 1, tweede zin: moet de erfpachter "aan de eigenaar van deze noodzakelijkheid kennis … geven en hem gelegenheid … verschaffen"? Bij een buitengewone herstelling, tenzij de akte afwijkt (lid 3). -/
@[artikel "5:96" 1, artikel "5:96" 3]
def Erfpachtlast.meldplicht (l : Erfpachtlast) (akte : Option Bool := none) : Bool := akte.getD (l == .buitengewoneHerstelling)

/-- Art. 5:96 lid 1, tweede zin: schiet de erfpachter hierin tekort? Hij moet beide doen: kennis geven en gelegenheid verschaffen. -/
@[artikel "5:96" 1, artikel "5:96" 3]
def Erfpachtlast.meldplichtGeschonden (l : Erfpachtlast) (kennisGegeven gelegenheidVerschaft : Bool) (akte : Option Bool := none) : Bool := l.meldplicht akte && !(kennisGegeven && gelegenheidVerschaft)

/-- **De erfpachter moet zeggen dat de fundering het begeeft en de aannemer van de eigenaar binnenlaten**, ook al hoeft de eigenaar niets te doen. Een lekkende kraan hoeft hij niet te melden: die maakt hij zelf. -/
theorem art5_96_melden (k g : Bool) : let l := Erfpachtlast.buitengewoneHerstelling
    l.meldplichtGeschonden true true = false ∧ l.meldplichtGeschonden false g = true ∧ l.meldplichtGeschonden k false = true ∧ l.meldplichtGeschonden k g (some false) = false ∧ Erfpachtlast.gewoneHerstelling.meldplichtGeschonden k g = false ∧ Erfpachtlast.gewoneHerstelling.voorErfpachter = true ∧
    Erfpachtlast.buitengewoneLast.meldplicht = false := by cases k <;> cases g <;> decide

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

/-- Art. 5:93 lid 1: mag een ondererfpachter iets? Ondererfpacht kan altijd, "voor zover in de akte van vestiging niet anders is bepaald" (`akteSluitOndererfpachtUit`). De ondererfpachter mag alleen wat de erfpachter zelf tegenover de eigenaar mag en wat hij op zijn beurt mag volgens de onderakte. -/
@[artikel "5:93" 1, artikel "5:93" 3]
def art5_93_ondererfpachterMag (akteSluitOndererfpachtUit : Bool) (gebruik : Erfpachtgebruik) (akte onderakte : Option Bool) (toestemmingEigenaar toestemmingErfpachter : Bool) : Bool :=
  !akteSluitOndererfpachtUit && gebruik.mag akte toestemmingEigenaar && gebruik.mag onderakte toestemmingErfpachter

/-- Art. 5:93 lid 2: kan de eigenaar de erfpacht voor de canon vrij van ondererfpacht uitwinnen? Niet als hij bij ingeschreven notariële akte met de ondererfpacht instemde. -/
@[artikel "5:93" 2]
def art5_93_vrijUitwinnen (eigenaarStemdeIn : Bool) : Bool := !eigenaarStemdeIn

/-- **Een ondererfpachter krijgt nooit meer dan de erfpachter had, en zonder de handtekening van de eigenaar is zijn recht zo sterk als dat van de erfpachter.** Eindigt de erfpacht door tijdsverloop, dan is hij ook weg; geeft de erfpachter zijn
recht zelf op, dan niet. -/
theorem art5_93_onder (t : Bool) (a o : Option Bool) : art5_93_ondererfpachterMag t .andereBestemming a o false true = false ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde false = true ∧ onderrechtVervalt (.afstand voorbeeldAfstand) false = false ∧
    art5_93_vrijUitwinnen true = false ∧ onderrechtVervalt (.opzegging .hoofdgerechtigde [.hoofdgerechtigde]) true = false := by
  refine ⟨by simp [art5_93_ondererfpachterMag, Erfpachtgebruik.mag], rfl, rfl, rfl, rfl⟩

/-- **Zegt de akte niets, dan mag de erfpachter de grond in ondererfpacht geven**, en gebruikt de ondererfpachter haar zoals hij. Sluit de akte het uit, dan mag de ondererfpachter niets, en wat de onderakte verbiedt mag hij ook niet. -/
theorem art5_93_zwijgendeAkte (g : Erfpachtgebruik) (a o : Option Bool) (t f : Bool) : let gewoon := Erfpachtgebruik.alsEigenaar {}
    art5_93_ondererfpachterMag false gewoon none none false false = true ∧ art5_93_ondererfpachterMag true g a o t f = false ∧ art5_93_ondererfpachterMag false gewoon none (some false) t f = false ∧ art5_93_ondererfpachterMag false gewoon (some false) none t f = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Ondererfpacht tot 2060 op erfpacht tot 2050 eindigt in 2050, maar loopt door tot 2060 als de eigenaar bij notariële akte instemde** (art. 5:93 lid 2 tegenover 3:81 lid 2 onder a). Voor een hypotheek of vruchtgebruik op die erfpacht helpt zijn instemming niet, en voor onderopstal wel (art. 5:104 lid 2). -/
theorem art5_93_einddag (e n : Dag) (h : e < n) (i : Bool) : art3_81_laatsteDag (some e) (some n) (if i then some (.erfpacht, .erfpacht) else none) = some (if onderrechtVervalt .tijdOfOntbindendeVoorwaarde i then e else n) ∧
    [Recht.hypotheek, .vruchtgebruik, .pand, .opstal].map (fun r => art3_81_laatsteDag (some e) (some n) (some (.erfpacht, r))) = List.replicate 4 (some e) ∧ art3_81_laatsteDag (some e) (some n) (some (.opstal, .opstal)) = some n := by
  have : min e n = e := Nat.min_eq_left (Nat.le_of_lt h)
  cases i <;> simp [art3_81_laatsteDag, instemmingEigenaarHelpt, onderrechtVervalt, Tenietgaan.voltooid, eerste, this, List.replicate]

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

/-- Wiens recht de gevraagde uitspraak betreft (art. 5:95). -/
@[artikel "5:95"]
inductive Procesonderwerp where
  /-- Alleen het recht van wie procedeert. -/
  | eigenRecht
  /-- Alleen het recht van de ander. -/
  | rechtVanAnder
  /-- "zowel het recht van de eigenaar als dat van de erfpachter" -/
  | beideRechten
  deriving DecidableEq, Repr

/-- Art. 5:95: mag de eigenaar of de erfpachter hierover procederen? Over beide rechten samen als hij de ander tijdig laat oproepen. Over alleen het recht van de ander geeft dit artikel hem geen bevoegdheid. -/
@[artikel "5:95"]
def Procesonderwerp.mag (p : Procesonderwerp) (anderTijdigGeroepen : Bool) : Bool := match p with
  | .eigenRecht => true
  | .rechtVanAnder => false
  | .beideRechten => anderTijdigGeroepen

/-- **De erfpachter mag ook voor de eigenaar procederen als het om hun beider recht gaat, maar niet achter zijn rug om.** Gaat het alleen om zijn eigen recht, dan hoeft hij niemand te roepen. Gaat het alleen om dat van de eigenaar, dan helpt art. 5:95 hem niet. -/
theorem art5_95_roepen (b : Bool) : Procesonderwerp.beideRechten.mag false = false ∧ Procesonderwerp.beideRechten.mag true = true ∧ Procesonderwerp.eigenRecht.mag b = true ∧ Procesonderwerp.rechtVanAnder.mag b = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Een vordering tot wijziging of opheffing van de erfpacht (art. 5:97). -/
@[artikel "5:97" 1, artikel "5:97" 2, artikel "5:97" 3]
structure Erfpachtwijziging where
  gevestigd : Dag
  /-- Onvoorziene omstandigheden, waardoor ongewijzigde instandhouding niet van de eiser is te vergen. -/
  nietTeVergen : Bool
  /-- Wie een beperkt recht op de erfpacht of de zaak heeft: is hij geroepen, en is ook voor hem aan de maatstaf voldaan? -/
  beperktGerechtigden : List (Bool × Bool) := []
  deriving DecidableEq, Repr

/-- Art. 5:97 lid 1 en 3: toewijsbaar, vanaf vijfentwintig jaar na de vestiging. -/
@[artikel "5:97" 1, artikel "5:97" 3]
def Erfpachtwijziging.toewijsbaar (e : Erfpachtwijziging) (op : Dag) : Bool :=
  decide (jarenLater e.gevestigd 25 ≤ op) && e.nietTeVergen && e.beperktGerechtigden.all fun (geroepen, maatstaf) => geroepen && maatstaf

/-- Art. 5:97 lid 1 en 2: kan de rechter zo beslissen? Hij kan wijzigen of opheffen, en daaraan voorwaarden verbinden. -/
@[artikel "5:97" 1, artikel "5:97" 2]
def Erfpachtwijziging.uitspraakMogelijk (e : Erfpachtwijziging) (op : Dag) (u : Wijzigingsbeslissing) : Bool := u.mogelijk (e.toewijsbaar op) (true, true)

/-- **De rechter kan de erfpacht opheffen op voorwaarde dat de eigenaar de erfpachter schadeloos stelt; zolang dat niet is gebeurd, loopt zij door** (art. 5:97 lid 2). Anders dan bij een ongebruikte erfdienstbaarheid (art. 5:79) kan hij ook wijzigen. Voor de vijfentwintig jaar om zijn, kan hij alleen afwijzen. -/
theorem art5_97_voorwaarde (h : Bool) (vs : List (String × Bool)) : let e : Erfpachtwijziging := { gevestigd := Datum.nr ⟨2001, 6, 1⟩, nietTeVergen := true }; let u := Wijzigingsbeslissing.toegewezen true [("schadeloosstelling betaald", false)]
    e.uitspraakMogelijk (Datum.nr ⟨2026, 6, 1⟩) (.toegewezen h vs) = true ∧ u.werkt = false ∧ e.uitspraakMogelijk (Datum.nr ⟨2026, 5, 31⟩) (.toegewezen h vs) = false ∧ e.uitspraakMogelijk (Datum.nr ⟨2026, 5, 31⟩) .afgewezen = true := by
  have h1 : Erfpachtwijziging.toewijsbaar { gevestigd := Datum.nr ⟨2001, 6, 1⟩, nietTeVergen := true } (Datum.nr ⟨2026, 6, 1⟩) = true := by decide +kernel
  have h2 : Erfpachtwijziging.toewijsbaar { gevestigd := Datum.nr ⟨2001, 6, 1⟩, nietTeVergen := true } (Datum.nr ⟨2026, 5, 31⟩) = false := by decide +kernel
  refine ⟨?_, rfl, ?_, rfl⟩ <;> cases h <;> simp [Erfpachtwijziging.uitspraakMogelijk, Wijzigingsbeslissing.mogelijk, h1, h2]

/-- **Een erfpachter moet vijfentwintig jaar wachten voor de rechter zijn canon aanpast, de eigenaar van een dienend erf kan meteen terecht** (art. 5:78). Ook de bank moet zijn geroepen, en anders dan bij art. 5:81 moet voor haar zelf aan de maatstaf
zijn voldaan. -/
theorem art5_97_wachten : let e : Erfpachtwijziging := { gevestigd := Datum.nr ⟨2001, 6, 1⟩, nietTeVergen := true }
    e.toewijsbaar (Datum.nr ⟨2026, 5, 31⟩) = false ∧ e.toewijsbaar (Datum.nr ⟨2026, 6, 1⟩) = true ∧ Erfpachtwijziging.toewijsbaar { e with beperktGerechtigden := [(true, false)] } (Datum.nr ⟨2026, 6, 1⟩) = false ∧
    (Wijzigingsgrond.onvoorzienDienend true).toewijsbaar .dienend (Datum.nr ⟨2001, 6, 1⟩) [⟨true, true⟩] = true ∧ Erfpachtwijziging.toewijsbaar { e with nietTeVergen := false } (Datum.nr ⟨2026, 6, 1⟩) = false ∧ Erfpachtwijziging.toewijsbaar { e with beperktGerechtigden := [(false, true)] } (Datum.nr ⟨2026, 6, 1⟩) = false := by decide +kernel

/-! ## Afrekenen (art. 5:99 en 5:100) -/

/-- Een gebouw, werk of beplanting die er aan het einde van de erfpacht nog is (art. 5:99). -/
@[artikel "5:99" 1, artikel "5:99" 2]
structure Achtergebleven where
  waarde : Nat
  /-- Lid 1: door hem of een voorganger aangebracht. -/
  aangebracht : Bool := true
  /-- Lid 1: van de eigenaar overgenomen tegen vergoeding van de waarde. -/
  overgenomenTegenVergoeding : Bool := false
  /-- Lid 2 onder b: de erfpachter bekostigde het zelf. -/
  zelfBekostigd : Bool := true
  /-- Lid 2 onder d: onverplicht aangebracht. -/
  onverplicht : Bool := false
  deriving DecidableEq, Repr

/-- De afrekening aan het einde van de erfpacht (art. 5:99). -/
@[artikel "5:99" 1, artikel "5:99" 2]
structure Achterlating where
  zaken : List Achtergebleven
  /-- Lid 2, aanhef: de akte sluit de vergoeding uit. -/
  akteSluitUit : Bool := false
  /-- Lid 2 onder a: de grond was bestemd voor woningbouw. -/
  voorWoningbouw : Bool
  /-- Onder c: de erfpachter zegde zelf op. -/
  erfpachterZegdeOp : Bool := false
  /-- Wat de akte over het wegnemen zegt (art. 5:89 lid 3 en 5:105 lid 2), van belang voor onder d. -/
  akteOverWegnemen : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5:99 lid 2: werkt het beding dat er geen vergoeding is voor deze zaak? Alleen in de vier genoemde gevallen. Onder d geldt "voor zover" zij onverplicht was aangebracht en hij haar mocht wegnemen (`magWegnemen`), dus per zaak. Leeskeuze: ook onder b wordt per zaak bekeken; andere lezing: alleen als hij niets zelf bekostigde. -/
@[artikel "5:99" 2]
def Achterlating.uitsluitingWerkt (a : Achterlating) (z : Achtergebleven) : Bool :=
  a.akteSluitUit && (!a.voorWoningbouw || !z.zelfBekostigd || a.erfpachterZegdeOp || (z.onverplicht && magWegnemen a.akteOverWegnemen z.onverplicht z.overgenomenTegenVergoeding true))

/-- Art. 5:99 lid 1 en 2: de waarde die in totaal moet worden vergoed. -/
@[artikel "5:99" 1, artikel "5:99" 2]
def Achterlating.teVergoeden (a : Achterlating) : Nat := ((a.zaken.filter fun z => (z.aangebracht || z.overgenomenTegenVergoeding) && !a.uitsluitingWerkt z).map (·.waarde)).sum

/-- Art. 5:99 lid 1–3: wat de eigenaar betaalt. Wat hij uit de erfpacht te vorderen heeft, trekt hij één keer af van het geheel. -/
@[artikel "5:99" 1, artikel "5:99" 2, artikel "5:99" 3]
def Achterlating.vergoeding (a : Achterlating) (vorderingEigenaar : Nat) : Nat := a.teVergoeden - vorderingEigenaar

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

/-- **Wie op erfpachtgrond een woning moest bouwen en betaalde, krijgt haar waarde vergoed, ook als de akte dat uitsluit**, en mag blijven zitten tot het geld er is. De uitsluiting werkt wel bij een bedrijfshal, als de bewoner zelf opzegt, als hij de woning niet zelf betaalde, en als hij haar onverplicht bouwde en mocht
weghalen. Ook wie de grond kort na het einde koopt, moet wachten tot de vergoeding is betaald. -/
theorem art5_99_woning (w : Nat) (b : Bool) (s e d : Dag) (hs : s ≤ e) : let gebouw : Achtergebleven := { waarde := w + 1 }; let huis : Achterlating := { zaken := [gebouw], akteSluitUit := true, voorWoningbouw := true }
    huis.vergoeding 0 = w + 1 ∧ art5_2_kanOpeisen true (.retentierecht (huis.retentie 0 0 s e b) (art5_100_opeiser e d)) = false ∧ Achterlating.vergoeding { huis with voorWoningbouw := false } 0 = 0 ∧ Achterlating.vergoeding { huis with erfpachterZegdeOp := true } 0 = 0 ∧
    Achterlating.vergoeding { huis with zaken := [{ gebouw with zelfBekostigd := false }] } 0 = 0 ∧ Achterlating.vergoeding { huis with zaken := [{ gebouw with onverplicht := true }] } 0 = 0 := by
  by_cases hd : d ≤ e
  · simp [Achterlating.vergoeding, Achterlating.teVergoeden, Achterlating.uitsluitingWerkt, magWegnemen, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, hd]
  · simp [Achterlating.vergoeding, Achterlating.teVergoeden, Achterlating.uitsluitingWerkt, magWegnemen, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, hd, Nat.not_le.1 hd, Nat.lt_of_le_of_lt hs (Nat.not_le.1 hd)]

/-- **Sluit de akte de vergoeding uit, dan krijgt de bewoner het huis van 100 dat hij moest bouwen wel vergoed en de schuur van 20 die hij zelf wilde niet** (art. 5:99 lid 2 onder d, "voor zover"). Heeft de eigenaar nog 30 te goed, dan trekt hij die één keer af. Mocht de erfpachter de schuur volgens de akte niet weghalen, dan
wordt zij toch vergoed. Zonder uitsluiting telt alles wat hij aanbracht of overnam, maar niet wat er al stond. -/
theorem art5_99_voorZover : let huis : Achtergebleven := { waarde := 100 }; let schuur : Achtergebleven := { waarde := 20, onverplicht := true }; let a : Achterlating := { zaken := [huis, schuur], akteSluitUit := true, voorWoningbouw := true }
    a.vergoeding 0 = 100 ∧ a.vergoeding 30 = 70 ∧ Achterlating.vergoeding { a with akteOverWegnemen := some false } 0 = 120 ∧ Achterlating.vergoeding { a with akteOverWegnemen := some true } 0 = 100 ∧ Achterlating.vergoeding { a with akteSluitUit := false } 30 = 90 ∧
    Achterlating.vergoeding { a with zaken := [huis, { waarde := 50, aangebracht := false }] } 0 = 100 ∧ Achterlating.vergoeding { a with zaken := [{ waarde := 50, aangebracht := false, overgenomenTegenVergoeding := true }] } 0 = 50 := by decide

/-- **De twee houden elkaar in evenwicht**: hoogstens een van beiden heeft nog iets te vorderen, omdat de eigenaar zijn canon eerst van de vergoeding aftrekt. -/
theorem art5_100_evenwicht (a : Achterlating) (v : Nat) (s e : Dag) (h : (a.retentie v 0 s e).magOpschorten = true) : v < a.teVergoeden ∧ (art5_100_retentieEigenaar v a.teVergoeden e).magOpschorten = false := by
  have hv : 0 < a.vergoeding v := of_decide_eq_true h
  have : v < a.teVergoeden := by
    unfold Achterlating.vergoeding at hv; omega
  refine ⟨this, ?_⟩
  simp [art5_100_retentieEigenaar, Retentie.magOpschorten, Nat.sub_eq_zero_of_le (Nat.le_of_lt this)]

/-- Is de toestemming er al, dan valt er niets te vervangen. -/
theorem art5_91_alGegeven : Toestemming.gegeven.vervangbaar = false ∧ Toestemming.geenVerklaring.vervangbaar = true := ⟨rfl, rfl⟩

/-- **Zijn er twee banken ingeschreven, dan moet de eigenaar aan allebei laten betekenen**; staat er niemand ingeschreven, dan hoeft er niets bij de inschrijving te worden overgelegd. -/
theorem art5_87_beideBanken : let o : Erfpachtopzegging := { grond := .doorErfpachter false, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2027, 6, 1⟩ }
    { o with grond := .tekortkoming [] true, betekendAanIngeschrevenen := [some (Datum.nr ⟨2026, 3, 3⟩), none] }.betekendAanAllen = false ∧ ({ o with grond := .tekortkoming [] true }.aanbieding false o.op 0).nodigeStukkenAangeboden = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
