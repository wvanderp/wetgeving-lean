import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 8, 10 en 12: recht van reclame, koop van vermogensrechten en ruil (art. 7:39–7:44 en 7:47–7:50)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Met het recht van reclame haalt een verkoper een onbetaalde zaak terug, ook uit een faillissement. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het recht van reclame (art. 7:39–7:44) -/

/-- Bij wie de zaak na de overdracht of vestiging kwam (art. 7:42 lid 1, 3:90 lid 2 en 3:236 lid 1). Was zij eenmaal bij de derde, dan blijft het `derde`, ook als hij haar later uitleent. -/
@[artikel "7:42" 1]
inductive Zaakplek where
  /-- In handen van de derde zelf, of bij pand van iemand over wie hij en de koper het eens zijn. -/
  | derde
  /-- "In handen van de koper … gebleven". -/
  | koper
  /-- Weg bij de koper, maar nooit bij de derde, zoals bij een buurman die haar van de koper leent. -/
  | iemandAnders
  deriving DecidableEq, Repr

/-- Wat de koper met de zaak deed (art. 7:42). -/
@[artikel "7:42" 1, artikel "7:42" 2]
structure Doorlevering where
  /-- De overdracht aan de derde (lid 1), of de vestiging van een vruchtgebruik of pandrecht (lid 2, art. 3:98). -/
  overdracht : Overdracht
  /-- Lid 2: het pand is met een authentieke of geregistreerde akte gevestigd (art. 3:237 lid 1). Dan hoeft de zaak niet bij de pandhouder te komen; waar zij is, zegt `zaakBij`. -/
  stilPand : Bool := false
  omNiet : Bool := false
  /-- Wat de derde wist van een onbevoegdheid van de koper, met zijn wegwijzersplicht (art. 3:86, 3:87 en 3:238). Of hij om niet verkreeg, zegt `omNiet`. -/
  derde : Verkrijgerspositie := {}
  /-- De derde moest redelijkerwijs verwachten dat de verkoper zou reclameren. -/
  moestReclameVerwachten : Bool := false
  zaakBij : Zaakplek := .derde
  deriving DecidableEq, Repr

/-- Art. 7:42: heeft de derde geldig verkregen? Lid 1: eigendom van de zaak zelf, geleverd volgens art. 3:90 lid 1 of 3:91. Lid 2: een vruchtgebruik of pandrecht; "van overeenkomstige toepassing" is ook dat de vestiging geldig moet zijn, met een titel, en dat de derde het bezit of de macht kreeg. Alleen een akte
(art. 3:95) is dus niet genoeg. Pand heeft een eigen vorm: de zaak in de macht van de pandhouder of van een derde over wie partijen het eens zijn (art. 3:236 lid 1), waarvoor hier bezits- en machtsverschaffing allebei volstaan, of een stil pandrecht bij akte (art. 3:237 lid 1).
Dat de zaak weg is bij de koper, is niet genoeg: voor een vuistpand, en bij art. 3:86 als zij eerst bij de koper bleef (art. 3:90 lid 2), moet zij bij de derde zijn gekomen (`zaakBij`).
Was de koper onbevoegd, dan beschermt goede trouw de derde: bij eigendom en vruchtgebruik volgens art. 3:86, bij pand volgens art. 3:238. Een stil pandrecht van een onbevoegde telt pas als de zaak in de macht van de pandhouder of een derde is gebracht; vul dan `.machtsverschaffing` in.
Leeskeuze: lid 1 zegt "de zaak … is overgedragen" en lid 2 noemt vruchtgebruik geven en verpanden; wie een aandeel in de zaak of een vruchtgebruik dat al bestond koopt, valt er niet onder, en ook niet wie een pandrecht of vruchtgebruik op een vordering kreeg, zoals op toonderpapier. Andere lezing: via art. 3:96 en 3:98 geldt voor hem hetzelfde als voor een koper van de zaak. -/
@[artikel "7:42" 1, artikel "7:42" 2]
def Doorlevering.verkregen (l : Doorlevering) : Bool :=
  let o := { l.overdracht with blijftBijVervreemder := l.overdracht.blijftBijVervreemder || l.zaakBij == Zaakplek.koper }
  let bezitOfMacht := [Levering.bezitsverschaffing, .machtsverschaffing].contains o.levering
  let volgensLid1 := bezitOfMacht && (o.geldig || o.beschermd86 { l.derde with omNiet := l.omNiet } { inHandenVerkrijger := l.zaakBij == Zaakplek.derde })
  match o.handeling, o.goed with
  | .overdracht, .zaak .. => volgensLid1
  | .vestiging, .beperktRecht .vruchtgebruik (.zaak ..) => volgensLid1
  | .vestiging, .beperktRecht .pand g@(.zaak ..) => o.overdraagbaar && o.titel.geldig false .vestiging &&
      ((bezitOfMacht && l.zaakBij == Zaakplek.derde && (Pandvestiging.inMacht false).geldig g && (o.bevoegd || art3_238_beschermd g false (some l.derde.wetenschap))) || (l.stilPand && Pandvestiging.stil.geldig g && o.bevoegd))
  | _, _ => false

/-- Art. 7:42: vervalt hierdoor het recht van reclame? Bij overdracht volgens art. 3:90 lid 1 of 3:91, en ook bij vruchtgebruik of pand, tegen een tegenprestatie en aan een derde die niets hoefde te verwachten. -/
@[artikel "7:42" 1, artikel "7:42" 2]
def Doorlevering.reclameVervalt (l : Doorlevering) : Bool :=
  l.zaakBij != Zaakplek.koper && !l.omNiet && !l.moestReclameVerwachten && l.verkregen

/-- Handelspapier, zoals een wissel, dat de koper voor de prijs accepteerde (art. 7:43). -/
@[artikel "7:43"]
inductive Handelspapier where
  | geen
  | volledigePrijs
  /-- Voor een deel. `zekerheid`: de verkoper stelt zekerheid voor wat de koper door zijn acceptatie zou moeten betalen. -/
  | deelPrijs (zekerheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:43: laat het papier reclame toe? -/
@[artikel "7:43"]
def Handelspapier.laatToe : Handelspapier → Bool
  | .geen => true
  | .volledigePrijs => false
  | .deelPrijs z => z

/-- De koper is insolvent (art. 7:40). -/
@[artikel "7:40" 1, artikel "7:40" 2]
structure Koperinsolventie where
  /-- Lid 2: schuldsanering; anders faillissement of surseance. -/
  schuldsanering : Bool := false
  /-- Lid 2: de koop kwam pas na de uitspraak tot schuldsanering tot stand. -/
  koopNaUitspraak : Bool := false
  /-- De laatste dag van de redelijke termijn die de verkoper stelde. -/
  termijnTot : Dag
  /-- De dag waarop de curator (of koper en bewindvoerder) betaalde of zekerheid stelde. -/
  betaaldOfZekerheid : Option Dag := none
  deriving DecidableEq, Repr

vereist Faillissementswet art "1" voor Koperinsolventie omdat "art. 7:40 lid 1: wanneer iemand in staat van faillissement is"
vereist Faillissementswet art "214" voor Koperinsolventie omdat "art. 7:40 lid 1: surseance van betaling"
vereist Faillissementswet art "284" voor Koperinsolventie omdat "art. 7:40 lid 2: de schuldsaneringsregeling natuurlijke personen"

/-- Art. 7:40: heeft de terugvordering geen gevolg omdat op tijd is betaald of zekerheid is gesteld? -/
@[artikel "7:40" 1, artikel "7:40" 2]
def Koperinsolventie.houdtZaak (i : Koperinsolventie) : Bool := !(i.schuldsanering && i.koopNaUitspraak) && i.betaaldOfZekerheid.any (· ≤ i.termijnTot)

/-- Art. 7:39 lid 2 en 3: hoeveel delen de verkoper terug kan vorderen en wat hij daarbij teruggeeft. Is een bepaald deel onbetaald (`bepaaldDeel`), dan dat deel. Anders een evenredig deel als het geleverde te verdelen is; en anders alleen alles, tegen teruggave van het betaalde. Leeskeuze: het evenredige deel gaat in hele delen, naar beneden afgerond, want meer dan het onbetaalde deel mag hij niet vorderen. Komt er zo geen enkel deel uit,
dan is het geleverde niet "voor een zodanige verdeling vatbaar" en geldt lid 3. Andere lezing: lid 3 geldt al zodra het deel niet precies uitkomt.
Is alles betaald, dan is er geen recht van reclame en geen omvang: lid 1 vraagt dat "de prijs niet betaald is". Is er niets betaald, dan gelden lid 2 en 3 niet en kan alles terug (lid 1).
Art. 7:41: alleen "voor zover" het nog in dezelfde staat is (`ongewijzigd` delen; bij een bepaald deel: daarvan). Leeskeuze: is een deel van de prijs betaald en kan daarom alleen het geheel terug (lid 3), dan moet ook het geheel nog in dezelfde staat zijn. -/
@[artikel "7:39" 1, artikel "7:39" 2, artikel "7:39" 3, artikel "7:41"]
def art7_39_omvang (r : Ruil) (bepaaldDeel : Option Nat) (verdeelbaar : Bool) (ongewijzigd : Nat) : Nat × Nat := if r.prijs ≤ r.betaald then (0, 0) else match bepaaldDeel with
  | some n => (min (min n r.geleverd) ongewijzigd, 0)
  | none => if r.betaald == 0 then (min r.geleverd ongewijzigd, 0) else
    let evenredig := (r.prijs - r.betaald) * r.geleverd / r.prijs
    if verdeelbaar && decide (0 < evenredig) then (min evenredig ongewijzigd, 0) else if r.geleverd ≤ ongewijzigd then (r.geleverd, r.betaald) else (0, 0)

/-- Een verkoper die een onbetaalde zaak terugvordert (art. 7:39–7:44). -/
@[artikel "7:39" 1, artikel "7:41", artikel "7:42" 1, artikel "7:43", artikel "7:44"]
structure Reclamerecht where
  zaak : Goed := voorbeeldFiets
  afgeleverd : Bool := true
  /-- De betaling, als verbintenis van de koper. -/
  betaling : Tekortkoming
  vorm : Verklaringsvorm := .schriftelijk
  /-- Art. 7:41: hoeveel van de afgeleverde delen nog in dezelfde staat zijn als bij de aflevering; bij één zaak 1 of 0. -/
  ongewijzigd : Nat := 1
  /-- Lid 2 en 3: de prijs, wat daarvan is betaald en hoeveel delen er zijn geleverd; standaard één onbetaalde zaak. -/
  koop : Ruil := ⟨1, 0, 1, 1⟩
  /-- Lid 2: alleen de prijs van dit aantal bepaalde delen is niet betaald. -/
  bepaaldDeel : Option Nat := none
  /-- Lid 2: het geleverde is te verdelen. -/
  verdeelbaar : Bool := false
  doorlevering : Option Doorlevering := none
  papier : Handelspapier := .geen
  /-- Art. 7:44: de dag waarop de zaak bij de koper, of bij iemand voor hem, is opgeslagen. -/
  opgeslagen : Dag
  insolventie : Option Koperinsolventie := none
  deriving DecidableEq, Repr

namespace Reclamerecht

/-- Art. 7:44: de laatste dag om te reclameren: zes weken na de opeisbaarheid en zestig dagen na de opslag moeten allebei voorbij zijn. Leeskeuze: de dag van de opslag telt zelf niet mee, en de Algemene termijnenwet geldt. -/
@[artikel "7:44"]
def laatsteDag (r : Reclamerecht) : Option Dag :=
  (AlgemeneTermijnenwet.einddag r.betaling.opeisbaar (.weken 6)).bind fun a => (AlgemeneTermijnenwet.einddag r.opgeslagen (.dagen 60)).map (max a)

/-- Art. 7:39 lid 1: gaat het om een roerende zaak die geen registergoed is? -/
@[artikel "7:39" 1]
def roerendeZaak (r : Reclamerecht) : Bool := !r.zaak.registergoed && match r.zaak with
  | .zaak o _ => art3_3_lid2_roerend o
  | _ => false

/-- Art. 7:39 lid 1 en 7:41–7:44: heeft de verkoper op dag `d` de bevoegdheid? Aan de eisen voor ontbinding (art. 6:265) moet zijn voldaan, dus de koper is meestal al in verzuim. Ook moet de prijs nog "niet betaald" zijn: na een te late betaling kan de verkoper soms nog ontbinden (art. 6:265), maar niet meer reclameren. Is maar een deel nog in dezelfde staat, dan blijft de bevoegdheid voor dat deel ("voor zover", art. 7:41); hoeveel hij terugkrijgt, zegt `art7_39_omvang`. `gerechtvaardigd`: het tekort is niet van te geringe betekenis (art. 6:265 lid 1, een open norm). -/
@[artikel "7:39" 1, artikel "7:41", artikel "7:42" 1, artikel "7:43", artikel "7:44"]
def bevoegd (r : Reclamerecht) (d : Dag) (gerechtvaardigd : Bool := true) : Bool :=
  r.roerendeZaak && r.afgeleverd && r.betaling.openstaand d && r.betaling.magOntbinden d gerechtvaardigd && decide (0 < r.ongewijzigd) && !r.doorlevering.any (·.reclameVervalt) && r.papier.laatToe && r.laatsteDag.any (d ≤ ·)

/-- Art. 7:39 lid 2 en 3 en 7:41: hoeveel delen de verkoper terugkrijgt en wat hij teruggeeft. -/
@[artikel "7:39" 2, artikel "7:39" 3, artikel "7:41"]
def omvang (r : Reclamerecht) : Nat × Nat := art7_39_omvang r.koop r.bepaaldDeel r.verdeelbaar r.ongewijzigd

/-- Art. 7:39 lid 1 en 7:40: heeft een verklaring op dag `d` gevolg, zodat de koop is ontbonden en het recht van de koper eindigt? Kan de verkoper geen enkel deel terugkrijgen (`omvang`), dan heeft zij geen gevolg: de koop wordt "slechts voor het teruggevorderde deel" ontbonden (lid 2). `gerechtvaardigd`: als bij `bevoegd`. -/
@[artikel "7:39" 1, artikel "7:40" 1]
def werkt (r : Reclamerecht) (d : Dag) (gerechtvaardigd : Bool := true) : Bool := r.bevoegd d gerechtvaardigd && decide (0 < r.omvang.1) && r.vorm.voldoet true && !r.insolventie.any (·.houdtZaak)

end Reclamerecht

/-- Een onbetaalde levering: op 2 maart 2026 geleverd, te betalen tot en met die dag. -/
def voorbeeldReclame : Reclamerecht := let d := Datum.nr ⟨2026, 3, 2⟩; { betaling := { opeisbaar := d, oorzaak := { schuld := true }, gronden := [.termijn d] }, opgeslagen := d }

/-- **Een leverancier kan onbetaalde spullen terughalen, zelfs uit een faillissement, maar niet lang.** Geleverd op 2 maart 2026: tot en met 1 mei. Zijn de zakken cement allemaal al gebruikt, doorverkocht of met een wissel betaald, dan kan het niet meer; betaalt de curator op tijd, dan ook niet. -/
theorem art7_39_leverancier : let r := voorbeeldReclame; let d := Datum.nr ⟨2026, 4, 1⟩; let door : Doorlevering := { overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing } }
    r.laatsteDag = some (Datum.nr ⟨2026, 5, 1⟩) ∧ r.werkt d = true ∧ r.werkt (Datum.nr ⟨2026, 5, 1⟩) = true ∧ r.werkt (Datum.nr ⟨2026, 5, 2⟩) = false ∧ r.werkt (Datum.nr ⟨2026, 3, 2⟩) = false ∧ { r with vorm := .mondeling }.werkt d = false ∧ { r with ongewijzigd := 0 }.werkt d = false ∧
    { r with doorlevering := some door }.werkt d = false ∧ { r with papier := .volledigePrijs }.werkt d = false ∧ { r with papier := .deelPrijs true }.werkt d = true ∧ { r with papier := .deelPrijs false }.werkt d = false ∧ { r with zaak := voorbeeldGrond }.werkt d = false ∧
    { r with zaak := .vordering .aanToonder }.werkt d = false ∧ { r with afgeleverd := false }.werkt d = false ∧ { r with insolventie := some { termijnTot := d } }.werkt d = true ∧ { r with insolventie := some { termijnTot := d, betaaldOfZekerheid := some d } }.werkt d = false := by decide +kernel

/-- **Staat er nog maar een paar euro open, dan mag de leverancier de spullen niet terughalen** als dat tekort de ontbinding niet rechtvaardigt (art. 7:39 lid 1 met 6:265 lid 1). -/
theorem art7_39_geringTekort (r : Reclamerecht) (d : Dag) : r.bevoegd d false = false ∧ voorbeeldReclame.bevoegd (Datum.nr ⟨2026, 4, 1⟩) true = true := by
  exact ⟨by simp [Reclamerecht.bevoegd, Tekortkoming.magOntbinden], by decide +kernel⟩

/-- **Betaalt de koper alsnog, dan kan de leverancier de spullen niet meer terughalen**, ook al kwam het geld te laat en zou hij volgens Boek 6 nog kunnen ontbinden (art. 7:39 lid 1, "indien de prijs niet betaald is"). -/
theorem art7_39_alsnogBetaald : let betaald := Datum.nr ⟨2026, 3, 20⟩; let r : Reclamerecht := { voorbeeldReclame with betaling := { voorbeeldReclame.betaling with nagekomen := some betaald } }
    r.werkt (betaald - 1) = true ∧ r.werkt betaald = false ∧ r.betaling.magOntbinden betaald true = true := by decide +kernel

/-- **Wie de spullen cadeau kreeg, of wist dat zij niet waren betaald, moet ze teruggeven.** Hetzelfde geldt zolang de zaak bij de koper bleef staan. Een pandhouder of vruchtgebruiker te goeder trouw is ook beschermd (lid 2), maar alleen als zijn recht geldig is gevestigd. Met een stil pandrecht pas als de zaak niet meer bij de koper is. -/
theorem art7_42_derde : let door : Doorlevering := { overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing } }
    door.reclameVervalt = true ∧ { door with omNiet := true }.reclameVervalt = false ∧ { door with moestReclameVerwachten := true }.reclameVervalt = false ∧ { door with zaakBij := .koper }.reclameVervalt = false ∧
    { door with overdracht := { goed := voorbeeldFiets, levering := .machtsverschaffing, omstandigheden := { voorwaarde := some .opschortend } } }.reclameVervalt = true ∧ { door with overdracht := { goed := voorbeeldFiets, levering := .akte, omstandigheden := { inMachtVervreemder := false } } }.reclameVervalt = false := by decide

/-- **Een pandrecht zonder geldige titel, of van iemand die niet mocht verpanden aan wie dat wist, houdt de leverancier niet tegen** (art. 7:42 lid 2 met 3:98 en 3:238). Bij een geldig pandrecht of vruchtgebruik vervalt de reclame. Een stil pandrecht vraagt een akte, en de zaak moet uit de handen van de koper zijn. -/
theorem art7_42_lid2_vestiging : let op (r : Recht) (t : Overdrachtstitel) (b : Bool) (l : Levering) : Doorlevering := { overdracht := { goed := .beperktRecht r voorbeeldFiets, handeling := .vestiging, titel := t, bevoegd := b, levering := l } }
    [Recht.pand, .vruchtgebruik].map (fun r => (op r {} true .bezitsverschaffing).reclameVervalt) = [true, true] ∧ [Recht.pand, .vruchtgebruik].map (fun r => (op r { geldigheid := .nietig } true .bezitsverschaffing).reclameVervalt) = [false, false] ∧
    [Recht.pand, .vruchtgebruik].map (fun r => { op r {} false .bezitsverschaffing with derde := { wetenschap := { kende := true } } }.reclameVervalt) = [false, false] ∧ (op .pand {} true .akte).reclameVervalt = false ∧ { op .pand {} true .akte with stilPand := true }.reclameVervalt = true ∧ { op .vruchtgebruik {} true .akte with stilPand := true }.reclameVervalt = false ∧
    { op .pand { geldigheid := .nietig } true .akte with stilPand := true }.reclameVervalt = false ∧ { op .pand { geldigheid := .vernietigbaar } true .akte with stilPand := true }.reclameVervalt = true ∧ { op .pand {} false .akte with stilPand := true }.reclameVervalt = false ∧ { op .pand {} true .akte with stilPand := true, zaakBij := .koper }.reclameVervalt = false ∧
    { op .pand {} true .bezitsverschaffing with omNiet := true }.reclameVervalt = false ∧ ({ overdracht := { goed := .beperktRecht .pand voorbeeldFiets, handeling := .afstand, levering := .bezitsverschaffing } } : Doorlevering).reclameVervalt = false := by decide

/-- **Wie toonder- of orderpapier van de koper in pand of vruchtgebruik neemt, houdt de leverancier van de fiets niet tegen**: art. 7:42 lid 2 vraagt dat "de zaak" zelf in vruchtgebruik is gegeven of verpand. -/
theorem art7_42_lid2_alleenDeZaak (v : Vorderingsvorm) (l : Levering) : let op (r : Recht) (g : Goed) : Doorlevering := { overdracht := { goed := .beperktRecht r g, handeling := .vestiging, levering := l }, stilPand := true }
    (op .pand (.vordering v)).reclameVervalt = false ∧ (op .vruchtgebruik (.vordering v)).reclameVervalt = false ∧ (op .pand voorbeeldFiets).reclameVervalt = true := by
  cases v <;> cases l <;> decide

/-- **Was de fiets al aan een ander verkocht en geleverd, dan verliest de leverancier zijn recht toch aan de bank die haar te goeder trouw in vuistpand neemt** (art. 3:238 lid 1), en ook aan een koper of vruchtgebruiker te goeder trouw (art. 3:86 lid 1). Wie de onbevoegdheid kende of niets betaalde, is niet
beschermd, en een koper of vruchtgebruiker die niet zegt van wie hij de fiets kreeg evenmin (art. 3:87). Een stil pandrecht beschermt pas als de zaak uit handen is gegeven. -/
theorem art7_42_goedeTrouw : let eigendom : Overdracht := { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing }; let recht (r : Recht) : Overdracht := { eigendom with goed := .beperktRecht r voorbeeldFiets, handeling := .vestiging }
    let drie (f : Doorlevering → Doorlevering) := [eigendom, recht .vruchtgebruik, recht .pand].map fun o => (f { overdracht := o }).reclameVervalt
    drie id = [true, true, true] ∧ drie ({ · with derde := { wetenschap := { kende := true } } }) = [false, false, false] ∧ drie ({ · with omNiet := true }) = [false, false, false] ∧ drie ({ · with moestReclameVerwachten := true }) = [false, false, false] ∧
    drie ({ · with derde := { wegwijzer := some { verkregenOp := 0, gevraagdOp := 0 } } }) = [false, false, true] ∧ ({ overdracht := { eigendom with blijftBijVervreemder := true } } : Doorlevering).verkregen = true ∧ ({ overdracht := { eigendom with blijftBijVervreemder := true }, zaakBij := .koper } : Doorlevering).verkregen = false ∧
    ({ overdracht := { recht .pand with levering := .akte }, stilPand := true } : Doorlevering).reclameVervalt = false ∧ ({ overdracht := { recht .pand with levering := .machtsverschaffing }, stilPand := true } : Doorlevering).reclameVervalt = true := by decide +kernel

/-- **Belooft de koper de fiets voor de bank te houden en leent hij haar daarna aan de buurman uit, dan heeft de bank geen vuistpand en houdt de leverancier zijn recht** (art. 3:236 lid 1), ook als de koper zelf mocht verpanden. Kwam de fiets wel bij de bank, dan vervalt de reclame. Een stil pandrecht
bestaat ook zonder dat. Is de fiets zo verkocht door een koper die dat niet mocht, dan is de verkrijger pas beschermd als hij haar in handen heeft (art. 3:90 lid 2). -/
theorem art7_42_buurman (b : Bool) : let bij (z : Zaakplek) (b s : Bool) (g : Goed) (h : Goederenhandeling) : Doorlevering := { overdracht := { goed := g, handeling := h, bevoegd := b, levering := .bezitsverschaffing, blijftBijVervreemder := true }, zaakBij := z, stilPand := s }
    let pand (z : Zaakplek) (b s : Bool) := bij z b s (.beperktRecht .pand voorbeeldFiets) .vestiging; let koop (z : Zaakplek) (b : Bool) := bij z b false voorbeeldFiets .overdracht
    (pand .koper b false).verkregen = false ∧ (pand .iemandAnders b false).verkregen = false ∧ (pand .iemandAnders b false).reclameVervalt = false ∧ (pand .derde b false).reclameVervalt = true ∧ (pand .iemandAnders true true).reclameVervalt = true ∧ (pand .iemandAnders false true).reclameVervalt = false ∧
    (koop .iemandAnders false).reclameVervalt = false ∧ (koop .derde false).reclameVervalt = true ∧ (koop .iemandAnders true).reclameVervalt = true ∧ ({ overdracht := { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing }, zaakBij := .koper } : Doorlevering).verkregen = false := by cases b <;> decide

/-- **Alleen wie de zaak zelf krijgt, of er een nieuw vruchtgebruik of pandrecht op krijgt, laat de reclame vervallen.** Een vruchtgebruik dat al bestond doorverkopen, of een aandeel, is geen overdracht van de zaak. -/
theorem art7_42_lid1_deZaak : let koop (g : Goed) : Doorlevering := { overdracht := { goed := g, levering := .bezitsverschaffing } }
    (koop voorbeeldFiets).reclameVervalt = true ∧ (koop (.beperktRecht .vruchtgebruik voorbeeldFiets)).reclameVervalt = false ∧ (koop (.aandeel voorbeeldFiets)).reclameVervalt = false ∧ (koop (.beperktRecht .vruchtgebruik voorbeeldFiets)).overdracht.geldig = true := by decide

/-- **Voor een vuistpand is de macht over de zaak genoeg** (art. 3:236 lid 1), ook als de bank haar door een ander laat bewaren. Vruchtgebruik vraagt zonder voorwaarde bezit. Op een huis kan zo geen pand komen. -/
theorem art7_42_vuistpand : let macht (r : Recht) (g : Goed) : Doorlevering := { overdracht := { goed := .beperktRecht r g, handeling := .vestiging, levering := .machtsverschaffing } }
    (macht .pand voorbeeldFiets).reclameVervalt = true ∧ (macht .vruchtgebruik voorbeeldFiets).reclameVervalt = false ∧ (macht .pand voorbeeldGrond).reclameVervalt = false := by decide

/-- **Staat de fiets bij de fietsenmaker en krijgt de derde alleen een akte, dan houdt de leverancier zijn recht**, of het nu om eigendom, vruchtgebruik of pand gaat (art. 7:42 met 3:90 lid 1, 3:91 en 3:95). Alleen een stil pandrecht komt met een akte tot stand, als die authentiek of geregistreerd is. -/
theorem art7_42_lid2_akte : let bijDerde : Leveringsomstandigheden := { inMachtVervreemder := false }; let akte (r : Recht) : Doorlevering := { overdracht := { goed := .beperktRecht r voorbeeldFiets, handeling := .vestiging, levering := .akte, omstandigheden := bijDerde } }
    (akte .vruchtgebruik).overdracht.geldig = true ∧ [Recht.vruchtgebruik, .pand].map (fun r => (akte r).reclameVervalt) = [false, false] ∧ ({ overdracht := { goed := voorbeeldFiets, levering := .akte, omstandigheden := bijDerde } } : Doorlevering).reclameVervalt = false ∧
    { akte .pand with stilPand := true }.reclameVervalt = true ∧ { akte .vruchtgebruik with stilPand := true }.reclameVervalt = false := by decide

/-- **Beide termijnen moeten om zijn**: staat de zaak er al lang maar is de rekening pas later opeisbaar, dan tellen de zes weken. -/
theorem art7_44_beide : let r := voorbeeldReclame; let later := Datum.nr ⟨2026, 6, 1⟩
    { r with betaling := { r.betaling with opeisbaar := later } }.laatsteDag = some (Datum.nr ⟨2026, 7, 13⟩) ∧ { r with opgeslagen := later }.laatsteDag = some (Datum.nr ⟨2026, 7, 31⟩) := by decide +kernel

/-- Bij schuldsanering mag de betaling de zaak alleen redden als de koop van vóór de uitspraak is. Een te late betaling redt nooit. -/
theorem art7_40_lid2 (t : Dag) (k : Bool) : ({ schuldsanering := true, koopNaUitspraak := k, termijnTot := t, betaaldOfZekerheid := some t } : Koperinsolventie).houdtZaak = !k ∧ ({ koopNaUitspraak := k, termijnTot := t, betaaldOfZekerheid := some t } : Koperinsolventie).houdtZaak = true ∧
    ({ schuldsanering := k, termijnTot := t, betaaldOfZekerheid := some (t + 1) } : Koperinsolventie).houdtZaak = false := by
  cases k <;> simp [Koperinsolventie.houdtZaak, Nat.not_succ_le_self]

/-- **Van tien balen waarvan er zes zijn betaald, kan de verkoper er vier terughalen; van één machine die voor zes tiende is betaald, de hele, tegen teruggave van het geld.** Dat stemt bij delen overeen met gedeeltelijke ontbinding (art. 6:270): over de zes balen is de prijs precies betaald. -/
theorem art7_39_balen : let r : Ruil := ⟨100000, 60000, 10, 10⟩
    art7_39_omvang r none true 10 = (4, 0) ∧ art7_39_omvang r (some 3) true 10 = (3, 0) ∧ art7_39_omvang r (some 12) true 12 = (10, 0) ∧ art7_39_omvang ⟨100000, 60000, 1, 1⟩ none false 1 = (1, 60000) ∧ r.prijsNa 4 = r.betaald ∧ r.ongedaan 4 = (0, 4) := by decide

/-- **Van twee balen die voor 60% zijn betaald, is 40% niet af te splitsen: de leverancier haalt ze allebei terug en geeft het geld terug** (art. 7:39 lid 3, "in alle andere gevallen van gedeeltelijke betaling"). Is er al een gebruikt, dan kan dat niet meer (art. 7:41). Is er de helft betaald, dan kan er
één terug; bij drie balen en 60% ook. -/
theorem art7_39_tweeBalen : let twee : Ruil := ⟨100000, 60000, 2, 2⟩; let r : Reclamerecht := { voorbeeldReclame with koop := twee, verdeelbaar := true, ongewijzigd := 2 }
    art7_39_omvang twee none true 2 = (2, 60000) ∧ r.werkt (Datum.nr ⟨2026, 4, 1⟩) = true ∧ art7_39_omvang twee none true 1 = (0, 0) ∧ art7_39_omvang { twee with betaald := 50000 } none true 2 = (1, 0) ∧ art7_39_omvang ⟨100000, 60000, 3, 3⟩ none true 3 = (1, 0) := by decide +kernel

/-- **Van tien onbetaalde zakken cement zijn er vier gebruikt: de andere zes kan de leverancier nog terughalen** (art. 7:41, "voor zover"). Van twee verschillende onbetaalde machines waarvan er één is verbouwd, kan de andere terug. Is er één machine geleverd en is die verbouwd, dan niets, en hoeft hij ook niets terug te geven. -/
theorem art7_41_cement : let r : Ruil := ⟨100000, 0, 10, 10⟩
    art7_39_omvang r none true 6 = (6, 0) ∧ art7_39_omvang { r with betaald := 50000 } (some 5) true 2 = (2, 0) ∧ art7_39_omvang { r with betaald := 50000 } none true 3 = (3, 0) ∧ art7_39_omvang ⟨100000, 0, 2, 2⟩ none false 1 = (1, 0) ∧ art7_39_omvang ⟨100000, 60000, 2, 2⟩ none false 1 = (0, 0) ∧ art7_39_omvang ⟨100000, 60000, 1, 1⟩ none false 0 = (0, 0) ∧ { voorbeeldReclame with ongewijzigd := 6 }.bevoegd (Datum.nr ⟨2026, 4, 1⟩) = true ∧ { voorbeeldReclame with ongewijzigd := 0 }.bevoegd (Datum.nr ⟨2026, 4, 1⟩) = false := by decide +kernel

/-- **Is van twee machines die alleen samen terug kunnen er één verbouwd en is er al deels betaald, dan ontbindt de verklaring van de leverancier niets** (art. 7:39 lid 3 met 7:41). Was er niets betaald, of was er niets verbouwd, dan werkt zij wel. Is alles betaald, dan valt er niets terug te vorderen. -/
theorem art7_39_lid3_nietsTerug : let d := Datum.nr ⟨2026, 4, 1⟩; let r : Reclamerecht := { voorbeeldReclame with koop := ⟨100000, 60000, 2, 2⟩ }
    r.omvang = (0, 0) ∧ r.werkt d = false ∧ { r with ongewijzigd := 2 }.omvang = (2, 60000) ∧ { r with ongewijzigd := 2 }.werkt d = true ∧ { r with koop := ⟨100000, 0, 2, 2⟩ }.werkt d = true ∧ { r with bepaaldDeel := some 1 }.omvang = (1, 0) ∧ { r with koop := ⟨100000, 50000, 2, 2⟩, verdeelbaar := true }.omvang = (1, 0) ∧
    art7_39_omvang ⟨100000, 100000, 1, 1⟩ none false 1 = (0, 0) ∧ art7_39_omvang ⟨100000, 100000, 2, 2⟩ (some 1) true 2 = (0, 0) ∧ art7_39_omvang ⟨100000, 99999, 1, 1⟩ none false 1 = (1, 99999) := by decide +kernel

/-- Wat er na de aflevering met de zaak gebeurde en telt als de verkoper haar terugvordert (art. 7:39 lid 1, slot). -/
@[artikel "7:39" 1]
structure Reclameafrekening where
  /-- De schade aan de teruggevorderde zaak, de dag waarop zij ontstond en of hij toen niet zorgde als een zorgvuldig schuldenaar. -/
  schade : Nat := 0
  schadeOp : Dag
  onzorgvuldig : Bool := false
  /-- Art. 6:84: de dag vanaf wanneer hij in verzuim is met de teruggave. -/
  verzuimTeruggave : Option Dag := none
  /-- Art. 6:84: de schade is aan de verkoper toe te rekenen. -/
  aanVerkoper : Bool := false
  /-- Art. 6:84: het deel van de schade dat de verkoper ook bij teruggave op tijd had geleden. -/
  ookAndersGeleden : Nat := 0
  /-- Art. 6:273, tweede zin, met 6:78: het voordeel dat hij van de schade heeft, zoals geld van een verzekeraar. -/
  voordeel : Nat := 0
  /-- Art. 6:275: de vruchten die de zaak opbracht. -/
  rekening : Bezitsrekening := {}
  teGoederTrouw : Bool := true
  /-- Art. 6:276: de koper is onbekwaam; `some`: hoeveel hem echt tot voordeel strekte of bij zijn vertegenwoordiger kwam. -/
  onbekwaamMetVoordeel : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:39 lid 1, slot: wat de koper naast de zaak zelf moet betalen als de verklaring op dag `d` werkt. Art. 6:273 (zorgplicht), 6:275 (vruchten en schade) en 6:276 (onbekwame) gelden "van overeenkomstige toepassing"; art. 6:271 geeft de teruggave zelf (`art7_39_lid1_ongedaan`). Art. 6:272 en
6:274 noemt het lid niet. Kosten die de koper vergoed krijgt, geeft `art6_275_afrekening`. Leeskeuze: schade aan de zaak telt pas vanaf de verklaring. Elke beschadiging van daarvoor verandert de staat, zodat dat deel niet terugkomt (art. 7:41, `ongewijzigd`) en de koop daarvoor blijft bestaan; ook een voordeel uit die schade blijft dan bij de koper. Andere lezing: een kleine
kras laat de zaak "in dezelfde staat", en dan geldt de zorgplicht van art. 6:273 al vanaf het tijdstip dat de koper "redelijkerwijze met een ontbinding rekening moet houden", dus soms vóór de verklaring.
`onrechtmatigeDaden`: daden van de koper tegen de verkoper, met de schade (art. 6:275 met 3:121 lid 1); wat al onder `schade` valt, hoort daar niet nog eens in. Te goeder trouw telt alleen een daad vanaf het inroepen van het recht (art. 3:121 lid 3), en dat is hier de verklaring: op dag `d` zelf telt zij mee. -/
@[artikel "7:39" 1]
def Reclamerecht.koperVerschuldigd (r : Reclamerecht) (d : Dag) (a : Reclameafrekening) (gerechtvaardigd : Bool := true) (onrechtmatigeDaden : List (OnrechtmatigeDaad × Nat) := []) : Nat :=
  if r.werkt d gerechtvaardigd then
    let naVerklaring := if d ≤ a.schadeOp then art6_273_vergoeding d (some d) a.schadeOp a.onzorgvuldig a.schade a.voordeel (verzuimVanaf := a.verzuimTeruggave.map (max d)) (aanWederpartij := a.aanVerkoper) (ookAndersGeleden := a.ookAndersGeleden) else 0
    let schades : List Bezittersschade := onrechtmatigeDaden.map fun (daad, schade) => { daad := daad, schade := schade, naInroepen := decide (d ≤ daad.op.nr) }
    let bedrag := naVerklaring + art6_275_verschuldigd a.rekening a.teGoederTrouw schades
    art6_276_onbekwame a.onbekwaamMetVoordeel.isSome bedrag (a.onbekwaamMetVoordeel.getD 0)
  else 0

/-- **Wie weet dat de leverancier zijn machine terugwil en haar in de regen zet, betaalt de schade, en geeft ook de huur af die hij er daarna mee verdiende.** Schade van vóór de verklaring telt niet, ook niet als de verzekeraar haar de koper vergoedde. Kon hij er niets aan doen, dan betaalt hij alleen wat zijn verzekeraar hem gaf, tenzij hij al te laat was met
teruggeven (art. 6:84; meer gevallen in `art7_39_lid1_teLaatTerug`). Een onbekwame betaalt niet meer dan zijn voordeel. Werkt de reclame niet, dan geldt dit
artikel niet. -/
theorem art7_39_lid1_afrekening : let d := Datum.nr ⟨2026, 4, 1⟩; let a : Reclameafrekening := { schade := 5000, schadeOp := d + 5, onzorgvuldig := true, rekening := { vruchtenVoorInroepen := 700, vruchtenNaInroepen := 300 } }
    voorbeeldReclame.koperVerschuldigd d a = 5300 ∧ voorbeeldReclame.koperVerschuldigd d { a with schadeOp := d - 1 } = 300 ∧ voorbeeldReclame.koperVerschuldigd d { a with schadeOp := d - 1, voordeel := 2000 } = 300 ∧ voorbeeldReclame.koperVerschuldigd d { a with onzorgvuldig := false } = 300 ∧ voorbeeldReclame.koperVerschuldigd d { a with onzorgvuldig := false, voordeel := 2000 } = 2300 ∧ voorbeeldReclame.koperVerschuldigd d { a with onzorgvuldig := false, voordeel := 2000, verzuimTeruggave := some (d + 5) } = 5300 ∧ voorbeeldReclame.koperVerschuldigd d { a with teGoederTrouw := false } = 6000 ∧
    voorbeeldReclame.koperVerschuldigd d { a with onbekwaamMetVoordeel := some 200 } = 200 ∧ { voorbeeldReclame with vorm := .mondeling }.koperVerschuldigd d a = 0 ∧ voorbeeldReclame.koperVerschuldigd d { a with schadeOp := d } = 5300 := by decide +kernel

/-- **Brandt de machine buiten schuld van de koper af terwijl hij al te laat was met teruggeven, dan betaalt hij toch** (art. 6:273 met 6:84), tenzij de brand aan de verkoper ligt of er bij teruggave op tijd ook was geweest. Was hij nog niet te laat, dan komt alleen zijn voordeel de verkoper toe. -/
theorem art7_39_lid1_teLaatTerug : let d := Datum.nr ⟨2026, 4, 1⟩; let betaalt (a : Reclameafrekening) := voorbeeldReclame.koperVerschuldigd d a; let a : Reclameafrekening := { schade := 5000, schadeOp := d + 5, verzuimTeruggave := some (d + 5) }
    betaalt a = 5000 ∧ betaalt { a with verzuimTeruggave := some (d + 6) } = 0 ∧ betaalt { a with aanVerkoper := true } = 0 ∧ betaalt { a with ookAndersGeleden := 5000 } = 0 ∧ betaalt { a with verzuimTeruggave := none, voordeel := 2000 } = 2000 ∧
    betaalt { a with schadeOp := d - 1, verzuimTeruggave := some (d - 3) } = 0 := by decide +kernel

/-- **Vernielt de koper de zaak met opzet op of na de dag van de verklaring, dan betaalt hij die schade naast de vruchten** (art. 6:275 met 3:121 lid 1 en 3). Voor een daad van daarvoor betaalt alleen een koper te kwader trouw. De dag van de daad beslist. -/
theorem art7_39_lid1_onrechtmatig : let d := Datum.nr ⟨2026, 4, 1⟩; let daad (op : Datum) : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := true }, op := op }
    let betaalt (trouw : Bool) (op : Datum) := voorbeeldReclame.koperVerschuldigd d { schadeOp := d, rekening := { vruchtenNaInroepen := 300 }, teGoederTrouw := trouw } true [(daad op, 400)]
    betaalt true ⟨2026, 4, 2⟩ = 700 ∧ betaalt true ⟨2026, 4, 1⟩ = 700 ∧ betaalt true ⟨2026, 3, 31⟩ = 300 ∧ betaalt false ⟨2026, 3, 31⟩ = 700 := by decide +kernel

/-- **Voor een paar euro kan de leverancier de spullen niet terughalen, en dan is de koper ook niets extra's schuldig** (art. 7:39 lid 1 met 6:265 lid 1). -/
theorem art7_39_geringTekort_geenGevolg (r : Reclamerecht) (d : Dag) (a : Reclameafrekening) : r.werkt d false = false ∧ r.koperVerschuldigd d a false = 0 ∧ voorbeeldReclame.werkt (Datum.nr ⟨2026, 4, 1⟩) true = true := by
  have h : r.werkt d false = false := by simp [Reclamerecht.werkt, (art7_39_geringTekort r d).1]
  exact ⟨h, by simp [Reclamerecht.koperVerschuldigd, h], by decide +kernel⟩

/-- **Het recht van reclame heeft altijd een laatste dag** (art. 7:44): beide termijnen zijn uit te rekenen, dus er is geen geval waarin het onbeperkt duurt. -/
theorem art7_44_altijdEinde (r : Reclamerecht) : ∃ e, r.laatsteDag = some e ∧ ∀ d, e < d → r.bevoegd d = false := by
  refine ⟨_, rfl, fun d h => ?_⟩
  have : ¬ d ≤ _ := Nat.not_le.2 h
  simp [Reclamerecht.bevoegd, Reclamerecht.laatsteDag, AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag] at this ⊢
  intros; omega

/-- **Haalt de verkoper alles terug, dan is dat gewone ongedaanmaking** (art. 6:271): hij krijgt wat hij leverde en geeft terug wat was betaald. -/
theorem art7_39_lid1_ongedaan (r : Ruil) (h : 0 < r.delen) (hp : r.betaald < r.prijs) : art7_39_omvang r none false r.geleverd = ((r.ongedaan r.delen).2, (r.ongedaan r.delen).1) := by
  have hn : ¬ r.prijs ≤ r.betaald := Nat.not_le.2 hp
  rw [art7_39_omvang, ite_eq_right hn, (art6_271_allesTerug r h).2]
  cases hb : r.betaald == 0 <;> simp_all

/-! ## Koop van een vermogensrecht en van een nalatenschap (art. 7:47 en 7:48) -/

/-- Art. 7:47: geldt een regel van afdeling 1–9 ook bij de koop van een vermogensrecht, zoals een vordering of een octrooi? Voor zover dat bij de aard van het recht past en titel 1AA niet geldt. -/
@[artikel "7:47"]
def art7_47_regelGeldt (g : Goed) (pastBijAard onderTitel1AA : Bool) : Bool := match g with
  | .zaak .. => true
  | _ => pastBijAard && !onderTitel1AA

/-- **Wie een vordering koopt, kan klagen dat zij niet bestaat, maar hoeft haar niet op te halen.** Een zaak valt altijd onder de koopregels, een digitale licentie voor een consument niet. -/
theorem art7_47_vordering (o : Object) (t p a : Bool) : art7_47_regelGeldt (.vordering .opNaam) true false = true ∧ art7_47_regelGeldt (.vordering .opNaam) false a = false ∧ art7_47_regelGeldt (.anderRecht false) p true = false ∧ art7_47_regelGeldt (.zaak o t) p a = true := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- De verkoop van een nalatenschap (art. 7:48). -/
@[artikel "7:48" 1, artikel "7:48" 2, artikel "7:48" 3]
structure Nalatenschapsverkoop where
  /-- Lid 1: de goederen zijn stuk voor stuk opgegeven. -/
  stukVoorStuk : Bool := false
  /-- Lid 2: wat de verkoper al aan vruchten genoot, inde of voor vervreemde goederen moet vergoeden. -/
  vruchtenGeindVervreemd : Nat := 0
  /-- Lid 3: wat hij voor schulden en lasten van de nalatenschap betaalde. -/
  schuldenBetaald : Nat := 0
  /-- Lid 3: wat hij zelf van de nalatenschap te vorderen had. -/
  eigenVordering : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:48 lid 1: staat de verkoper alleen in voor zijn hoedanigheid van erfgenaam, en niet voor de afzonderlijke goederen? -/
@[artikel "7:48" 1]
def Nalatenschapsverkoop.alleenErfgenaam (n : Nalatenschapsverkoop) : Bool := !n.stukVoorStuk

/-- Art. 7:48 lid 2 en 3: wat de verkoper en wat de koper boven de prijs aan de ander moet betalen. -/
@[artikel "7:48" 2, artikel "7:48" 3]
def Nalatenschapsverkoop.afrekening (n : Nalatenschapsverkoop) : Nat × Nat := (n.vruchtenGeindVervreemd, n.schuldenBetaald + n.eigenVordering)

/-- **Wie zijn erfenis verkoopt, verkoopt een sprong in het duister**: blijkt de Rembrandt vals, dan is dat voor de koper, tenzij het schilderij apart was genoemd. Wat er al uit is gehaald en wat er al voor is betaald, wordt verrekend. -/
theorem art7_48_rembrandt : ({} : Nalatenschapsverkoop).alleenErfgenaam = true ∧ ({ stukVoorStuk := true } : Nalatenschapsverkoop).alleenErfgenaam = false ∧ ({ vruchtenGeindVervreemd := 5000, schuldenBetaald := 2000, eigenVordering := 1000 } : Nalatenschapsverkoop).afrekening = (5000, 3000) := by decide

/-! ## Ruil (art. 7:49 en 7:50) -/

/-- Art. 7:49: is dit ruil: zaak tegen zaak? -/
@[artikel "7:49"]
def art7_49_ruil (c : Contract) (tegenprestatieIsZaak : Bool) : Bool := c.prestatie == .zaakGeven && c.tegenprestatie == .anders && tegenprestatieIsZaak

/-- Art. 7:50: de ene kant van een ruil als koop: wie de zaak geeft, is verkoper; wie haar krijgt, is koper. -/
@[artikel "7:50"]
def art7_50_kant (gever ontvanger : Partij) (zaak : Object) : Koopfeiten := { contract := ⟨.zaakGeven, .geld⟩, zaak := zaak, verkoper := gever, koper := ontvanger }

/-- **Ruilt een klant zijn oude telefoon bij de winkel tegen een andere, dan is hij beschermd voor wat hij krijgt, de winkel niet voor wat zij krijgt.** Ruil zelf is geen koop en geen schenking. -/
theorem art7_50_inruil : art7_49_ruil ⟨.zaakGeven, .anders⟩ true = true ∧ art7_1_koop ⟨.zaakGeven, .anders⟩ = false ∧ art7_49_ruil ⟨.zaakGeven, .geld⟩ true = false ∧ art7_49_ruil ⟨.zaakGeven, .anders⟩ false = false ∧ (art7_50_kant ⟨false, true⟩ ⟨true, false⟩ {}).consumentenkoop = true ∧
    (art7_50_kant ⟨true, false⟩ ⟨false, true⟩ {}).consumentenkoop = false ∧ (art7_50_kant ⟨true, false⟩ ⟨true, false⟩ {}).consumentenkoop = false := by decide

end Wetgeving.BurgerlijkWetboek
