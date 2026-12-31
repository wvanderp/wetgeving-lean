import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging

import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrijking

/-!
# Burgerlijk Wetboek Boek 3, titel 5: bezit en houderschap (art. 3:107–3:125)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Bezit is een feit met rechtsgevolgen: het zegt niets over wie eigenaar is. De feiten (macht, bedoeling naar verkeersopvatting, goede trouw) zijn invoer; hier staat wat er uit volgt.
De vordering uit onrechtmatige daad naast het bezit (art. 3:121 lid 1 en 3:125 lid 3) staat in `Boek6/OnrechtmatigeDaadGevolgen.lean`.
Titel 6 (Bewind) bestaat alleen uit art. 3:126, "Gereserveerd".
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wie bezit, wie houdt (art. 3:107–3:111) -/

/-- Hoe iemand een goed houdt (art. 3:107). -/
@[artikel "3:107" 1, artikel "3:107" 2, artikel "3:107" 3, artikel "3:107" 4]
structure Houding where
  /-- Voor zichzelf: bezit. Voor een ander: houderschap. -/
  voorZichzelf : Bool
  /-- Iemand anders heeft het goed voor hem onder zich: middellijk. -/
  viaAnder : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:107" 1]
def Houding.bezitter (h : Houding) : Bool := h.voorZichzelf

/-- Een verhuurder is middellijk bezitter, zijn huurder onmiddellijk houder, en wie onderverhuurt middellijk houder. -/
@[artikel "3:107" 2, artikel "3:107" 3, artikel "3:107" 4]
def Houding.onmiddellijk (h : Houding) : Bool := !h.viaAnder

/-- **Een verhuurder is middellijk bezitter, zijn huurder onmiddellijk houder, en wie onderverhuurt middellijk houder** (art. 3:107 lid 1–4). -/
theorem art3_107_verhuur : let verhuurder : Houding := ⟨true, true⟩; let huurder : Houding := ⟨false, false⟩; let onderverhuurder : Houding := ⟨false, true⟩
    (verhuurder.bezitter, verhuurder.onmiddellijk) = (true, false) ∧ (huurder.bezitter, huurder.onmiddellijk) = (false, true) ∧ (onderverhuurder.bezitter, onderverhuurder.onmiddellijk) = (false, false) := by decide

/-- Waardoor de titel verandert waaronder iemand houdt (art. 3:111). `teGoederTrouw`: begint met de verandering bezit, is hij dan te goeder trouw (art. 3:118 lid 1)? Zonder bewijs van het tegendeel wel (lid 3). Gaat hij voor een ander houden, dan doet dat er niet toe. -/
@[artikel "3:111"]
inductive Titelverandering where
  /-- Een handeling van hem voor wie men houdt. `voortaanVoorZichzelf`: ja bij verkoop aan de huurder, nee als de verhuurder de zaak aan een derde verkoopt en de huurder voortaan voor die derde houdt. -/
  | handelingVanDieAnder (voortaanVoorZichzelf : Bool) (teGoederTrouw : Bool := true)
  /-- Tegenspraak van diens recht. Alleen anders gaan denken is geen tegenspraak. -/
  | tegenspraak (teGoederTrouw : Bool := true)
  deriving DecidableEq, Repr

/-- Houdt hij na de verandering voor zichzelf? -/
@[artikel "3:111"]
def Titelverandering.voorZichzelf : Titelverandering → Bool
  | .handelingVanDieAnder voortaanVoorZichzelf _ => voortaanVoorZichzelf
  | .tegenspraak _ => true

/-- Is hij te goeder trouw als hij door deze verandering gaat bezitten? -/
@[artikel "3:111", artikel "3:118" 1]
def Titelverandering.teGoederTrouw : Titelverandering → Bool
  | .handelingVanDieAnder _ teGoederTrouw | .tegenspraak teGoederTrouw => teGoederTrouw

/-- Wat er over het houden vaststaat op de dag waarop wordt getoetst (art. 3:108–3:111). -/
@[artikel "3:108", artikel "3:109", artikel "3:110", artikel "3:111"]
structure Houdfeiten where
  /-- Art. 3:109: bewezen dat hij het nu voor een ander houdt, naar verkeersopvatting en uiterlijke feiten (art. 3:108). -/
  bewezenVoorAnder : Bool := false
  /-- Art. 3:110: hij verkreeg ter uitvoering van een rechtsverhouding die strekt tot houden voor de ander. -/
  rechtsverhoudingTotHoudenVoorAnder : Bool := false
  /-- Art. 3:111: begonnen als houder krachtens een rechtsverhouding, zoals huur of lening. -/
  begonnenAlsHouder : Bool := false
  /-- Art. 3:111: de veranderingen die zijn gebleken, elk met haar dag en op volgorde, tot en met de dag waarop wordt getoetst. Ook van wie voor zichzelf begon, zoals een dief die de zaak later van de eigenaar huurt. -/
  veranderingen : List (Dag × Titelverandering) := []
  deriving DecidableEq, Repr

/-- Begon hij met houden voor een ander: krachtens een rechtsverhouding (art. 3:111) of langs art. 3:110? -/
@[artikel "3:110", artikel "3:111"]
def Houdfeiten.begonVoorAnder (h : Houdfeiten) : Bool := h.begonnenAlsHouder || h.rechtsverhoudingTotHoudenVoorAnder

/-- Art. 3:108–3:111: houdt hij voor zichzelf? Zonder bewijs van het tegendeel wel. Wie voor een ander begon, ook langs art. 3:110, gaat daarmee door tot blijkt dat hij voortaan voor zichzelf houdt. Van meer veranderingen beslist de laatste. -/
@[artikel "3:108", artikel "3:109", artikel "3:110", artikel "3:111"]
def Houdfeiten.voorZichzelf (h : Houdfeiten) : Bool :=
  !h.bewezenVoorAnder && h.veranderingen.foldl (fun _ v => v.2.voorZichzelf) (!h.begonVoorAnder)

/-- **Wie iets leent, wordt niet vanzelf bezitter, hoe lang hij het ook houdt.** Daarvoor moet hij de eigenaar tegenspreken of moet de eigenaar iets doen. -/
theorem art3_111_lener (h : Houdfeiten) (h1 : h.begonnenAlsHouder = true) (h2 : h.veranderingen = []) : h.voorZichzelf = false := by
  simp [Houdfeiten.voorZichzelf, Houdfeiten.begonVoorAnder, h1, h2]

/-- **Verkoopt de verhuurder de fiets aan een ander, dan blijft de huurder houder; verkoopt hij haar aan de huurder, dan wordt die bezitter** (art. 3:111). Ook de lasthebber die voor zijn opdrachtgever verkreeg (art. 3:110), wordt pas bezitter door tegenspraak.
Wie na zijn tegenspraak toch weer voor de ander gaat houden, is houder, en ook de dief die de fiets van de eigenaar gaat huren. Van wie niets bekend is, wordt vermoed dat hij voor zichzelf houdt (art. 3:109). -/
theorem art3_111_verandering : let huurder : Houdfeiten := { begonnenAlsHouder := true }; let lasthebber : Houdfeiten := { rechtsverhoudingTotHoudenVoorAnder := true }
    { huurder with veranderingen := [(9, .handelingVanDieAnder false)] }.voorZichzelf = false ∧ { huurder with veranderingen := [(9, .handelingVanDieAnder true)] }.voorZichzelf = true ∧ { huurder with veranderingen := [(9, .tegenspraak)] }.voorZichzelf = true ∧
    lasthebber.voorZichzelf = false ∧ { lasthebber with veranderingen := [(9, .tegenspraak)] }.voorZichzelf = true ∧ { huurder with veranderingen := [(9, .tegenspraak)], bewezenVoorAnder := true }.voorZichzelf = false ∧
    { huurder with veranderingen := [(9, .tegenspraak), (12, .handelingVanDieAnder false)] }.voorZichzelf = false ∧ { huurder with veranderingen := [(9, .tegenspraak), (12, .tegenspraak)] }.voorZichzelf = true ∧
    { huurder with veranderingen := [(9, .tegenspraak), (12, .handelingVanDieAnder false), (15, .tegenspraak)] }.voorZichzelf = true ∧
    ({ veranderingen := [(9, .handelingVanDieAnder false)] } : Houdfeiten).voorZichzelf = false ∧ ({ veranderingen := [(9, .handelingVanDieAnder false), (12, .tegenspraak)] } : Houdfeiten).voorZichzelf = true ∧
    ({} : Houdfeiten).voorZichzelf = true ∧ ({ bewezenVoorAnder := true } : Houdfeiten).voorZichzelf = false := by decide

/-! ## Bezit krijgen en verliezen (art. 3:112–3:117) -/

/-- Hoe een bezitter zijn bezit overdraagt (art. 3:114 en 3:115). `tweezijdigeVerklaring`: beide partijen verklaren dat het bezit overgaat; een feitelijke handeling is dan niet nodig. -/
@[artikel "3:114", artikel "3:115"]
inductive Bezitsoverdracht where
  /-- Art. 3:114: de verkrijger kan de macht uitoefenen die de bezitter zelf kon uitoefenen. -/
  | machtVerschaft (inStaatGesteld : Bool)
  /-- Art. 3:115 onder a: de vervreemder houdt de zaak door een beding bij de levering voortaan voor de verkrijger. -/
  | vervreemderHoudtVoorVerkrijger (tweezijdigeVerklaring : Bool)
  /-- Art. 3:115 onder b: de verkrijger had de zaak al als houder voor de vervreemder. -/
  | verkrijgerWasHouder (tweezijdigeVerklaring : Bool)
  /-- Art. 3:115 onder c: een derde hield voor de vervreemder en houdt voortaan voor de verkrijger. Het bezit gaat pas over als de derde de overdracht erkent of een van de partijen haar aan hem meedeelt. -/
  | derdeHoudt (tweezijdigeVerklaring erkendDoorDerde meegedeeldAanDerde : Bool)
  deriving DecidableEq, Repr

@[artikel "3:114", artikel "3:115"]
def Bezitsoverdracht.voltooid : Bezitsoverdracht → Bool
  | .machtVerschaft b | .vervreemderHoudtVoorVerkrijger b | .verkrijgerWasHouder b => b
  | .derdeHoudt verklaring erkend meegedeeld => verklaring && (erkend || meegedeeld)

/-- Houdt na de overdracht een ander voor de verkrijger? Dan is diens bezit middellijk (art. 3:107 lid 3). -/
@[artikel "3:107" 3, artikel "3:115"]
def Bezitsoverdracht.viaAnder : Bezitsoverdracht → Bool
  | .vervreemderHoudtVoorVerkrijger _ | .derdeHoudt .. => true
  | .machtVerschaft _ | .verkrijgerWasHouder _ => false

/-- Hoe iemand een goed houdt, en of hij te goeder trouw is: de "hoedanigheden en gebreken" van art. 3:116. -/
@[artikel "3:116"]
structure Bezitspositie where
  houding : Houding
  teGoederTrouw : Bool
  deriving DecidableEq, Repr

/-- Hoe men bezit krijgt (art. 3:112). -/
@[artikel "3:112", artikel "3:113" 1, artikel "3:113" 2, artikel "3:114", artikel "3:115", artikel "3:116"]
inductive Bezitsverkrijging where
  /-- Art. 3:113. `feitelijkeMacht`: hij verschafte zich de feitelijke macht. `bijAnderInBezit`: het goed was in het bezit van een ander. `alleenLosseDaden`: enkele op zichzelf staande machtsuitoefeningen. -/
  | inbezitneming (feitelijkeMacht bijAnderInBezit alleenLosseDaden : Bool)
  /-- Art. 3:114 en 3:115. `vervreemderBezit`: de vervreemder is zelf bezitter; anders heeft hij geen bezit om over te dragen. -/
  | overdracht (vervreemderBezit : Bool) (wijze : Bezitsoverdracht)
  /-- Art. 3:116: opvolging onder algemene titel. `voorganger`: de positie van wie wordt opgevolgd. -/
  | algemeneTitel (voorganger : Bezitspositie)
  deriving DecidableEq, Repr

/-- Heeft de verkrijger nu bezit? Bij opvolging onder algemene titel alleen als de voorganger bezat. -/
@[artikel "3:112", artikel "3:113" 1, artikel "3:113" 2, artikel "3:114", artikel "3:115", artikel "3:116"]
def Bezitsverkrijging.geslaagd : Bezitsverkrijging → Bool
  | .inbezitneming macht bijAnder los => macht && !(bijAnder && los)
  | .overdracht vervreemderBezit wijze => vervreemderBezit && wijze.voltooid
  | .algemeneTitel voorganger => voorganger.houding.bezitter

/-- De positie van de verkrijger; `none`: langs deze weg kreeg hij geen bezit. Wie onder algemene titel opvolgt, neemt de positie van zijn voorganger over, ook als die alleen houder of te kwader trouw was (art. 3:116). `eigenGoedeTrouw` telt voor de andere wegen. -/
@[artikel "3:112", artikel "3:116"]
def Bezitsverkrijging.positie (b : Bezitsverkrijging) (eigenGoedeTrouw : Bool) : Option Bezitspositie := match b with
  | .algemeneTitel voorganger => some voorganger
  | .inbezitneming .. => if b.geslaagd then some { houding := { voorZichzelf := true }, teGoederTrouw := eigenGoedeTrouw } else none
  | .overdracht _ wijze => if b.geslaagd then some { houding := { voorZichzelf := true, viaAnder := wijze.viaAnder }, teGoederTrouw := eigenGoedeTrouw } else none

/-- **De buurman die twee keer het pad oversteekt, neemt de grond niet in bezit.** Staat er niemand anders als bezitter tegenover, dan kan een losse daad wel genoeg zijn; zonder feitelijke macht is er nooit bezit. -/
theorem art3_113_pad (b l : Bool) : (Bezitsverkrijging.inbezitneming true true true).geslaagd = false ∧ (Bezitsverkrijging.inbezitneming true false true).geslaagd = true ∧ (Bezitsverkrijging.inbezitneming true true false).geslaagd = true ∧
    (Bezitsverkrijging.inbezitneming false b l).geslaagd = false := by cases b <;> cases l <;> decide

/-- **Wie een geleende fiets verkoopt, draagt geen bezit over**, op welke manier van art. 3:114 of 3:115 ook: een lener heeft geen bezit. -/
theorem art3_115_lener (w : Bezitsoverdracht) : (Bezitsverkrijging.overdracht false w).geslaagd = false ∧ (Bezitsverkrijging.overdracht true w).geslaagd = w.voltooid := ⟨rfl, rfl⟩

/-- **Zonder verklaring van beide kanten gaat er niets over, en staat de zaak bij een derde, dan moet die er ook van weten** (art. 3:115). De verklaring alleen is dan niet genoeg; zijn erkenning of een mededeling aan hem maakt haar af. -/
theorem art3_115_verklaring (e m : Bool) : (∀ b, (Bezitsoverdracht.vervreemderHoudtVoorVerkrijger b).voltooid = b ∧ (Bezitsoverdracht.verkrijgerWasHouder b).voltooid = b ∧ (Bezitsoverdracht.machtVerschaft b).voltooid = b) ∧
    (Bezitsoverdracht.derdeHoudt false e m).voltooid = false ∧ (Bezitsoverdracht.derdeHoudt true false false).voltooid = false ∧ (Bezitsoverdracht.derdeHoudt true true false).voltooid = true ∧ (Bezitsoverdracht.derdeHoudt true false true).voltooid = true :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **De erfgenaam van een huurder wordt houder, die van een dief bezitter te kwader trouw**, wat hij er zelf ook van denkt (art. 3:116). Wie van de dief koopt, brengt zijn eigen goede trouw mee. -/
theorem art3_116_erfgenaam (g : Bool) : let huurder : Bezitspositie := ⟨{ voorZichzelf := false }, g⟩; let dief : Bezitspositie := ⟨{ voorZichzelf := true }, false⟩
    (Bezitsverkrijging.algemeneTitel huurder).geslaagd = false ∧ (Bezitsverkrijging.algemeneTitel huurder).positie true = some huurder ∧ (Bezitsverkrijging.algemeneTitel dief).geslaagd = true ∧ (Bezitsverkrijging.algemeneTitel dief).positie true = some dief ∧
    (Bezitsverkrijging.overdracht true (.machtVerschaft true)).positie g = some ⟨{ voorZichzelf := true }, g⟩ ∧ (Bezitsverkrijging.inbezitneming true false false).positie g = some ⟨{ voorZichzelf := true }, g⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Blijft de zaak bij de verkoper of bij een derde, dan is de koper middellijk bezitter** (art. 3:107 lid 3 met 3:115). Had hij haar al onder zich, dan onmiddellijk. Een mislukte overdracht of inbezitneming geeft niets. -/
theorem art3_115_middellijk (g : Bool) : let onmiddellijk (w : Bezitsoverdracht) := ((Bezitsverkrijging.overdracht true w).positie g).map (·.houding.onmiddellijk)
    onmiddellijk (.vervreemderHoudtVoorVerkrijger true) = some false ∧ onmiddellijk (.derdeHoudt true true false) = some false ∧ onmiddellijk (.verkrijgerWasHouder true) = some true ∧ onmiddellijk (.machtVerschaft true) = some true ∧
    onmiddellijk (.machtVerschaft false) = none ∧ (Bezitsverkrijging.inbezitneming false false false).positie g = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:115 onder a met art. 3:90 lid 2: levering waarbij de zaak bij de verkoper blijft, werkt niet tegen iemand met een ouder recht op de zaak. -/
@[artikel "3:115", artikel "3:90" 2]
def Bezitsverkrijging.werktTegenOudere (b : Bezitsverkrijging) (laterInHandenVerkrijger ouderGerechtigdeStemdeIn : Bool) : Bool := b.geslaagd && match b with
  | .overdracht _ (.vervreemderHoudtVoorVerkrijger _) => art3_90_lid2_werktTegenOudere laterInHandenVerkrijger ouderGerechtigdeStemdeIn
  | _ => true

/-- **Wie een fiets koopt en hem bij de verkoper laat staan, bezit hem wel, maar kan dat niet tegenwerpen aan iemand met een ouder recht erop**, tenzij hij hem later in handen krijgt. Neemt hij hem meteen mee, dan speelt dit niet. Zonder bezit valt er niets tegen te werpen. -/
theorem art3_115_bijVerkoper : let bij (b : Bool) := Bezitsverkrijging.overdracht b (.vervreemderHoudtVoorVerkrijger true)
    (bij true).geslaagd = true ∧ (bij true).werktTegenOudere false false = false ∧ (bij true).werktTegenOudere true false = true ∧ (bij false).werktTegenOudere true false = false ∧
    (Bezitsverkrijging.overdracht true (.machtVerschaft true)).werktTegenOudere false false = true := by decide

/-- Hoe bezit eindigt (art. 3:117). -/
@[artikel "3:117" 1, artikel "3:117" 2]
inductive Bezitsverlies where
  | kennelijkPrijsgegeven
  | anderKreegBezit
  /-- Iets anders, zoals kwijtraken; het bezit duurt dan voort (lid 2). -/
  | anders
  deriving DecidableEq, Repr

@[artikel "3:117" 1, artikel "3:117" 2]
def Bezitsverlies.eindigt : Bezitsverlies → Bool
  | .kennelijkPrijsgegeven | .anderKreegBezit => true
  | .anders => false

/-- **Wie zijn ring verliest, blijft bezitter tot iemand anders hem in bezit neemt** of tot hij hem kennelijk prijsgeeft. -/
theorem art3_117_ring : Bezitsverlies.anders.eindigt = false ∧ Bezitsverlies.anderKreegBezit.eindigt = true ∧ Bezitsverlies.kennelijkPrijsgegeven.eindigt = true := ⟨rfl, rfl, rfl⟩

/-! ## Goede trouw en vermoedens (art. 3:118 en 3:119) -/

/-- Art. 3:118 lid 1: hij zag zichzelf als rechthebbende en mocht dat redelijkerwijs ook. -/
@[artikel "3:118" 1]
def art3_118_teGoederTrouw (beschouwtZichAlsRechthebbende mochtDatOok : Bool) : Bool := beschouwtZichAlsRechthebbende && mochtDatOok

/-- **Wie zich eigenaar waant zonder goede reden, is niet te goeder trouw**, en wie beter weet evenmin. -/
theorem art3_118_beide (a b : Bool) : art3_118_teGoederTrouw a b = true ↔ a = true ∧ b = true := by simp [art3_118_teGoederTrouw]

/-- Art. 3:118 lid 2 en 3: vanaf welke dag geldt de bezitter als te goeder trouw? Goede trouw wordt vermoed, dus zonder bewijs van het ontbreken vanaf het begin van het bezit. `alsnogOp`: is dat bewijs geleverd, de dag waarop hij het later toch werd; `none`: nooit.
Leeskeuze: "eenmaal te goeder trouw" hoeft niet het begin van het bezit te zijn. Andere lezing: alleen het begin telt. -/
@[artikel "3:118" 2, artikel "3:118" 3]
def art3_118_teGoederTrouwVanaf (bezitVanaf : Dag) (ontbrekenBewezenBijBegin : Bool) (alsnogOp : Option Dag := none) : Option Dag :=
  if ontbrekenBewezenBijBegin then alsnogOp.map (max bezitVanaf) else some bezitVanaf

/-- Art. 3:118 lid 2: geldt hij op dag `op` als te goeder trouw? Wat hij na `art3_118_teGoederTrouwVanaf` nog hoort, telt niet. -/
@[artikel "3:118" 2]
def art3_118_geldtAlsTeGoederTrouw (vanaf : Option Dag) (op : Dag) : Bool := vanaf.any (· ≤ op)

/-- **Eenmaal te goeder trouw, altijd te goeder trouw**: ook wie later hoort dat het goed van een ander is. Wel telt het moment waarop de rechthebbende zijn recht inroept (art. 3:121 lid 3). -/
theorem art3_118_eenmaal (vanaf : Option Dag) (op later : Dag) (h : op ≤ later) (ht : art3_118_geldtAlsTeGoederTrouw vanaf op = true) : art3_118_geldtAlsTeGoederTrouw vanaf later = true := by
  cases vanaf with
  | none => cases ht
  | some v => simp only [art3_118_geldtAlsTeGoederTrouw, Option.any_some, decide_eq_true_eq] at ht ⊢; exact Nat.le_trans ht h

/-- **Wie te kwader trouw begint maar op dag 50 goede reden krijgt om zich eigenaar te achten, is vanaf die dag te goeder trouw.** Zonder bewijs van kwade trouw is hij het vanaf het begin, dag 10; met dat bewijs en zonder ommekeer nooit. Goede trouw van voor het bezit telt pas vanaf het bezit. -/
theorem art3_118_later : let geldt (kwaad : Bool) (alsnog : Option Dag) (op : Dag) := art3_118_geldtAlsTeGoederTrouw (art3_118_teGoederTrouwVanaf 10 kwaad alsnog) op
    geldt false none 10 = true ∧ geldt false none 9 = false ∧ geldt true (some 50) 50 = true ∧ geldt true (some 50) 49 = false ∧ geldt true none 99 = false ∧ geldt true (some 5) 9 = false ∧ geldt true (some 5) 10 = true := by decide

/-- Art. 3:119: de bezitter wordt vermoed rechthebbende te zijn. Bij een registergoed wijkt dat als vaststaat dat de wederpartij of diens rechtsvoorganger het op `wederpartijRechthebbendeOp` was, en de bezitter geen verkrijging nadien onder bijzondere titel kan tonen waarvoor inschrijving vereist is (`verkrijgingBezitterOp`).
Leeskeuze: een verkrijging op dezelfde dag geldt als nadien, want wie vandaag verkoopt, was vandaag nog rechthebbende. -/
@[artikel "3:119" 1, artikel "3:119" 2]
def art3_119_vermoedRechthebbende (g : Goed) (wederpartijRechthebbendeOp verkrijgingBezitterOp : Option Dag) : Bool :=
  !(g.registergoed && wederpartijRechthebbendeOp.any fun d => !verkrijgingBezitterOp.any (d ≤ ·))

/-- **Voor een fiets helpt het de oude eigenaar niet dat hij ooit eigenaar was, voor een huis wel.** Bij de fiets moet hij bewijzen dat de bezitter het niet is. -/
theorem art3_119_fietsEnHuis (d : Dag) : art3_119_vermoedRechthebbende voorbeeldFiets (some d) none = true ∧ art3_119_vermoedRechthebbende voorbeeldGrond (some d) none = false ∧ art3_119_vermoedRechthebbende voorbeeldGrond none none = true := ⟨rfl, rfl, rfl⟩

/-- **Een oude akte redt de bezitter van een huis niet.** Was de wederpartij op dag 20 rechthebbende, dan helpt een akte van dag 19 niet, een van dag 20 of later wel. -/
theorem art3_119_nadien : let met (akte : Dag) := art3_119_vermoedRechthebbende voorbeeldGrond (some 20) (some akte)
    met 19 = false ∧ met 20 = true ∧ met 21 = true := by decide

/-! ## Afrekenen met de rechthebbende (art. 3:120–3:124) -/

/-- Wat er tijdens het bezit is ontvangen en uitgegeven, in centen. Alleen afgescheiden natuurlijke en opeisbare burgerlijke vruchten tellen (`Vruchtsoort.zelfstandig`). "Inroepen": het tijdstip waarop de rechthebbende zijn recht tegen de bezitter inroept (art. 3:121 lid 3). -/
@[artikel "3:120" 1, artikel "3:120" 2, artikel "3:121" 1, artikel "3:121" 2, artikel "3:121" 3]
structure Bezitsrekening where
  /-- Vruchten van voor het inroepen. -/
  vruchtenVoorInroepen : Nat := 0
  /-- Vruchten daarna. -/
  vruchtenNaInroepen : Nat := 0
  /-- Andere voordelen van voor het inroepen. -/
  overigeVoordelen : Nat := 0
  /-- Kosten ten behoeve van het goed, van voor het inroepen. -/
  kosten : Nat := 0
  /-- Kosten tot winning van `vruchtenVoorInroepen`. Te kwader trouw komen zij voor vergoeding in aanmerking (art. 3:121 lid 2); te goeder trouw houdt hij die vruchten, en verkleinen deze kosten alleen het voordeel dat hij ervan had. -/
  kostenVruchten : Nat := 0
  /-- Kosten ten behoeve van het goed, van na het inroepen. -/
  kostenNaInroepen : Nat := 0
  /-- Kosten tot winning van `vruchtenNaInroepen`, ook als zij al voor het inroepen zijn gemaakt, zoals bij zaaien. Leeskeuze: winningskosten volgen de vruchten waarvoor zij zijn gemaakt. Moet hij die afgeven, dan geldt ook te goeder trouw art. 3:121 lid 2. Andere lezing: beslissend is wanneer de kosten zijn gemaakt. -/
  kostenVruchtenNaInroepen : Nat := 0
  /-- Schade van voor het inroepen waarvoor de bezitter uit hoofde van zijn bezit jegens derden aansprakelijk is (titel 3 van Boek 6). -/
  schadeDerden : Nat := 0
  /-- Wat van `kosten` en `kostenVruchten` via ongerechtvaardigde verrijking kan worden gevorderd (`Bezitsrekening.metVerrijking`). -/
  kostenAlsVerrijking : Nat := 0
  /-- Hetzelfde voor `kostenNaInroepen` en `kostenVruchtenNaInroepen` (`Bezitsrekening.metVerrijkingNa`). -/
  kostenNaAlsVerrijking : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3:120 lid 1 en 3:121 lid 1 en 3: de vruchten die de bezitter moet afgeven. Te goeder trouw houdt hij wat er kwam voordat de rechthebbende zijn recht inriep. Zijn aansprakelijkheid voor schade staat hiernaast (`art3_121_lid1_verschuldigd` in Boek 6). -/
@[artikel "3:120" 1, artikel "3:121" 1, artikel "3:121" 3]
def Bezitsrekening.afTeGeven (r : Bezitsrekening) (teGoederTrouw : Bool) : Nat := if teGoederTrouw then r.vruchtenNaInroepen else r.vruchtenVoorInroepen + r.vruchtenNaInroepen

/-- Art. 3:120 lid 2, tweede zin: de rechter beperkt de vergoeding. -/
@[artikel "3:120" 2]
structure Vergoedingsbeperking where
  /-- Volledige vergoeding zou leiden tot onbillijke bevoordeling van de bezitter jegens de rechthebbende (open norm). -/
  onbillijkeBevoordeling : Bool
  /-- Het bedrag waartoe de rechter beperkt. -/
  tot : Nat
  deriving DecidableEq, Repr

/-- Zonder onbillijke bevoordeling mag de rechter niet beperken. -/
@[artikel "3:120" 2]
def Vergoedingsbeperking.toegepast (b : Vergoedingsbeperking) (vergoeding : Nat) : Nat := if b.onbillijkeBevoordeling then min vergoeding b.tot else vergoeding

/-- Wat de bezitter vergoed krijgt, naar het artikel dat het hem geeft. Alleen voor het eerste deel mag hij de afgifte opschorten (art. 3:120 lid 3). -/
@[artikel "3:120" 2, artikel "3:120" 3, artikel "3:121" 2, artikel "3:121" 3]
structure Bezittersvergoeding where
  /-- Art. 3:120 lid 2: alleen te goeder trouw, en over de tijd voor het inroepen. -/
  volgens120 : Nat := 0
  /-- Art. 3:121 lid 2 en 3: te kwader trouw, en voor iedereen vanaf het inroepen. -/
  volgens121 : Nat := 0
  deriving DecidableEq, Repr

@[artikel "3:120" 2, artikel "3:121" 2]
def Bezittersvergoeding.totaal (v : Bezittersvergoeding) : Nat := v.volgens120 + v.volgens121

/-- Art. 3:120 lid 2 en 3:121 lid 2 en 3: wat de bezitter vergoed krijgt. Te goeder trouw: kosten ten behoeve van het goed en schade, voor zover de vruchten en voordelen hem niet al schadeloos stellen; de rechter kan dat beperken. Voor de kosten van na het inroepen en die tot winning van de vruchten van daarna, en te kwader trouw voor alle kosten, alleen wat hij als ongerechtvaardigde verrijking kan vorderen.
Leeskeuze: "door de vruchten … schadeloos gesteld" is hij voor wat zij hem netto opleverden, na aftrek van de kosten tot winning. Andere lezing: de hele opbrengst telt. -/
@[artikel "3:120" 2, artikel "3:121" 2, artikel "3:121" 3]
def Bezitsrekening.vergoedingen (r : Bezitsrekening) (teGoederTrouw : Bool) (beperking : Option Vergoedingsbeperking := none) : Bezittersvergoeding :=
  let naInroepen := min (r.kostenNaInroepen + r.kostenVruchtenNaInroepen) r.kostenNaAlsVerrijking
  if teGoederTrouw then
    let vol := (r.kosten + r.schadeDerden) - ((r.vruchtenVoorInroepen - r.kostenVruchten) + r.overigeVoordelen)
    { volgens120 := beperking.elim vol (·.toegepast vol), volgens121 := naInroepen }
  else { volgens121 := min (r.kosten + r.kostenVruchten) r.kostenAlsVerrijking + naInroepen }

/-- Alles wat de bezitter vergoed krijgt, op grond van art. 3:120 en 3:121 samen. -/
@[artikel "3:120" 2, artikel "3:121" 2, artikel "3:121" 3]
def Bezitsrekening.vergoeding (r : Bezitsrekening) (teGoederTrouw : Bool) (beperking : Option Vergoedingsbeperking := none) : Nat := (r.vergoedingen teGoederTrouw beperking).totaal

/-- Art. 3:121 lid 2 met art. 6:212: de vergoeding voor de kosten van voor het inroepen, ook die tot winning van de vruchten van daarvoor, binnen de grenzen van ongerechtvaardigde verrijking. -/
@[artikel "3:121" 2]
def Bezitsrekening.metVerrijking (r : Bezitsrekening) (verrijking : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Bezitsrekening :=
  { r with kostenAlsVerrijking := art6_212_vergoeding (r.kosten + r.kostenVruchten) verrijking redelijkMaximum verminderingen }

/-- Art. 3:121 lid 2 en 3 met art. 6:212: hetzelfde voor de kosten van na het inroepen en die tot winning van de vruchten van daarna, die ook de bezitter te goeder trouw alleen zo vergoed krijgt. -/
@[artikel "3:121" 2, artikel "3:121" 3]
def Bezitsrekening.metVerrijkingNa (r : Bezitsrekening) (verrijking : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Bezitsrekening :=
  { r with kostenNaAlsVerrijking := art6_212_vergoeding (r.kostenNaInroepen + r.kostenVruchtenNaInroepen) verrijking redelijkMaximum verminderingen }

/-- De bezitter te kwader trouw ontvangt bij verrijking alleen het laagste
bedrag uit gemaakte kosten, verrijking en de redelijke grens. -/
theorem art3_121_ongerechtvaardigdeVerrijking :
    let r : Bezitsrekening := { kosten := 500 }
    (r.metVerrijking 300).vergoeding false = 300 ∧
    (r.metVerrijking 700).vergoeding false = 500 ∧
    (r.metVerrijking 700 (some 250)).vergoeding false = 250 ∧
    ({ r with kostenAlsVerrijking := 700 } : Bezitsrekening).vergoeding false = 500 := by decide

/-- **Een dief krijgt zijn oogstkosten terug voor zover de eigenaar erdoor is verrijkt; de bezitter te goeder trouw niet, want die houdt de oogst** (art. 3:121 lid 2 en 3:120 lid 1). -/
theorem art3_121_lid2_oogst : let r := ({ vruchtenVoorInroepen := 900, kostenVruchten := 300 } : Bezitsrekening).metVerrijking 300
    (r.afTeGeven false, r.vergoeding false) = (900, 300) ∧ (r.afTeGeven true, r.vergoeding true) = (0, 0) ∧ (({ kosten := 200, kostenVruchten := 300 } : Bezitsrekening).metVerrijking 900).vergoeding false = 500 := by decide

/-- **Wie zaait voordat de eigenaar zijn recht inroept en daarna oogst, geeft de oogst af en krijgt het zaaien vergoed, te goeder trouw net zo goed als te kwader trouw** (art. 3:121 lid 2 en 3), voor zover de eigenaar erdoor is verrijkt. Kosten aan het goed zelf komen daar nog bij. -/
theorem art3_121_lid3_zaaien : let r : Bezitsrekening := { vruchtenNaInroepen := 900, kostenVruchtenNaInroepen := 300 }
    (∀ g, (r.afTeGeven g, (r.metVerrijkingNa 300).vergoeding g) = (900, 300) ∧ (r.metVerrijkingNa 200).vergoeding g = 200) ∧
    (({ r with kostenNaInroepen := 50 } : Bezitsrekening).metVerrijkingNa 900).vergoeding true = 350 := by decide

/-- **Wie doorbouwt nadat de eigenaar zijn recht heeft ingeroepen, krijgt ook te goeder trouw alleen de verrijking vergoed** (art. 3:121 lid 3). De 100 van daarvoor krijgt hij gewoon, en de latere kosten worden niet met de eerdere vruchten verrekend. -/
theorem art3_121_lid3_kostenDaarna : let r : Bezitsrekening := { kosten := 100, kostenNaInroepen := 500 }
    r.vergoeding true = 100 ∧ (r.metVerrijkingNa 500).vergoeding true = 600 ∧ (r.metVerrijkingNa 200).vergoeding true = 300 ∧ (r.metVerrijkingNa 200).vergoeding false = 200 ∧
    ({ r with kostenNaAlsVerrijking := 900 } : Bezitsrekening).vergoeding true = 600 ∧ (({ r with vruchtenVoorInroepen := 900 } : Bezitsrekening).metVerrijkingNa 500).vergoeding true = 500 := by decide

/-- **De rechter mag de vergoeding alleen beperken als zij de bezitter onbillijk zou bevoordelen** (art. 3:120 lid 2). Van 500 kan dan 200 worden gemaakt, maar nooit meer dan 500, en wat onder art. 3:121 valt, beperkt hij hiermee niet. -/
theorem art3_120_lid2_beperking : let r : Bezitsrekening := { kosten := 500 }
    r.vergoeding true (some ⟨false, 200⟩) = 500 ∧ r.vergoeding true (some ⟨true, 200⟩) = 200 ∧ r.vergoeding true (some ⟨true, 900⟩) = 500 ∧
    (({ r with kostenNaInroepen := 50 } : Bezitsrekening).metVerrijkingNa 50).vergoeding true (some ⟨true, 200⟩) = 250 := by decide

/-- **Kosten en schade aan derden worden vergoed na aftrek van vruchten en andere voordelen** (art. 3:120 lid 2). -/
theorem art3_120_lid2_aftrek : ({ kosten := 500, schadeDerden := 100, vruchtenVoorInroepen := 250, overigeVoordelen := 50 } : Bezitsrekening).vergoeding true = 300 := by decide

/-- **Een oogst die net zoveel kostte als hij opbracht, stelt de bezitter niet schadeloos** (art. 3:120 lid 2). Van 300 aan vruchten blijft na 300 oogstkosten niets over, dus de 100 aan het goed krijgt hij vergoed; na 220 oogstkosten nog 20. Een oogst met verlies komt niet voor rekening van de rechthebbende. -/
theorem art3_120_lid2_nettoVruchten : let na (oogst : Nat) := ({ vruchtenVoorInroepen := 300, kostenVruchten := oogst, kosten := 100 } : Bezitsrekening).vergoeding true
    na 300 = 100 ∧ na 220 = 20 ∧ na 0 = 0 ∧ na 500 = 100 := by decide

/-- **De bezitter te goeder trouw hoeft nooit bij te betalen over de tijd voor de opeising, ook niet als hij meer kreeg dan hij uitgaf.** -/
theorem art3_120_overschot (r : Bezitsrekening) (h : r.vruchtenNaInroepen = 0) (hk : r.kostenNaInroepen = 0) (hw : r.kostenVruchtenNaInroepen = 0) (hv : r.kosten + r.schadeDerden ≤ r.vruchtenVoorInroepen - r.kostenVruchten) : r.afTeGeven true = 0 ∧ r.vergoeding true = 0 := by
  simp [Bezitsrekening.afTeGeven, Bezitsrekening.vergoeding, Bezitsrekening.vergoedingen, Bezittersvergoeding.totaal, h, hk, hw]; omega

/-- **Kwade trouw kost de bezitter precies de vruchten van voor het inroepen.** -/
theorem art3_121_meer (r : Bezitsrekening) : r.afTeGeven false = r.vruchtenVoorInroepen + r.afTeGeven true := rfl

/-- Art. 3:120 lid 4: ook wie weet dat de levering nog moet gebeuren, maar meent en mocht menen dat hij het bezit rechtmatig heeft, wordt als bezitter te goeder trouw behandeld. -/
@[artikel "3:120" 4]
def art3_120_lid4_alsTeGoederTrouw (teGoederTrouw meentRechtmatigBezit mochtDatMenen : Bool) : Bool := teGoederTrouw || (meentRechtmatigBezit && mochtDatMenen)

/-- **De koper die vast in het huis trekt voor de akte passeert, is geen bezitter te goeder trouw, maar rekent wel zo af.** Hij weet immers dat hij nog geen eigenaar is. -/
theorem art3_120_vroegIngetrokken : art3_118_teGoederTrouw false false = false ∧ art3_120_lid4_alsTeGoederTrouw (art3_118_teGoederTrouw false false) true true = true := by decide

/-- **Alleen menen is niet genoeg, het moet ook redelijk zijn** (art. 3:120 lid 4). Wie al te goeder trouw is, heeft dit lid niet nodig. -/
theorem art3_120_lid4_beide (a b : Bool) : (art3_120_lid4_alsTeGoederTrouw false a b = true ↔ a = true ∧ b = true) ∧ art3_120_lid4_alsTeGoederTrouw true a b = true := by simp [art3_120_lid4_alsTeGoederTrouw]

/-- Art. 3:120 lid 3: de bezitter te goeder trouw mag de afgifte opschorten zolang hij de vergoeding niet heeft ontvangen. `openstaand`: wat hij nog krijgt.
Leeskeuze: "de hem verschuldigde vergoeding" is die van art. 3:120 lid 2. Voor kosten van na het inroepen geldt art. 3:121, en dat kent geen opschorting. Andere lezing: hij mag opschorten tot alles is betaald. -/
@[artikel "3:120" 3, artikel "3:121" 3]
def art3_120_magOpschorten (teGoederTrouw : Bool) (openstaand : Bezittersvergoeding) : Bool := teGoederTrouw && decide (0 < openstaand.volgens120)

/-- **Wie pas kosten maakt nadat de eigenaar zijn recht heeft ingeroepen, mag het huis daarvoor niet vasthouden**, ook niet te goeder trouw (art. 3:120 lid 3 met 3:121 lid 3). Voor kosten van daarvoor wel, tot die zijn betaald. Te kwader trouw mag het nooit. -/
theorem art3_120_lid3_naInroepen : let mag (r : Bezitsrekening) (goed : Bool) := art3_120_magOpschorten goed (r.vergoedingen goed); let na := ({ kostenNaInroepen := 500 } : Bezitsrekening).metVerrijkingNa 500
    na.vergoeding true = 500 ∧ mag na true = false ∧ mag { na with kosten := 100 } true = true ∧ mag (({ kosten := 100 } : Bezitsrekening).metVerrijking 100) false = false ∧ art3_120_magOpschorten true ⟨0, 500⟩ = false ∧ art3_120_magOpschorten false ⟨1, 0⟩ = false := by decide

/-- Art. 3:122: wil de rechthebbende het goed op zijn kosten aan de bezitter overdragen om van de vergoedingen van art. 3:120 en 3:121 af te zijn, dan moet de bezitter meewerken. Uitkomst: wat de rechthebbende nog moet vergoeden, en of de bezitter moet meewerken.
Het aanbod bevrijdt nog niet, de geldige overdracht wel. Is er niets te vergoeden, dan hoeft de bezitter niet mee te werken. -/
@[artikel "3:122"]
def art3_122_overdracht (vergoeding : Bezittersvergoeding) (aangebodenOpKostenRechthebbende : Bool) (overdracht : Option Overdracht) : Bezittersvergoeding × Bool :=
  (if aangebodenOpKostenRechthebbende && overdracht.any (·.geldig) then {} else vergoeding, aangebodenOpKostenRechthebbende && decide (0 < vergoeding.totaal))

/-- **Wie niet wil betalen, kan de bezitter het goed geven, en die mag niet weigeren** (art. 3:122), ook niet als hij te kwader trouw is. Tot de overdracht rond is, blijft de vergoeding staan en mag de bezitter te goeder trouw de afgifte opschorten; daarna niet meer.
Een overdracht die niet op kosten van de rechthebbende gaat, of die ongeldig is, bevrijdt hem niet. -/
theorem art3_122_bevrijding : let o : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }
    let v : Bezittersvergoeding := ⟨200, 100⟩
    art3_122_overdracht v true none = (v, true) ∧ art3_122_overdracht v true (some o) = (⟨0, 0⟩, true) ∧ art3_122_overdracht v false (some o) = (v, false) ∧ art3_122_overdracht v true (some { o with bevoegd := false }) = (v, true) ∧
    art3_122_overdracht ⟨1, 0⟩ true none = (⟨1, 0⟩, true) ∧ art3_122_overdracht ⟨0, 1⟩ true none = (⟨0, 1⟩, true) ∧ art3_122_overdracht ⟨0, 0⟩ true none = (⟨0, 0⟩, false) ∧
    art3_120_magOpschorten true (art3_122_overdracht v true none).1 = true ∧ art3_120_magOpschorten true (art3_122_overdracht v true (some o)).1 = false ∧ art3_120_magOpschorten true ⟨1, 0⟩ = true := by decide

/-- Iets wat de bezitter aan de zaak veranderde of toevoegde (art. 3:123). -/
@[artikel "3:123"]
structure AangebrachteVerandering where
  /-- Het deel van de vergoeding van art. 3:120 of 3:121 dat hiervoor toekomt. -/
  vergoeding : Nat
  /-- De bezitter kiest voor wegnemen in plaats van de vergoeding. -/
  kiestWegnemen : Bool
  /-- Hij brengt de zaak in de oude toestand terug. -/
  hersteltOudeToestand : Bool
  /-- Aangebracht nadat de rechthebbende zijn recht inriep. -/
  naInroepen : Bool
  deriving DecidableEq, Repr

/-- Art. 3:123: neemt de bezitter deze verandering bevoegd weg? Dit geldt te goeder en te kwader trouw. -/
@[artikel "3:123"]
def AangebrachteVerandering.weggenomen (v : AangebrachteVerandering) : Bool := v.kiestWegnemen && v.hersteltOudeToestand

/-- Volgt de vergoeding ervoor uit art. 3:121? Te kwader trouw altijd, te goeder trouw vanaf het inroepen. -/
@[artikel "3:123", artikel "3:121" 2, artikel "3:121" 3]
def AangebrachteVerandering.volgens121 (v : AangebrachteVerandering) (teGoederTrouw : Bool) : Bool := !teGoederTrouw || v.naInroepen

/-- Art. 3:123: wat er van de vergoeding overblijft, want wegnemen komt per verandering "in plaats van" de vergoeding daarvoor. -/
@[artikel "3:123"]
def art3_123_vergoeding (teGoederTrouw : Bool) (v : Bezittersvergoeding) (veranderingen : List AangebrachteVerandering) : Bezittersvergoeding :=
  let weg (volgens121 : Bool) := ((veranderingen.filter fun a => a.weggenomen && a.volgens121 teGoederTrouw == volgens121).map (·.vergoeding)).sum
  { volgens120 := v.volgens120 - weg false, volgens121 := v.volgens121 - weg true }

/-- **Wie de nieuwe kozijnen meeneemt, krijgt ze niet ook nog betaald**; voor het dak dat blijft zitten, krijgt hij wel geld. Wie de oude toestand niet herstelt, mag niets wegnemen en houdt zijn vergoeding.
Kozijnen van na het inroepen verkleinen alleen de vergoeding van art. 3:121. Te kwader trouw gaat alles van die vergoeding af, wanneer het ook is aangebracht. -/
theorem art3_123_kozijnen : let kozijnen (weg herstel : Bool) : AangebrachteVerandering := ⟨500, weg, herstel, false⟩; let dak : AangebrachteVerandering := ⟨300, false, true, false⟩
    art3_123_vergoeding true ⟨800, 600⟩ [kozijnen true true, dak] = ⟨300, 600⟩ ∧ art3_123_vergoeding true ⟨800, 600⟩ [kozijnen false true, dak] = ⟨800, 600⟩ ∧ art3_123_vergoeding true ⟨800, 600⟩ [kozijnen true false, dak] = ⟨800, 600⟩ ∧
    art3_123_vergoeding true ⟨800, 600⟩ [{ kozijnen true true with naInroepen := true }, dak] = ⟨800, 100⟩ ∧
    (∀ na, art3_123_vergoeding false ⟨0, 800⟩ [{ kozijnen true true with naInroepen := na }, dak] = ⟨0, 300⟩) ∧ (kozijnen true true).weggenomen = true ∧ (kozijnen true false).weggenomen = false := by decide

/-- De rechtsverhouding waarin een houder stond tot degene voor wie hij hield (art. 3:124). -/
@[artikel "3:124"]
structure Houdersverhouding where
  /-- Wat hem in die verhouding hoogstens aan vergoeding toekomt. -/
  recht : Nat
  /-- De vruchten van voor het inroepen die hij aan die ander heeft afgedragen, en dus niet zelf heeft genoten. -/
  afgedragenVruchten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3:124: eist de rechthebbende het goed bij een houder op, dan gelden art. 3:120–3:123 voor die houder, "met inachtneming van de rechtsverhouding" tot degene voor wie hij hield. Met deze vergoeding gelden ook art. 3:120 lid 3, 3:122 en 3:123.
Leeskeuze: vruchten die hij aan die ander afdroeg, gaan niet van zijn vergoeding af, en hij krijgt nooit meer dan hem in die verhouding toekomt; tot dat bedrag gaat de vergoeding van art. 3:120 voor. Voor de afgifte van vruchten (`Bezitsrekening.afTeGeven`) maakt afdracht geen verschil. -/
@[artikel "3:124"]
def art3_124_vergoedingenHouder (r : Bezitsrekening) (teGoederTrouw : Bool) (h : Houdersverhouding) (beperking : Option Vergoedingsbeperking := none) : Bezittersvergoeding :=
  let v := { r with vruchtenVoorInroepen := r.vruchtenVoorInroepen - h.afgedragenVruchten }.vergoedingen teGoederTrouw beperking
  { volgens120 := min v.volgens120 h.recht, volgens121 := min v.volgens121 (h.recht - v.volgens120) }

/-- Alles wat de houder vergoed krijgt. -/
@[artikel "3:124"]
def art3_124_vergoedingHouder (r : Bezitsrekening) (teGoederTrouw : Bool) (h : Houdersverhouding) (beperking : Option Vergoedingsbeperking := none) : Nat := (art3_124_vergoedingenHouder r teGoederTrouw h beperking).totaal

/-- De vergoeding van een bezitter, of met `houder` die van een houder. -/
@[artikel "3:120" 2, artikel "3:121" 2, artikel "3:124"]
def Bezitsrekening.vergoedingenVan (r : Bezitsrekening) (teGoederTrouw : Bool) (houder : Option Houdersverhouding) (beperking : Option Vergoedingsbeperking) : Bezittersvergoeding :=
  houder.elim (r.vergoedingen teGoederTrouw beperking) (art3_124_vergoedingenHouder r teGoederTrouw · beperking)

/-- **De houder krijgt wat de bezitter zou krijgen, tot hoogstens wat hem in zijn verhouding toekomt** (art. 3:124). Hier droeg hij geen vruchten af. -/
theorem art3_124_hoogstens (r : Bezitsrekening) (g : Bool) (recht : Nat) (b : Option Vergoedingsbeperking) : art3_124_vergoedingHouder r g ⟨recht, 0⟩ b = min (r.vergoeding g b) recht := by
  show min (r.vergoedingen g b).volgens120 recht + min (r.vergoedingen g b).volgens121 (recht - (r.vergoedingen g b).volgens120) = min ((r.vergoedingen g b).volgens120 + (r.vergoedingen g b).volgens121) recht
  omega

/-- **Een beheerder die de huur aan zijn opdrachtgever afdroeg, krijgt zijn kosten vergoed; hield hij de huur zelf, dan niet.** Meer dan hem tegenover de opdrachtgever toekomt, krijgt hij niet, en de rechter kan ook zijn vergoeding beperken. -/
theorem art3_124_beheerder : let r : Bezitsrekening := { vruchtenVoorInroepen := 100, kosten := 100 }
    art3_124_vergoedingHouder r true ⟨100, 100⟩ = 100 ∧ art3_124_vergoedingHouder r true ⟨100, 0⟩ = 0 ∧ art3_124_vergoedingHouder r true ⟨100, 60⟩ = 60 ∧ art3_124_vergoedingHouder r true ⟨40, 100⟩ = 40 ∧
    art3_124_vergoedingHouder r true ⟨100, 100⟩ (some ⟨true, 30⟩) = 30 ∧ art3_120_magOpschorten true (art3_124_vergoedingenHouder r true ⟨100, 100⟩) = true ∧
    art3_124_vergoedingenHouder (({ r with kostenNaInroepen := 50 } : Bezitsrekening).metVerrijkingNa 50) true ⟨120, 100⟩ = ⟨100, 20⟩ := by decide

/-! ## De bezitsactie (art. 3:125) -/

/-- Een vordering wegens verlies of stoornis van het bezit. -/
@[artikel "3:125" 1, artikel "3:125" 2]
structure Bezitsactie where
  /-- De eiser had het bezit toen het verlies of de stoornis intrad. -/
  eiserHadBezit : Bool := true
  /-- Lid 1: een rechthebbende op het goed zou deze vordering hebben. Niet bij hinder die ook hij moet dulden. -/
  rechthebbendeZouVorderingHebben : Bool := true
  /-- De dag van het verlies of de stoornis. -/
  verliesOp : Dag
  ingesteldOp : Dag
  /-- Lid 2: de verweerder heeft een beter recht dan de eiser om het goed te houden of te doen wat stoort. -/
  verweerderBeterRecht : Bool := false
  /-- Lid 2: hij nam of stoorde het bezit van de eiser met geweld of heimelijk. -/
  geweldOfHeimelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:125 lid 1 en 2. De bezitter heeft dezelfde vorderingen als de rechthebbende, maar moet haar binnen het jaar instellen; een beter recht helpt de verweerder niet als hij geweld gebruikte of heimelijk te werk ging. -/
@[artikel "3:125" 1, artikel "3:125" 2]
def Bezitsactie.toewijsbaar (b : Bezitsactie) : Bool :=
  b.eiserHadBezit && b.rechthebbendeZouVorderingHebben && decide (b.verliesOp ≤ b.ingesteldOp) && decide (b.ingesteldOp ≤ jarenLater b.verliesOp 1) && (!b.verweerderBeterRecht || b.geweldOfHeimelijk)

/-- **De eigenaar die zijn fiets 's nachts bij de dief terughaalt, verliest de bezitsactie.** De tekst beschermt het bezit, niet het recht: de dief was bezitter en de eigenaar ging heimelijk te werk. (Misbruik van recht, art. 3:13, blijft mogelijk.) -/
theorem art3_125_eigenrichting (d op : Dag) (h1 : d ≤ op) (h2 : op ≤ jarenLater d 1) :
    Bezitsactie.toewijsbaar { verliesOp := d, ingesteldOp := op, verweerderBeterRecht := true, geweldOfHeimelijk := true } = true := by simp [Bezitsactie.toewijsbaar, h1, h2]

/-- Openlijk en zonder geweld terugnemen kan de eigenaar wel. -/
theorem art3_125_openlijk (d op : Dag) : Bezitsactie.toewijsbaar { verliesOp := d, ingesteldOp := op, verweerderBeterRecht := true } = false := by simp [Bezitsactie.toewijsbaar]

/-- **Precies een jaar na het verlies kan het nog, een dag later niet meer** (art. 3:125 lid 1). Verlies op 1 maart 2024. Een houder heeft deze vordering niet, en een bezitter niet tegen hinder die ook de eigenaar moet dulden. -/
theorem art3_125_lid1_jaar : let b (op : Datum) : Bezitsactie := { verliesOp := Datum.nr ⟨2024, 3, 1⟩, ingesteldOp := op.nr }
    (b ⟨2025, 3, 1⟩).toewijsbaar = true ∧ (b ⟨2025, 3, 2⟩).toewijsbaar = false ∧ (b ⟨2024, 3, 1⟩).toewijsbaar = true ∧ (b ⟨2024, 2, 29⟩).toewijsbaar = false ∧
    { b ⟨2024, 6, 1⟩ with eiserHadBezit := false }.toewijsbaar = false ∧ { b ⟨2024, 6, 1⟩ with rechthebbendeZouVorderingHebben := false }.toewijsbaar = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
