import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrijking

/-!
# Burgerlijk Wetboek Boek 6: niet nakomen, verzuim en schadevergoeding (art. 6:64, 6:74–6:90)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Een `Tekortkoming` beschrijft wat er met één verbintenis gebeurde: wanneer zij opeisbaar was, of zij is nagekomen, waardoor het misging en wat de schuldeiser liet weten. Daaruit volgen het verzuim (`inVerzuim`), de plicht tot
schadevergoeding (`schadeplichtig`) en, in `Ontbinding.lean`, het recht om te ontbinden. Een dag van verzuim is een hele dag: een termijn die op 1 maart afloopt, geeft verzuim vanaf 2 maart.

De gevolgen in geld staan in `WettelijkeRente.lean` (art. 6:119) en `Incassokosten.lean` (art. 6:96).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Toerekening (art. 6:75–6:77) -/

/-- Waardoor het misging, met de gronden waarop dat voor rekening van de schuldenaar komt. -/
@[artikel "6:75", artikel "6:76", artikel "6:77"]
structure Oorzaak where
  schuld : Bool := false
  /-- Art. 6:76: het gedrag van iemand die hij bij de uitvoering inschakelde, zou hemzelf zijn te verwijten. -/
  schuldHulppersoon : Bool := false
  /-- Art. 6:77: hij gebruikte bij de uitvoering een zaak die daarvoor ongeschikt is. -/
  ongeschikteZaak : Bool := false
  /-- Art. 6:77: toerekening van die zaak zou onredelijk zijn. -/
  zaakOnredelijk : Bool := false
  krachtensWet : Bool := false
  /-- Zoals een garantie in het contract. -/
  krachtensRechtshandeling : Bool := false
  krachtensVerkeersopvatting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:75–6:77: kan de tekortkoming de schuldenaar worden toegerekend? Zo niet, dan is er overmacht. -/
@[artikel "6:75", artikel "6:76", artikel "6:77"]
def Oorzaak.toerekenbaar (o : Oorzaak) : Bool :=
  o.schuld || o.schuldHulppersoon || (o.ongeschikteZaak && !o.zaakOnredelijk) || o.krachtensWet || o.krachtensRechtshandeling || o.krachtensVerkeersopvatting

/-- **"Het was de onderaannemer" en "de machine was stuk" zijn geen overmacht.** Zonder enige grond is er wel overmacht, en een garantie neemt die weer weg. -/
theorem art6_75_overmacht : ({ schuldHulppersoon := true } : Oorzaak).toerekenbaar = true ∧ ({ ongeschikteZaak := true } : Oorzaak).toerekenbaar = true ∧
    ({ ongeschikteZaak := true, zaakOnredelijk := true } : Oorzaak).toerekenbaar = false ∧ ({} : Oorzaak).toerekenbaar = false ∧
    ({ krachtensRechtshandeling := true } : Oorzaak).toerekenbaar = true := by decide

/-! ## Hoe verzuim begint (art. 6:82 en 6:83) -/

/-- Een ingebrekestelling. -/
@[artikel "6:82" 1, artikel "6:82" 2]
inductive Ingebrekestelling where
  /-- Lid 1: een aanmaning met een redelijke termijn tot en met `uiterlijk`. -/
  | aanmaning (vorm : Verklaringsvorm) (bezorging : Bezorging) (uiterlijk : Dag) (termijnRedelijk : Bool)
  /-- Lid 2: een mededeling waaruit blijkt dat de schuldenaar aansprakelijk wordt gesteld. Zij volstaat als hij tijdelijk niet kan nakomen of uit zijn houding blijkt dat aanmanen nutteloos is. -/
  | aansprakelijkstelling (vorm : Verklaringsvorm) (bezorging : Bezorging) (tijdelijkOnmogelijk aanmaningNutteloos : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:82: de eerste dag van verzuim door een ingebrekestelling. Zij moet schriftelijk zijn (art. 3:37 lid 2) en de schuldenaar hebben bereikt (art. 3:37 lid 3) voordat de termijn om is.
Of een te korte termijn toch iets doet, zegt de wet niet; hier niet. -/
@[artikel "6:82" 1, artikel "6:82" 2]
def Ingebrekestelling.verzuimVanaf : Ingebrekestelling → Option Dag
  | .aanmaning vorm bezorging uiterlijk redelijk => bezorging.werktOp.bind fun b =>
    if vorm.voldoet true && redelijk && decide (b ≤ uiterlijk) then some (uiterlijk + 1) else none
  | .aansprakelijkstelling vorm bezorging tijdelijk nutteloos => bezorging.werktOp.bind fun b =>
    if vorm.voldoet true && (tijdelijk || nutteloos) then some b else none

/-- **Bellen is niet genoeg.** Een mondelinge aanmaning brengt niemand in verzuim, hoe redelijk de termijn ook is; en een brief die nooit aankwam evenmin. -/
theorem art6_82_schriftelijk (b : Bezorging) (u z : Dag) (r : Bool) (v : Verklaringsvorm) : (Ingebrekestelling.aanmaning .mondeling b u r).verzuimVanaf = none ∧
    (Ingebrekestelling.aanmaning v ⟨none, z, false, none⟩ u r).verzuimVanaf = none := by
  constructor
  · cases h : b.werktOp <;> simp [Ingebrekestelling.verzuimVanaf, Verklaringsvorm.voldoet, h]
  · rfl

/-- **Wat een ingebrekestelling nodig heeft.** Een bezorgde aanmaning werkt alleen schriftelijk (of bij exploit), met een redelijke termijn die bij ontvangst nog niet om is. Zonder termijn kan het ook, maar alleen schriftelijk en als nakomen
tijdelijk niet kan of aanmanen nutteloos is; dan begint het verzuim meteen. -/
theorem art6_82_eisen (v : Verklaringsvorm) (b u : Dag) (r t n : Bool) :
    ((Ingebrekestelling.aanmaning v ⟨some b, b, false, none⟩ u r).verzuimVanaf = some (u + 1) ↔ (v = .schriftelijk ∨ v = .exploit ∨ v = .notarieleAkte) ∧ r = true ∧ b ≤ u) ∧
    ((Ingebrekestelling.aansprakelijkstelling v ⟨some b, b, false, none⟩ t n).verzuimVanaf = some b ↔ (v = .schriftelijk ∨ v = .exploit ∨ v = .notarieleAkte) ∧ (t = true ∨ n = true)) := by
  cases v <;> cases r <;> cases t <;> cases n <;> simp [Ingebrekestelling.verzuimVanaf, Bezorging.werktOp, Verklaringsvorm.voldoet]

/-- Waardoor de schuldenaar in verzuim komt. -/
@[artikel "6:82", artikel "6:83"]
inductive Verzuimgrond where
  | ingebrekestelling (i : Ingebrekestelling)
  /-- Art. 6:83 onder a: een bepaalde termijn liep tot en met `uiterlijk`. `andereStrekking`: de termijn is bijvoorbeeld alleen een streefdatum. -/
  | termijn (uiterlijk : Dag) (andereStrekking : Bool := false)
  /-- Onder b: een verbintenis uit onrechtmatige daad of tot schadevergoeding van art. 6:74, die op `ontstaan` ontstond en niet terstond is nagekomen. -/
  | schadevergoeding (ontstaan : Dag)
  /-- Onder c: op `ontvangen` moest de schuldeiser uit een mededeling van de schuldenaar afleiden dat die zal tekortschieten. -/
  | mededeling (ontvangen : Dag)
  /-- Art. 6:205: een onverschuldigd gegeven goed te kwader trouw aangenomen. -/
  | onverschuldigdTeKwaderTrouw (ontvangen : Dag)
  deriving DecidableEq, Repr

/-- Art. 6:82 en 6:83: de eerste dag waarop deze grond verzuim geeft. -/
@[artikel "6:82", artikel "6:83"]
def Verzuimgrond.vanaf : Verzuimgrond → Option Dag
  | .ingebrekestelling i => i.verzuimVanaf
  | .termijn uiterlijk anders => if anders then none else some (uiterlijk + 1)
  | .schadevergoeding d | .mededeling d | .onverschuldigdTeKwaderTrouw d => some d

/-- Art. 6:82 lid 1: een aanmaning waarvan de termijn afloopt voordat de prestatie opeisbaar is. -/
@[artikel "6:82" 1]
def Verzuimgrond.looptAfVoor (opeisbaar : Dag) : Verzuimgrond → Bool
  | .ingebrekestelling (.aanmaning _ _ uiterlijk _) => decide (uiterlijk < opeisbaar)
  | _ => false

/-- De grens van art. 6:82 lid 1 geldt alleen voor een aanmaning, niet voor een aansprakelijkstelling (lid 2) of een grond van art. 6:83. -/
@[simp]
theorem Verzuimgrond.looptAfVoor_alleenAanmaning (o : Dag) : (∀ u a, (Verzuimgrond.termijn u a).looptAfVoor o = false) ∧ (∀ d, (Verzuimgrond.schadevergoeding d).looptAfVoor o = false) ∧ (∀ d, (Verzuimgrond.mededeling d).looptAfVoor o = false) ∧
    (∀ d, (Verzuimgrond.onverschuldigdTeKwaderTrouw d).looptAfVoor o = false) ∧ (∀ v b t n, (Verzuimgrond.ingebrekestelling (.aansprakelijkstelling v b t n)).looptAfVoor o = false) ∧
    ∀ v b u r, (Verzuimgrond.ingebrekestelling (.aanmaning v b u r)).looptAfVoor o = decide (u < o) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## De gevolgen vóór de opeisbaarheid (art. 6:80) -/

/-- Art. 6:80 lid 1: waarom de gevolgen van niet-nakoming al vóór de opeisbaarheid intreden. -/
@[artikel "6:80" 1]
inductive Vervroeging where
  /-- Onder a: sinds deze dag staat vast "dat nakoming zonder tekortkoming onmogelijk zal zijn", bijvoorbeeld omdat hij zeker te laat zal zijn. Is nakomen blijvend onmogelijk, dan volgt hetzelfde uit `Onmogelijkheid`. -/
  | vaststaand (sinds : Dag)
  /-- Onder b. -/
  | mededeling (ontvangen : Dag)
  /-- Onder c: goede gronden voor vrees en een aanmaning met opgave van die gronden om zich tot en met `uiterlijk` bereid te verklaren. `bereidVerklaard`: de dag waarop zijn bereidverklaring de schuldeiser bereikte; een verklaring van vóór de aanmaning voldoet daar niet aan. -/
  | vrees (goedeGronden metOpgaveVanGronden : Bool) (vorm : Verklaringsvorm) (bezorging : Bezorging) (uiterlijk : Dag) (termijnRedelijk : Bool) (bereidVerklaard : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 6:80 lid 1: de dag waarop de gevolgen vervroegd intreden. De aanmaning van onder c moet schriftelijk zijn (art. 3:37 lid 2) en de schuldenaar hebben bereikt (art. 3:37 lid 3) voordat de termijn om is, net als bij art. 6:82. -/
@[artikel "6:80" 1]
def Vervroeging.vanaf : Vervroeging → Option Dag
  | .vaststaand d | .mededeling d => some d
  | .vrees gronden opgegeven vorm bezorging uiterlijk redelijk bereid => bezorging.werktOp.bind fun b =>
    if gronden && opgegeven && vorm.voldoet true && redelijk && decide (b ≤ uiterlijk) && !(bereid.any fun e => decide (b ≤ e) && decide (e ≤ uiterlijk)) then some (uiterlijk + 1) else none

/-! ## Eén verbintenis die niet goed gaat -/

/-- Nakoming is blijvend onmogelijk geworden, geheel of voor een deel van de prestatie (zie `Tekortkoming.schadeDoorOnmogelijkheid`). -/
@[artikel "6:64", artikel "6:84"]
structure Onmogelijkheid where
  sinds : Dag
  oorzaak : Oorzaak := {}
  /-- Art. 6:84: de onmogelijkheid is aan de schuldeiser toe te rekenen. -/
  aanSchuldeiser : Bool := false
  /-- Art. 6:64 en 6:266 lid 2: door schuld van de schuldenaar of zijn ondergeschikte schoot de zorg tekort die van hem mocht worden gevergd. -/
  zorgTekort : Bool := false
  deriving DecidableEq, Repr

/-- Wat er met één verbintenis gebeurde. -/
@[artikel "6:74", artikel "6:81"]
structure Tekortkoming where
  opeisbaar : Dag
  nagekomen : Option Dag := none
  /-- Waardoor de prestatie uitblijft. -/
  oorzaak : Oorzaak := {}
  onmogelijk : Option Onmogelijkheid := none
  gronden : List Verzuimgrond := []
  schuldeiser : Option Schuldeisersverzuim := none
  vervroeging : Option Vervroeging := none
  deriving DecidableEq, Repr

namespace Tekortkoming

/-- De prestatie is op dag `d` nog niet verricht. -/
def openstaand (t : Tekortkoming) (d : Dag) : Bool := t.nagekomen.all (d < ·)

/-- De eerste dag van verzuim door één grond: niet voordat de prestatie opeisbaar is. Leeskeuze bij art. 6:82 lid 1, "nakoming binnen deze termijn uitblijft": een aanmaning mag aan de opeisbaarheid voorafgaan en haar termijn mag dan al lopen, maar die termijn mag niet vóór die dag aflopen, want zolang de schuldenaar nog niet hoeft na te komen,
blijft nakoming niet uit (`art6_82_vooraf`). Andere lezing: art. 6:81 noemt de opeisbaarheid en de eisen van art. 6:82 en 6:83 zonder volgorde, dus ook een termijn die eerder afloopt, telt vanaf de opeisbaarheid. -/
def begin_ (t : Tekortkoming) (g : Verzuimgrond) : Option Dag := if g.looptAfVoor t.opeisbaar then none else g.vanaf.map (max t.opeisbaar)

/-- Art. 6:81 en 6:61, nog zonder te letten op onmogelijkheid: opeisbaar, niet nagekomen, aan art. 6:82 of 6:83 voldaan, toerekenbaar en geen schuldeisersverzuim. -/
@[artikel "6:81", artikel "6:61"]
def verzuimLoopt (t : Tekortkoming) (d : Dag) : Bool :=
  t.oorzaak.toerekenbaar && t.openstaand d && t.gronden.any fun g => (t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)

/-- Nakoming is op dag `d` blijvend onmogelijk. -/
def isOnmogelijk (t : Tekortkoming) (d : Dag) : Bool := t.onmogelijk.any fun o => decide (o.sinds ≤ d)

/-- Art. 6:81: de schuldenaar is op dag `d` in verzuim. Is nakoming blijvend onmogelijk, dan is er geen verzuim meer: het is er ook niet meer voor nodig. -/
@[artikel "6:81"]
def inVerzuim (t : Tekortkoming) (d : Dag) : Bool := t.verzuimLoopt d && !t.isOnmogelijk d

/-- Art. 6:80 lid 1: de gevolgen zijn ingetreden "voordat de vordering opeisbaar is"; de grond moet dus van vóór die dag zijn. Zij blijven daarna gelden. Doet de grond zich pas later voor, dan geldt art. 6:74 lid 2: er is verzuim nodig, bijvoorbeeld door art. 6:82 lid 2 of 6:83 onder c.
Zolang de schuldeiser in verzuim is, gelden de gevolgen niet (art. 6:61 lid 2). Leeskeuze: valt zijn verzuim (ook) op of na de dag van opeisbaarheid, dan is de grond daarna uitgewerkt, net als bij verzuim (`Schuldeisersverzuim.laatVerzuimToe`). Eindigde het eerder, dan was er nog geen
verzuim om te beëindigen en gelden de gevolgen weer. Andere lezing: art. 6:61 lid 1 noemt alleen verzuim, dus de gevolgen van art. 6:80 komen altijd terug. -/
@[artikel "6:80" 1, artikel "6:61" 1, artikel "6:61" 2]
def vervroegd (t : Tekortkoming) (d : Dag) : Bool :=
  t.openstaand d && t.schuldeiser.all (·.laatVerzuimToe (min t.opeisbaar d) d) && t.vervroeging.any fun v => v.vanaf.any fun b => decide (b < t.opeisbaar) && decide (b ≤ d)

/-- Art. 6:64, 6:75 en 6:84: komt de blijvende onmogelijkheid voor rekening van de schuldenaar? Tijdens zijn eigen verzuim altijd, tenzij zij aan de schuldeiser is toe te rekenen. Tijdens verzuim van de schuldeiser alleen als hij slecht voor de prestatie zorgde.
Art. 6:80 lid 2: het verzuim van art. 6:84 volgt de oorspronkelijke opeisbaarheid. -/
@[artikel "6:64", artikel "6:84", artikel "6:80" 2]
def onmogelijkheidToegerekend (t : Tekortkoming) (o : Onmogelijkheid) : Bool :=
  if t.schuldeiser.any (·.op o.sinds) then o.zorgTekort else o.oorzaak.toerekenbaar || (t.verzuimLoopt o.sinds && !o.aanSchuldeiser)

/-- Art. 6:74: moet de schuldenaar op dag `d` schade vergoeden omdat de prestatie uitblijft? Bij blijvende onmogelijkheid direct (art. 6:80 lid 1 onder a: ook vóór de opeisbaarheid), anders pas bij verzuim (lid 2) of vervroeging. Zonder toerekening nooit.
Vertragingsschade over dagen die al voorbij zijn, staat bij `vertragingsdagen`; `heeftSchadevordering` neemt beide samen. Schade door een gebrek in een prestatie die wel is verricht, staat bij `gebrekSchade`. -/
@[artikel "6:74" 1, artikel "6:74" 2, artikel "6:80" 1]
def schadeplichtig (t : Tekortkoming) (d : Dag) : Bool := match t.onmogelijk.filter (·.sinds ≤ d) with
  | some o => t.openstaand d && t.onmogelijkheidToegerekend o
  | none => t.inVerzuim d || (t.oorzaak.toerekenbaar && t.vervroegd d)

/-- Art. 6:85: het aantal dagen van verzuim vóór dag `tot`. Op de dag van nakoming is het verzuim voorbij. -/
@[artikel "6:85", artikel "6:80" 2]
def verzuimdagen (t : Tekortkoming) (tot : Dag) : Nat := ((List.range (tot - t.opeisbaar)).filter fun i => t.inVerzuim (t.opeisbaar + i)).length

/-- Art. 6:85 en 6:80 lid 2: het aantal dagen vóór dag `tot` waarover vertragingsschade is verschuldigd: de dagen van verzuim, en vanaf "het oorspronkelijke tijdstip van opeisbaarheid" ook de dagen waarop de gevolgen al volgens art. 6:80 waren ingetreden.
Is nakoming blijvend onmogelijk, dan loopt er geen vertraging meer (art. 6:81); of de schade door die onmogelijkheid is verschuldigd, zegt `schadeplichtig`. De dag van nakoming telt niet mee; liep de termijn tot en met de leverdag en is er één dag te laat geleverd, dan is het aantal dus 0, terwijl er wel een vordering is (`heeftSchadevordering`).
Leeskeuze bij art. 6:80 lid 2: voor vertraging staan de vervroegde gevolgen vanaf de leverdag gelijk aan verzuim, voor het risico van art. 6:84 niet, want lid 2 noemt daar onmogelijkheid "tijdens zijn verzuim" (`onmogelijkheidToegerekend`).
Andere lezingen: art. 6:85 vraagt ook voor vertraging echt verzuim, of de gevolgen van art. 6:80 omvatten ook het risico van art. 6:84. -/
@[artikel "6:85", artikel "6:80" 2]
def vertragingsdagen (t : Tekortkoming) (tot : Dag) : Nat :=
  ((List.range (tot - t.opeisbaar)).filter fun i => t.inVerzuim (t.opeisbaar + i) || (t.oorzaak.toerekenbaar && t.vervroegd (t.opeisbaar + i) && !t.isOnmogelijk (t.opeisbaar + i))).length

/-- Dezelfde verbintenis alsof er niet is nagekomen. Alleen onmogelijkheid van vóór de dag van nakoming telt: wat er op die dag of later met de zaak gebeurt, maakte nakomen niet "reeds blijvend onmogelijk" (art. 6:81). Zo rekent ook `Tekortkoming.magOntbinden`. -/
def zonderLevering (t : Tekortkoming) : Tekortkoming := { t with nagekomen := none, onmogelijk := t.onmogelijk.filter fun o => t.nagekomen.all (o.sinds < ·) }

/-- Art. 6:74 en 6:85: heeft de schuldeiser op dag `d` een vordering tot schadevergoeding, omdat de prestatie uitblijft of omdat zij te laat kwam? De vordering blijft als het verzuim voorbij is. Is er nagekomen, dan telt ook de dag van nakoming mee: verstreek de termijn de dag ervoor
(art. 6:83 onder a), dan was de prestatie te laat. Leeskeuze: dat geldt ook als het verzuim pas op de dag van nakoming zelf begon, door een aansprakelijkstelling (art. 6:82 lid 2) of mededeling (art. 6:83 onder c) van die dag, want op hele dagen is niet te zien wat eerst kwam.
Andere lezing: kwam de prestatie die dag vóór de brief, dan was er nooit verzuim. Nakomen op of voor de dag van opeisbaarheid is geen tekortkoming; zo rekent ook `Tekortkoming.magOntbinden`.
Deze regel kent geen omzettingsbrief (art. 6:87); zie daarvoor `heeftSchadevorderingNaMededeling`. -/
@[artikel "6:74" 1, artikel "6:85", artikel "6:80" 2]
def heeftSchadevordering (t : Tekortkoming) (d : Dag) : Bool :=
  t.schadeplichtig d || (t.nagekomen.all (t.opeisbaar < ·) && decide (0 < t.zonderLevering.vertragingsdagen (t.nagekomen.elim d (min d) + 1)))

/-- Art. 6:64 en 6:84: de schade in centen als delen van de prestatie onmogelijk worden, elk met een eigen dag en oorzaak. "Geheel of gedeeltelijk onmogelijk": de schuldenaar betaalt alleen de schade door de delen die voor zijn rekening komen. -/
@[artikel "6:64", artikel "6:84"]
def schadeDoorOnmogelijkheid (t : Tekortkoming) (delen : List (Onmogelijkheid × Nat)) : Nat :=
  ((delen.filter fun deel => t.onmogelijkheidToegerekend deel.1).map (·.2)).sum

/-- De eerste dag van verzuim als de schuldeiser zelf niet in verzuim is geweest. Vanaf deze dag loopt de wettelijke rente (art. 6:119 lid 1). -/
@[artikel "6:81", artikel "6:119" 1]
def eersteVerzuimdag (t : Tekortkoming) : Option Dag := if t.oorzaak.toerekenbaar then t.gronden.foldr (fun g r => eerste (t.begin_ g) r) none else none

/-! ### Eigenschappen van het verzuim -/

/-- **Zonder verzuimgrond geen verzuim**: dat een schuld opeisbaar is, is niet genoeg. -/
theorem art6_81_alleenOpeisbaar (t : Tekortkoming) (d : Dag) (h : t.gronden = []) : t.inVerzuim d = false := by simp [inVerzuim, verzuimLoopt, h]

/-- **Niemand is in verzuim voordat de prestatie opeisbaar is**, ook niet na een mededeling dat hij niet zal nakomen (art. 6:80 lid 2). -/
theorem art6_81_nietEerder (t : Tekortkoming) (d : Dag) (h : d < t.opeisbaar) : t.inVerzuim d = false := by
  have aux : ∀ g, ((t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)) = false := by
    intro g
    unfold begin_
    split
    · rfl
    · cases hg : g.vanaf with
      | none => rfl
      | some v =>
        have : ¬ max t.opeisbaar v ≤ d := fun hh => absurd (Nat.le_trans (Nat.le_max_left _ _) hh) (Nat.not_le.mpr h)
        simp [this]
  have hn : (t.gronden.any fun g => (t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)) = false := by
    simp only [aux, List.any_eq_false]; simp
  simp [inVerzuim, verzuimLoopt, hn]

/-- **Zolang de schuldeiser in verzuim is, is de schuldenaar dat niet** (art. 6:61). -/
theorem art6_61_geenVerzuim (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (hs : t.schuldeiser = some s) (h : s.op d = true) : t.inVerzuim d = false := by
  have hn : (t.gronden.any fun g => (t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)) = false := by
    rw [List.any_eq_false]
    intro g _
    cases hg : t.begin_ g with
    | none => simp
    | some b =>
      by_cases hb : b ≤ d
      · simp [hs, art6_61_nooitBeide s b d h hb]
      · simp [hb]
  simp [inVerzuim, verzuimLoopt, hn]

/-- **Zolang de schuldeiser in verzuim is en nakomen nog kan, is er geen schadeplicht**, ook niet als de schuldenaar al had gezegd dat hij niet zou nakomen (art. 6:61 lid 2 en 6:80). -/
theorem art6_61_geenGevolgen (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (hs : t.schuldeiser = some s) (h : s.op d = true) (ho : t.onmogelijk = none) : t.schadeplichtig d = false := by
  simp [schadeplichtig, ho, t.art6_61_geenVerzuim s d hs h, vervroegd, hs, art6_61_nooitBeide s (min t.opeisbaar d) d h (Nat.min_le_right _ _)]

/-- **Raakt de schuldeiser na de leverdatum zelf in verzuim, dan is een eerdere weigering van de schuldenaar daarna uitgewerkt** (art. 6:61 lid 1), voor art. 6:80 net zo goed als voor art. 6:83 onder c. Hij zei op dag 5 dat hij niet zou leveren, en de schuldeiser was van dag 22 tot en met 30 in verzuim.
Was de levering pas op dag 100, dan telt de weigering na dag 30 weer; eindigde het verzuim van de schuldeiser op die leverdatum zelf, dan niet. -/
theorem art6_61_weigeringUitgewerkt : let t (levering tot : Dag) : Tekortkoming := { opeisbaar := levering, oorzaak := { schuld := true }, gronden := [.mededeling 5], vervroeging := some (.mededeling 5), schuldeiser := some { grond := .verhindering true true, van := 22, totEnMet := some tot } }
    [4, 5, 21, 22, 30, 31].map (t 20 30).schadeplichtig = [false, true, true, false, false, false] ∧ (t 20 30).inVerzuim 31 = false ∧
    [21, 22, 30, 31, 100].map (t 100 30).schadeplichtig = [true, false, false, true, true] ∧ (t 31 30).schadeplichtig 31 = true ∧ (t 30 30).schadeplichtig 31 = false := by decide

/-- **Een aanmaning waarvan de termijn pas op de laatste dag van het schuldeisersverzuim of later afloopt, hoeft niet opnieuw; liep de termijn eerder af, dan wel** (art. 6:61). De schuldeiser maande op dag 3 aan en was van dag 5 tot en met 10 zelf in verzuim. -/
theorem art6_61_lopendeTermijn : let t (termijn : Dag) : Tekortkoming :=
      { opeisbaar := 1, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 3, 3, false, none⟩ termijn true)], schuldeiser := some { grond := .verhindering true true, van := 5, totEnMet := some 10 } }
    [10, 20, 21].map (t 20).inVerzuim = [false, false, true] ∧ [8, 9, 10, 11, 30].map (t 8).inVerzuim = [false, false, false, false, false] ∧ [10, 11, 30].map (t 9).inVerzuim = [false, false, false] ∧ [10, 11].map (t 10).inVerzuim = [false, true] ∧ (t 3).inVerzuim 4 = true ∧ (t 3).inVerzuim 11 = false := by decide

/-- **Bij een hoofdelijke schuld beschermt het verzuim van de schuldeiser ook de andere schuldenaren** (art. 6:72): zij raken niet in verzuim (art. 6:61) en dragen het risico van onmogelijkheid niet (art. 6:64). -/
theorem art6_72_verzuimEnRisico (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (o : Onmogelijkheid) (h : s.op d = true) (ho : o.sinds = d) :
    ({ t with schuldeiser := s.voorMedeschuldenaar true } : Tekortkoming).inVerzuim d = false ∧ ({ t with schuldeiser := s.voorMedeschuldenaar true } : Tekortkoming).onmogelijkheidToegerekend o = o.zorgTekort ∧
    ({ t with schuldeiser := s.voorMedeschuldenaar false } : Tekortkoming) = { t with schuldeiser := none } :=
  ⟨art6_61_geenVerzuim _ s d rfl h, by simp [onmogelijkheidToegerekend, Schuldeisersverzuim.voorMedeschuldenaar, ho, h], rfl⟩

/-- **Wie terecht opschort, raakt niet in verzuim** (art. 6:59 en 6:61): de klant die niet betaalt omdat de geleverde keuken niet deugt, en die dat door de leverancier komt. -/
theorem art6_59_terechtOpgeschort (t : Tekortkoming) (g : Opschortingsgrond) (b : Opschortingsbeletsel) (van d : Dag) (hm : g.magOpschorten b = true)
    (hs : t.schuldeiser = some ⟨.opschorting true true g b, van, none⟩) (h : van ≤ d) : t.inVerzuim d = false :=
  art6_61_geenVerzuim t _ d hs (by simp [Schuldeisersverzuim.op, Schuldeisersgrond.geldt, hm, h])

private theorem eerste_le (a b : Option Dag) (d : Dag) : (eerste a b).any (· ≤ d) = (a.any (· ≤ d) || b.any (· ≤ d)) := by
  cases a <;> cases b <;> simp [eerste]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  unfold Dag at *
  omega

/-- **De rente loopt precies over de dagen van verzuim** (art. 6:119 lid 1): van `eersteVerzuimdag` tot de dag van betaling, als de schuldeiser zelf niet in verzuim is geweest. -/
theorem art6_119_overVerzuim (t : Tekortkoming) (d : Dag) (hs : t.schuldeiser = none) (ho : t.onmogelijk = none) :
    t.inVerzuim d = (t.eersteVerzuimdag.any (· ≤ d) && t.openstaand d) := by
  have aux : ∀ l : List Verzuimgrond, (l.foldr (fun g r => eerste (t.begin_ g) r) none).any (· ≤ d) = l.any fun g => (t.begin_ g).any (· ≤ d) := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih => simp only [List.foldr_cons, List.any_cons, eerste_le, ih]
  cases hc : t.oorzaak.toerekenbaar with
  | false => simp [inVerzuim, verzuimLoopt, eersteVerzuimdag, hc]
  | true => simp [inVerzuim, verzuimLoopt, isOnmogelijk, eersteVerzuimdag, hc, hs, ho, aux, Bool.and_comm]

/-- **Op de laatste dag van de termijn is niemand te laat, de dag erna wel.** -/
theorem art6_83_a_grens (u : Dag) : let t : Tekortkoming := { opeisbaar := u, oorzaak := { schuld := true }, gronden := [.termijn u] }
    t.inVerzuim u = false ∧ t.inVerzuim (u + 1) = true ∧ ({ t with gronden := [.termijn u true] } : Tekortkoming).inVerzuim (u + 1) = false := by
  simp [inVerzuim, verzuimLoopt, isOnmogelijk, openstaand, begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar]

/-- **Een aanmaning mag al vóór de leverdatum komen, maar haar termijn moet tot en met die dag lopen** (art. 6:82 lid 1). Leeskeuze, zie `begin_`. Levering op dag 20: een termijn tot en met dag 19 doet niets, een tot en met dag 20 geeft verzuim vanaf dag 21. -/
theorem art6_82_vooraf : let t (termijn : Dag) : Tekortkoming := { opeisbaar := 20, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 1, 1, false, none⟩ termijn true)] }
    [11, 20, 21, 40].map (t 10).inVerzuim = [false, false, false, false] ∧ [20, 21, 40].map (t 19).inVerzuim = [false, false, false] ∧ [20, 21].map (t 20).inVerzuim = [false, true] := by decide

/-- **Wie binnen de termijn van de aanmaning alsnog nakomt, is nooit in verzuim geweest.** -/
theorem art6_82_opTijdAlsnog (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (u n d : Dag) (r : Bool) (hg : t.gronden = [.ingebrekestelling (.aanmaning v b u r)])
    (hn : t.nagekomen = some n) (h : n ≤ u) : t.inVerzuim d = false := by
  by_cases hl : u < t.opeisbaar
  · simp [inVerzuim, verzuimLoopt, begin_, hg, hl]
  simp only [Verzuimgrond.looptAfVoor, decide_eq_false hl, Bool.false_eq_true, ite_false, inVerzuim, verzuimLoopt, openstaand, begin_, hg, hn, Verzuimgrond.vanaf, Ingebrekestelling.verzuimVanaf, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hd : d < n
  · have hm : ¬ max t.opeisbaar (u + 1) ≤ d := fun hh => absurd (Nat.lt_of_lt_of_le hd h) (Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ u) (Nat.le_trans (Nat.le_max_right _ _) hh)))
    cases b.werktOp with
    | none => simp
    | some w =>
      by_cases hc : (v.voldoet true && r && decide (w ≤ u)) = true
      · simp only [Option.bind_some, hc, ite_true, Option.map_some, Option.any_some, decide_eq_false hm, Bool.false_and, Bool.and_false]
      · simp only [Option.bind_some, ite_eq_right hc, Option.map_none, Option.any_none, Bool.and_false, Bool.false_and]
  · simp [hd]

/-! ### Eigenschappen van de schadevergoeding -/

/-- **Overmacht: geen schadevergoeding zolang nakomen nog kan.** -/
theorem art6_74_overmacht (t : Tekortkoming) (d : Dag) (h : t.oorzaak.toerekenbaar = false) (ho : t.onmogelijk = none) : t.schadeplichtig d = false := by
  simp [schadeplichtig, inVerzuim, verzuimLoopt, h, ho]

/-- **Wie te laat is, draagt ook het risico van de brand** (art. 6:84). Dezelfde brand zonder schuld: vóór het verzuim is er geen schadevergoeding, erna wel, en niet als zij aan de schuldeiser is te wijten. -/
theorem art6_84_brand (u : Dag) : let t (dag : Dag) (s : Bool) : Tekortkoming :=
      { opeisbaar := u, oorzaak := { schuld := true }, gronden := [.termijn u], onmogelijk := some { sinds := dag, aanSchuldeiser := s } }
    (t u false).schadeplichtig u = false ∧ (t (u + 1) false).schadeplichtig (u + 1) = true ∧ (t (u + 1) true).schadeplichtig (u + 1) = false := by
  simp [schadeplichtig, onmogelijkheidToegerekend, verzuimLoopt, openstaand, begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar, Option.filter, Nat.max_eq_right]

/-- **Haalt de koper zijn spullen niet op, dan is brand zijn risico** (art. 6:64), tenzij de verkoper slecht op ze paste. -/
theorem art6_64_nietOpgehaald (t : Tekortkoming) (o : Onmogelijkheid) (s : Schuldeisersverzuim) (hs : t.schuldeiser = some s) (h : s.op o.sinds = true) :
    t.onmogelijkheidToegerekend o = o.zorgTekort := by simp [onmogelijkheidToegerekend, hs, h]

/-- **Wie te laat leverde, blijft de schade van de vertraging schuldig** (art. 6:85), ook als het één dag was. De termijn liep tot en met dag 10. Bij levering op dag 10 is er nooit een vordering geweest, en bij overmacht evenmin. Is de levering op dag 11 opeisbaar en komt zij die dag, dan is zij op tijd, ook al liep een termijn eerder af. -/
theorem art6_85_naLevering : let t (geleverd : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10], nagekomen := some geleverd }
    (t 15).schadeplichtig 20 = false ∧ (t 15).verzuimdagen 20 = 4 ∧ [10, 11, 20].map (t 15).heeftSchadevordering = [false, true, true] ∧
    [10, 11, 20].map (t 11).heeftSchadevordering = [false, true, true] ∧ (t 10).heeftSchadevordering 20 = false ∧ ({ t 11 with opeisbaar := 11 } : Tekortkoming).heeftSchadevordering 20 = false ∧
    ({ t 15 with oorzaak := {} } : Tekortkoming).heeftSchadevordering 20 = false := by decide

/-- **Stond het tekort al vóór de leverdatum vast en kwam de prestatie te laat, dan blijft de schade over de vertraging verschuldigd**, ook zonder aanmaning (art. 6:80 lid 2). Zij telt vanaf dag 10, de oorspronkelijke leverdatum, en niet vanaf dag 5. Kwam de prestatie toch op tijd, of was er overmacht, dan is er niets verschuldigd. -/
theorem art6_80_naLevering : let t (geleverd : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, vervroeging := some (.vaststaand 5), nagekomen := some geleverd }
    [4, 5, 14, 15, 20].map (t 15).heeftSchadevordering = [false, true, true, true, true] ∧ (t 15).vertragingsdagen 20 = 5 ∧ (t 15).vertragingsdagen 10 = 0 ∧ (t 15).verzuimdagen 20 = 0 ∧
    (t 11).heeftSchadevordering 20 = true ∧ (t 10).heeftSchadevordering 20 = false ∧ ({ t 15 with oorzaak := {} } : Tekortkoming).heeftSchadevordering 20 = false := by decide

/-- **Een brief van dezelfde dag als de levering telt** (art. 6:82 lid 2 en 6:83 onder c). Leeskeuze, zie `heeftSchadevordering`. De leverdag was dag 10, zonder fatale termijn; de aansprakelijkstelling kwam op dag 15. Wie op dag 14 leverde, was nooit in verzuim. -/
theorem art6_82_lid2_zelfdeDag : let t (g : Verzuimgrond) (geleverd : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [g], nagekomen := some geleverd }
    let brief := Verzuimgrond.ingebrekestelling (.aansprakelijkstelling .schriftelijk ⟨some 15, 15, false, none⟩ true false)
    [14, 15, 16].map (fun n => (t brief n).heeftSchadevordering 20) = [false, true, true] ∧ [14, 15, 16].map (fun n => (t (.mededeling 15) n).heeftSchadevordering 20) = [false, true, true] := by decide

/-- **Gaat de zaak door overmacht verloren voordat zij geleverd moest worden, dan leeft een eerdere weigering op de leverdag niet op** (art. 6:81: "behalve voor zover … nakoming reeds blijvend onmogelijk is"). De verkoper weigerde op dag 5, de zaak verging op dag 8, de leverdag was dag 10.
Vergaat zij pas op dag 12, dan is er vertraging over dag 10 en 11, en komt het verlies voor zijn rekening als hij toen in verzuim was (art. 6:84), maar niet als alleen art. 6:80 gold (leeskeuze, zie `vertragingsdagen`). -/
theorem art6_80_verlorenGegaan : let t (g : List Verzuimgrond) (verloren : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := g, vervroeging := some (.mededeling 5), onmogelijk := some { sinds := verloren } }
    [7, 8, 9, 10, 20].map (t [.mededeling 5] 8).heeftSchadevordering = [true, false, false, false, false] ∧ (t [.mededeling 5] 8).vertragingsdagen 21 = 0 ∧ (t [] 12).vertragingsdagen 21 = 2 ∧ (t [.mededeling 5] 12).vertragingsdagen 21 = 2 ∧
    (t [.mededeling 5] 12).schadeplichtig 20 = true ∧ (t [] 12).schadeplichtig 20 = false := by decide

/-- **Wie één dag te laat levert, blijft schade schuldig, ook als de zaak nog diezelfde dag bij de koper tenietgaat** (art. 6:81 en 6:83 onder a). De termijn liep tot en met dag 10, geleverd werd op dag 11. Was de zaak al op dag 10 door overmacht verloren, dan is er geen verzuim geweest. -/
theorem art6_85_verlorenNaLevering : let t (verloren : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10], nagekomen := some 11, onmogelijk := some { sinds := verloren } }
    [10, 11, 12, 20].map (t 11).heeftSchadevordering = [false, true, true, true] ∧ (t 12).heeftSchadevordering 20 = true ∧ (t 10).heeftSchadevordering 20 = false := by decide

/-- **Zonder een dag van verzuim of vervroeging is er geen vertragingsschade.** -/
theorem art6_85_geenDagen (t : Tekortkoming) (d : Dag) (h : ∀ e ≤ d, t.inVerzuim e = false ∧ (t.oorzaak.toerekenbaar && t.vervroegd e) = false) : t.vertragingsdagen (d + 1) = 0 := by
  unfold vertragingsdagen
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i hi
  have hi := List.mem_range.mp hi
  have : t.opeisbaar + i ≤ d := by unfold Dag at *; omega
  simp only [(h _ this).1, (h _ this).2, Bool.false_and]
  decide

/-- Op een dag waarop nog niet is nagekomen, maakt een latere nakoming voor het verzuim geen verschil. -/
theorem inVerzuim_zonderLevering (t : Tekortkoming) (d : Dag) : t.inVerzuim d = (t.openstaand d && t.zonderLevering.inVerzuim d) := by
  have ho (h : t.openstaand d = true) : t.zonderLevering.isOnmogelijk d = t.isOnmogelijk d := by
    unfold isOnmogelijk zonderLevering
    cases hm : t.onmogelijk with
    | none => rfl
    | some o =>
      cases hn : t.nagekomen with
      | none => rfl
      | some n =>
        have hd : d < n := by simpa [openstaand, hn] using h
        by_cases hs : o.sinds < n
        · simp [Option.filter, hs]
        · have : ¬ o.sinds ≤ d := fun hh => hs (Nat.lt_of_le_of_lt hh hd)
          simp [Option.filter, hs, this]
  have hv : t.verzuimLoopt d = (t.openstaand d && t.zonderLevering.verzuimLoopt d) := by
    simp only [verzuimLoopt, zonderLevering, begin_, openstaand, Option.all_none, Bool.and_true]
    cases t.oorzaak.toerekenbaar <;> cases t.nagekomen.all (d < ·) <;> simp <;> rfl
  unfold inVerzuim
  rw [hv]
  cases h : t.openstaand d with
  | false => simp
  | true => rw [ho h]; simp

/-- **Wordt de helft van de prestatie onmogelijk terwijl de koper haar niet afneemt, dan is die helft zijn risico** (art. 6:64), tenzij de verkoper er slecht voor zorgde. Voor de helft die al eerder door schuld van de verkoper verloren ging, betaalt hij wel. -/
theorem art6_64_gedeeltelijk : let t : Tekortkoming := { opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11 } }
    let delen (zorg : Bool) : List (Onmogelijkheid × Nat) := [({ sinds := 5, oorzaak := { schuld := true } }, 300), ({ sinds := 12, oorzaak := { schuld := true }, zorgTekort := zorg }, 500)]
    t.schadeDoorOnmogelijkheid (delen false) = 300 ∧ t.schadeDoorOnmogelijkheid (delen true) = 800 := by decide

/-- **Staat vast dat de aannemer te laat zal zijn, dan hoeft de klant niet op de opleverdatum te wachten** (art. 6:80 lid 1 onder a), ook als nakomen later nog wel kan. Oplevering op dag 100, op dag 90 staat de vertraging vast.
Vertragingsschade is er dan nog niet (lid 2), en bij overmacht is er geen schadeplicht. -/
theorem art6_80_a_zekerTeLaat : let t (o : Oorzaak) : Tekortkoming := { opeisbaar := 100, oorzaak := o, vervroeging := some (.vaststaand 90) }
    [89, 90, 99].map (t { schuld := true }).schadeplichtig = [false, true, true] ∧ (t { schuld := true }).inVerzuim 90 = false ∧ (t { schuld := true }).verzuimdagen 100 = 0 ∧
    (t {}).schadeplichtig 90 = false ∧ (t {}).vervroegd 90 = true := by decide

/-- **Blijkt pas na de leverdatum dat het voorlopig niet lukt, dan is eerst verzuim nodig** (art. 6:80 lid 1: "voordat de vordering opeisbaar is"; art. 6:74 lid 2). Leverdatum was dag 100. Een grond van dag 99 telt, ook daarna nog; een van dag 100 of later niet, en dan werkt ook een omzettingsbrief niet.
Met een aansprakelijkstelling (art. 6:82 lid 2) is er wel schadeplicht. Een aanmaning om zich bereid te verklaren die na de leverdatum afloopt, is geen aanmaning tot nakoming. -/
theorem art6_80_alleenVooraf : let t (v : Vervroeging) (g : List Verzuimgrond) : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, vervroeging := some v, gronden := g }
    let brief : Bezorging := ⟨some 105, 105, false, none⟩; let vrees (termijn : Dag) := Vervroeging.vrees true true .schriftelijk ⟨some 90, 90, false, none⟩ termijn true none
    [99, 100, 105].map (t (.vaststaand 99) []).schadeplichtig = [true, true, true] ∧ [100, 105, 110].map (t (.vaststaand 100) []).schadeplichtig = [false, false, false] ∧ (t (.vaststaand 105) []).schadeplichtig 105 = false ∧
    (t (.vaststaand 105) [.ingebrekestelling (.aansprakelijkstelling .schriftelijk brief true false)]).schadeplichtig 105 = true ∧
    (t (.mededeling 105) []).schadeplichtig 105 = false ∧ (t (.mededeling 105) [.mededeling 105]).schadeplichtig 105 = true ∧ (t (vrees 98) []).schadeplichtig 99 = true ∧ (t (vrees 103) []).schadeplichtig 104 = false := by decide

/-- **"Ik ga het niet doen" telt meteen, ook als de leverdatum nog moet komen** (art. 6:80 lid 1 onder b). Verzuim is er dan nog niet, dus ook geen vertragingsschade (lid 2). -/
theorem art6_80_aankondiging (o m : Dag) (h : m < o) : let t : Tekortkoming := { opeisbaar := o, oorzaak := { schuld := true }, gronden := [.mededeling m], vervroeging := some (.mededeling m) }
    t.schadeplichtig m = true ∧ t.inVerzuim m = false ∧ t.verzuimdagen o = 0 ∧ t.inVerzuim o = true := by
  refine ⟨?_, art6_81_nietEerder _ m h, ?_, ?_⟩
  · simp [schadeplichtig, vervroegd, openstaand, Vervroeging.vanaf, Oorzaak.toerekenbaar, h]
  · simp [verzuimdagen]
  · simp [inVerzuim, verzuimLoopt, isOnmogelijk, openstaand, begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_of_lt h⟩

/-- **Wie op tijd zegt dat hij wel zal leveren, voorkomt de vervroeging** (art. 6:80 lid 1 onder c); een dag te laat niet, en zwijgen ook niet. Zei hij het al voordat hij de aanmaning kreeg, dan moet hij het herhalen. -/
theorem art6_80_c_bereid (b u : Dag) (h : b ≤ u) : let v := Vervroeging.vrees true true .schriftelijk ⟨some b, b, false, none⟩ u true
    (v (some u)).vanaf = none ∧ (v (some (u + 1))).vanaf = some (u + 1) ∧ (v none).vanaf = some (u + 1) ∧ (v (some b)).vanaf = none ∧ ∀ e < b, (v (some e)).vanaf = some (u + 1) := by
  simp only [Vervroeging.vanaf, Bezorging.werktOp, Verklaringsvorm.voldoet]
  refine ⟨by simp, by simp [h], by simp [h], by simp [h], fun e he => ?_⟩
  simp [h, Nat.not_le.mpr he]

/-- **Een brief die nooit aankwam, vervroegt niets** (art. 6:80 lid 1 onder c en 3:37 lid 3). De aanmaning moet ook schriftelijk zijn, de goede gronden noemen en een redelijke termijn geven die bij ontvangst nog niet om is; de schuldenaar is dan nergens toe gehouden. -/
theorem art6_80_c_eisen (v : Verklaringsvorm) (b u z : Dag) (g m r : Bool) :
    ((Vervroeging.vrees g m v ⟨some b, b, false, none⟩ u r none).vanaf = some (u + 1) ↔ g = true ∧ m = true ∧ (v = .schriftelijk ∨ v = .exploit ∨ v = .notarieleAkte) ∧ r = true ∧ b ≤ u) ∧
    (Vervroeging.vrees g m v ⟨none, z, false, none⟩ u r none).vanaf = none ∧
    ({ opeisbaar := u + 9, oorzaak := { schuld := true }, vervroeging := some (.vrees g m v ⟨none, z, false, none⟩ u r none) } : Tekortkoming).schadeplichtig (u + 1) = false := by
  refine ⟨?_, rfl, ?_⟩
  · cases v <;> cases g <;> cases m <;> cases r <;> simp [Vervroeging.vanaf, Bezorging.werktOp, Verklaringsvorm.voldoet]
  · simp [schadeplichtig, inVerzuim, verzuimLoopt, vervroegd, Vervroeging.vanaf, Bezorging.werktOp]

end Tekortkoming

/-! ## Hoeveel (art. 6:78 en 6:84) -/

/-- Art. 6:74 lid 1, 6:78 lid 1 en 6:84: het bedrag in centen. Kan de tekortkoming niet worden toegerekend, dan hoogstens het voordeel dat de schuldenaar ervan had. `ookAndersGeleden`: bij onmogelijkheid tijdens verzuim, de schade die de
schuldeiser ook bij tijdige nakoming had geleden. Bij overmacht wordt het voordeel uit
het tekort afgerekend volgens de regels over ongerechtvaardigde verrijking (art. 6:212). -/
@[artikel "6:74" 1, artikel "6:78" 1, artikel "6:84"]
def art6_78_vergoeding (toegerekend : Bool) (schade voordeel : Nat) (ookAndersGeleden : Nat := 0)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Nat :=
  if toegerekend then schade - ookAndersGeleden
  else art6_212_vergoeding schade voordeel redelijkMaximum verminderingen

/-- **Overmacht mag niets opleveren.** Kreeg de verkoper € 800 van zijn verzekeraar voor de verbrande fiets, dan komt dat tot de schade van € 500 bij de koper; zonder voordeel krijgt die niets. -/
theorem art6_78_verzekering (s v : Nat) : art6_78_vergoeding false 50000 80000 = 50000 ∧ art6_78_vergoeding false s 0 = 0 ∧ art6_78_vergoeding false s v ≤ art6_78_vergoeding true s v := by
  refine ⟨by decide, by simp [art6_78_vergoeding, art6_212_vergoeding], ?_⟩
  simpa [art6_78_vergoeding, art6_212_vergoeding] using (Nat.min_le_left s v)

/-- Art. 6:78 lid 2: de schuldenaar kan de vergoeding uit lid 1 voldoen door de vordering
op een derde waaruit het voordeel bestaat over te dragen. Daarvoor moet die overdracht
geldig zijn volgens Boek 3. -/
@[artikel "6:78" 2]
def art6_78_voldaanDoorOverdracht (toegerekend : Bool) (schade voordeel : Nat)
    (overdrachtVoordeel : Overdracht) (redelijkMaximum : Option Nat := none)
    (verminderingen : List VerminderingVerrijking := []) : Bool :=
  match overdrachtVoordeel.goed with
  | .vordering _ =>
    !toegerekend &&
      decide (0 < art6_78_vergoeding false schade voordeel (redelijkMaximum := redelijkMaximum) (verminderingen := verminderingen)) &&
      overdrachtVoordeel.geldig
  | _ => false

/-- Alleen de geldige overdracht van de vordering kan bevrijden. Een akte voor een cessie
die mededeling vereist, volstaat zolang geen mededeling is gedaan nog niet. Ook voor één cent kan het; de overdracht van een
fiets is geen overdracht van een vordering, hoe geldig zij ook is. -/
theorem art6_78_lid2_cessie :
    let cessie : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling }
    art6_78_voldaanDoorOverdracht false 500 800 cessie = true ∧
    art6_78_voldaanDoorOverdracht false 500 800 { cessie with levering := .akte } = false ∧
    art6_78_voldaanDoorOverdracht true 500 800 cessie = false ∧
    art6_78_voldaanDoorOverdracht false 500 800 cessie (some 0) = false ∧
    art6_78_voldaanDoorOverdracht false 1 1 cessie = true ∧ art6_78_voldaanDoorOverdracht false 500 0 cessie = false ∧
    let fiets : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }
    fiets.geldig = true ∧ art6_78_voldaanDoorOverdracht false 500 800 fiets = false := by decide

/-- Art. 6:79: kan de schuldenaar buiten zijn schuld niet nakomen, dan mag de schuldeiser het zich toch verschaffen als hij dat kan, door executie of verrekening. -/
@[artikel "6:79"]
def art6_79_magZichVerschaffen (o : Oorzaak) (verhinderd kanZelf : Bool) : Bool := !o.toerekenbaar && verhinderd && kanZelf

/-- **Overmacht van de schuldenaar houdt verrekening niet tegen.** Kan hij door een bankstoring niet betalen, dan is hij geen schadevergoeding verschuldigd, maar mag de schuldeiser wel verrekenen (art. 6:127) als hij daartoe bevoegd is. -/
theorem art6_79_verrekenen (t : Tekortkoming) (v : Tegenvordering) (d : Dag) (h : t.oorzaak.toerekenbaar = false) (ho : t.onmogelijk = none) :
    t.schadeplichtig d = false ∧ art6_79_magZichVerschaffen t.oorzaak true v.magVerrekenen = v.magVerrekenen := by
  simp [t.art6_74_overmacht d h ho, art6_79_magZichVerschaffen, h]

/-! ## Weigeren en omzetten (art. 6:86 en 6:87) -/

/-- Art. 6:86: de schuldeiser mag een te late prestatie weigeren zolang schade en kosten niet ook worden aangeboden. -/
@[artikel "6:86"]
def Tekortkoming.magWeigeren (t : Tekortkoming) (d : Dag) (schadeEnKostenAangeboden : Bool) : Bool := t.inVerzuim d && !schadeEnKostenAangeboden

/-- **Wie te laat komt met de levering én de schade, kan niet worden geweigerd**; met alleen de levering wel, vanaf de dag na de termijn. -/
theorem art6_86_alles (t : Tekortkoming) (d : Dag) : t.magWeigeren d true = false ∧ t.magWeigeren d false = t.inVerzuim d := by simp [Tekortkoming.magWeigeren]

/-- Art. 6:87: de verbintenis wordt omgezet in vervangende schadevergoeding na een schriftelijke mededeling tijdens verzuim, tenzij de tekortkoming daarvoor te klein is. -/
@[artikel "6:87" 1, artikel "6:87" 2]
def Tekortkoming.omgezet (t : Tekortkoming) (mededeling : Verklaringsvorm) (bezorging : Bezorging) (ondergeschikt : Bool) (d : Dag) : Bool :=
  bezorging.werktOp.any fun m => decide (m ≤ d) && (t.inVerzuim m || (t.oorzaak.toerekenbaar && t.vervroegd m && !t.isOnmogelijk m)) && mededeling.voldoet true && !ondergeschikt

/-- **Een omzettingsbrief die te vroeg komt, werkt niet**: is er nog geen verzuim, dan kan de schuldenaar gewoon nakomen. Vóór het verzuim mag een prestatie ook niet worden geweigerd. -/
theorem art6_87_teVroeg (t : Tekortkoming) (v : Verklaringsvorm) (m d : Dag) (o a : Bool) (h : t.inVerzuim m = false) (hv : t.vervroeging = none) :
    t.omgezet v ⟨some m, m, false, none⟩ o d = false ∧ t.magWeigeren m a = false := by
  simp [Tekortkoming.omgezet, Tekortkoming.magWeigeren, Bezorging.werktOp, h, Tekortkoming.vervroegd, hv]

/-- **Omzetten kan vanaf de dag waarop de brief aankomt, alleen schriftelijk, niet voor een kleinigheid** en niet als nakomen al blijvend onmogelijk is (art. 6:87). Is het tekort vooraf al duidelijk (art. 6:80), dan kan het ook vóór de leverdatum. -/
theorem art6_87_eisen : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }; let brief : Bezorging := ⟨some 12, 12, false, none⟩
    [11, 12, 13].map (t.omgezet .schriftelijk brief false) = [false, true, true] ∧ t.omgezet .mondeling brief false 12 = false ∧ t.omgezet .schriftelijk brief true 12 = false ∧
    ({ t with onmogelijk := some { sinds := 12 } } : Tekortkoming).omgezet .schriftelijk brief false 12 = false ∧
    ({ t with opeisbaar := 50, gronden := [], vervroeging := some (.vaststaand 12) } : Tekortkoming).omgezet .schriftelijk brief false 12 = true ∧
    ({ t with opeisbaar := 50, gronden := [], vervroeging := some (.vaststaand 13) } : Tekortkoming).omgezet .schriftelijk brief false 13 = false := by decide

/-- Art. 6:87 lid 1: heeft de schuldeiser op dag `d` een vordering tot schadevergoeding, als hij een omzettingsbrief stuurde? Vanaf de omzetting is de verbintenis er een "tot vervangende schadevergoeding". Of de oude prestatie daarna nog onmogelijk wordt of de schuldeiser in verzuim raakt, doet er dan niet meer toe.
Werkte de brief niet, dan geldt `heeftSchadevordering`. De boete (art. 6:93) en de borgtocht (art. 7:854) rekenen nog zonder brief. -/
@[artikel "6:87" 1, artikel "6:74" 1]
def Tekortkoming.heeftSchadevorderingNaMededeling (t : Tekortkoming) (mededeling : Verklaringsvorm) (bezorging : Bezorging) (ondergeschikt : Bool) (d : Dag) : Bool :=
  t.omgezet mededeling bezorging ondergeschikt d || t.heeftSchadevordering d

/-- **Na een omzettingsbrief is de schuldenaar niet meer vrij als de zaak door overmacht verloren gaat** (art. 6:87 lid 1). Hij weigerde op dag 5, de leverdag was dag 10 en de zaak verging op dag 8. Kwam de brief op dag 6, dan blijft hij schadevergoeding schuldig; kwam zij op dag 8 of was zij mondeling, dan niet. -/
theorem art6_87_verlorenNaOmzetting : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.mededeling 5], vervroeging := some (.mededeling 5), onmogelijk := some { sinds := 8 } }
    let vordering (vorm : Verklaringsvorm) (brief : Dag) := t.heeftSchadevorderingNaMededeling vorm ⟨some brief, brief, false, none⟩ false
    [4, 5, 7, 8, 20].map (vordering .schriftelijk 6) = [false, true, true, true, true] ∧ [7, 8, 20].map (vordering .schriftelijk 8) = [true, false, false] ∧ [7, 8, 20].map (vordering .mondeling 6) = [true, false, false] := by decide

/-- **Omzetten kan alleen als er schadevergoeding is verschuldigd**: op de dag van de mededeling is de schuldenaar schadeplichtig (art. 6:74). Voor de dagen erna, zie `Tekortkoming.heeftSchadevorderingNaMededeling`. -/
theorem art6_87_schadeplichtig (t : Tekortkoming) (v : Verklaringsvorm) (m d : Dag) (o : Bool) (h : t.omgezet v ⟨some m, m, false, none⟩ o d = true) : t.schadeplichtig m = true := by
  have hf (hi : t.isOnmogelijk m = false) : t.onmogelijk.filter (·.sinds ≤ m) = none := by
    unfold Tekortkoming.isOnmogelijk at hi
    cases hh : t.onmogelijk with
    | none => rfl
    | some o => simp_all [Option.filter]
  simp only [Tekortkoming.omgezet, Bezorging.werktOp, Bool.false_eq_true, ite_false, Option.any_none, Option.any_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, h⟩, _⟩, _⟩ := h
  cases h with
  | inl h =>
    have hi : t.isOnmogelijk m = false := by simp only [Tekortkoming.inVerzuim, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    simp [Tekortkoming.schadeplichtig, hf hi, h]
  | inr h => simp [Tekortkoming.schadeplichtig, hf h.2, h.1.1, h.1.2]

/-! ## Kiezen en klagen (art. 6:88 en 6:89) -/

/-- Wat een schuldeiser kan vragen als de schuldenaar tekortschiet. -/
@[artikel "6:88" 1]
inductive Middel where
  | nakoming | schadevergoeding | ontbinding
  deriving DecidableEq, Repr

/-- Art. 6:88 lid 1: houdt de schuldeiser op dag `d` zijn keuze? De straf treft alleen wie een "redelijke termijn" kreeg en haar liet verlopen: bij een te korte termijn hoeft hij niet te kiezen, en tot en met `uiterlijk` kan hij het nog. -/
@[artikel "6:88" 1]
def art6_88_keuzeBehouden (termijnRedelijk : Bool) (uiterlijk : Dag) (gekozenOp : Option Dag) (d : Dag) : Bool :=
  !termijnRedelijk || decide (d ≤ uiterlijk) || gekozenOp.any (· ≤ uiterlijk)

/-- Art. 6:88 lid 1: welke middelen overblijven als de schuldenaar een redelijke termijn stelde om te kiezen. `opTijdGekozen`: volgens `art6_88_keuzeBehouden`. Zwijgt de schuldeiser, dan alleen schadevergoeding, bij een geldschuld ook het geld zelf, en ontbinding alleen als de schuldenaar
zich op overmacht beroept. -/
@[artikel "6:88" 1]
def art6_88_beschikbaar (opTijdGekozen geldschuld beroeptOpOvermacht : Bool) : Middel → Bool
  | .schadevergoeding => true
  | .nakoming => opTijdGekozen || geldschuld
  | .ontbinding => opTijdGekozen || beroeptOpOvermacht

/-- **Wie niet kiest, raakt nakoming en ontbinding kwijt, maar nooit alles.** -/
theorem art6_88_zwijgen (m : Middel) : art6_88_beschikbaar false false false m = true ↔ m = .schadevergoeding := by cases m <;> decide

/-- **"U heeft een uur om te kiezen" kost de schuldeiser niets**: alleen na een redelijke termijn verliest wie zweeg zijn recht om te ontbinden. Kiezen kan tot en met de laatste dag. -/
theorem art6_88_redelijkeTermijn (u : Dag) : let kan (redelijk : Bool) (gekozen : Option Dag) (d : Dag) := art6_88_beschikbaar (art6_88_keuzeBehouden redelijk u gekozen d) false false .ontbinding
    kan false none (u + 1) = true ∧ kan true none u = true ∧ kan true none (u + 1) = false ∧ kan true (some u) (u + 1) = true ∧ kan true (some (u + 1)) (u + 1) = false := by
  simp [art6_88_beschikbaar, art6_88_keuzeBehouden]

/-- Art. 6:88 lid 2: "Heeft de schuldeiser nakoming verlangd, doch wordt daaraan niet binnen een redelijke termijn voldaan, dan kan hij al zijn rechten wederom doen gelden". Dat helpt alleen wie nog nakoming kon verlangen
(`vorigeKeuze`: hij koos op tijd of hoefde niet te kiezen): wie de keuzetermijn liet verlopen, kan dat volgens lid 1 alleen bij een geldschuld. Tot `laatsteNakoming` kan hij niet ontbinden ("wederom"). `nagekomenOp`: de dag van nakoming;
na de termijn is te laat, maar vragen om nakoming kan daarna niet meer. Stelt de schuldenaar daarna opnieuw een keuzetermijn, dan geldt lid 1 opnieuw; `nieuweKeuze` pas als ook die termijn om is. -/
@[artikel "6:88" 2]
def art6_88_lid2_beschikbaar (nakomingGevraagd : Bool) (laatsteNakoming vandaag : Dag)
    (nagekomenOp : Option Dag) (vorigeKeuze geldschuld beroeptOpOvermacht : Bool)
    (nieuweKeuze : Option Bool) (middel : Middel) : Bool :=
  if middel == .nakoming && nagekomenOp.any (· ≤ vandaag) then false
  else if nakomingGevraagd && art6_88_beschikbaar vorigeKeuze geldschuld beroeptOpOvermacht .nakoming then
    if decide (laatsteNakoming < vandaag) && !nagekomenOp.any (· ≤ laatsteNakoming) then
      nieuweKeuze.all fun gekozen => art6_88_beschikbaar gekozen geldschuld beroeptOpOvermacht middel
    else middel != .ontbinding
  else art6_88_beschikbaar vorigeKeuze geldschuld beroeptOpOvermacht middel

/-- **Wie nakoming koos en haar niet kreeg, mag alsnog ontbinden**, ook als de schuldenaar na de termijn toch nog komt, maar niet zolang de termijn loopt of als er op tijd is nagekomen. Na een tweede onbeantwoorde
keuzetermijn verliest hij die mogelijkheid, als de schuldenaar geen overmacht inroept. -/
theorem art6_88_lid2_opnieuwKiezen (uiterste : Dag) :
    let kan (dag : Dag) (nagekomen : Option Dag) (nieuw : Option Bool) := art6_88_lid2_beschikbaar true uiterste dag nagekomen true false false nieuw .ontbinding
    kan uiterste none none = false ∧ kan (uiterste + 1) none none = true ∧ kan (uiterste + 1) (some (uiterste + 1)) none = true ∧
    kan (uiterste + 1) none (some false) = false ∧ kan (uiterste + 1) (some uiterste) none = false ∧
    (∀ m, art6_88_lid2_beschikbaar true uiterste (uiterste + 1) (some uiterste) true false false none m = (m == .schadevergoeding)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;> (try cases m) <;> simp [art6_88_lid2_beschikbaar, art6_88_beschikbaar]

/-- **Vanaf de dag waarop alsnog is nagekomen, valt er geen nakoming meer te vragen**, ook niet op die dag zelf; de dag ervoor nog wel. -/
theorem art6_88_lid2_nagekomen (uiterste dag : Dag) (h : uiterste < dag) : let kan (nagekomen : Dag) := art6_88_lid2_beschikbaar true uiterste dag (some nagekomen) true false false none .nakoming
    kan dag = false ∧ kan (dag + 1) = true := by
  have : ¬ dag + 1 ≤ uiterste := by unfold Dag at *; omega
  simp [art6_88_lid2_beschikbaar, art6_88_beschikbaar, h, this]

/-- **Wie de keuzetermijn liet verlopen, krijgt zijn rechten niet terug door alsnog om nakoming te vragen**: dat recht had hij al verloren. Bij een geldschuld hield hij het wel, en dan helpt lid 2. -/
theorem art6_88_lid2_zwijger (uiterste dag : Dag) (n : Option Dag) (h : uiterste < dag) (m : Middel) :
    art6_88_lid2_beschikbaar true uiterste dag n false false false none m = (m == .schadevergoeding) ∧ art6_88_lid2_beschikbaar true uiterste dag none false true false none m = true := by
  cases m <;> simp [art6_88_lid2_beschikbaar, art6_88_beschikbaar, h]

/-- **Wie zwijgt, houdt schadevergoeding over; ontbinden kan alleen nog als de schuldenaar zich op overmacht beroept, nakoming vragen alleen bij een geldschuld** (lid 1 onder a en b). -/
theorem art6_88_lid1_straf (g o : Bool) : art6_88_beschikbaar false g o .ontbinding = o ∧ art6_88_beschikbaar false g o .nakoming = g ∧ art6_88_beschikbaar false g o .schadevergoeding = true ∧ ∀ m, art6_88_beschikbaar true g o m = true := by
  refine ⟨rfl, rfl, rfl, fun m => ?_⟩
  cases m <;> rfl

/-- Art. 6:89: de klachtplicht. Een beroep op een gebrek kan alleen na protest binnen bekwame tijd nadat de schuldeiser het ontdekte of had moeten ontdekken. Hoe lang dat is (`bekwameDagen`), hangt van het geval af. -/
@[artikel "6:89"]
def art6_89_opTijdGeklaagd (ontdekt : Option Dag) (hadMoetenOntdekken : Dag) (bekwameDagen : Nat) (protest : Option Dag) : Bool :=
  protest.any (· ≤ ontdekt.elim hadMoetenOntdekken (min hadMoetenOntdekken) + bekwameDagen)

/-- **Niet kijken helpt niet, en eerder ontdekken geeft geen extra tijd.** Wie nooit protesteert, heeft geen beroep op het gebrek. -/
theorem art6_89_nietGekeken (o : Dag) (e : Option Dag) (h n : Dag) : art6_89_opTijdGeklaagd e h n none = false ∧
    (art6_89_opTijdGeklaagd (some o) h n (some (h + n + 1)) = false) ∧ art6_89_opTijdGeklaagd none h n (some (h + n)) = true := by
  refine ⟨rfl, ?_, by simp [art6_89_opTijdGeklaagd]⟩
  simp only [art6_89_opTijdGeklaagd, Option.any_some, Option.elim_some]
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.min_le_left _ _) n)))

/-- Een gebrek in een prestatie die wel is verricht, met de schade in centen en wat voor de klachtplicht telt. -/
@[artikel "6:74" 1, artikel "6:89"]
structure Prestatiegebrek where
  /-- De dag waarop de gebrekkige prestatie werd verricht; eerder is er geen tekortkoming. -/
  geleverd : Dag
  /-- Schade die ook een alsnog behoorlijke prestatie niet wegneemt, zoals waterschade door een lekkende leiding. -/
  blijvendeSchade : Nat := 0
  /-- Schade die verdwijnt als alsnog behoorlijk wordt nagekomen, zoals de kosten om de leiding te vervangen. -/
  herstelbareSchade : Nat := 0
  ontdekt : Option Dag := none
  hadMoetenOntdekken : Dag
  bekwameDagen : Nat
  protest : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 6:89: kan de schuldeiser op dag `d` nog een beroep op het gebrek doen? Er moet gebrekkig zijn geleverd, en hij protesteerde op tijd of kan dat op dag `d` nog. -/
@[artikel "6:89"]
def Prestatiegebrek.inTeRoepen (g : Prestatiegebrek) (d : Dag) : Bool :=
  let geklaagd := art6_89_opTijdGeklaagd g.ontdekt g.hadMoetenOntdekken g.bekwameDagen
  decide (g.geleverd ≤ d) && (geklaagd (some d) || geklaagd (g.protest.filter (· ≤ d)))

/-- Art. 6:74 lid 1: "Iedere tekortkoming", dus ook een gebrekkige prestatie. Lid 2 vraagt alleen verzuim "voor zover nakoming niet reeds blijvend onmogelijk is". Leeskeuze: voor schade die herstel niet meer wegneemt, is nakoming in die zin onmogelijk, zodat daarvoor geen verzuim nodig is;
voor de rest wel. `t` gaat over de behoorlijke nakoming: `nagekomen` is de dag waarop het gebrek is verholpen. Vóór `geleverd` is er niets verschuldigd. Zonder tijdig protest krijgt de schuldeiser niets (art. 6:89), maar zolang hij op dag `d` nog op tijd kan protesteren, is zijn recht niet verloren. De schade is wat er op dag `d` is. -/
@[artikel "6:74" 1, artikel "6:74" 2, artikel "6:89"]
def Tekortkoming.gebrekSchade (t : Tekortkoming) (g : Prestatiegebrek) (d : Dag) : Nat :=
  if g.inTeRoepen d then
    (if t.oorzaak.toerekenbaar then g.blijvendeSchade else 0) + (if t.schadeplichtig d then g.herstelbareSchade else 0)
  else 0

/-- Art. 6:74, 6:85 en 6:89: heeft de schuldeiser op dag `d` een vordering tot schadevergoeding als de prestatie gebrekkig kan zijn geweest? `none`: er is geen gebrek, zie `heeftSchadevordering`. Bij een gebrek staan twee gronden naast elkaar. De eerste is dat de levering zelf te laat kwam; daarvoor
telt `geleverd` als de dag van nakoming en hoeft hij niet te klagen. De tweede is het gebrek: de schade daardoor (`gebrekSchade`), of verzuim met een behoorlijke prestatie, ook als het gebrek later is verholpen. Die grond vervalt zonder tijdig protest (`Prestatiegebrek.inTeRoepen`). -/
@[artikel "6:74" 1, artikel "6:85", artikel "6:89"]
def Tekortkoming.heeftSchadevorderingBij (t : Tekortkoming) (gebrek : Option Prestatiegebrek) (d : Dag) : Bool :=
  match gebrek with
  | none => t.heeftSchadevordering d
  | some g => ({ t with nagekomen := some g.geleverd } : Tekortkoming).heeftSchadevordering d || (g.inTeRoepen d && (t.heeftSchadevordering d || decide (0 < t.gebrekSchade g d)))

/-- **Wie niet op tijd klaagt, verliest zijn vordering wegens het gebrek, maar niet die wegens te late levering** (art. 6:89). De termijn liep tot en met dag 10 en klagen kon tot en met dag 25. Klaagde hij wel, dan houdt hij zijn vordering ook als het gebrek op dag 15 is verholpen. -/
theorem art6_89_zwijger : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }
    let lek (geleverd : Dag) (protest : Option Dag) : Prestatiegebrek := { geleverd, herstelbareSchade := 200, hadMoetenOntdekken := 11, bekwameDagen := 14, protest }
    [10, 11, 25, 26].map (t.heeftSchadevorderingBij (some (lek 10 none))) = [false, true, true, false] ∧ t.heeftSchadevorderingBij (some (lek 10 (some 12))) 26 = true ∧ t.heeftSchadevorderingBij (some (lek 11 none)) 26 = true ∧
    ({ t with nagekomen := some 15 } : Tekortkoming).heeftSchadevorderingBij (some (lek 10 (some 12))) 26 = true ∧ ({ t with nagekomen := some 15 } : Tekortkoming).heeftSchadevorderingBij (some (lek 10 none)) 26 = false ∧
    [9, 10, 26].map (({ t with gronden := [] } : Tekortkoming).heeftSchadevorderingBij (some { lek 10 (some 12) with blijvendeSchade := 1 })) = [false, true, true] := by decide

/-- **De natte vloer moet de loodgieter meteen vergoeden, de nieuwe leiding pas als hij in verzuim is** (art. 6:74 lid 2). Bij overmacht, of als de klant te laat klaagt, betaalt hij niets; repareert hij op tijd, dan alleen de vloer.
Het werk was op dag 10 klaar; ervoor is er niets verschuldigd. De klant kan tot en met dag 25 klagen. -/
theorem art6_74_gebrek : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 12, 12, false, none⟩ 20 true)] }
    let lek : Prestatiegebrek := { geleverd := 10, blijvendeSchade := 700, herstelbareSchade := 200, hadMoetenOntdekken := 11, bekwameDagen := 14, protest := some 12 }
    [5, 9, 10, 20, 21, 30].map (t.gebrekSchade lek) = [0, 0, 700, 700, 900, 900] ∧ ({ t with nagekomen := some 18 } : Tekortkoming).gebrekSchade lek 21 = 700 ∧
    ({ t with oorzaak := {} } : Tekortkoming).gebrekSchade lek 21 = 0 ∧ [25, 26, 30].map (t.gebrekSchade { lek with protest := some 26 }) = [900, 0, 0] ∧ [25, 26].map (t.gebrekSchade { lek with protest := none }) = [900, 0] ∧
    t.gebrekSchade { lek with protest := some 25 } 26 = 900 := by decide

/-- Art. 6:90 lid 1: bij verhindering de zaak af te leveren mag de schuldenaar haar
geschikt verkopen als zij snel verloren gaat of achteruitgaat, of bewaring in redelijkheid
niet meer te vergen is. Dan is hij daartoe verplicht als de belangen van de schuldeiser
dat onmiskenbaar eisen of de schuldeiser de verkoop verlangt. -/
@[artikel "6:90" 1]
def art6_90_verkoop (afleveringVerhinderd snelAchteruit verdereBewaringOnvergbaar
    belangVereist schuldeiserVerlangt : Bool) : Bool × Bool :=
  let bevoegd := afleveringVerhinderd && (snelAchteruit || verdereBewaringOnvergbaar)
  (bevoegd, bevoegd && (belangVereist || schuldeiserVerlangt))

/-- Art. 6:90 lid 2: bij een verkoop overeenkomstig lid 1 neemt de netto-opbrengst de
plaats van de zaak in. De tweede uitkomst: de vordering tot schadevergoeding wegens tekortkomingen, ook die over een
vertraging die al voorbij is, blijft bestaan ("onverminderd"). Ook het recht om te ontbinden verandert door de verkoop niet:
`Tekortkoming.magOntbinden` vraagt er niet naar. -/
@[artikel "6:90" 2]
def Tekortkoming.gevolgNoodverkoop (t : Tekortkoming) (d : Dag) (verkoopBevoegd : Bool)
    (opbrengst kosten : Nat) : Option Nat × Bool :=
  (if verkoopBevoegd then some (opbrengst - kosten) else none, t.heeftSchadevordering d)

/-- Het verzoek van de schuldeiser verplicht tot verkoop als bewaring onredelijk is.
Alleen de netto-opbrengst vervangt de zaak, zonder verlies van schadevergoeding: was de verkoper vier dagen te laat voordat
de koper zelf in verzuim raakte, dan houdt de koper na de verkoop zijn vordering over die dagen. -/
theorem art6_90_netto (t : Tekortkoming) (d : Dag) :
    let verkoop := art6_90_verkoop true false true false true
    (art6_90_verkoop true false false false true).2 = false ∧ verkoop.2 = true ∧
    t.gevolgNoodverkoop d verkoop.1 1200 250 = (some 950, t.heeftSchadevordering d) ∧
    let teLaat : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10], schuldeiser := some { grond := .verhindering true true, van := 15 } }
    teLaat.schadeplichtig 16 = false ∧ teLaat.gevolgNoodverkoop 16 verkoop.1 1200 250 = (some 950, true) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  simp [art6_90_verkoop, Tekortkoming.gevolgNoodverkoop]

end Wetgeving.BurgerlijkWetboek
