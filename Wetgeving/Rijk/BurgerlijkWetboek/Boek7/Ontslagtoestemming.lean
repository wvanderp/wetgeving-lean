import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.Slotbepalingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OpzeggingMetInstemming
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Samenstelling

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: toestemming om op te zeggen (art. 7:671a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wil de werkgever opzeggen omdat arbeidsplaatsen vervallen of omdat de werknemer langdurig ziek is, dan vraagt hij eerst toestemming aan het UWV of aan een ontslagcommissie. `Toestemmingsbeslissing.draagt` zegt of een opzegging op die toestemming kan steunen;
`Werkgeversopzegging.metToestemming` vult daarmee art. 7:671 lid 1 onder a in.

**Lezingen.**
1. *De commissie (lid 2).* Zij komt alleen in de plaats van het UWV als zij onafhankelijk en onpartijdig is, over alle vier de onderwerpen regels zijn gesteld, en een cao is gesloten met ten minste één vereniging die aan lid 3 voldoet. Anders blijft het UWV bevoegd. Andere lezing: een gebrek in de regels tast de aanwijzing niet aan.
2. *Twee jaar rechtsbevoegd (lid 3).* Geteld op de dag waarop de cao is gesloten. De dagen waarop zij of een voorganger volledig rechtsbevoegd was, tellen samen; een dag waarop twee voorgangers dat waren, telt één keer.
   De twee jaar worden geteld zoals de jaren van art. 7:672 lid 2 (`heeftGeduurd`): wie op 29 februari 2024 begon, heeft ze op 1 maart 2026. Andere lezing: al op 28 februari, zoals `Werknemersvereniging.erkend` bij art. 9 van de Wet op de ondernemingsraden telt.
3. *Wat de instantie toetst.* Lid 1 en 2 gaan over toestemming "op grond van artikel 669, lid 3", dus aan dat artikel moet zijn voldaan op de dag van de beslissing. Lid 5 en 11 komen daarbij.
4. *Wie eerst weg moet (lid 5).* Wie onder a tot en met d valt: de onderdelen gelden naast elkaar. Een ingeleende kracht heeft geen arbeidsrelatie met de werkgever en valt alleen onder c. Een zelfstandige valt onder a.
5. *Vier weken geldig (lid 6).* Van de dag van de dagtekening tot en met de dag vier weken later, ook als dat geen werkdag is: art. 7A:2031 lid 1 sluit de Algemene termijnenwet uit voor titel 10.
6. *Schriftelijk opzeggen (lid 6).* Een mondelinge opzegging die alleen op de toestemming steunt, is nietig (art. 3:39). Was de toestemming niet nodig, bijvoorbeeld omdat de werknemer schriftelijk instemde, dan geldt deze eis niet. Ontbreekt alleen de reden, dan is lid 6 geschonden maar noemt de wet geen gevolg.
7. *Opzegverboden (lid 11).* Of een verbod geldt, volgt uit art. 7:670 en 7:670a op de dag van de dagtekening. Bij ziekte telt de dag waarop het verzoek is ontvangen, ook als het nog niet volledig was: art. 7:670 lid 1 vraagt niet naar een volledig verzoek, lid 4 van dit artikel en art. 7:672 lid 6 wel.
8. *Binnen vier weken na de dagtekening (lid 11).* Dezelfde vier weken als in lid 6, zodat de werkgever de toestemming nog kan gebruiken.
9. *Een opzegging om vakbondswerk, verlof of iets anders uit art. 7:670 lid 5 tot en met 9* staat niet in lid 11. De toestemming kan dan worden verleend, maar de opzegging blijft verboden.

**Invoer.** Wat partijen redelijkerwijs van de duur van een opzegverbod mogen verwachten. Welke arbeidsrelaties de Minister uitzondert en wie mede als werkgever geldt (lid 7): de Ontslagregeling staat niet in Lean, net als de regels over de procedure (lid 8 en 10).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)
open WetOpDeOndernemingsraden (Werknemersvereniging)

/-! ## De vakbond (art. 7:671a lid 3) -/

/-- Een vereniging van werknemers die een collectieve arbeidsovereenkomst sluit. Art. 7:673b lid 2 stelt dezelfde eisen. -/
@[artikel "7:671a" 3, artikel "7:673b" 2]
structure Caovereniging where
  organisatie : Organisatie
  /-- Zij telt "in de onderneming of bedrijfstak werkzame personen onder hun leden". -/
  ledenWerkzaam : Bool := true
  /-- Zij heeft "krachtens hun statuten ten doel … de belangen van hun leden als werknemers te behartigen". -/
  behartigtBelangen : Bool := true
  /-- Zij is "als zodanig in de betrokken onderneming of bedrijfstak werkzaam". -/
  zelfWerkzaam : Bool := true
  /-- Sinds wanneer zij volledige rechtsbevoegdheid heeft. -/
  rechtsbevoegdSinds : Dag
  /-- Tweede zin: van elke vereniging waarvan zij volgens haar statuten de voortzetting is, de eerste en de laatste dag van volledige rechtsbevoegdheid. Op volgorde van de eerste dag. -/
  voorgangers : List (Dag × Dag) := []
  deriving DecidableEq, Repr

/-- Heeft iets dat begon op dag `vanaf`, op dag `op` zoveel jaar of langer geduurd? Die jaren moeten voor dag `op` om zijn. Voor de arbeidsovereenkomst van art. 7:672 lid 2 en de rechtsbevoegdheid van art. 7:671a lid 3. -/
@[artikel "7:672" 2, artikel "7:671a" 3, artikel "7:673b" 2]
def heeftGeduurd (vanaf op : Dag) (jaren : Nat) : Bool := decide (termijnEinde (vanaf - 1) jaren < op)

/-- Art. 7:671a lid 3: op hoeveel dagen vóór dag `op` had zij of een voorganger volledige rechtsbevoegdheid? -/
@[artikel "7:671a" 3, artikel "7:673b" 2]
def Caovereniging.rechtsbevoegdeDagen (v : Caovereniging) (op : Dag) : Nat :=
  let eerder := v.voorgangers.map fun (a, b) => (a, min op (b + 1))
  let alle := eerder.filter (·.1 < v.rechtsbevoegdSinds) ++ (v.rechtsbevoegdSinds, op) :: eerder.filter (v.rechtsbevoegdSinds ≤ ·.1)
  (alle.foldl (fun (som, tot) (a, b) => (som + (b - max a tot), max tot b)) (0, 0)).1

/-- Art. 7:671a lid 3 en 7:673b lid 2: voldoet deze vereniging op dag `op`? Volledige rechtsbevoegdheid heeft een vereniging met statuten in een notariële akte (art. 2:30 lid 1). -/
@[artikel "7:671a" 3, artikel "7:673b" 2]
def Caovereniging.voldoet (v : Caovereniging) (op : Dag) : Bool :=
  art2_26_vereniging v.organisatie && art2_30_volledigRechtsbevoegd v.organisatie && v.ledenWerkzaam && v.behartigtBelangen && v.zelfWerkzaam && heeftGeduurd (op - v.rechtsbevoegdeDagen op) op 2

/-- Een vakbond die op 1 januari 2024 bij de notaris is opgericht. -/
def voorbeeldBond : Caovereniging := { organisatie := { heeftLeden := true, meerzijdigOpgericht := true, notarieleAkte := true, statuten := some { naam := some "Bond", zetel := some "Utrecht", doel := some "belangen van werknemers" } }, rechtsbevoegdSinds := Datum.nr ⟨2024, 1, 1⟩ }

/-- **Een vakbond kan pas na twee jaar meetekenen voor een ontslagcommissie**, en moet aan alle andere eisen voldoen. Een bond zonder notariële akte telt nooit mee. -/
theorem art7_671a_lid3_eisen : let b := voorbeeldBond; let op := Datum.nr ⟨2026, 1, 1⟩
    b.voldoet op = true ∧ b.voldoet (op - 1) = false ∧ { b with ledenWerkzaam := false }.voldoet op = false ∧ { b with behartigtBelangen := false }.voldoet op = false ∧ { b with zelfWerkzaam := false }.voldoet op = false ∧
    { b with organisatie := { b.organisatie with notarieleAkte := false } }.voldoet op = false ∧ { b with organisatie := { b.organisatie with heeftLeden := false } }.voldoet op = false := by decide +kernel

/-- **De jaren van een voorganger tellen mee, een gat ertussen niet.** Twee bonden die samengaan, tellen hun gelijktijdige jaren één keer. Het maakt niet uit of de voorganger eerder of later begon dan de bond zelf. -/
theorem art7_671a_lid3_voortzetting : let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let b (l : List (Dag × Dag)) : Caovereniging := { voorbeeldBond with rechtsbevoegdSinds := d 2026 7 1, voorgangers := l }; let op := d 2027 1 1
    (b []).voldoet op = false ∧ (b [(d 2025 1 1, d 2026 6 30)]).voldoet op = true ∧ (b [(d 2025 1 2, d 2026 6 30)]).voldoet op = false ∧ (b [(d 2025 1 1, d 2026 6 29)]).voldoet op = false ∧
    (b [(d 2025 1 1, d 2025 9 30), (d 2025 10 1, d 2026 6 30)]).voldoet op = true ∧ (b [(d 2025 7 1, d 2026 6 30), (d 2025 7 1, d 2026 6 30)]).voldoet op = false ∧
    (b [(d 2025 1 1, d 2030 1 1)]).rechtsbevoegdeDagen op = 730 ∧ (b [(d 2026 8 1, d 2026 9 30)]).rechtsbevoegdeDagen op = 184 ∧ (b [(d 2026 7 1, d 2026 9 30)]).rechtsbevoegdeDagen op = 184 := by decide +kernel

/-- **Wie volgens de Wet op de ondernemingsraden een kandidatenlijst mag indienen, mag ook een cao met een ontslagcommissie sluiten**, en omgekeerd, zolang er geen voorganger is en er leden in het bedrijf werken. Beide wetten stellen dezelfde eisen. `hj`: de begindag komt twee jaar later terug; alleen bij 29 februari is dat niet zo (`art7_671a_lid3_schrikkeldag`). -/
theorem art7_671a_lid3_en_wor9 (o : Organisatie) (b w : Bool) (s op : Dag) (h : s ≤ op) (hj : termijnEinde (s - 1) 2 + 1 = jarenLater s 2) (l : List WetOpDeOndernemingsraden.Personeelslid) :
    ({ organisatie := o, behartigtBelangen := b, zelfWerkzaam := w, rechtsbevoegdSinds := s } : Caovereniging).voldoet op = (Werknemersvereniging.mk o b w s none l).erkend op := by
  have e : op - (op - s) = s := Nat.sub_sub_self h
  simp [Caovereniging.voldoet, Caovereniging.rechtsbevoegdeDagen, Werknemersvereniging.erkend, Werknemersvereniging.volledigRechtsbevoegd, heeftGeduurd, e, ← hj, Nat.succ_le_iff]

/-- **Een bond die op 29 februari 2024 bij de notaris was, kan vanaf 1 maart 2026 meetekenen**, net zoals een dienstverband van die dag dan pas twee jaar heeft geduurd. Bij de kandidatenlijst van de ondernemingsraad telt dit model een dag eerder. Op een gewone begindag is er geen verschil. -/
theorem art7_671a_lid3_schrikkeldag : let s := Datum.nr ⟨2024, 2, 29⟩; let b : Caovereniging := { voorbeeldBond with rechtsbevoegdSinds := s }; let feb := Datum.nr ⟨2026, 2, 28⟩
    b.voldoet feb = false ∧ b.voldoet (feb + 1) = true ∧ heeftGeduurd s feb 2 = false ∧ heeftGeduurd s (feb + 1) 2 = true ∧ (Werknemersvereniging.mk b.organisatie true true s none []).erkend feb = true ∧
    (let n := Datum.nr ⟨2024, 1, 1⟩; termijnEinde (n - 1) 2 + 1 = jarenLater n 2) := by decide +kernel

/-! ## Het UWV of de commissie (art. 7:671a lid 1 en 2) -/

/-- Aan wie de werkgever toestemming vraagt. -/
@[artikel "7:671a" 1, artikel "7:671a" 2]
inductive Toestemmingsinstantie where
  /-- Lid 1: het Uitvoeringsinstituut werknemersverzekeringen. -/
  | uwv
  /-- Lid 2. -/
  | commissie
  deriving DecidableEq, Repr

vereist WetStructuurUitvoeringsorganisatieWerkEnInkomen art "2" lid 1 voor Toestemmingsinstantie omdat "art. 7:671a lid 1: het Uitvoeringsinstituut werknemersverzekeringen"

/-- Een commissie die voor deze werkgever is aangewezen (art. 7:671a lid 2). -/
@[artikel "7:671a" 2, artikel "7:671a" 3]
structure Ontslagcommissie where
  /-- Waarin zij is aangewezen. -/
  bron : Afspraakbron := .cao
  /-- De dag waarop de cao is gesloten. -/
  gesloten : Dag
  /-- De verenigingen van werknemers die de cao sloten. -/
  verenigingen : List Caovereniging := []
  /-- "van de werkgever onafhankelijke en onpartijdige" -/
  onafhankelijk : Bool := true
  /-- Waarover die cao of regeling regels stelt. -/
  regels : List Commissieregel := [.hoorEnWederhoor, .vertrouwelijkheid, .reactietermijnen, .beslistermijn]
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 2 en 3: is zij aangewezen zoals de wet dat vraagt? De eisen van lid 3 gelden alleen voor een cao. -/
@[artikel "7:671a" 2, artikel "7:671a" 3]
def Ontslagcommissie.aangewezen (c : Ontslagcommissie) : Bool := collectieveBronnen.contains c.bron && c.onafhankelijk && Commissieregel.volledig c.regels && (c.bron != .cao || c.verenigingen.any (·.voldoet c.gesloten))

/-- Art. 7:671a lid 1 en 2: aan wie vraagt de werkgever toestemming voor een opzegging om deze grond? `none`: bij een andere grond dan a en b bestaat deze toestemming niet en gaat hij naar de rechter (art. 7:671b). -/
@[artikel "7:671a" 1, artikel "7:671a" 2]
def art7_671a_instantie (grond : RedelijkeOntslaggrond) (c : Option Ontslagcommissie) : Option Toestemmingsinstantie := match grond with
  | .a => some (if c.any (·.aangewezen) then .commissie else .uwv)
  | .b => some .uwv
  | _ => none

/-- Een commissie uit een cao die de voorbeeldbond op 1 januari 2026 sloot. -/
def voorbeeldCommissie : Ontslagcommissie := { gesloten := Datum.nr ⟨2026, 1, 1⟩, verenigingen := [voorbeeldBond] }

/-- **Bij een reorganisatie kan een cao het UWV vervangen door een eigen commissie, bij langdurige ziekte nooit.** Voor alle andere gronden geven zij geen van beide toestemming. -/
theorem art7_671a_lid1_lid2 (grond : RedelijkeOntslaggrond) (c : Option Ontslagcommissie) : art7_671a_instantie .a none = some .uwv ∧ art7_671a_instantie .a (some voorbeeldCommissie) = some .commissie ∧ art7_671a_instantie .b c = some .uwv ∧
    (art7_671a_instantie grond c = none ↔ grond ≠ .a ∧ grond ≠ .b) := by
  refine ⟨rfl, by decide +kernel, rfl, ?_⟩
  cases grond <;> simp [art7_671a_instantie]

/-- **Een commissie zonder regels over hoor en wederhoor, of een die niet onafhankelijk is, telt niet.** Ook de andere drie onderwerpen moeten zijn geregeld. Eén geschikte bond is genoeg, en een regeling van een bestuursorgaan heeft geen bond nodig. In het contract zelf kan geen commissie worden aangewezen. -/
theorem art7_671a_lid2_eisen (r : Commissieregel) : let c := voorbeeldCommissie; let jong : Caovereniging := { voorbeeldBond with rechtsbevoegdSinds := Datum.nr ⟨2024, 1, 2⟩ }
    c.aangewezen = true ∧ { c with onafhankelijk := false }.aangewezen = false ∧ { c with regels := c.regels.filter (· != r) }.aangewezen = false ∧ { c with verenigingen := [jong] }.aangewezen = false ∧ { c with verenigingen := [] }.aangewezen = false ∧
    { c with verenigingen := [jong, voorbeeldBond] }.aangewezen = true ∧ { c with bron := .bestuursorgaan, verenigingen := [] }.aangewezen = true ∧ { c with bron := .schriftelijk }.aangewezen = false := by
  cases r <;> decide +kernel

/-- **Waar de cao een eigen volgorde van ontslag mag bepalen, oordeelt ook de commissie, en andersom.** Art. 7:669 lid 6 vraagt dezelfde commissie. -/
theorem art7_671a_lid2_en_7_669 (c : Ontslagcommissie) : art7_669_lid6_volgorde .a (some c.bron) c.aangewezen = some .eigen ↔ art7_671a_instantie .a (some c) = some .commissie := by
  cases h : c.aangewezen
  · simp [art7_669_lid6_volgorde, art7_671a_instantie, h]
  · have : c.bron ∈ collectieveBronnen := by simp only [Ontslagcommissie.aangewezen, Bool.and_eq_true] at h; simpa using h.1.1.1
    simp [art7_669_lid6_volgorde, art7_671a_instantie, h, this]

/-! ## Wie eerst weg moet (art. 7:671a lid 5 en 7) -/

/-- Op welke basis iemand op een arbeidsplaats werkt die vervalt (art. 7:671a lid 5). -/
@[artikel "7:671a" 5]
inductive Plaatsband where
  /-- Met een arbeidsovereenkomst. `aow`: hij heeft de AOW-leeftijd bereikt. -/
  | arbeidsovereenkomst (onbepaaldeTijd omvangVastgelegd aow : Bool)
  /-- Een andere arbeidsrelatie met de werkgever, zoals een opdracht. -/
  | andereArbeidsrelatie
  /-- "ingeleende personen" -/
  | ingeleend
  deriving DecidableEq, Repr

/-- De onderdelen van art. 7:671a lid 5. -/
@[artikel "7:671a" 5]
inductive Afvloeigroep where
  /-- a: "niet op grond van een arbeidsovereenkomst voor onbepaalde tijd". -/
  | a
  /-- b: een arbeidsovereenkomst "waarin de omvang van de arbeid niet is vastgelegd". -/
  | b
  /-- c: "ingeleende personen". -/
  | c
  /-- d: een arbeidsovereenkomst en de AOW-leeftijd bereikt. -/
  | d
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 5: valt iemand met deze band in de groep? -/
@[artikel "7:671a" 5]
def Plaatsband.valtOnder : Plaatsband → Afvloeigroep → Bool
  | .arbeidsovereenkomst onbepaald _ _, .a => !onbepaald
  | .andereArbeidsrelatie, .a => true
  | .arbeidsovereenkomst _ vastgelegd _, .b => !vastgelegd
  | .ingeleend, .c => true
  | .arbeidsovereenkomst _ _ aow, .d => aow
  | _, _ => false

/-- Voor wie iemand op de arbeidsplaats werkt (art. 7:671a lid 5 en 7). -/
@[artikel "7:671a" 5, artikel "7:671a" 7]
inductive Plaatswerkgever where
  | werkgever
  /-- Een ander. `medeWerkgever`: de Minister bepaalde dat die "mede onder de werkgever … wordt verstaan". -/
  | ander (medeWerkgever : Bool)
  deriving DecidableEq, Repr

/-- Iemand anders die werkt op de arbeidsplaatsen die vervallen. -/
@[artikel "7:671a" 5, artikel "7:671a" 7]
structure Plaatsbezetter where
  band : Plaatsband
  voor : Plaatswerkgever := .werkgever
  /-- Lid 7: de Minister heeft deze arbeidsrelatie of overeenkomst aangewezen als een "waarop lid 5 niet van toepassing is". -/
  uitgezonderd : Bool := false
  /-- De werkgever heeft de relatie of de overeenkomst "beëindigd". -/
  beeindigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 5 en 7: had de werkgever eerst afscheid van deze persoon moeten nemen? -/
@[artikel "7:671a" 5, artikel "7:671a" 7]
def Plaatsbezetter.gaatVoor (p : Plaatsbezetter) : Bool := !p.beeindigd && !p.uitgezonderd && p.voor != .ander false && [Afvloeigroep.a, .b, .c, .d].any p.band.valtOnder

/-- Art. 7:671a lid 5 en 7, ook via art. 7:671b lid 3: staat niemand in de weg? Dit geldt alleen voor "een arbeidsovereenkomst voor onbepaalde tijd" en alleen bij grond a. -/
@[artikel "7:671a" 5, artikel "7:671a" 7, artikel "7:671b" 3]
def art7_671a_lid5_voldaan (grond : RedelijkeOntslaggrond) (onbepaaldeTijd : Bool) (bezetters : List Plaatsbezetter) : Bool := grond != .a || !onbepaaldeTijd || !bezetters.any (·.gaatVoor)

/-- **Eerst gaan tijdelijke krachten, zelfstandigen, oproepkrachten, uitzendkrachten en wie de AOW-leeftijd heeft**, dan pas vaste werknemers. Elke groep is op zichzelf genoeg om de toestemming tegen te houden. Een vaste collega met vaste uren staat niet in de weg. -/
theorem art7_671a_lid5_groepen : let groepen (b : Plaatsband) := [Afvloeigroep.a, .b, .c, .d].filter b.valtOnder
    groepen (.arbeidsovereenkomst false true false) = [.a] ∧ groepen .andereArbeidsrelatie = [.a] ∧ groepen (.arbeidsovereenkomst true false false) = [.b] ∧ groepen .ingeleend = [.c] ∧ groepen (.arbeidsovereenkomst true true true) = [.d] ∧
    groepen (.arbeidsovereenkomst true true false) = [] ∧ groepen (.arbeidsovereenkomst false false true) = [.a, .b, .d] := by decide

/-- **Alleen voor een vast contract en alleen bij een reorganisatie moet de werkgever eerst de anderen laten gaan.** Wie al weg is, wie de Minister uitzondert en wie voor een ander bedrijf werkt, telt niet, tenzij dat bedrijf mede als werkgever geldt. -/
theorem art7_671a_lid5_lid7 (grond : RedelijkeOntslaggrond) (hg : grond ≠ .a) : let p : Plaatsbezetter := { band := .ingeleend }; let v (p : Plaatsbezetter) := art7_671a_lid5_voldaan .a true [p]
    v p = false ∧ v { p with beeindigd := true } = true ∧ v { p with uitgezonderd := true } = true ∧ v { p with voor := .ander false } = true ∧ v { p with voor := .ander true } = false ∧ v { band := .arbeidsovereenkomst true true false } = true ∧
    art7_671a_lid5_voldaan .a true [{ p with beeindigd := true }, p] = false ∧ art7_671a_lid5_voldaan .a true [] = true ∧ art7_671a_lid5_voldaan .a false [p] = true ∧ art7_671a_lid5_voldaan grond true [p] = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [art7_671a_lid5_voldaan, hg]

/-! ## Opzegverboden (art. 7:671a lid 11) -/

/-- Art. 7:671a lid 6 en 11: de laatste van de "vier weken na de dagtekening van de beslissing". -/
@[artikel "7:671a" 6, artikel "7:671a" 11]
def toestemmingGeldigTot (dagtekening : Dag) : Dag := (art7A_2031_einddag .titel7_10 dagtekening (.weken 4)).getD dagtekening

/-- Art. 7:671a lid 11: welke van deze opzegverboden houden de toestemming tegen? Alleen die van art. 7:670 lid 1 tot en met 4 en 10 en wat daarop lijkt. `verwacht`: van een verbod de eerste dag waarop het naar redelijke verwachting "niet meer geldt". -/
@[artikel "7:671a" 11]
def art7_671a_lid11_beletsels (verboden : List Opzegverbod) (verwacht : List (Opzegverbod × Dag)) (dagtekening : Dag) : List Opzegverbod :=
  verboden.filter fun v => v.gedurendeLid.isSome && !verwacht.any fun (w, vrij) => w == v && decide (vrij ≤ toestemmingGeldigTot dagtekening)

/-- **Is de werknemer naar verwachting binnen vier weken beter, dan kan de toestemming toch worden verleend.** Een dag later niet. Eindigen de vier weken op tweede paasdag, dan telt de dinsdag niet meer mee. Verwacht herstel helpt niet tegen een ander verbod. -/
theorem art7_671a_lid11_verwachting (v w : Opzegverbod) (hv : v.gedurendeLid.isSome = true) (hw : (w == v) = false) (d : Dag) : let r (vrij : Dag) := art7_671a_lid11_beletsels [v] [(v, vrij)] d
    r (toestemmingGeldigTot d) = [] ∧ r (toestemmingGeldigTot d + 1) = [v] ∧ art7_671a_lid11_beletsels [v] [] d = [v] ∧ art7_671a_lid11_beletsels [v] [(w, d)] d = [v] ∧
    toestemmingGeldigTot (Datum.nr ⟨2026, 9, 1⟩) = Datum.nr ⟨2026, 9, 29⟩ ∧ toestemmingGeldigTot (Datum.nr ⟨2027, 3, 1⟩) = Datum.nr ⟨2027, 3, 29⟩ := by
  have h : ¬ toestemmingGeldigTot d + 1 ≤ toestemmingGeldigTot d := Nat.not_succ_le_self _
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩ <;> simp [art7_671a_lid11_beletsels, hv, hw, h, List.filter]

/-- **Ziekte, zwangerschap, dienstplicht en medezeggenschap houden de toestemming tegen; vakbondswerk of verlof niet.** Zo'n opzegging blijft wel verboden, maar dat is een zaak voor de rechter. -/
theorem art7_671a_lid11_welke (d : Dag) : art7_671a_lid11_beletsels voorbeeldVerboden [] d = voorbeeldGedurende [1, 2, 3, 4, 10] := by
  simp [art7_671a_lid11_beletsels, voorbeeldVerboden, voorbeeldGedurende, Opzegverbod.gedurendeLid, Eldersverbod.gedurendeAls, List.filter]

/-- Art. 7:671a lid 11, tweede zin: kan de commissie van een bijzondere school toestemming geven voor een ontslag om de grondslag (art. 7:671 lid 1 onder h)? -/
@[artikel "7:671a" 11, artikel "7:671" 1]
def Grondslagontslag.toestemmingMogelijk (g : Grondslagontslag) (geval : Opzeggeval) (feiten : Opzegfeiten) (verwacht : List (Opzegverbod × Dag)) (dagtekening : Dag) : Bool :=
  { g with toestemming := true }.voldoet && (art7_671a_lid11_beletsels (Opzeggeval.resterend { geval with op := dagtekening } feiten) verwacht dagtekening).isEmpty

/-- **Ook een bijzondere school krijgt geen toestemming om een zieke leraar te ontslaan**, tenzij hij naar verwachting binnen vier weken beter is. -/
theorem art7_671a_lid11_school : let g : Grondslagontslag := { wet := some .primair, toestemming := false }; let d := Datum.nr ⟨2026, 9, 1⟩; let ziek : Opzegfeiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ }
    let m (f : Opzegfeiten) (l : List (Opzegverbod × Dag)) := g.toestemmingMogelijk { op := 0 } f l d
    m {} [] = true ∧ m ziek [] = false ∧ m ziek [(.lid 1, d + 28)] = true ∧ m ziek [(.lid 1, d + 29)] = false ∧ { g with onverenigbaar := false }.toestemmingMogelijk { op := 0 } {} [] d = false := by decide +kernel

/-! ## Het verzoek en de beslissing (art. 7:671a lid 1, 2, 4 en 6) -/

/-- Een verzoek om toestemming. -/
@[artikel "7:671a" 1, artikel "7:671a" 2, artikel "7:671a" 4]
structure Toestemmingsverzoek where
  /-- De grond, met de mogelijkheid van herplaatsing. De ziekte komt uit `feiten`. -/
  grondgeval : Grondgeval
  /-- Lid 1: hij "verzoekt hiervoor schriftelijk toestemming". -/
  schriftelijk : Bool := true
  aan : Toestemmingsinstantie := .uwv
  commissie : Option Ontslagcommissie := none
  /-- De dag waarop het verzoek is ontvangen (art. 7:670 lid 1 onder b). -/
  ontvangen : Dag
  /-- Lid 4: "de datum waarop het volledige verzoek … is ontvangen". -/
  volledigOntvangen : Dag := ontvangen
  onbepaaldeTijd : Bool := true
  /-- Lid 5: de anderen op de arbeidsplaatsen die vervallen. -/
  bezetters : List Plaatsbezetter := []
  feiten : Opzegfeiten := {}
  /-- Wat art. 7:670a verder wil weten. De dag en de grond worden hier ingevuld. -/
  geval : Opzeggeval := { op := ontvangen }
  /-- Lid 11: van een opzegverbod de eerste dag waarop het naar redelijke verwachting niet meer geldt. -/
  verwacht : List (Opzegverbod × Dag) := []
  deriving DecidableEq, Repr

/-- De grond waarvoor toestemming wordt gevraagd. -/
@[artikel "7:671a" 1]
def Toestemmingsverzoek.grond (v : Toestemmingsverzoek) : RedelijkeOntslaggrond := v.grondgeval.omstandigheden.grond

/-- Is het verzoek gedaan bij wie er volgens lid 1 en 2 over gaat? -/
@[artikel "7:671a" 1, artikel "7:671a" 2]
def Toestemmingsverzoek.bijBevoegde (v : Toestemmingsverzoek) : Bool := art7_671a_instantie v.grond v.commissie == some v.aan

/-- Wat na dit verzoek voor de opzegverboden geldt: ziekte die pas na de ontvangst begint, telt niet (art. 7:670 lid 1 onder b). -/
@[artikel "7:670" 1, artikel "7:671a" 11]
def Toestemmingsverzoek.feitenNa (v : Toestemmingsverzoek) : Opzegfeiten := { v.feiten with verzoekOntvangen := some v.ontvangen }

/-- Art. 7:671a lid 11: de opzegverboden die de toestemming op dag `dagtekening` tegenhouden. -/
@[artikel "7:671a" 11]
def Toestemmingsverzoek.beletsels (v : Toestemmingsverzoek) (dagtekening : Dag) : List Opzegverbod :=
  art7_671a_lid11_beletsels (Opzeggeval.resterend { v.geval with op := dagtekening, grond := some v.grondgeval.omstandigheden } v.feitenNa) v.verwacht dagtekening

/-- Art. 7:671a lid 1, 2, 5 en 11: mag de toestemming op dag `dagtekening` worden verleend? -/
@[artikel "7:671a" 1, artikel "7:671a" 2, artikel "7:671a" 5, artikel "7:671a" 11]
def Toestemmingsverzoek.magVerleend (v : Toestemmingsverzoek) (dagtekening : Dag) : Bool :=
  v.schriftelijk && v.bijBevoegde && { v.grondgeval with ziekte := v.feiten.ziekte }.opzegbaar dagtekening && art7_671a_lid5_voldaan v.grond v.onbepaaldeTijd v.bezetters && (v.beletsels dagtekening).isEmpty

/-- De beslissing op een verzoek om toestemming. -/
@[artikel "7:671a" 4, artikel "7:671a" 6]
structure Toestemmingsbeslissing where
  verzoek : Toestemmingsverzoek
  verleend : Bool := true
  /-- "de dagtekening van de beslissing op het verzoek" -/
  dagtekening : Dag
  deriving DecidableEq, Repr

/-- Hoe de beslissing bekend wordt gemaakt (art. 7:671a lid 4). -/
@[artikel "7:671a" 4]
structure Beslisbericht where
  schriftelijk : Bool := true
  /-- De dagen waarop zij aan de werkgever en aan de werknemer is uitgebracht. -/
  aanWerkgever : Option Dag
  aanWerknemer : Option Dag
  /-- De datum van ontvangst van het volledige verzoek die erin staat. -/
  vermeldeOntvangst : Option Dag
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 4: is de beslissing "gelijktijdig schriftelijk uitgebracht aan de werkgever en de werknemer", met de juiste datum? -/
@[artikel "7:671a" 4]
def Toestemmingsbeslissing.juistUitgebracht (b : Toestemmingsbeslissing) (m : Beslisbericht) : Bool := m.schriftelijk && m.aanWerkgever.isSome && m.aanWerkgever == m.aanWerknemer && m.vermeldeOntvangst == some b.verzoek.volledigOntvangen

/-- Art. 7:671a lid 6, eerste zin: steunt een opzegging op dag `op` om deze grond op de toestemming? Zij moet zijn verleend door wie erover gaat, voor dezelfde grond, en nog geldig zijn. Of zij terecht is verleend, is hier niet de vraag; daarvoor is er art. 7:682. -/
@[artikel "7:671a" 6, artikel "7:671" 1]
def Toestemmingsbeslissing.draagt (b : Toestemmingsbeslissing) (op : Dag) (grond : Option RedelijkeOntslaggrond) : Bool :=
  b.verleend && b.verzoek.bijBevoegde && grond == some b.verzoek.grond && decide (b.dagtekening ≤ op) && decide (op ≤ toestemmingGeldigTot b.dagtekening)

/-- Een verzoek van 1 juli 2026 aan het UWV wegens een reorganisatie, compleet op 10 juli. -/
def voorbeeldVerzoek : Toestemmingsverzoek :=
  { grondgeval := { omstandigheden := .vervallen (.maatregelen true true true 26), herplaatsing := { redelijkeTermijn := 30 } }, ontvangen := Datum.nr ⟨2026, 7, 1⟩, volledigOntvangen := Datum.nr ⟨2026, 7, 10⟩ }

/-- **Toestemming vraagt een schriftelijk verzoek bij de juiste instantie, een redelijke grond, geen herplaatsing en niemand die eerst weg moet.** -/
theorem art7_671a_magVerleend : let v := voorbeeldVerzoek; let d := Datum.nr ⟨2026, 9, 1⟩; let m (v : Toestemmingsverzoek) := v.magVerleend d; let c := voorbeeldCommissie
    m v = true ∧ m { v with schriftelijk := false } = false ∧ m { v with aan := .commissie } = false ∧ m { v with commissie := some c } = false ∧ m { v with aan := .commissie, commissie := some c } = true ∧
    m { v with grondgeval := { v.grondgeval with omstandigheden := .vervallen (.maatregelen true true true 25) } } = false ∧ m { v with grondgeval := { v.grondgeval with herplaatsing := { redelijkeTermijn := 30, zonderScholing := some 1 } } } = false ∧
    m { v with bezetters := [{ band := .ingeleend }] } = false ∧ m { v with bezetters := [{ band := .ingeleend }], onbepaaldeTijd := false } = true ∧
    m { v with grondgeval := { v.grondgeval with omstandigheden := .verstoord true true } } = false := by decide +kernel

/-- **Ziek worden nadat het UWV het verzoek kreeg, houdt het ontslag niet tegen**, ook als het verzoek toen nog niet compleet was. Wie op de dag van ontvangst al ziek was, is beschermd, tenzij hij binnen vier weken beter zal zijn of het bedrijf helemaal sluit. -/
theorem art7_671a_lid11_ziekNaVerzoek : let v := voorbeeldVerzoek; let d := Datum.nr ⟨2026, 9, 1⟩; let ziek (van : Datum) : Opzegfeiten := { ziekte := voorbeeldZiek van }
    { v with feiten := ziek ⟨2026, 7, 2⟩ }.magVerleend d = true ∧ { v with feiten := ziek ⟨2026, 7, 1⟩ }.magVerleend d = false ∧ { v with feiten := ziek ⟨2026, 7, 1⟩ }.beletsels d = [.lid 1] ∧
    { v with feiten := ziek ⟨2026, 7, 1⟩, verwacht := [(.lid 1, d + 28)] }.magVerleend d = true ∧ { v with feiten := ziek ⟨2026, 7, 1⟩, grondgeval := { v.grondgeval with omstandigheden := .vervallen .eindeOnderneming } }.magVerleend d = true := by decide +kernel

/-- **Wie twee jaar ziek is, kan met toestemming van het UWV worden ontslagen; een commissie gaat daar niet over.** Het opzegverbod is dan voorbij, en een maand eerder ontbreekt zelfs de grond. -/
theorem art7_671a_langdurigZiek : let v : Toestemmingsverzoek := { voorbeeldVerzoek with grondgeval := { omstandigheden := .langdurigZiek true ⟨26, 26⟩, herplaatsing := { redelijkeTermijn := 30 } }, feiten := { ziekte := voorbeeldZiek ⟨2024, 8, 1⟩ }, bezetters := [{ band := .ingeleend }] }
    v.magVerleend (Datum.nr ⟨2026, 9, 1⟩) = true ∧ v.magVerleend (Datum.nr ⟨2026, 7, 31⟩) = false ∧ { v with aan := .commissie, commissie := some voorbeeldCommissie }.magVerleend (Datum.nr ⟨2026, 9, 1⟩) = false := by decide +kernel

/-- **Werkgever en werknemer horen het op dezelfde dag, op papier, met de datum waarop het verzoek compleet was.** Die datum is nodig om de opzegtermijn te verkorten (art. 7:672 lid 6). -/
theorem art7_671a_lid4_bericht : let b : Toestemmingsbeslissing := { verzoek := voorbeeldVerzoek, dagtekening := Datum.nr ⟨2026, 9, 1⟩ }; let d := b.dagtekening
    let m : Beslisbericht := { aanWerkgever := some d, aanWerknemer := some d, vermeldeOntvangst := some (Datum.nr ⟨2026, 7, 10⟩) }; let j := b.juistUitgebracht
    j m = true ∧ j { m with schriftelijk := false } = false ∧ j { m with aanWerknemer := some (d + 1) } = false ∧ j { m with aanWerknemer := none } = false ∧ j { m with aanWerkgever := none, aanWerknemer := none } = false ∧
    j { m with vermeldeOntvangst := none } = false ∧ j { m with vermeldeOntvangst := some (Datum.nr ⟨2026, 7, 1⟩) } = false := by decide +kernel

/-- **Met toestemming van 1 september 2026 kan de werkgever opzeggen tot en met 29 september**, alleen om de reden waarvoor hij toestemming kreeg. Toestemming van een instantie die er niet over gaat, telt niet. -/
theorem art7_671a_lid6_vierWeken : let b : Toestemmingsbeslissing := { verzoek := voorbeeldVerzoek, dagtekening := Datum.nr ⟨2026, 9, 1⟩ }; let d := b.dagtekening
    b.draagt d (some .a) = true ∧ b.draagt (d - 1) (some .a) = false ∧ b.draagt (d + 28) (some .a) = true ∧ b.draagt (d + 29) (some .a) = false ∧ b.draagt d (some .b) = false ∧ b.draagt d none = false ∧
    { b with verleend := false }.draagt d (some .a) = false ∧ { b with verzoek := { voorbeeldVerzoek with aan := .commissie } }.draagt d (some .a) = false := by decide +kernel

/-! ## Opzeggen met de toestemming (art. 7:671a lid 6 en 7:671 lid 1 onder a) -/

/-- Hoe de werkgever met toestemming opzegt (art. 7:671a lid 6, tweede zin). -/
@[artikel "7:671a" 6]
structure Toestemmingsopzegging where
  schriftelijk : Bool := true
  /-- "onder vermelding van de reden voor de opzegging" -/
  redenVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 6 met 3:39: is de opzegging naar haar vorm geldig? -/
@[artikel "7:671a" 6, artikel "3:39"]
def Toestemmingsopzegging.geldigheid (o : Toestemmingsopzegging) : Geldigheid := if o.schriftelijk then .geldig else (Gebrek.vorm none).gevolg .eenzijdigGericht

/-- Art. 7:671a lid 6: houdt de werkgever zich aan het voorschrift? -/
@[artikel "7:671a" 6]
def Toestemmingsopzegging.volgensLid6 (o : Toestemmingsopzegging) : Bool := o.geldigheid == .geldig && o.redenVermeld

/-- **Opzeggen met toestemming gaat op papier, met de reden erbij.** Mondeling opzeggen is nietig; een brief zonder reden is geldig, maar niet zoals het hoort. -/
theorem art7_671a_lid6_vorm : Toestemmingsopzegging.volgensLid6 {} = true ∧ Toestemmingsopzegging.geldigheid { schriftelijk := false } = .nietig ∧ Toestemmingsopzegging.volgensLid6 { schriftelijk := false } = false ∧
    Toestemmingsopzegging.geldigheid { redenVermeld := false } = .geldig ∧ Toestemmingsopzegging.volgensLid6 { redenVermeld := false } = false := by decide

/-- Art. 7:671 lid 1 onder a met 7:671a: de opzegging met deze beslissing erbij, gedaan op de manier `o`. Zo volgt `toestemming671a` uit de toestemming zelf. Een opzegging die door haar vorm nietig is, kan niet op de toestemming steunen. -/
@[artikel "7:671" 1, artikel "7:671a" 6]
def Werkgeversopzegging.metToestemming (w : Werkgeversopzegging) (b : Toestemmingsbeslissing) (o : Toestemmingsopzegging) : Werkgeversopzegging :=
  { w with toestemming671a := b.draagt w.geval.op (w.geval.grond.map (·.grond)) && o.geldigheid == .geldig }

/-- Art. 7:671 en 7:671a lid 6: is de opzegging geldig? Steunt zij alleen op de toestemming en is zij mondeling, dan is zij nietig. Ontbreekt elke weg, dan kan de rechter haar vernietigen (art. 7:681 lid 1 onder a). Na een herroeping wordt zij geacht niet te hebben plaatsgevonden; dat heeft hetzelfde gevolg als nietigheid. Een opzegverbod staat hier niet in; zie `Werkgeversopzegging.verboden`. -/
@[artikel "7:671" 1, artikel "7:671" 4, artikel "7:671a" 6, artikel "3:39"]
def Werkgeversopzegging.geldigheidVolgens671 (w : Werkgeversopzegging) (b : Toestemmingsbeslissing) (o : Toestemmingsopzegging) (f : Opzegfeiten) : Geldigheid := match (w.metToestemming b o).stand f with
  | .rechtsgeldig => .geldig
  | .geachtNietGedaan => .nietig
  | .nietRechtsgeldig => if b.draagt w.geval.op (w.geval.grond.map (·.grond)) then o.geldigheid else .vernietigbaar

/-- **De werkgever heeft geen instemming van de werknemer nodig zolang de toestemming geldt en hij schriftelijk opzegt.** -/
theorem art7_671_lid1_a_toestemming (w : Werkgeversopzegging) (b : Toestemmingsbeslissing) (o : Toestemmingsopzegging) : .toestemming ∈ (w.metToestemming b o).wegen ↔ b.draagt w.geval.op (w.geval.grond.map (·.grond)) = true ∧ o.geldigheid = .geldig := by
  simp [Werkgeversopzegging.wegen, Werkgeversopzegging.metToestemming, Werkgeversopzegging.viaWeg]

/-- **Te laat opzeggen maakt de toestemming waardeloos.** Op 29 september is de opzegging rechtsgeldig, op 30 september niet meer. Werd hij ziek op de dag na het verzoek, dan is er geen opzegverbod; was hij toen al ziek, dan wel, ook al is er toestemming. -/
theorem art7_671a_en_7_671 : let v := voorbeeldVerzoek; let b : Toestemmingsbeslissing := { verzoek := v, dagtekening := Datum.nr ⟨2026, 9, 1⟩ }
    let w (op : Datum) : Werkgeversopzegging := Werkgeversopzegging.metToestemming { geval := { op := op.nr, grond := some v.grondgeval.omstandigheden } } b {}; let ziek (van : Datum) : Toestemmingsverzoek := { v with feiten := { ziekte := voorbeeldZiek van } }
    (w ⟨2026, 9, 29⟩).stand {} = .rechtsgeldig ∧ (w ⟨2026, 9, 30⟩).stand {} = .nietRechtsgeldig ∧ (w ⟨2026, 9, 29⟩).verboden (ziek ⟨2026, 7, 2⟩).feitenNa = [] ∧ (w ⟨2026, 9, 29⟩).verboden (ziek ⟨2026, 7, 1⟩).feitenNa = [.lid 1] := by decide +kernel

/-- **Steunt de opzegging alleen op de toestemming, dan beslist haar vorm of zij geldig is.** Art. 7:671 en 7:671a lid 6 geven dan hetzelfde antwoord. -/
theorem art7_671a_lid6_enkelToestemming (w : Werkgeversopzegging) (b : Toestemmingsbeslissing) (o : Toestemmingsopzegging) (f : Opzegfeiten) (hd : b.draagt w.geval.op (w.geval.grond.map (·.grond)) = true)
    (hw : { w with toestemming671a := false }.wegen = []) (hi : w.instemming = none) : w.geldigheidVolgens671 b o f = o.geldigheid := by
  cases hs : o.schriftelijk
  · have g : o.geldigheid = .nietig := by simp [Toestemmingsopzegging.geldigheid, hs, Gebrek.gevolg]
    have m : w.metToestemming b o = { w with toestemming671a := false } := by simp [Werkgeversopzegging.metToestemming, g]
    simp only [hi] at hw
    simp [Werkgeversopzegging.geldigheidVolgens671, m, Werkgeversopzegging.stand, hw, hi, hd]
  · have g : o.geldigheid = .geldig := by simp [Toestemmingsopzegging.geldigheid, hs]
    have e : (w.metToestemming b o).wegen.isEmpty = false := by
      have := (art7_671_lid1_a_toestemming w b o).2 ⟨hd, g⟩
      cases h : (w.metToestemming b o).wegen <;> simp_all
    have i : (w.metToestemming b o).instemming = none := hi
    simp [Werkgeversopzegging.geldigheidVolgens671, Werkgeversopzegging.stand, e, i, g]

/-- **Mondeling opzeggen met toestemming is nietig**, ook volgens art. 7:671 is er dan geen rechtsgeldige opzegging. Stemde de werknemer schriftelijk in, dan doet de vorm er niet toe. Is de toestemming verlopen, dan is de opzegging vernietigbaar, op papier of niet. -/
theorem art7_671a_lid6_mondeling : let b : Toestemmingsbeslissing := { verzoek := voorbeeldVerzoek, dagtekening := Datum.nr ⟨2026, 9, 1⟩ }; let w : Werkgeversopzegging := { geval := { op := b.dagtekening, grond := some voorbeeldVerzoek.grondgeval.omstandigheden } }
    let g (w : Werkgeversopzegging) (o : Toestemmingsopzegging) := w.geldigheidVolgens671 b o {}; let laat := { w with geval := { w.geval with op := b.dagtekening + 29 } }; let mondeling : Toestemmingsopzegging := { schriftelijk := false }
    g w {} = .geldig ∧ g w mondeling = .nietig ∧ (w.metToestemming b mondeling).stand {} = .nietRechtsgeldig ∧ g w { redenVermeld := false } = .geldig ∧ g laat {} = .vernietigbaar ∧ g laat mondeling = .vernietigbaar ∧
    g { w with instemming := some { dagtekening := b.dagtekening } } mondeling = .geldig ∧ g { laat with instemming := some voorbeeldHerroepen } {} = .nietig := by decide +kernel

/-! ## Bedingen en nadere regels (art. 7:671a lid 7 tot en met 10) -/

/-- De bedingen die art. 7:671a lid 9 noemt. -/
@[artikel "7:671a" 9]
inductive Toestemmingsbeding where
  /-- Over de plicht om toestemming te vragen. `beperkt`: het sluit die uit of beperkt haar. -/
  | aanvraagplicht (beperkt : Bool)
  /-- Over hoelang de toestemming geldig is: tot en met dag `laatste`. -/
  | geldigheidsduur (laatste : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 9: nietig is een beding dat de plicht om toestemming te vragen "uitsluit of beperkt", en een beding dat de termijn van lid 6 "verruimt", waar het ook in staat. -/
@[artikel "7:671a" 9]
def Toestemmingsbeding.geldigheid (b : Toestemmingsbeding) (bron : Afspraakbron) (dagtekening : Dag) : Geldigheid := (Arbeidsdwang.tenNadeleAlleen [] (some .nietig)).beding bron (match b with
  | .aanvraagplicht beperkt => beperkt
  | .geldigheidsduur laatste => decide (toestemmingGeldigTot dagtekening < laatste))

/-- **Afspreken dat het UWV niet nodig is, kan niet, en een toestemming langer laten gelden ook niet.** Korter mag wel. Zelfs een cao kan hier niets aan veranderen. -/
theorem art7_671a_lid9_nietig (bron : Afspraakbron) (d : Dag) : let g (b : Toestemmingsbeding) := b.geldigheid bron d
    g (.aanvraagplicht true) = .nietig ∧ g (.aanvraagplicht false) = .geldig ∧ g (.geldigheidsduur (toestemmingGeldigTot d + 1)) = .nietig ∧ g (.geldigheidsduur (toestemmingGeldigTot d)) = .geldig := by
  have h := Arbeidsdwang.tenNadele [] bron
  have h' := Arbeidsdwang.inVoordeel [] (some .nietig) bron
  simp only [List.contains_nil, Bool.false_eq_true, ite_false] at h
  simp [Toestemmingsbeding.geldigheid, h.2.1, h'.1]

/-- Waarover de Minister van Sociale Zaken en Werkgelegenheid bij art. 7:671a regels stelt. -/
@[artikel "7:671a" 7, artikel "7:671a" 8, artikel "7:671a" 10]
inductive Ontslagregelonderwerp where
  /-- Lid 7: arbeidsrelaties en inleenovereenkomsten waarop lid 5 niet van toepassing is. -/
  | uitgezonderdeRelaties
  /-- Lid 7: "wat mede onder de werkgever … wordt verstaan". -/
  | medeWerkgever
  /-- Lid 8: de procedure van lid 1, dus bij het UWV. -/
  | procedureUwv
  /-- Lid 10. -/
  | commissie
  /-- Lid 10. -/
  | procedureCommissie
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 7, 8 en 10: moet de Minister dit regelen ("worden regels gesteld"), of mag het ("kunnen")? -/
@[artikel "7:671a" 7, artikel "7:671a" 8, artikel "7:671a" 10]
def Ontslagregelonderwerp.verplicht (o : Ontslagregelonderwerp) : Bool := o == .procedureUwv

/-- **Alleen voor de procedure bij het UWV moet de Minister regels geven.** De procedure bij een commissie regelt de cao of de regeling die haar aanwijst, en daarin mag geen van de vier onderwerpen van lid 2 ontbreken. -/
theorem art7_671a_regels (o : Ontslagregelonderwerp) (r : Commissieregel) (regels : List Commissieregel) (h : regels.contains r = false) : (o.verplicht = true ↔ o = .procedureUwv) ∧ Commissieregel.volledig regels = false := by
  refine ⟨by cases o <;> decide, ?_⟩
  cases r <;> simp_all [Commissieregel.volledig]

end Wetgeving.BurgerlijkWetboek
