import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen

/-!
# Burgerlijk Wetboek Boek 1, titel 8: huwelijkse voorwaarden en verrekenbedingen (art. 1:114–1:143)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Art. 1:131 (wie eigenaar is als niemand het kan bewijzen) staat bij art. 1:94 lid 8 in `Boek1/Gemeenschap.lean`, en de schade van art. 1:139 lid 2 daar bij art. 1:111. Afdeling 3 (giften bij huwelijkse voorwaarden) bestaat alleen uit
vervallen artikelen.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeRechterlijkeIndeling (Gemeente Rechtbank)

/-! ## Maken en werken (art. 1:114–1:121) -/

/-- Een volmacht om huwelijkse voorwaarden aan te gaan. -/
@[artikel "1:115" 2]
structure Voorwaardenvolmacht where
  schriftelijk : Bool
  /-- Zij bevat "de in de huwelijkse voorwaarden op te nemen bepalingen". -/
  bevatBepalingen : Bool
  deriving DecidableEq, Repr

/-- Art. 1:115 lid 2: allebei de eisen. -/
@[artikel "1:115" 2]
def Voorwaardenvolmacht.voldoet (v : Voorwaardenvolmacht) : Bool := v.schriftelijk && v.bevatBepalingen

/-- Wanneer de curator met de voorwaarden instemde. -/
@[artikel "1:117" 1, artikel "1:118"]
inductive Toestemmingsmoment where
  | bijDeAkte
  | losVanDeAkte
  deriving DecidableEq, Repr

/-- Een van de twee die de voorwaarden maken, en wie er voor hem met de voorwaarden instemde. -/
@[artikel "1:117" 1, artikel "1:118"]
structure Huwelijksvoorwaardenpartij where
  /-- Zijn staat op de dag van de akte. -/
  wie : Aanstaande
  /-- De toestemming van zijn curator met de voorwaarden. -/
  curator : Option Toestemmingsmoment := none
  /-- De toestemming van de kantonrechter voor de voorwaarden. -/
  kantonrechter : Option Rechterstoestemming := none
  /-- Zijn beschikking is vastgehecht "aan de minuut van de akte". -/
  beschikkingVastgehecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:117 lid 1: stemde bij voorwaarden van vóór het huwelijk iedereen toe van wie de toestemming "tot het huwelijk noodzakelijk is"? Wie dat is, volgt uit art. 1:37 en 1:38. Zij stemmen toe "bij de akte"; van de rechter volstaat een
vastgehechte beschikking. Daarvoor geldt art. 1:39 lid 1 overeenkomstig: tijdens de beroepstermijn van veertien dagen is zij nog niet te gebruiken. -/
@[artikel "1:117" 1, artikel "1:37" 1, artikel "1:37" 2, artikel "1:38", artikel "1:39" 1]
def Huwelijksvoorwaardenpartij.toestemmingVooraf (p : Huwelijksvoorwaardenpartij) (akteOp : Dag) : Bool :=
  ({ p.wie with toestemmingCurator := p.curator == some Toestemmingsmoment.bijDeAkte, toestemmingKantonrechter := if p.beschikkingVastgehecht then p.kantonrechter else none }.curatelebeletsel akteOp).isEmpty

/-- Art. 1:118: na de huwelijksvoltrekking kan wie onder curatele staat "slechts met toestemming van zijn curator" voorwaarden maken of wijzigen, op welke grond hij ook onder curatele staat. Dat hoeft niet bij de akte. -/
@[artikel "1:118"]
def Huwelijksvoorwaardenpartij.toestemmingTijdens (p : Huwelijksvoorwaardenpartij) : Bool := p.wie.curatele.isNone || p.curator.isSome

/-- Waar het huwelijksgoederenregister wordt gehouden. -/
@[artikel "1:116" 1, artikel "1:116" 3]
inductive Goederenregisterplaats where
  | griffie (r : Rechtbank)
  /-- Lid 3: "elders dan ter griffie der rechtbank". -/
  | elders (waar : String)
  deriving DecidableEq, Repr

/-- Art. 1:116 lid 1 en 3: in welk register moeten de voorwaarden staan? Bij de rechtbank "binnen welker rechtsgebied het huwelijk is voltrokken", of in Den Haag als het buiten Nederland is aangegaan (`voltrokkenIn` is dan `none`). Een
algemene maatregel van bestuur kan een andere plaats aanwijzen (`volgensAmvb`). -/
@[artikel "1:116" 1, artikel "1:116" 3]
def art1_116_register (voltrokkenIn : Option Gemeente) (volgensAmvb : Option String) : Option Goederenregisterplaats :=
  match volgensAmvb, voltrokkenIn with
  | some waar, _ => some (.elders waar)
  | none, none => some (.griffie .denHaag)
  | none, some g => g.arrondissement.map .griffie

/-- Een inschrijving in een huwelijksgoederenregister. -/
@[artikel "1:116" 1, artikel "1:116" 3]
structure Goederenregisterinschrijving where
  plaats : Goederenregisterplaats
  op : Dag
  /-- Lid 3: de gegevens zijn verstrekt op de wijze die een algemene maatregel van bestuur voorschrijft, als er zo'n voorschrift is. -/
  opVoorgeschrevenWijze : Bool := true
  deriving DecidableEq, Repr

/-- Wat over het register kan worden geregeld. -/
@[artikel "1:116" 2, artikel "1:116" 3]
inductive Registeronderwerp where
  | inrichting
  | raadpleging
  | plaats
  /-- De wijze waarop gegevens ter inschrijving worden verstrekt. -/
  | verstrekking
  /-- Wanneer een bepaling aan een derde kan worden tegengeworpen. -/
  | werkingTegenDerden
  deriving DecidableEq, Repr

/-- Art. 1:116 lid 2 en 3: wat bij algemene maatregel van bestuur wordt geregeld (`some true`), kan worden geregeld (`some false`), of niet (`none`). -/
@[artikel "1:116" 2, artikel "1:116" 3]
def Registeronderwerp.bijAmvb : Registeronderwerp → Option Bool
  | .inrichting | .raadpleging => some true
  | .plaats | .verstrekking => some false
  | .werkingTegenDerden => none

/-- Huwelijkse voorwaarden. -/
@[artikel "1:114", artikel "1:115" 1, artikel "1:115" 2, artikel "1:117" 1, artikel "1:118"]
structure HuwelijkseVoorwaarden where
  notarieleAkte : Bool := true
  akteOp : Dag
  /-- De trouwdag. -/
  huwelijk : Dag
  /-- Is de akte op de trouwdag zelf verleden: vóór de voltrekking? Op een andere dag doet dit er niet toe. -/
  voorDeVoltrekking : Bool
  /-- De volmachten, als een van hen of beiden niet zelf tekenen. -/
  volmachten : List Voorwaardenvolmacht := []
  een : Huwelijksvoorwaardenpartij
  ander : Huwelijksvoorwaardenpartij
  /-- Voorwaarden die vernietigbaar waren, zijn vernietigd. -/
  vernietigd : Bool := false
  /-- Art. 1:120 lid 1: een latere dag, in de akte genoemd. -/
  laterAangewezen : Option Dag := none
  /-- Waar het huwelijk is voltrokken; `none`: buiten Nederland. -/
  voltrokkenIn : Option Gemeente
  /-- Art. 1:116 lid 3: de plaats van het register volgens een algemene maatregel van bestuur. -/
  registerVolgensAmvb : Option String := none
  inschrijvingen : List Goederenregisterinschrijving := []
  deriving DecidableEq, Repr

/-- Art. 1:114: zijn zij "vóór het sluiten van het huwelijk" gemaakt, of tijdens het huwelijk? -/
@[artikel "1:114"]
def HuwelijkseVoorwaarden.vooraf (v : HuwelijkseVoorwaarden) : Bool := decide (v.akteOp < v.huwelijk) || (v.akteOp == v.huwelijk && v.voorDeVoltrekking)

/-- Art. 1:115, 1:117 lid 1 en 1:118: wat er aan de voorwaarden schort. Zonder notariële akte of met een gebrekkige volmacht is de vorm niet in orde. Zonder de toestemming van art. 1:117 zijn zij niet geldig. Art. 1:118 noemt geen gevolg;
wie zonder zijn curator handelt, is onbekwaam (art. 1:381), en dan geldt art. 3:32 lid 2. -/
@[artikel "1:115" 1, artikel "1:115" 2, artikel "1:117" 1, artikel "1:118", artikel "3:32" 2, artikel "3:39"]
def HuwelijkseVoorwaarden.gebreken (v : HuwelijkseVoorwaarden) : List Gebrek :=
  (if v.notarieleAkte && v.volmachten.all (·.voldoet) then [] else [.vorm none]) ++
    if v.vooraf then (if v.een.toestemmingVooraf v.akteOp && v.ander.toestemmingVooraf v.akteOp then [] else [.anders .nietig])
    else if v.een.toestemmingTijdens && v.ander.toestemmingTijdens then [] else [.onbekwaamheid]

/-- Zijn de voorwaarden geldig, vernietigbaar of nietig? -/
@[artikel "1:115" 1, artikel "1:117" 1, artikel "1:118"]
def HuwelijkseVoorwaarden.geldigheid (v : HuwelijkseVoorwaarden) : Geldigheid := Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := v.gebreken }

/-- Gelden zij nu? Vernietigbare voorwaarden gelden tot zij zijn vernietigd. -/
@[artikel "1:115" 1, artikel "1:117" 1, artikel "1:118"]
def HuwelijkseVoorwaarden.geldig (v : HuwelijkseVoorwaarden) : Bool := match v.geldigheid with
  | .geldig => true
  | .vernietigbaar => !v.vernietigd
  | .nietig => false

/-- **Tekent iemand onder curatele tijdens het huwelijk zonder zijn curator, dan gelden de voorwaarden tot zij worden vernietigd.** -/
theorem art1_118_totVernietiging :
    let hij : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1990, 1, 1⟩, curatele := some .toestand } }
    let v (vernietigd : Bool) : HuwelijkseVoorwaarden :=
      { akteOp := Datum.nr ⟨2024, 6, 3⟩, huwelijk := Datum.nr ⟨2020, 6, 1⟩, voorDeVoltrekking := false, een := hij, ander := { wie := { geboren := ⟨1990, 1, 1⟩ } }, vernietigd := vernietigd, voltrokkenIn := none }
    (v false).geldigheid = .vernietigbaar ∧ (v false).geldig = true ∧ (v true).geldig = false := by decide +kernel

/-- **Voorwaarden op een briefje van de keukentafel zijn altijd nietig**, net als voorwaarden via een mondelinge volmacht of een volmacht die niet zegt wat erin komt te staan. -/
theorem art1_115_vorm (v : HuwelijkseVoorwaarden) (w : Voorwaardenvolmacht) (h : v.geldig = true) :
    { v with notarieleAkte := false }.geldig = false ∧ ({ v with volmachten := [w] }.geldig = true ↔ w.schriftelijk = true ∧ w.bevatBepalingen = true) := by
  have e (l : List Gebrek) : Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := .vorm none :: l } = .nietig :=
    Rechtshandeling.nietig_door_een _ (.vorm none) (List.mem_cons_self ..) rfl
  refine ⟨by simp [HuwelijkseVoorwaarden.geldig, HuwelijkseVoorwaarden.geldigheid, HuwelijkseVoorwaarden.gebreken, e], ?_⟩
  cases c : v.notarieleAkte && v.volmachten.all (·.voldoet) with
  | false => simp [HuwelijkseVoorwaarden.geldig, HuwelijkseVoorwaarden.geldigheid, HuwelijkseVoorwaarden.gebreken, c, e] at h
  | true =>
    have n : v.notarieleAkte = true := by simp at c; exact c.1
    cases s : w.voldoet with
    | false =>
      have z : ¬(w.schriftelijk = true ∧ w.bevatBepalingen = true) := by simpa [Voorwaardenvolmacht.voldoet] using s
      simp [HuwelijkseVoorwaarden.geldig, HuwelijkseVoorwaarden.geldigheid, HuwelijkseVoorwaarden.gebreken, s, e]
      simpa using z
    | true =>
      have z : w.schriftelijk = true ∧ w.bevatBepalingen = true := by simpa [Voorwaardenvolmacht.voldoet] using s
      have l : (v.notarieleAkte && [w].all (·.voldoet)) = true := by simp [n, s]
      have g : { v with volmachten := [w] }.gebreken = v.gebreken := by
        show (if (v.notarieleAkte && [w].all (·.voldoet)) = true then [] else _) ++ (if v.vooraf = true then _ else _) = v.gebreken
        rw [l]
        unfold HuwelijkseVoorwaarden.gebreken
        rw [c]
      simp only [HuwelijkseVoorwaarden.geldig, HuwelijkseVoorwaarden.geldigheid, g] at h ⊢
      simp [h, z]

/-- **Wie wegens zijn geestelijke toestand onder curatele staat, heeft vóór het huwelijk de kantonrechter nodig en daarna zijn curator.** Bij de eerste moet de beschikking aan de akte vastzitten en de beroepstermijn van veertien dagen om zijn.
Staat hij onder curatele wegens drankmisbruik, dan stemt de curator vóór het huwelijk bij de akte toe; een brief vooraf telt pas tijdens het huwelijk. Zonder curator zijn voorwaarden van tijdens het huwelijk vernietigbaar. -/
theorem art1_117_118_curatele :
    let vrij : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1990, 1, 1⟩ } }
    let hij (g : Art1_378_Grond) : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1988, 1, 1⟩, curatele := some g } }
    let v (p : Huwelijksvoorwaardenpartij) (huwelijk : Datum) : HuwelijkseVoorwaarden :=
      { akteOp := Datum.nr ⟨2024, 4, 1⟩, huwelijk := huwelijk.nr, voorDeVoltrekking := true, een := p, ander := vrij, voltrokkenIn := none }
    let vooraf (p : Huwelijksvoorwaardenpartij) := (v p ⟨2024, 5, 10⟩).geldigheid
    let tijdens (p : Huwelijksvoorwaardenpartij) := (v p ⟨2020, 5, 10⟩).geldigheid
    let beschikking (d : Datum) : Option Rechterstoestemming := some { beschikking := d.nr }
    vooraf { hij .toestand with curator := some .bijDeAkte } = .nietig ∧ vooraf { hij .toestand with kantonrechter := beschikking ⟨2024, 3, 1⟩, beschikkingVastgehecht := true } = .geldig ∧
      vooraf { hij .toestand with kantonrechter := beschikking ⟨2024, 3, 1⟩ } = .nietig ∧ vooraf { hij .toestand with kantonrechter := beschikking ⟨2024, 3, 25⟩, beschikkingVastgehecht := true } = .nietig ∧
      vooraf { hij .drankOfDrugs with curator := some .bijDeAkte } = .geldig ∧ vooraf { hij .drankOfDrugs with curator := some .losVanDeAkte } = .nietig ∧
      tijdens { hij .toestand with curator := some .losVanDeAkte } = .geldig ∧ tijdens (hij .toestand) = .vernietigbaar ∧ tijdens (hij .drankOfDrugs) = .vernietigbaar ∧
      vooraf vrij = .geldig ∧ tijdens vrij = .geldig := by decide +kernel

/-- Art. 1:117 lid 2 en 1:120 lid 1: vanaf wanneer zij werken. Van vóór het huwelijk: vanaf de voltrekking, en "geen ander tijdstip kan daarvoor worden aangewezen". Van tijdens het huwelijk: vanaf de dag na de akte, of een latere dag uit de
akte. -/
@[artikel "1:114", artikel "1:117" 2, artikel "1:120" 1]
def HuwelijkseVoorwaarden.werktVanaf (v : HuwelijkseVoorwaarden) : Dag := if v.vooraf then v.huwelijk else max (v.akteOp + 1) (v.laterAangewezen.getD 0)

/-- **Huwelijkse voorwaarden werken nooit terug**: niet vóór de trouwdag en niet vóór de akte, en van tijdens het huwelijk pas vanaf de dag erna. -/
theorem art1_120_nietTerug (v : HuwelijkseVoorwaarden) : v.huwelijk ≤ v.werktVanaf ∧ v.akteOp ≤ v.werktVanaf ∧ (v.vooraf = false → v.akteOp < v.werktVanaf) := by
  have k (a h l : Nat) (b : Bool) : let w := decide (a < h) || (a == h && b); h ≤ (if w then h else max (a + 1) l) ∧ a ≤ (if w then h else max (a + 1) l) ∧ (w = false → a < if w then h else max (a + 1) l) := by
    rcases Nat.lt_trichotomy a h with c | c | c
    · simp [c]; omega
    · cases b <;> simp [c] <;> omega
    · simp [Nat.not_lt.2 (Nat.le_of_lt c), Nat.ne_of_gt c]; omega
  exact k v.akteOp v.huwelijk (v.laterAangewezen.getD 0) v.voorDeVoltrekking

/-- Art. 1:116 lid 1 en 3: sinds wanneer staan zij in het goede register? Een inschrijving bij een andere rechtbank, of op een andere dan de voorgeschreven wijze, telt niet. -/
@[artikel "1:116" 1, artikel "1:116" 3]
def HuwelijkseVoorwaarden.ingeschreven (v : HuwelijkseVoorwaarden) : Option Dag :=
  ((v.inschrijvingen.filter fun i => some i.plaats == art1_116_register v.voltrokkenIn v.registerVolgensAmvb && i.opVoorgeschrevenWijze).map (·.op)).min?

/-- Art. 1:116 lid 1 en 1:120 lid 2: gelden zij op dag `op` tegenover een derde? Tegen wie er "onkundig" van was, alleen als zij waren ingeschreven; voorwaarden van tijdens het huwelijk "ten minste veertien dagen". -/
@[artikel "1:116" 1, artikel "1:120" 2]
def HuwelijkseVoorwaarden.tegenDerde (v : HuwelijkseVoorwaarden) (onkundig : Bool) (op : Dag) : Bool :=
  v.geldig && decide (v.werktVanaf ≤ op) && (!onkundig || v.ingeschreven.any fun d => if v.vooraf then decide (d ≤ op) else decide (d + 14 ≤ op))

/-- **Wie 's ochtends bij de notaris zit en 's middags trouwt, heeft voorwaarden die vanaf het huwelijk werken**, ook tegen de bank als zij die dag zijn ingeschreven. Tekenen zij pas na de voltrekking, dan werken zij een dag later en tegen de bank
pas na veertien dagen. Een later tijdstip in de akte telt alleen bij de tweede. -/
theorem art1_117_lid2_trouwdag :
    let dag := Datum.nr ⟨2024, 5, 10⟩
    let p : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1990, 1, 1⟩ } }
    let v (vooraf : Bool) : HuwelijkseVoorwaarden :=
      { akteOp := dag, huwelijk := dag, voorDeVoltrekking := vooraf, een := p, ander := p, voltrokkenIn := some ⟨"Zwolle", .overijssel⟩, inschrijvingen := [{ plaats := .griffie .overijssel, op := dag }] }
    (v true).werktVanaf = dag ∧ (v false).werktVanaf = dag + 1 ∧ (v true).tegenDerde true dag = true ∧ (v false).tegenDerde true (dag + 13) = false ∧ (v false).tegenDerde true (dag + 14) = true ∧
      (v false).tegenDerde false (dag + 1) = true ∧ { v true with laterAangewezen := some (dag + 30) }.werktVanaf = dag ∧ { v false with laterAangewezen := some (dag + 30) }.werktVanaf = dag + 30 := by decide +kernel

/-- **Wie in Zwolle trouwt en zijn voorwaarden in Den Haag laat inschrijven, heeft er tegenover de bank niets aan**; na een huwelijk in Parijs is Den Haag juist goed. Wijst een algemene maatregel van bestuur een ander register aan, dan telt alleen
dat; hij kan niet bepalen dat inschrijving overbodig is. -/
theorem art1_116_lid1_welkeGriffie :
    let p : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1990, 1, 1⟩ } }
    let v (waar : Option Gemeente) (plaats : Goederenregisterplaats) : HuwelijkseVoorwaarden :=
      { akteOp := 100, huwelijk := 200, voorDeVoltrekking := true, een := p, ander := p, voltrokkenIn := waar, inschrijvingen := [{ plaats := plaats, op := 200 }] }
    let zwolle : Option Gemeente := some ⟨"Zwolle", .overijssel⟩
    (v zwolle (.griffie .denHaag)).tegenDerde true 300 = false ∧ (v zwolle (.griffie .overijssel)).tegenDerde true 300 = true ∧ (v none (.griffie .denHaag)).tegenDerde true 300 = true ∧
      { v zwolle (.griffie .overijssel) with registerVolgensAmvb := some "centraal" }.tegenDerde true 300 = false ∧ { v zwolle (.elders "centraal") with registerVolgensAmvb := some "centraal" }.tegenDerde true 300 = true ∧
      { v zwolle (.griffie .overijssel) with inschrijvingen := [{ plaats := .griffie .overijssel, op := 200, opVoorgeschrevenWijze := false }] }.tegenDerde true 300 = false ∧
      ([.inrichting, .raadpleging, .plaats, .verstrekking, .werkingTegenDerden] : List Registeronderwerp).map (·.bijAmvb) = [some true, some true, some false, some false, none] := by decide +kernel

/-- **Een tweede inschrijving schuift de eerste niet op**: voor de bank telt de eerste die goed is gedaan. Was de eerste op de verkeerde plaats, dan telt de tweede. -/
theorem art1_116_eersteInschrijving :
    let p : Huwelijksvoorwaardenpartij := { wie := { geboren := ⟨1990, 1, 1⟩ } }
    let v (eerste : Goederenregisterplaats) : HuwelijkseVoorwaarden :=
      { akteOp := 100, huwelijk := 200, voorDeVoltrekking := true, een := p, ander := p, voltrokkenIn := some ⟨"Zwolle", .overijssel⟩, inschrijvingen := [{ plaats := eerste, op := 200 }, { plaats := .griffie .overijssel, op := 400 }] }
    [199, 200, 300, 400].map ((v (.griffie .overijssel)).tegenDerde true) = [false, true, true, true] ∧ [300, 399, 400].map ((v (.griffie .denHaag)).tegenDerde true) = [false, false, true] := by decide +kernel

/-- Art. 1:121: wat partijen niet kunnen afspreken. -/
@[artikel "1:121" 1, artikel "1:121" 2, artikel "1:121" 3]
structure Beding where
  /-- Lid 1. -/
  strijdMetDwingendRechtZedenOfOrde : Bool := false
  /-- Lid 2: de delen van de eerste en de tweede in de goederen van de gemeenschap; (1, 2) is een derde en twee derde. -/
  goederen : Nat × Nat := (1, 1)
  /-- Lid 2: hun delen in de schulden. -/
  schulden : Nat × Nat := (1, 1)
  /-- Lid 3: rechten uit ouderlijk gezag of van de langstlevende. -/
  wijktAfVanGezagOfLangstlevende : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:121: mag dit? Lid 2: "Zij kunnen niet bepalen dat een hunner tot een groter aandeel in de schulden zal zijn gehouden, dan zijn aandeel in de goederen der gemeenschap beloopt." -/
@[artikel "1:121" 1, artikel "1:121" 2, artikel "1:121" 3]
def Beding.toegestaan (b : Beding) : Bool :=
  !b.strijdMetDwingendRechtZedenOfOrde && !b.wijktAfVanGezagOfLangstlevende && decide (b.schulden.1 * (b.goederen.1 + b.goederen.2) ≤ b.goederen.1 * (b.schulden.1 + b.schulden.2)) &&
    decide (b.schulden.2 * (b.goederen.1 + b.goederen.2) ≤ b.goederen.2 * (b.schulden.1 + b.schulden.2))

/-- **Lid 2 laat maar één verdeling van de schulden over: precies die van de goederen.** Wie minder schulden krijgt dan zijn aandeel, geeft de ander er meer, en dat verbiedt hetzelfde lid. Een derde van de goederen en een derde van de schulden mag. -/
theorem art1_121_lid2_gelijk (b : Beding) (h : b.toegestaan = true) :
    b.schulden.1 * b.goederen.2 = b.goederen.1 * b.schulden.2 ∧ ({ goederen := (1, 2), schulden := (10, 20) } : Beding).toegestaan = true ∧ ({ goederen := (1, 2), schulden := (1, 3) } : Beding).toegestaan = false := by
  refine ⟨?_, by decide, by decide⟩
  simp only [Beding.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  have e : b.schulden.2 * b.goederen.1 = b.goederen.1 * b.schulden.2 := Nat.mul_comm _ _
  have f : b.goederen.2 * b.schulden.1 = b.schulden.1 * b.goederen.2 := Nat.mul_comm _ _
  have g : b.schulden.1 * b.goederen.1 = b.goederen.1 * b.schulden.1 := Nat.mul_comm _ _
  have i : b.schulden.2 * b.goederen.2 = b.goederen.2 * b.schulden.2 := Nat.mul_comm _ _
  simp only [Nat.mul_add] at h1 h2
  omega

/-- Art. 1:116, 1:120 en 1:121: kan dit beding op dag `op` aan een derde worden tegengeworpen? -/
@[artikel "1:116" 1, artikel "1:120" 2, artikel "1:121" 1]
def HuwelijkseVoorwaarden.bedingTegenDerde (v : HuwelijkseVoorwaarden) (b : Beding) (onkundig : Bool) (op : Dag) : Bool := b.toegestaan && v.tegenDerde onkundig op

/-- **Een verboden beding werkt niet, ook niet als het netjes is ingeschreven**: een bank hoeft zich niets aan te trekken van de afspraak dat de een alle goederen krijgt en de ander alle schulden. -/
theorem art1_121_ingeschreven (v : HuwelijkseVoorwaarden) (o : Bool) (op : Dag) :
    v.bedingTegenDerde { goederen := (1, 0), schulden := (0, 1) } o op = false ∧ v.bedingTegenDerde { wijktAfVanGezagOfLangstlevende := true } o op = false ∧
      v.bedingTegenDerde { strijdMetDwingendRechtZedenOfOrde := true } o op = false ∧ v.bedingTegenDerde {} o op = v.tegenDerde o op := by
  simp [HuwelijkseVoorwaarden.bedingTegenDerde, Beding.toegestaan]

/-! ## Verrekenbedingen: wanneer de regels gelden (art. 1:132) -/

/-- Een beding om te verrekenen. -/
@[artikel "1:132" 1]
structure Verrekenbeding where
  overInkomsten : Bool := true
  overVermogen : Bool := true
  bijHuwelijkseVoorwaarden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:132 lid 1: geldt afdeling 2? Op "huwelijkse voorwaarden die een of meer verplichtingen inhouden tot verrekening van inkomsten of van vermogen". -/
@[artikel "1:132" 1]
def Verrekenbeding.afdelingGeldt (b : Verrekenbeding) : Bool := b.bijHuwelijkseVoorwaarden && (b.overInkomsten || b.overVermogen)

/-- Waarover kan worden verrekend. -/
@[artikel "1:132" 1, artikel "1:133" 1, artikel "1:133" 2]
inductive Verrekensoort where
  /-- "inkomsten", zoals loon, winst of rente. -/
  | inkomsten
  /-- "vermogen", zoals een prijs in de loterij. Een goed dat van te verrekenen inkomsten is gekocht, telt ook bij een beding over alleen inkomsten mee (art. 1:136 lid 1, `Vermogenspost.verkregenMet`). -/
  | vermogen
  deriving DecidableEq, Repr

/-- Art. 1:132 lid 1 en 1:133 lid 2: ziet het beding hierop? "Verrekening van inkomsten of van vermogen": een beding over alleen inkomsten gaat niet over vermogen, en omgekeerd. -/
@[artikel "1:132" 1, artikel "1:133" 2]
def Verrekenbeding.omvat (b : Verrekenbeding) : Verrekensoort → Bool
  | .inkomsten => b.overInkomsten
  | .vermogen => b.overVermogen

/-- Hoe de echtgenoten iets afspraken. -/
@[artikel "1:132" 2, artikel "1:142" 2]
inductive Afwijkingsvorm where
  /-- "uitdrukkelijk of door de aard der bedingen". -/
  | huwelijkseVoorwaarden
  /-- "bij op schrift gestelde overeenkomst". -/
  | geschrift
  | mondeling
  deriving DecidableEq, Repr

/-- Een afwijking van een bepaling uit art. 1:132–1:143. -/
@[artikel "1:132" 2]
structure Afwijking where
  artikel : Nat
  lid : Nat := 1
  /-- Alleen van belang bij art. 1:142 lid 1. -/
  onderdeel : Option Char := none
  /-- Bij art. 1:141 lid 6: zij maken de termijn korter. -/
  verkortTermijn : Bool := false
  vorm : Afwijkingsvorm := .huwelijkseVoorwaarden
  deriving DecidableEq, Repr

/-- Art. 1:132 lid 2: mag het? Bij huwelijkse voorwaarden mag van de afdeling worden afgeweken, "tenzij anders is bepaald". Anders bepaald is het voor art. 1:138 lid 2, 1:139, 1:140 en 1:143, voor de termijn van art. 1:141 lid 6 ("kan niet
worden verkort"), en voor art. 1:142 lid 1: alleen onder b tot en met f, en daar volstaat een geschrift. Gekozen lezing: van onder a, g en h (overlijden, vermissing
en opheffing bij huwelijkse voorwaarden) kan ook bij huwelijkse voorwaarden niet worden afgeweken, want lid 2 zegt van welke onderdelen het wel kan. Andere lezing: lid 2 staat voor b tot en met f alleen een lichtere vorm toe, en voor a, g en h geldt art. 1:132
lid 2, want anders dan bij art. 1:138, 1:139, 1:140 en 1:143 staat er niet dat het niet kan. -/
@[artikel "1:132" 2, artikel "1:138" 2, artikel "1:139" 3, artikel "1:140" 3, artikel "1:141" 6, artikel "1:142" 2, artikel "1:143" 4]
def Afwijking.mag (a : Afwijking) : Bool :=
  decide (132 ≤ a.artikel) && decide (a.artikel ≤ 143) && match a.artikel, a.lid with
    | 138, 2 | 139, _ | 140, _ | 143, _ => false
    | 141, 6 => !a.verkortTermijn && a.vorm == .huwelijkseVoorwaarden
    | 142, 1 => a.onderdeel.any (['b', 'c', 'd', 'e', 'f'].contains ·) && a.vorm != .mondeling
    | _, _ => a.vorm == .huwelijkseVoorwaarden

/-- **De jaarlijkse opgave, de opheffing, het uitstel en de beschrijving zijn niet weg te contracteren, en de drie jaar om te vorderen zijn niet te verkorten**, wel te verlengen. Van de verdeling bij helfte kan wel worden afgeweken, maar alleen
in huwelijkse voorwaarden. -/
theorem art1_132_lid2_dwingend (v : Afwijkingsvorm) (l : Nat) :
    ({ artikel := 138, lid := 2, vorm := v } : Afwijking).mag = false ∧ ({ artikel := 139, lid := l, vorm := v } : Afwijking).mag = false ∧ ({ artikel := 140, lid := l, vorm := v } : Afwijking).mag = false ∧
      ({ artikel := 143, lid := l, vorm := v } : Afwijking).mag = false ∧ ({ artikel := 141, lid := 6, verkortTermijn := true, vorm := v } : Afwijking).mag = false ∧ ({ artikel := 141, lid := 6 } : Afwijking).mag = true ∧
      ({ artikel := 138 } : Afwijking).mag = true ∧ (({ artikel := 135, vorm := v } : Afwijking).mag = true ↔ v = .huwelijkseVoorwaarden) ∧ ({ artikel := 121, vorm := v } : Afwijking).mag = false ∧
      ({ artikel := 142, onderdeel := some 'g', vorm := v } : Afwijking).mag = false := by
  refine ⟨?_, by simp [Afwijking.mag], by simp [Afwijking.mag], by simp [Afwijking.mag], ?_, by decide, by decide, ?_, ?_, ?_⟩ <;> cases v <;> decide

/-- **Art. 1:132 lid 2 gaat over deze afdeling, van art. 1:132 tot en met 1:143, en niet over de artikelen ervoor of erna.** Van art. 1:142 lid 1 als geheel kan niet worden afgeweken, alleen van de onderdelen b tot en met f. -/
theorem art1_132_lid2_afdeling (v : Afwijkingsvorm) :
    [131, 132, 133, 137, 144].map (fun n => ({ artikel := n } : Afwijking).mag) = [false, true, true, true, false] ∧ ({ artikel := 142, vorm := v } : Afwijking).mag = false ∧
      ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'].map (fun o => ({ artikel := 142, onderdeel := some o, vorm := .geschrift } : Afwijking).mag) = [false, true, true, true, true, true, false, false] := by
  cases v <;> decide

/-! ### Het peilmoment (art. 1:142) -/

/-- Onder welk onderdeel van art. 1:142 lid 1 dit einde valt. De gevallen lopen gelijk met art. 1:99 lid 1; b, c, d en f noemen allemaal het tijdstip waarop het verzoek is ingediend. -/
@[artikel "1:142" 1]
def Gemeenschapseinde.onderdeel142 : Gemeenschapseinde → Char
  | .overlijden _ => 'a'
  | .verzoek .. => 'b'
  | .wederzijdsGoedvinden .. => 'e'
  | .vermissingEnNieuwHuwelijk .. => 'g'
  | .huwelijkseVoorwaarden _ => 'h'

/-- Art. 1:142: het tijdstip waarop het te verrekenen vermogen wordt bepaald. `afgesproken`: een andere dag, en hoe zij die afspraken; die telt alleen als lid 2 het toelaat. -/
@[artikel "1:142" 1, artikel "1:142" 2]
def art1_142_peildatum (e : Gemeenschapseinde) (afgesproken : Option (Afwijkingsvorm × Dag) := none) : Dag :=
  match afgesproken with
  | some (vorm, d) => if ({ artikel := 142, onderdeel := some e.onderdeel142, vorm := vorm } : Afwijking).mag then d else e.ontbondenOp
  | none => e.ontbondenOp

/-- **Lid 2 laat op schrift een andere peildatum toe voor b tot en met f, niet bij overlijden, vermissing of een opheffing bij huwelijkse voorwaarden**, ook niet in huwelijkse voorwaarden (gekozen lezing bij `Afwijking.mag`). Een mondelinge afspraak
telt nooit. Zonder afspraak valt de datum samen met die van de
gemeenschap. -/
@[artikel "1:142" 2]
theorem art1_142_alsGemeenschap (e : Gemeenschapseinde) (d u x : Dag) (v : Afwijkingsvorm) :
    art1_142_peildatum e = e.ontbondenOp ∧ art1_142_peildatum e (some (.mondeling, x)) = e.ontbondenOp ∧ art1_142_peildatum (.verzoek d u) (some (.geschrift, x)) = x ∧
      art1_142_peildatum (.wederzijdsGoedvinden d u) (some (.geschrift, x)) = x ∧ art1_142_peildatum (.verzoek d u) (some (.huwelijkseVoorwaarden, x)) = x ∧ art1_142_peildatum (.overlijden d) (some (v, x)) = d ∧
      art1_142_peildatum (.vermissingEnNieuwHuwelijk d u) (some (v, x)) = d ∧ art1_142_peildatum (.huwelijkseVoorwaarden d) (some (v, x)) = d := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · cases e <;> rfl
  all_goals cases v <;> rfl

/-! ### Wat wordt verrekend, en hoeveel (art. 1:133–1:137) -/

/-- Waar een goed in het vermogen van een echtgenoot vandaan komt. -/
@[artikel "1:133" 2, artikel "1:134"]
inductive Vermogensherkomst where
  /-- Inkomsten, of vermogen dat niet onder de andere gevallen valt. -/
  | gewoon
  /-- "krachtens erfopvolging bij versterf, making, lastbevoordeling of gift". -/
  | erfenisOfGift
  /-- "de vruchten daaruit". -/
  | vruchtVanErfenisOfGift
  /-- "de voor dat vermogen of voor die vruchten in de plaats getreden goederen", zoals een huis dat van een erfenis is gekocht. -/
  | inPlaatsVanErfenisOfGift
  /-- Lid 2, derde zin: de rechten uit Boek 4 die daar zijn genoemd, zoals de legitieme. -/
  | rechtUitBoek4
  deriving DecidableEq, Repr

/-- Een schuld die is aangegaan "in verband met de verwerving van een goed". -/
@[artikel "1:136" 1]
structure Verwervingsschuld where
  bedrag : Nat
  /-- Het deel van de schuld dat tot het te verrekenen vermogen "wordt gerekend". -/
  gerekend : Nat := 0
  /-- Wat van de rest uit het te verrekenen vermogen "is afgelost of betaald". -/
  afgelost : Nat := 0
  deriving DecidableEq, Repr

/-- Hoe een goed is betaald. -/
@[artikel "1:136" 1]
structure Verwerving where
  tegenprestatie : Nat
  /-- "het bij de verkrijging uit het te verrekenen vermogen aangewende gedeelte". -/
  uitTeVerrekenen : Nat := 0
  schulden : List Verwervingsschuld := []
  /-- Art. 1:134: is het goed voor een deel geschonken, zoals bij koop onder de waarde: hoeveel het toen meer waard was dan de tegenprestatie; is het
  gewoon gekocht, dan 0. Verplicht in te vullen, want `Vermogenspost.teVerrekenenDeel` rekent ermee als de gever verrekening uitsloot (herkomst `.erfenisOfGift`). -/
  geschonken : Nat
  deriving DecidableEq, Repr

/-- Art. 1:136 lid 1: welk deel van de tegenprestatie komt uit het te verrekenen vermogen? Een schuld telt mee "voor zover de schuld daartoe wordt gerekend of daaruit is afgelost of betaald". Nooit meer dan de hele tegenprestatie. -/
@[artikel "1:136" 1]
def Verwerving.aangewend (v : Verwerving) : Nat := min v.tegenprestatie (v.uitTeVerrekenen + (v.schulden.map fun s => min s.bedrag (s.gerekend + s.afgelost)).sum)

/-- Art. 1:136 lid 1: voor welk bedrag het goed tot het te verrekenen vermogen hoort: het aangewende gedeelte "gedeeld door de totale tegenprestatie", naar de waarde van het goed op het peilmoment. -/
@[artikel "1:136" 1]
def art1_136_aandeel (waardeNu : Nat) (v : Verwerving) : Nat := waardeNu * v.aangewend / v.tegenprestatie

/-- Een post in het vermogen van een echtgenoot. -/
@[artikel "1:133" 2, artikel "1:134"]
structure Vermogenspost where
  waarde : Nat
  /-- Inkomsten of vermogen; van belang als het beding maar over een van de twee gaat. -/
  soort : Verrekensoort := .vermogen
  tijdensVerrekenplicht : Bool := true
  herkomst : Vermogensherkomst := .gewoon
  /-- Wat de voorwaarden over deze post bepalen (art. 1:132 lid 2): `some true`: hij telt mee, `some false`: niet, `none`: zij zwijgen. -/
  volgensVoorwaarden : Option Bool := none
  /-- Art. 1:136 lid 1: hoe het goed is betaald, als er een tegenprestatie was en vaststaat welk deel uit te verrekenen vermogen kwam. -/
  verkregenMet : Option Verwerving := none
  /-- Art. 1:134: "bij uiterste wilsbeschikking of bij de gift" is bepaald dat niet wordt verrekend. -/
  uitgeslotenDoorGever : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:134: op welk vermogen kan een erflater of gever verrekening uitsluiten? Op wat "krachtens erfopvolging bij versterf, making, lastbevoordeling of gift" is verkregen "en van de vruchten daarvan". De rechten uit Boek 4 staan er niet bij.
Gekozen lezing: de goederen die in de plaats zijn getreden ook niet, want art. 1:133 lid 2 noemt die wel. Andere lezing: de uitsluiting gaat op die goederen over. -/
@[artikel "1:134"]
def Vermogensherkomst.uitTeSluiten : Vermogensherkomst → Bool
  | .erfenisOfGift | .vruchtVanErfenisOfGift => true
  | _ => false

/-- Art. 1:133 lid 2 en 1:134: telt de post mee bij dit beding? Zonder nadere bepaling over de post alleen wat het beding omvat. Is het goed met te verrekenen vermogen gekocht, dan gaat art. 1:136 voor; zie `Vermogenspost.teVerrekenenDeel`. -/
@[artikel "1:132" 1, artikel "1:133" 2, artikel "1:134"]
def Vermogenspost.telt (p : Vermogenspost) (b : Verrekenbeding := {}) : Bool :=
  p.volgensVoorwaarden.getD (b.omvat p.soort && p.tijdensVerrekenplicht && p.herkomst == .gewoon) && !(p.uitgeslotenDoorGever && p.herkomst.uitTeSluiten)

/-- **Een huis dat van een erfenis is gekocht, telt net zo min mee als de erfenis zelf.** Bepalen de voorwaarden dat alles meetelt, dan kan de erflater zijn erfenis en de rente daarop daarbuiten houden, maar de legitieme niet; dat goed heeft de
dochter niet van hem gekregen maar opgeëist. -/
theorem art1_133_134_herkomst (w : Nat) (t : Bool) :
    let telt (h : Vermogensherkomst) (voorwaarden : Option Bool) (uitgesloten : Bool) := ({ waarde := w, herkomst := h, volgensVoorwaarden := voorwaarden, uitgeslotenDoorGever := uitgesloten } : Vermogenspost).telt
    let alle : List Vermogensherkomst := [.gewoon, .erfenisOfGift, .vruchtVanErfenisOfGift, .inPlaatsVanErfenisOfGift, .rechtUitBoek4]
    alle.map (telt · none t) = [true, false, false, false, false] ∧ alle.map (telt · (some true) false) = [true, true, true, true, true] ∧ alle.map (telt · (some true) true) = [true, false, false, true, true] ∧
      ({ waarde := w, tijdensVerrekenplicht := false } : Vermogenspost).telt = false := by cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 1:133 lid 2, 1:134 en 1:136 lid 1: voor welk bedrag de post tot het te verrekenen vermogen hoort. Is het goed "onder aanwending van te verrekenen vermogen" verkregen, dan voor het aandeel van art. 1:136, ook als het beding alleen over inkomsten gaat;
bepalen de voorwaarden dat de post meetelt, dan telt hij helemaal (art. 1:132 lid 2), maar sloot de gever verrekening uit, dan blijft het aandeel van art. 1:136 staan en telt van de rest alleen wat is
gekocht, naar de verhouding bij de verkrijging tussen de tegenprestatie en de gift (`Verwerving.geschonken`): art. 1:134 houdt alleen de gift erbuiten, voor zover die niet al volgens art. 1:136 meetelt. Anders telt hij helemaal of niet. Gekozen lezing: art. 1:136 telt alleen de tegenprestatie, dus is een goed voor een deel geschonken, dan blijft de gift niet
apart. Andere lezing: het geschonken deel blijft er volgens art. 1:133 lid 2 en 1:134 buiten. -/
@[artikel "1:132" 2, artikel "1:133" 2, artikel "1:134", artikel "1:136" 1]
def Vermogenspost.teVerrekenenDeel (p : Vermogenspost) (b : Verrekenbeding := {}) : Nat :=
  match p.volgensVoorwaarden, p.verkregenMet with
  | none, some v => art1_136_aandeel p.waarde v
  | some true, some v => if p.telt b then p.waarde else
      art1_136_aandeel p.waarde v + (p.waarde - art1_136_aandeel p.waarde v) * v.tegenprestatie / (v.tegenprestatie + v.geschonken)
  | _, _ => if p.telt b then p.waarde else 0

/-- Wat een echtgenoot aan te verrekenen vermogen heeft. Houden de voorwaarden geen verrekenplicht in, dan niets. -/
@[artikel "1:132" 1, artikel "1:133" 2, artikel "1:136" 1]
def teVerrekenen (b : Verrekenbeding) (ps : List Vermogenspost) : Nat := if b.afdelingGeldt then (ps.map (·.teVerrekenenDeel b)).sum else 0

/-- **Sluiten zij alleen de gemeenschap uit, zonder verrekenbeding, dan valt er niets te verrekenen.** Is alleen verrekening van inkomsten afgesproken, dan telt het loon mee, maar een prijs in de loterij niet, tenzij de voorwaarden dat zeggen; bij een
beding over alleen vermogen is het andersom. -/
theorem art1_132_lid1_koudeUitsluiting (ps : List Vermogenspost) (w : Nat) :
    let prijs : Vermogenspost := { waarde := w }
    let loon : Vermogenspost := { waarde := w, soort := .inkomsten }
    teVerrekenen { overInkomsten := false, overVermogen := false } ps = 0 ∧ teVerrekenen { bijHuwelijkseVoorwaarden := false } ps = 0 ∧ teVerrekenen { overVermogen := false } [prijs] = 0 ∧ teVerrekenen { overVermogen := false } [loon] = w ∧
      teVerrekenen { overInkomsten := false } [prijs] = w ∧ teVerrekenen { overInkomsten := false } [loon] = 0 ∧ teVerrekenen {} [prijs, loon] = w + w ∧
      teVerrekenen { overVermogen := false } [{ prijs with volgensVoorwaarden := some true }] = w := by simp [teVerrekenen, Vermogenspost.teVerrekenenDeel, Verrekenbeding.afdelingGeldt, Vermogenspost.telt, Verrekenbeding.omvat, Vermogensherkomst.uitTeSluiten]

/-- Art. 1:137 lid 2: ontstaan "over en weer opeisbare vorderingen", dan worden zij van rechtswege met elkaar verrekend "tot aan hun gemeenschappelijk beloop". Wat ieder dan nog moet betalen. -/
@[artikel "1:137" 2]
def art1_137_lid2_verrekend (eersteSchuldig tweedeSchuldig : Nat) (beideOpeisbaar : Bool) : Nat × Nat :=
  if beideOpeisbaar then (eersteSchuldig - tweedeSchuldig, tweedeSchuldig - eersteSchuldig) else (eersteSchuldig, tweedeSchuldig)

/-- Art. 1:133 lid 1, 1:135 lid 1 en 1:137 lid 1 en 2: verrekening is wederkerig, bij helfte en in geld. Ieder is de ander de helft van zijn te verrekenen vermogen schuldig. Wat de eerste en wat de tweede betaalt. -/
@[artikel "1:133" 1, artikel "1:135" 1, artikel "1:137" 1, artikel "1:137" 2]
def art1_135_betaling (eerste tweede : Nat) (beideOpeisbaar : Bool := true) : Nat × Nat := art1_137_lid2_verrekend (eerste / 2) (tweede / 2) beideOpeisbaar

/-- **Na de verrekening hebben beiden evenveel** (op een cent afronding na), wie van de twee ook het meeste had, en hoogstens een van beiden betaalt. Zijn de vorderingen nog niet allebei opeisbaar, dan betaalt ieder zijn eigen deel, met dezelfde
uitkomst. -/
theorem art1_135_gelijk (a b : Nat) (o : Bool) :
    let p := art1_135_betaling a b o
    a - p.1 + p.2 ≤ b - p.2 + p.1 + 1 ∧ b - p.2 + p.1 ≤ a - p.1 + p.2 + 1 ∧ ((art1_135_betaling a b).1 = 0 ∨ (art1_135_betaling a b).2 = 0) ∧ art1_135_betaling a b false = (a / 2, b / 2) := by
  cases o <;> simp [art1_135_betaling, art1_137_lid2_verrekend] <;> omega

vereist WetboekVanBurgerlijkeRechtsvordering art "677" voor art1_135_betaling omdat "art. 1:135 lid 2: verdeling volgens art. 677–680 Rv"

/-- Art. 1:135 lid 3: wat hij aan de ander vergoedt voor een goed. Wie een te verrekenen goed "opzettelijk [...] verzwijgt, zoek maakt of verborgen houdt waardoor de waarde daarvan niet in de verrekening is betrokken", betaalt de hele waarde; anders
is het de helft. Hoort het goed maar voor een deel tot het te verrekenen vermogen (art. 1:136 lid 1), dan gaat het om dat deel, en zonder verrekenbeding in huwelijkse voorwaarden is er niets te vergoeden (`teVerrekenen`). -/
@[artikel "1:132" 1, artikel "1:135" 1, artikel "1:135" 3, artikel "1:136" 1]
def art1_135_lid3_vergoeding (p : Vermogenspost) (opzettelijkVerborgen daardoorNietVerrekend : Bool) (b : Verrekenbeding := {}) : Nat :=
  if opzettelijkVerborgen && daardoorNietVerrekend then teVerrekenen b [p] else teVerrekenen b [p] / 2

/-- **Verzwijgen loont nooit**: het kost minstens evenveel als eerlijk opgeven. Komt het spaargeld nog voor de afrekening boven water, dan wordt het gewoon gedeeld, en wie een erfenis verzwijgt die niet meetelt, of een prijs bij een beding over alleen
inkomsten, is daarvoor niets schuldig. -/
theorem art1_135_verzwijgen (p : Vermogenspost) (o d : Bool) :
    art1_135_lid3_vergoeding p false d ≤ art1_135_lid3_vergoeding p o d ∧ art1_135_lid3_vergoeding p true false = art1_135_lid3_vergoeding p false false ∧ art1_135_lid3_vergoeding { waarde := 1000 } true true = 1000 ∧
      art1_135_lid3_vergoeding { waarde := 1000 } true false = 500 ∧ art1_135_lid3_vergoeding { waarde := 1000, herkomst := .erfenisOfGift } true true = 0 ∧
      art1_135_lid3_vergoeding { waarde := 1000 } true true { overVermogen := false } = 0 := by
  refine ⟨?_, by simp [art1_135_lid3_vergoeding], by decide, by decide, by decide, by decide⟩
  simp only [art1_135_lid3_vergoeding]
  cases o <;> cases d <;> simp <;> omega

/-- **Wie een goed verzwijgt, vergoedt precies wat hij had moeten verrekenen, nooit meer**: bij een mondelinge afspraak of zonder verrekenbeding dus niets. -/
theorem art1_135_lid3_nietMeer (p : Vermogenspost) (b : Verrekenbeding) (o d : Bool) :
    art1_135_lid3_vergoeding p o d b ≤ teVerrekenen b [p] ∧ art1_135_lid3_vergoeding p true true b = teVerrekenen b [p] ∧ art1_135_lid3_vergoeding p o d { b with bijHuwelijkseVoorwaarden := false } = 0 ∧
      art1_135_lid3_vergoeding p o d { b with overInkomsten := false, overVermogen := false } = 0 := by
  refine ⟨?_, by simp [art1_135_lid3_vergoeding], by simp [art1_135_lid3_vergoeding, teVerrekenen, Verrekenbeding.afdelingGeldt], by simp [art1_135_lid3_vergoeding, teVerrekenen, Verrekenbeding.afdelingGeldt]⟩
  simp only [art1_135_lid3_vergoeding]
  split <;> omega

/-- **Koopt iemand een huis voor de helft van de waarde van zijn vader en betaalt hij alles van zijn loon, dan telt het hele huis mee**, ook al is de andere helft een gift waarvan de vader verrekening uitsloot (gekozen lezing). Is niets uit
te verrekenen vermogen betaald, dan telt het voor niets mee. Bepalen de voorwaarden dat het huis meetelt, dan houdt de uitsluiting alleen de gift erbuiten, voor zover die niet al volgens art. 1:136 meetelt: betaalde hij alles van spaargeld van voor het huwelijk, dan telt de gekochte helft, en kwam de helft van de prijs uit zijn loon,
dan telt driekwart. Zonder uitsluiting telt het dan altijd helemaal. -/
theorem art1_136_deelsGeschonken (w : Nat) :
    let huis (uitLoon : Nat) : Vermogenspost := { waarde := w, herkomst := .erfenisOfGift, uitgeslotenDoorGever := true, verkregenMet := some { tegenprestatie := 150000, uitTeVerrekenen := uitLoon, geschonken := 150000 } }
    (huis 150000).teVerrekenenDeel = w ∧ (huis 0).teVerrekenenDeel = 0 ∧ { huis 150000 with volgensVoorwaarden := some true }.teVerrekenenDeel = w ∧ { huis 0 with volgensVoorwaarden := some true }.teVerrekenenDeel = w / 2 ∧
      { huis 75000 with waarde := 300000, volgensVoorwaarden := some true }.teVerrekenenDeel = 225000 ∧
      { huis 0 with volgensVoorwaarden := some true, uitgeslotenDoorGever := false }.teVerrekenenDeel = w := by
  simp [Vermogenspost.teVerrekenenDeel, Vermogenspost.telt, Vermogensherkomst.uitTeSluiten, art1_136_aandeel, Verwerving.aangewend]
  omega

/-- **Een beding dat een goed laat meetellen, maakt nooit dat er minder wordt verrekend dan wanneer de voorwaarden zwijgen**, wat de gever ook uitsloot. -/
theorem art1_132_lid2_nooitMinder (p : Vermogenspost) (b : Verrekenbeding) :
    { p with volgensVoorwaarden := none }.teVerrekenenDeel b ≤ { p with volgensVoorwaarden := some true }.teVerrekenenDeel b := by
  have k (v : Verwerving) : art1_136_aandeel p.waarde v ≤ p.waarde :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm v.tegenprestatie]; exact Nat.mul_le_mul_left _ (Nat.min_le_left ..))
  cases p.verkregenMet with
  | some v => simp only [Vermogenspost.teVerrekenenDeel]; split <;> simp [k]
  | none =>
    cases p.herkomst <;> simp [Vermogenspost.teVerrekenenDeel, Vermogenspost.telt, Vermogensherkomst.uitTeSluiten] <;> split <;> simp

/-- **Koopt hij van zijn nooit verrekende loon een huis, dan hoort dat huis bij de verrekening, ook als alleen verrekening van inkomsten is afgesproken**, en verzwijgt hij het, dan is hij de hele waarde kwijt. Kwam de helft van de prijs uit een erfenis, dan telt
de andere helft mee, ook bij een beding over al het vermogen; kwam alles daaruit, dan niets. De voorwaarden kunnen anders bepalen. -/
theorem art1_136_huisVanLoon (w : Nat) :
    let huis (uitLoon : Nat) : Vermogenspost := { waarde := w, verkregenMet := some { tegenprestatie := 300000, uitTeVerrekenen := uitLoon, geschonken := 0 } }
    let inkomsten : Verrekenbeding := { overVermogen := false }
    teVerrekenen inkomsten [huis 300000] = w ∧ art1_135_lid3_vergoeding (huis 300000) true true inkomsten = w ∧ art1_135_lid3_vergoeding (huis 300000) false true inkomsten = w / 2 ∧ teVerrekenen inkomsten [huis 150000] = w / 2 ∧
      teVerrekenen {} [huis 150000] = w / 2 ∧ teVerrekenen {} [huis 0] = 0 ∧ teVerrekenen {} [{ huis 300000 with volgensVoorwaarden := some false }] = 0 := by
  simp [art1_135_lid3_vergoeding, teVerrekenen, Vermogenspost.teVerrekenenDeel, Vermogenspost.telt, Verrekenbeding.afdelingGeldt, art1_136_aandeel, Verwerving.aangewend]
  all_goals omega

/-- **Spraken de echtgenoten af de gemeenschap voorlopig niet te verdelen, dan kan geen van beiden dat na de ontbinding of samen met het verzoek vorderen** (art. 1:99 lid 4 met 3:178 lid 5). Een afspraak die alleen de ander met iemand sloot, bindt hem niet, en na het tijdvak kan het weer. -/
theorem art1_99_lid4_afspraak (p : Huwelijkspartner) (tegelijk : Bool) : let afspraak (ps : List Huwelijkspartner) : List Verdelingsuitsluiting := [{ partijen := some (ps.map (·.naam)), van := 100, tot := 1000 }]
    art1_99_verdelingVorderen p.naam true tegelijk (afspraak [.eerste, .tweede]) 500 = false ∧ art1_99_verdelingVorderen p.naam false tegelijk (afspraak [.eerste, .tweede]) 500 = false ∧
      art1_99_verdelingVorderen p.naam true tegelijk (afspraak [p.ander]) 500 = true ∧ art1_99_verdelingVorderen p.naam true tegelijk (afspraak [.eerste, .tweede]) 1001 = true := by
  cases p <;> cases tegelijk <;> decide +kernel

/-- Wie er bij de verrekening voor een echtgenoot staat, en hoe hij meedoet. -/
@[artikel "1:135" 2, artikel "3:183" 1, artikel "3:195" 1]
inductive Verrekenzijde where
  | zelf (d : Deelname)
  /-- Hij is overleden: al zijn erfgenamen, ieder onder een eigen naam. Een langstlevende die ook erft, staat alleen als echtgenoot. -/
  | erfgenamen (es : List (String × Deelname))
  deriving DecidableEq, Repr

/-- Wie er van deze kant moeten meewerken, met hoe zij dat doen. -/
@[artikel "1:135" 2, artikel "3:195" 1]
def Verrekenzijde.deelnemers (z : Verrekenzijde) (p : Huwelijkspartner) : List (Medewerker × Deelname) := match z with
  | .zelf d => [(.deelgenoot p.naam, d)]
  | .erfgenamen es => es.map fun e => (.deelgenoot e.1, e.2)

/-- Doet er van deze kant iemand niet mee? -/
@[artikel "1:135" 2, artikel "3:181" 1]
def Verrekenzijde.weigert (z : Verrekenzijde) (p : Huwelijkspartner) : Bool := (z.deelnemers p).any (·.2 == .afwezig)

/-- Een uitgevoerde verrekening, met wat er misging. -/
@[artikel "1:135" 2]
structure Verrekening where
  einde : Gemeenschapseinde
  /-- Art. 1:142 lid 2: een afgesproken peildatum. -/
  afgesproken : Option (Afwijkingsvorm × Dag) := none
  /-- Wat de benadeelde toekwam en wat hij kreeg, naar de waarde op deze dag. -/
  waardering : Dag → Toedeling
  verrekendOp : Dag
  /-- Hoe de ene echtgenoot eraan meedeed, of zijn erfgenamen. -/
  eerste : Verrekenzijde := .zelf .vrijBeheer
  /-- Hoe de andere echtgenoot eraan meedeed, of zijn erfgenamen. -/
  tweede : Verrekenzijde := .zelf .vrijBeheer
  notarieel : Bool := false
  /-- Art. 3:183 lid 2: de kantonrechter keurde haar goed. -/
  goedgekeurd : Bool := false
  /-- Art. 3:183 lid 2, "tenzij de rechter anders bepaalt": er is geen notariële akte nodig. -/
  rechterZonderAkte : Bool := false
  /-- Art. 3:183 lid 2, "tenzij de rechter anders bepaalt": er is geen goedkeuring nodig. -/
  rechterZonderGoedkeuring : Bool := false
  /-- Art. 3:195 lid 1: de dag waarop de verrekening ter kennis kwam van degene die niet meedeed en haar wil laten vernietigen. -/
  bekendAanAfwezige : Option Dag := none
  /-- Art. 3:196 lid 1, aanhef: zij is vernietigbaar op een algemene grond, zoals bedrog of bedreiging. -/
  algemeneGrond : Bool := false
  /-- Wat de ander heeft bijgelegd om vernietiging te voorkomen. -/
  bijgelegd : Nat := 0

/-- Art. 1:135 lid 2: de toedeling, gemeten op "de in artikel 142 genoemde tijdstippen", en niet op de dag van de verrekening zoals bij een verdeling (art. 3:196 lid 3). -/
@[artikel "1:135" 2, artikel "1:142" 1]
def Verrekening.toedeling (v : Verrekening) : Toedeling := v.waardering (art1_142_peildatum v.einde v.afgesproken)

/-- Art. 1:135 lid 2 met art. 3:196, 3:197 en 3:200: kan de benadeelde op dag `op` vernietiging vragen? Voor meer dan een kwart benadeeld, binnen drie jaar, en de ander heeft niet alles bijgelegd wat ontbrak. -/
@[artikel "1:135" 2, artikel "3:196" 1, artikel "3:197", artikel "3:200"]
def Verrekening.aantastbaar (v : Verrekening) (op : Dag) : Bool :=
  v.toedeling.vernietigbaar && decide (v.bijgelegd < v.toedeling.bijTeLeggen) && decide (op ≤ vernietigingVerdelingLaatsteDag v.verrekendOp)

/-- **Voor de benadeling telt de waarde op de peildatum.** Aandelen zijn bij het verzoek om te scheiden € 100.000 waard en bij de verrekening nog € 60.000: wie toen € 60.000 kreeg, is benadeeld. Een koersval vóór de peildatum helpt niet. Na drie jaar
is het te laat, en ook als de ander het tekort bijlegt is er niets meer te vernietigen; de helft bijleggen is niet genoeg. -/
theorem art1_135_lid2_peildatum :
    let v (kelderdeOp : Datum) : Verrekening :=
      { einde := .verzoek (Datum.nr ⟨2024, 1, 10⟩) (Datum.nr ⟨2024, 8, 1⟩), verrekendOp := Datum.nr ⟨2024, 10, 1⟩, waardering := fun d => { toekomend := if d < kelderdeOp.nr then 100000 else 60000, gekregen := 60000 } }
    (v ⟨2024, 6, 1⟩).aantastbaar (Datum.nr ⟨2027, 10, 1⟩) = true ∧ (v ⟨2024, 6, 1⟩).aantastbaar (Datum.nr ⟨2027, 10, 2⟩) = false ∧ (v ⟨2024, 1, 5⟩).aantastbaar (Datum.nr ⟨2025, 1, 1⟩) = false ∧
      { v ⟨2024, 6, 1⟩ with bijgelegd := 20000 }.aantastbaar (Datum.nr ⟨2025, 1, 1⟩) = true ∧ { v ⟨2024, 6, 1⟩ with bijgelegd := 40000 }.aantastbaar (Datum.nr ⟨2025, 1, 1⟩) = false ∧
      { v ⟨2024, 6, 1⟩ with afgesproken := some (.geschrift, Datum.nr ⟨2024, 7, 1⟩) }.aantastbaar (Datum.nr ⟨2025, 1, 1⟩) = false := by decide +kernel

/-- Art. 1:135 lid 2 met art. 3:195 lid 1: wie er aan de verrekening moeten meewerken, met hoe zij dat deden: beide echtgenoten, of na een overlijden de erfgenamen in de plaats van de overledene. -/
@[artikel "1:135" 2, artikel "3:195" 1]
def Verrekening.deelnemers (v : Verrekening) : List (Medewerker × Deelname) := v.eerste.deelnemers .eerste ++ v.tweede.deelnemers .tweede

/-- Art. 1:135 lid 2 met art. 3:195 lid 1: alle personen wier medewerking nodig is. -/
@[artikel "1:135" 2, artikel "3:195" 1]
def Verrekening.nodig (v : Verrekening) : List Medewerker := v.deelnemers.map (·.1)

/-- Art. 1:135 lid 2 met art. 3:183: de vorm. Beheren allen hun goederen vrij, dan staat die vrij. -/
@[artikel "1:135" 2, artikel "3:183" 1, artikel "3:183" 2]
def Verrekening.vorm (v : Verrekening) : Verdelingsvorm := vereisteVerdelingsvorm (v.deelnemers.map (·.2)) v.rechterZonderAkte v.rechterZonderGoedkeuring

/-- Art. 1:135 lid 2 met art. 3:195 lid 1: wie van hen meewerkte. -/
@[artikel "1:135" 2, artikel "3:195" 1]
def Verrekening.meegewerkt (v : Verrekening) : List Medewerker := (v.deelnemers.filter (·.2 != .afwezig)).map (·.1)

/-- Art. 3:183 lid 2: is aan deze vorm voldaan? -/
@[artikel "1:135" 2, artikel "3:183" 2]
def Verdelingsvorm.nageleefd (vorm : Verdelingsvorm) (notarieel goedgekeurd : Bool) : Bool := match vorm with
  | .vormvrij => true
  | .notarieel => notarieel
  | .metGoedkeuring => goedgekeurd
  | .notarieelMetGoedkeuring => notarieel && goedgekeurd

/-- Art. 1:135 lid 2 met art. 3:183 en 3:195 lid 1: is de verrekening geldig, gelet op wie meededen en op de vorm? Doet iemand niet mee, dan is zij nietig, of met een notariële akte vernietigbaar. Deed iemand mee die zijn goederen niet vrij beheert, maar niet in de vorm van art. 3:183
lid 2, dan is zij nietig volgens art. 3:39. Gekozen lezing: ook als de ander niet meedeed, want die vorm beschermt wie wel meedeed. Andere lezing: art. 3:195 lid 1 regelt de verrekening waaraan niet allen meededen volledig, en met een notariële akte is zij dan
alleen vernietigbaar. -/
@[artikel "1:135" 2, artikel "3:183" 2, artikel "3:195" 1, artikel "3:39"]
def Verrekening.geldigheid (v : Verrekening) : Geldigheid :=
  let vormVoorAanwezigen := vereisteVerdelingsvorm ((v.deelnemers.map (·.2)).filter (· != .afwezig)) v.rechterZonderAkte v.rechterZonderGoedkeuring
  if !vormVoorAanwezigen.nageleefd v.notarieel v.goedgekeurd then (Gebrek.vorm none).gevolg .meerzijdig else art3_195_geldigheid v.nodig v.meegewerkt v.notarieel

/-- Art. 1:135 lid 2 met art. 3:195 lid 1 en 3:200: kan wie niet meedeed, een notariële verrekening op dag `op` laten vernietigen? Tot een jaar nadat hij ervan hoorde, en hoogstens tot drie jaar na de verrekening. -/
@[artikel "1:135" 2, artikel "3:195" 1, artikel "3:200"]
def Verrekening.afwezigeKanVernietigen (v : Verrekening) (op : Dag) : Bool := v.geldigheid == .vernietigbaar && decide (op ≤ vernietigingVerdelingLaatsteDag v.verrekendOp v.bekendAanAfwezige)

/-- Art. 1:135 lid 2 met art. 3:181: werkt iemand niet mee aan een bevolen verrekening, dan benoemt de rechter op verzoek van de meest gerede partij een onzijdig persoon die hem vertegenwoordigt, als dat niet al bij het bevel is gebeurd. Weigert er van beide kanten iemand, dan zijn hun belangen
tegenstrijdig en krijgt "ieder van hen" er een. Weigeren alleen erfgenamen van dezelfde echtgenoot, dan volstaat er een voor hen samen, tenzij ook hun belangen botsen (`erfgenamenTegenstrijdig`). -/
@[artikel "1:135" 2, artikel "3:181" 1]
def Verrekening.onzijdigePersonen (v : Verrekening) (bevolen verzoekMeestGeredePartij : Bool) (alBenoemdBijBevel erfgenamenTegenstrijdig : Bool := false) : Nat :=
  art3_181_aantalOnzijdigePersonen bevolen verzoekMeestGeredePartij alBenoemdBijBevel v.nodig v.meegewerkt ((v.eerste.weigert .eerste && v.tweede.weigert .tweede) || erfgenamenTegenstrijdig)

/-- Art. 1:135 lid 2 met art. 3:181 lid 2: geldt deze regel voor de voogd ook voor de onzijdige persoon bij een verrekening? Hij neemt in ontvangst wat aan zijn vertegenwoordigde toekomt, en voert daarover het bewind tot hij het afgeeft. -/
@[artikel "1:135" 2, artikel "3:181" 2]
def art1_135_lid2_voogdregelGeldt (ontvangen afgegeven : Bool) (artikelnummer : Nat) (lid : Nat := 1) : Bool := art3_181_voogdregelGeldt ontvangen afgegeven artikelnummer lid

/-- Art. 1:135 lid 2 met art. 3:181 lid 3: wat de onzijdige persoon bij een verrekening verdient, en wie dat betaalt: de `rechthebbende` voor wie hij optrad. -/
@[artikel "1:135" 2, artikel "3:181" 3]
def art1_135_lid2_beloning (verzoekVanOnzijdigePersoon : Bool) (rechter benoemdDoor rechthebbende : String) (vastgesteld : Nat) : Option (String × Nat) := art3_181_beloning verzoekVanOnzijdigePersoon rechter benoemdDoor rechthebbende vastgesteld

/-- **Wie voor de weigerende echtgenoot het verrekende geld ontvangt, beheert het tot hij het afgeeft**, en heeft voor een belangrijke stap de machtiging van art. 1:345 nodig. Zijn loon komt niet uit art. 1:358 lid 3, maar stelt de rechter die hem benoemde op zijn verzoek vast, ten laste van die echtgenoot. -/
theorem art1_135_lid2_onzijdigePersoon (n l b : Nat) : let betaler := Huwelijkspartner.tweede.naam
    art1_135_lid2_voogdregelGeldt true false 345 = true ∧ art1_135_lid2_voogdregelGeldt true false 358 3 = false ∧ art1_135_lid2_voogdregelGeldt true true n l = false ∧ art1_135_lid2_voogdregelGeldt false false n l = false ∧
      art1_135_lid2_beloning true "rechtbank" "rechtbank" betaler b = some (betaler, b) ∧ art1_135_lid2_beloning false "rechtbank" "rechtbank" betaler b = none ∧ art1_135_lid2_beloning true "hof" "rechtbank" betaler b = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:135 lid 2 met art. 3:198: kan de rechter de verrekening wijzigen in plaats van haar te vernietigen? Bij elk "beroep in rechte op vernietigbaarheid": wegens benadeling, omdat een van beiden niet meedeed, of op een algemene grond. Een nietige
verrekening valt er niet onder. -/
@[artikel "1:135" 2, artikel "3:198"]
def Verrekening.wijzigbaar (v : Verrekening) (op : Dag) (partijVerlangt : Bool) : Bool :=
  art3_198_kanWijzigen (v.geldigheid != .nietig && (v.aantastbaar op || v.afwezigeKanVernietigen op || (v.algemeneGrond && decide (op ≤ vernietigingVerdelingLaatsteDag v.verrekendOp)))) partijVerlangt

/-- Art. 1:135 lid 2 met art. 3:195 lid 2: wat `naam` moet teruggeven, omdat hij meedeed zonder gerechtigd te zijn, of opkwam "voor een groter aandeel dan hem toekwam"; de verrekening blijft verder staan. `verrekendAls`: wie meededen en voor welk aandeel. `gerechtigd`: wie dat hadden moeten zijn;
standaard de echtgenoten, ieder voor de helft (art. 1:135 lid 1), na een overlijden ook de erfgenamen. -/
@[artikel "1:135" 2, artikel "3:195" 2]
def art1_135_lid2_terug (teVerrekenen : Nat) (verrekendAls : Deelgenootschap) (naam : String) (gerechtigd : Deelgenootschap := huwelijksdeelgenoten) : Nat := gerechtigd.terug verrekendAls teVerrekenen naam

/-- **Wie van 300.000 voor twee derde opkwam, geeft 50.000 terug; wie ten onrechte als erfgenaam meedeed, geeft alles terug.** Wie niet meer dan zijn deel vroeg, houdt wat hij kreeg. -/
theorem art1_135_lid2_teVeel : let als (a b : Nat) : Deelgenootschap := { deelgenoten := [{ naam := Huwelijkspartner.eerste.naam, aandeel := a }, { naam := Huwelijkspartner.tweede.naam, aandeel := b }] }
    let weduwe := Huwelijkspartner.eerste.naam; let boedel (w : Nat) (es : List String) : Deelgenootschap := { deelgenoten := { naam := weduwe, aandeel := w } :: es.map fun e => { naam := e } }
    let terug (naam : String) := art1_135_lid2_terug 300000 (boedel 3 ["zoon", "dochter", "vermeend"]) naam (boedel 2 ["zoon", "dochter"])
    art1_135_lid2_terug 300000 (als 2 1) weduwe = 50000 ∧ art1_135_lid2_terug 300000 (als 2 1) Huwelijkspartner.tweede.naam = 0 ∧ art1_135_lid2_terug 100 (als 70 30) weduwe = 20 ∧ art1_135_lid2_terug 100 (als 50 50) weduwe = 0 ∧
      terug "vermeend" = 50000 ∧ terug "zoon" = 0 ∧ terug weduwe = 0 := by decide +kernel

/-- Art. 1:135 lid 2 met art. 3:199: de gewone regels over dwaling (art. 6:228–6:230) gelden voor een verrekening niet, net als voor een verdeling. -/
@[artikel "1:135" 2, artikel "3:199"]
def art1_135_lid2_gewoneDwaling : Bool := art3_199_gewoneDwalingGeldt true

/-- **Verrekenen gaat als het verdelen van een erfenis.** Staat een van beiden onder curatele, dan zijn er een notaris en de goedkeuring van de kantonrechter nodig, en anders is zij nietig; doet een van beiden niet mee, dan is de verrekening nietig
en kan de rechter op verzoek iemand voor hem aanwijzen. De rechter wijzigt
een verrekening alleen als een partij dat verlangt, en een gewoon beroep op dwaling kan niet. -/
theorem art1_135_lid2_alsVerdeling (x : Verrekening) (d : Deelname) (g : Bool) (op : Dag) :
    let v (d : Deelname) (notarieel goedgekeurd : Bool) : Verrekening := { x with eerste := .zelf .vrijBeheer, tweede := .zelf d, notarieel := notarieel, goedgekeurd := goedgekeurd, rechterZonderAkte := false, rechterZonderGoedkeuring := false }
    (v .vrijBeheer false g).vorm = .vormvrij ∧ (v .zonderVrijBeheer false g).vorm = .notarieelMetGoedkeuring ∧ (v .vrijBeheer false false).geldigheid = .geldig ∧ (v .zonderVrijBeheer false true).geldigheid = .nietig ∧
      (v .zonderVrijBeheer true false).geldigheid = .nietig ∧ (v .zonderVrijBeheer true true).geldigheid = .geldig ∧ (v d false g).nodig = huwelijksdeelgenoten.medewerkers [] [] ∧
      (v .afwezig false g).geldigheid = .nietig ∧ (v .afwezig true g).geldigheid = .vernietigbaar ∧
      (v .afwezig true g).onzijdigePersonen true true = 1 ∧ (v .afwezig true g).onzijdigePersonen false true = 0 ∧ (v .afwezig true g).onzijdigePersonen true false = 0 ∧ (v .afwezig true g).onzijdigePersonen true true true = 0 ∧ x.wijzigbaar op false = false ∧
      art1_135_lid2_gewoneDwaling = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Verrekening.wijzigbaar, art3_198_kanWijzigen], rfl⟩

/-- **Werken beide echtgenoten niet mee aan een bevolen verrekening, dan krijgt ieder op verzoek een eigen onzijdig persoon**, want hun belangen zijn tegengesteld. Werken zij allebei mee, dan is er geen nodig. -/
theorem art1_135_lid2_beidenWeigeren (x : Verrekening) :
    { x with eerste := .zelf .afwezig, tweede := .zelf .afwezig }.onzijdigePersonen true true = 2 ∧ { x with eerste := .zelf .vrijBeheer, tweede := .zelf .zonderVrijBeheer }.onzijdigePersonen true true = 0 := ⟨rfl, rfl⟩

/-- **De rechter kan de notaris laten vallen, de goedkeuring, of allebei; wat hij niet laat vallen, blijft nodig.** Doet er iemand mee die onder curatele staat, dan is de verrekening nietig zodra er een van de twee ontbreekt. -/
theorem art1_135_lid2_rechterAnders (x : Verrekening) (akte goedgekeurd zonderAkte zonderGoedkeuring : Bool) :
    { x with eerste := .zelf .vrijBeheer, tweede := .zelf .zonderVrijBeheer, notarieel := akte, goedgekeurd := goedgekeurd, rechterZonderAkte := zonderAkte, rechterZonderGoedkeuring := zonderGoedkeuring }.geldigheid =
      if (akte || zonderAkte) && (goedgekeurd || zonderGoedkeuring) then .geldig else .nietig := by
  cases akte <;> cases goedgekeurd <;> cases zonderAkte <;> cases zonderGoedkeuring <;> rfl

/-- **Verrekent een weduwe met de erfgenamen van haar man, dan moeten zij allemaal meedoen.** Is de dochter overgeslagen, dan is de verrekening nietig, en met een notariële akte vernietigbaar. Weigeren zoon en dochter allebei, dan is een vertegenwoordiger genoeg, tenzij hun belangen botsen; weigert de weduwe
ook, dan krijgt ieder er een. -/
theorem art1_135_lid2_erfgenamen (x : Verrekening) :
    let v (weduwe zoon dochter : Deelname) (akte : Bool) : Verrekening := { x with eerste := .zelf weduwe, tweede := .erfgenamen [("zoon", zoon), ("dochter", dochter)], notarieel := akte, rechterZonderAkte := false, rechterZonderGoedkeuring := false }
    (v .vrijBeheer .vrijBeheer .vrijBeheer false).geldigheid = .geldig ∧ (v .vrijBeheer .vrijBeheer .afwezig false).geldigheid = .nietig ∧ (v .vrijBeheer .vrijBeheer .afwezig true).geldigheid = .vernietigbaar ∧
      (v .vrijBeheer .vrijBeheer .zonderVrijBeheer false).vorm = .notarieelMetGoedkeuring ∧ (v .vrijBeheer .vrijBeheer .afwezig false).onzijdigePersonen true true = 1 ∧ (v .vrijBeheer .afwezig .afwezig false).onzijdigePersonen true true = 1 ∧
      (v .vrijBeheer .afwezig .afwezig false).onzijdigePersonen true true false true = 2 ∧ (v .afwezig .vrijBeheer .afwezig false).onzijdigePersonen true true = 2 ∧ (v .afwezig .afwezig .afwezig false).onzijdigePersonen true true = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Dat de een niet is gevraagd, geneest het gebrek bij de ander niet**: tekent iemand onder curatele zonder goedkeuring van de kantonrechter, dan is de verrekening nietig, of zijn echtgenoot nu meedeed of niet. Is zij wel goedgekeurd, dan kan alleen de afwezige
haar nog aantasten. -/
theorem art1_135_lid2_samenloop (x : Verrekening) (d : Deelname) :
    let v (d : Deelname) (goedgekeurd : Bool) : Verrekening := { x with eerste := .zelf .zonderVrijBeheer, tweede := .zelf d, notarieel := true, goedgekeurd := goedgekeurd, rechterZonderAkte := false, rechterZonderGoedkeuring := false }
    (v d false).geldigheid = .nietig ∧ (v .afwezig true).geldigheid = .vernietigbaar ∧ (v .vrijBeheer true).geldigheid = .geldig := by
  refine ⟨?_, rfl, rfl⟩
  cases d <;> rfl

/-- **Wie bij de notaris is overgeslagen, kan de verrekening ook laten wijzigen als hij niet te weinig kreeg**, tot een jaar nadat hij ervan hoorde, en nooit later dan drie jaar na de verrekening. Bij bedrog kan wijzigen ook, tot en met de laatste dag
van die drie jaar; een nietige verrekening valt niet te wijzigen. -/
theorem art1_135_lid2_wijzigen :
    let v : Verrekening := { einde := .verzoek (Datum.nr ⟨2023, 6, 1⟩) (Datum.nr ⟨2023, 12, 1⟩), waardering := fun _ => { toekomend := 100, gekregen := 100 }, verrekendOp := Datum.nr ⟨2024, 1, 1⟩, tweede := .zelf .afwezig, notarieel := true,
                             bekendAanAfwezige := some (Datum.nr ⟨2024, 3, 1⟩) }
    let w : Verrekening := { v with tweede := .zelf .vrijBeheer }
    v.aantastbaar (Datum.nr ⟨2025, 3, 1⟩) = false ∧ v.wijzigbaar (Datum.nr ⟨2025, 3, 1⟩) true = true ∧ v.wijzigbaar (Datum.nr ⟨2025, 3, 2⟩) true = false ∧ { v with bekendAanAfwezige := none }.wijzigbaar (Datum.nr ⟨2027, 1, 1⟩) true = true ∧
      { v with bekendAanAfwezige := none }.wijzigbaar (Datum.nr ⟨2027, 1, 2⟩) true = false ∧ { v with bekendAanAfwezige := some (Datum.nr ⟨2026, 12, 1⟩) }.wijzigbaar (Datum.nr ⟨2027, 1, 2⟩) true = false ∧
      { v with notarieel := false }.wijzigbaar (Datum.nr ⟨2025, 3, 1⟩) true = false ∧ w.wijzigbaar (Datum.nr ⟨2025, 3, 1⟩) true = false ∧ [(⟨2025, 3, 1⟩ : Datum), ⟨2027, 1, 1⟩, ⟨2027, 1, 2⟩].map (fun d => { w with algemeneGrond := true }.wijzigbaar d.nr true) = [true, true, false] ∧
      { w with waardering := fun _ => { toekomend := 100, gekregen := 60 } }.wijzigbaar (Datum.nr ⟨2025, 3, 1⟩) true = true := by decide +kernel

/-- **Een huis dat helemaal is geleend, telt helemaal mee als de hypotheek bij het te verrekenen vermogen hoort, ook als er nog niets is afgelost.** Hoort de schuld er niet bij, dan telt alleen wat er uit het te verrekenen vermogen op is afgelost.
Het goed telt nooit voor meer dan zijn waarde. -/
theorem art1_136_schuld (w : Nat) (v : Verwerving) :
    art1_136_aandeel w v ≤ w ∧ art1_136_aandeel 400000 { tegenprestatie := 300000, geschonken := 0, schulden := [{ bedrag := 300000, gerekend := 300000 }] } = 400000 ∧
      art1_136_aandeel 400000 { tegenprestatie := 300000, geschonken := 0, schulden := [{ bedrag := 300000 }] } = 0 ∧ art1_136_aandeel 400000 { tegenprestatie := 300000, geschonken := 0, schulden := [{ bedrag := 300000, afgelost := 75000 }] } = 100000 ∧
      art1_136_aandeel 400000 { tegenprestatie := 300000, geschonken := 0, uitTeVerrekenen := 150000, schulden := [{ bedrag := 150000, afgelost := 75000 }] } = 300000 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have h : v.aangewend ≤ v.tegenprestatie := Nat.min_le_left ..
  rcases Nat.eq_zero_or_pos v.tegenprestatie with z | z
  · simp [art1_136_aandeel, z]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm v.tegenprestatie]; exact Nat.mul_le_mul_left _ h)

/-- Art. 1:136 lid 2: twisten zij of een goed moet worden verrekend en kan "geen van beiden bewijzen" dat het er niet bij hoort, dan telt het mee. Zoals bij art. 1:94 lid 8 "werkt [dat] niet ten nadele van de schuldeisers". -/
@[artikel "1:136" 2]
def art1_136_lid2_telt (bewezenNietTeVerrekenen : Bool) (tegenover : Vermoedenpartij) : Bool := vermoedenGezamenlijk bewezenNietTeVerrekenen tegenover

/-- **Een schuldeiser van wie geld uit de verrekening krijgt, kan het vermoeden gebruiken; een schuldeiser die erdoor zou verliezen, heeft er geen last van.** -/
theorem art1_136_lid2_schuldeiser (p : Vermoedenpartij) :
    art1_136_lid2_telt false .echtgenoten = true ∧ art1_136_lid2_telt false (.schuldeiser false) = true ∧ art1_136_lid2_telt false (.schuldeiser true) = false ∧ art1_136_lid2_telt true p = false := by
  simp [art1_136_lid2_telt, vermoedenGezamenlijk]

/-- Art. 1:137 lid 1 en 3: hoeveel in goederen en hoeveel in geld. Goederen aanvaarden hoeft hij, en verlangen kan hij ze, "slechts [...] voor zover de verrekening in geld naar maatstaven van redelijkheid en billijkheid onaanvaardbaar zou zijn"
(`geldOnaanvaardbaarVoor`). -/
@[artikel "1:137" 1, artikel "1:137" 3]
def art1_137_lid3_inNatura (bedrag geldOnaanvaardbaarVoor : Nat) : Nat × Nat := (min bedrag geldOnaanvaardbaarVoor, bedrag - geldOnaanvaardbaarVoor)

/-- **Is betalen in geld voor € 40.000 van de € 100.000 onaanvaardbaar, dan komt de rest gewoon in geld.** Samen is het altijd het hele bedrag. -/
theorem art1_137_lid3_voorZover (b x : Nat) :
    (art1_137_lid3_inNatura b x).1 + (art1_137_lid3_inNatura b x).2 = b ∧ art1_137_lid3_inNatura b 0 = (0, b) ∧ art1_137_lid3_inNatura 100000 40000 = (40000, 60000) := by
  simp [art1_137_lid3_inNatura]; omega

/-! ### Tijdens het huwelijk (art. 1:138–1:140) -/

/-- De opgave die een echtgenoot geeft. -/
@[artikel "1:138" 2]
structure Opgave where
  gespecificeerd : Bool := true
  schriftelijk : Bool := true
  ondertekend : Bool := true
  vanInkomsten : Bool := true
  vanVermogen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:138 lid 2: is het "een gespecificeerde, schriftelijke en ondertekende opgave [...] van de te verrekenen inkomsten en van het te verrekenen vermogen"? -/
@[artikel "1:138" 2]
def Opgave.voldoet (o : Opgave) : Bool := o.gespecificeerd && o.schriftelijk && o.ondertekend && o.vanInkomsten && o.vanVermogen

/-- Een verzoek om een opgave. -/
@[artikel "1:138" 2]
structure Opgaveverzoek where
  /-- De dag van het vorige verzoek waaraan is voldaan. -/
  vorige : Option Dag := none
  gevraagd : Dag
  gekregen : Option Opgave := none
  /-- De ander weigert (nog) iets te geven. -/
  weigert : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:138 lid 2: is de ander een opgave verschuldigd? Hij kan haar "jaarlijks" verzoeken. Gekozen lezing: een vol jaar na de vorige keer. Andere lezing: een keer per kalenderjaar. -/
@[artikel "1:138" 2]
def Opgaveverzoek.verschuldigd (v : Opgaveverzoek) : Bool := v.vorige.all fun d => decide (Kalender.jarenLater d 1 ≤ v.gevraagd)

/-- Art. 1:139 lid 1: weigert hij "de in artikel 138, tweede lid, bedoelde verplichte opgave [...] te verstrekken"? -/
@[artikel "1:138" 2, artikel "1:139" 1]
def Opgaveverzoek.geweigerd (v : Opgaveverzoek) : Bool := v.verschuldigd && v.weigert && !v.gekregen.any (·.voldoet)

/-- Art. 1:139 lid 1: opheffing van de verrekenplicht kan bij lichtvaardige schulden, verspilling of een geweigerde opgave. De schade staat bij `Benadeling` (lid 2). -/
@[artikel "1:139" 1]
def art1_139_opheffen (lichtvaardigSchulden verspilling : Bool) (opgave : Option Opgaveverzoek) : Bool := lichtvaardigSchulden || verspilling || opgave.any (·.geweigerd)

/-- Wat een echtgenoot van de ander kan verlangen over het bestuur van diens eigen goederen. -/
@[artikel "1:138" 1, artikel "1:138" 2]
inductive Bestuursvordering where
  | verantwoording
  /-- De schade door slecht bestuur. -/
  | schadevergoeding
  | opgave (v : Opgaveverzoek)
  deriving DecidableEq, Repr

/-- Art. 1:138 lid 1 en 2: kan hij dat? "Geen verantwoording" en geen schadevergoeding, wel de opgave. -/
@[artikel "1:138" 1, artikel "1:138" 2]
def Bestuursvordering.kan : Bestuursvordering → Bool
  | .verantwoording | .schadevergoeding => false
  | .opgave v => v.verschuldigd

/-- Art. 1:138 lid 3: een geschil over de opgave beslist de rechtbank "op verzoek van een van hen". -/
@[artikel "1:138" 3]
def art1_138_lid3_rechtbank (geschilOverOpgave : Bool) (verzoekers : List Huwelijkspartner) : Bool := geschilOverOpgave && !verzoekers.isEmpty

/-- **Belegt de een slecht, dan kan de ander geen rekening en verantwoording of schadevergoeding vragen, maar wel een opgave.** Wie die weigert, of een blaadje zonder handtekening geeft, geeft de ander een reden om de verrekening te laten opheffen. Wie
op 1 december 2024 al een opgave vroeg, kan dat pas op 1 december 2025 weer (gekozen lezing); een eerder verzoek mag de ander weigeren. -/
theorem art1_138_139_opgave (e : Huwelijkspartner) (b : Benadeling) (op : Dag) :
    let v (d : Datum) (o : Option Opgave) : Opgaveverzoek := { vorige := some (Datum.nr ⟨2024, 12, 1⟩), gevraagd := d.nr, gekregen := o, weigert := true }
    [Bestuursvordering.verantwoording, .schadevergoeding, .opgave (v ⟨2025, 12, 1⟩ none), .opgave (v ⟨2025, 11, 30⟩ none)].map (·.kan) = [false, false, true, false] ∧ { b with handeling := .anders }.vergoeding op = 0 ∧
      art1_139_opheffen false false (some (v ⟨2025, 12, 1⟩ none)) = true ∧ art1_139_opheffen false false (some (v ⟨2025, 12, 1⟩ (some { ondertekend := false }))) = true ∧
      art1_139_opheffen false false (some (v ⟨2025, 12, 1⟩ (some {}))) = false ∧ art1_139_opheffen false false (some (v ⟨2025, 11, 30⟩ none)) = false ∧ art1_139_opheffen true false none = true ∧ art1_139_opheffen false true none = true ∧
      art1_139_opheffen false false none = false ∧ art1_138_lid3_rechtbank true [e] = true ∧ art1_138_lid3_rechtbank true [] = false := by
  refine ⟨by decide +kernel, by simp [Benadeling.vergoeding, Benadelingswijze.telt], by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie nog nooit een opgave vroeg, kan dat op elke dag**, en weigert de ander dan, dan is dat een reden om de verrekenplicht op te heffen. -/
theorem art1_138_lid2_eersteKeer (d : Dag) :
    ({ gevraagd := d } : Opgaveverzoek).verschuldigd = true ∧ art1_139_opheffen false false (some { gevraagd := d, weigert := true }) = true := ⟨rfl, rfl⟩

/-- **Een opgave die niet gespecificeerd, schriftelijk en ondertekend is, of alleen over het inkomen gaat, is geen opgave.** -/
theorem art1_138_lid2_vorm (o : Opgave) : o.voldoet = true ↔ o = {} := by
  rcases o with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Wie er bij de verrekening voor een echtgenoot staat (art. 1:140 lid 2 en 1:143 lid 3). -/
@[artikel "1:140" 2, artikel "1:143" 3]
inductive Verrekenpartij where
  | echtgenoot
  /-- "na zijn overlijden": een rechtverkrijgende, zoals een erfgenaam (onder algemene titel) of een legataris (niet). -/
  | rechtverkrijgende (onderAlgemeneTitel : Bool)
  deriving DecidableEq, Repr

/-- Treedt hij in de plaats van de echtgenoot? -/
@[artikel "1:140" 2, artikel "1:143" 3]
def Verrekenpartij.telt : Verrekenpartij → Bool
  | .echtgenoot => true
  | .rechtverkrijgende algemeen => algemeen

/-- Wat de rechter bepaalt over de betaling. -/
@[artikel "1:140" 1]
structure Betalingsregeling where
  /-- Wanneer hoeveel van de geldsom wordt betaald: "in termijnen of eerst na verloop van zekere tijd, hetzij ineens, hetzij in termijnen". -/
  termijnen : List (Dag × Nat)
  /-- Een rente boven op de geldsom. -/
  rente : Nat := 0
  /-- Voor welke dag hij "zakelijke of persoonlijke zekerheid" stelt. -/
  zekerheidVoor : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:140 lid 1 en 2: kan de rechter deze regeling geven voor een verschuldigde geldsom? Op verzoek van de verrekenplichtige of zijn erfgenamen, "wegens gewichtige redenen", met een blik op "de belangen van beide partijen". Hij verdeelt de betaling
over de tijd, maar scheldt niets kwijt. Rente en zekerheid mogen, maar hoeven niet. -/
@[artikel "1:140" 1, artikel "1:140" 2]
def Betalingsregeling.kan (r : Betalingsregeling) (verzoeker : Verrekenpartij) (gewichtigeRedenen belangenAfgewogen : Bool) (geldsom : Nat) : Bool :=
  verzoeker.telt && gewichtigeRedenen && belangenAfgewogen && (r.termijnen.map (·.2)).sum == geldsom

/-- **Wie zijn bedrijf zou moeten verkopen om te betalen, kan uitstel krijgen, en zijn erfgenamen ook.** Een legataris niet, en een deel laten vallen kan de rechter niet, ook niet tegen rente of met een hypotheek als zekerheid. -/
theorem art1_140_uitstel (d : Dag) (r : Nat) (z : Option Dag) (g : Bool) :
    let halfHalf : Betalingsregeling := { termijnen := [(d, 50), (d + 365, 50)], rente := r, zekerheidVoor := z }
    halfHalf.kan .echtgenoot true true 100 = true ∧ halfHalf.kan (.rechtverkrijgende true) true true 100 = true ∧ halfHalf.kan (.rechtverkrijgende false) true true 100 = false ∧ halfHalf.kan .echtgenoot false g 100 = false ∧
      halfHalf.kan .echtgenoot g false 100 = false ∧ { halfHalf with termijnen := [(d + 365, 100)] }.kan .echtgenoot true true 100 = true ∧ { halfHalf with termijnen := [(d, 50)] }.kan .echtgenoot true true 100 = false := by
  cases g <;> simp [Betalingsregeling.kan, Verrekenpartij.telt]

/-! ### Periodieke verrekening (art. 1:141) -/

/-- Een "in de huwelijkse voorwaarden omschreven tijdvak van het huwelijk", zoals een kalenderjaar. -/
@[artikel "1:141" 1, artikel "1:141" 2]
structure Verrekentijdvak where
  laatsteDag : Dag
  /-- De laatste dag om over dit tijdvak af te rekenen, als de voorwaarden die noemen, zoals 1 juli van het volgende jaar. -/
  afrekenenVoor : Option Dag := none
  /-- Over dit tijdvak is afgerekend. Voor art. 1:141 lid 3 telt de stand "bij het einde van het huwelijk": wie pas daarna afrekent, heeft dan nog niet voldaan. -/
  afgerekend : Bool := false
  /-- "het saldo, ontstaan door belegging en herbelegging van hetgeen niet verrekend is". -/
  saldo : Nat := 0
  /-- "alsmede [...] de vruchten daarvan". -/
  vruchten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 1:141 lid 1: wat over dit tijdvak nog moet worden verrekend. Is niet afgerekend, dan "blijft de verplichting tot verrekening over dat tijdvak in stand", over het saldo en de vruchten. -/
@[artikel "1:141" 1]
def Verrekentijdvak.nogTeVerrekenen (t : Verrekentijdvak) : Nat := if t.afgerekend then 0 else t.saldo + t.vruchten

/-- Art. 1:141 lid 2: tot welke dag de plicht over dit tijdvak loopt: tot het einde, of tot het tijdstip van art. 1:142 "als dat tijdvak nog loopt". -/
@[artikel "1:141" 2]
def Verrekentijdvak.looptTot (t : Verrekentijdvak) (e : Gemeenschapseinde) (afgesproken : Option (Afwijkingsvorm × Dag) := none) : Dag := min t.laatsteDag (art1_142_peildatum e afgesproken)

/-- **Wie in 2010 vergat af te rekenen, deelt later ook wat er sindsdien met dat geld is verdiend.** Vraagt een van beiden halverwege 2024 echtscheiding aan, dan stopt de verrekening over 2024 op die dag; over 2023 blijft zij het hele jaar. -/
theorem art1_141_lid1_belegd (s v : Nat) (u : Dag) :
    let e := Gemeenschapseinde.verzoek (Datum.nr ⟨2024, 7, 1⟩) u
    ({ laatsteDag := 0, saldo := s, vruchten := v } : Verrekentijdvak).nogTeVerrekenen = s + v ∧ ({ laatsteDag := 0, afgerekend := true, saldo := s, vruchten := v } : Verrekentijdvak).nogTeVerrekenen = 0 ∧
      ({ laatsteDag := Datum.nr ⟨2024, 12, 31⟩ } : Verrekentijdvak).looptTot e = Datum.nr ⟨2024, 7, 1⟩ ∧ ({ laatsteDag := Datum.nr ⟨2023, 12, 31⟩ } : Verrekentijdvak).looptTot e = Datum.nr ⟨2023, 12, 31⟩ := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [Verrekentijdvak.looptTot, art1_142_peildatum, Gemeenschapseinde.ontbondenOp] <;> decide +kernel

/-- De dag waarop het huwelijk of partnerschap zelf eindigt, die na de peildatum van art. 1:142 kan liggen: bij een verzoek de dag waarop de uitspraak werkt, bij wederzijds goedvinden de inschrijving. Bij scheiding van tafel en bed en bij opheffing
duurt het huwelijk voort. Gekozen lezing: dan geldt lid 3 ook, vanaf de dag waarop die werkt, want ook dan eindigt de verrekenplicht (art. 1:142 lid 1) en is art. 1:143 van toepassing. Andere lezing: lid 3 geldt alleen als het huwelijk zelf
eindigt, want lid 6 noemt de scheiding van tafel en bed naast "de beëindiging van het huwelijk" en lid 3 niet. -/
@[artikel "1:141" 3]
def Gemeenschapseinde.huwelijkEindigtOp : Gemeenschapseinde → Dag
  | .overlijden d | .verzoek _ d | .wederzijdsGoedvinden _ d | .vermissingEnNieuwHuwelijk _ d | .huwelijkseVoorwaarden d => d

/-- Art. 1:141 lid 3: is er een tijdvak waarover niet is afgerekend? Eén is genoeg: dan is "bij het einde van het huwelijk" (`einde`) aan de verrekenplicht "niet [...] voldaan". `peil`: het tijdstip van art. 1:142.
Gekozen lezing: het tijdvak dat op de peildatum nog loopt, telt niet; de plicht daarover eindigt pas op dat tijdstip (lid 2). Een tijdvak dat toen al voorbij was, telt ook niet als de termijn die de voorwaarden voor de afrekening geven,
bij het einde van het huwelijk nog loopt. Noemen zij geen termijn, dan moet er meteen na het tijdvak worden afgerekend. Andere lezing: elk tijdvak zonder afrekening telt, ook het lopende of een waarvan de termijn nog loopt. -/
@[artikel "1:141" 2, artikel "1:141" 3]
def nietNageleefd (tijdvakken : List Verrekentijdvak) (peil einde : Dag) : Bool :=
  tijdvakken.any fun t => !t.afgerekend && decide (t.laatsteDag < peil) && decide (t.afrekenenVoor.getD t.laatsteDag < einde)

/-- Art. 1:141 lid 3: welk vermogen wordt "bij het einde van het huwelijk" vermoed te zijn gevormd uit wat verrekend had moeten worden? Al het vermogen dat er dan is. `einde`: de dag van `Gemeenschapseinde.huwelijkEindigtOp`, dus ook die van een scheiding van tafel en bed of
opheffing (gekozen lezing); `none`: er is nog geen einde. `bewezenAnders`: het deel waarvan het tegendeel vaststaat of waarvoor redelijkheid en billijkheid anders meebrengen. -/
@[artikel "1:141" 3]
def art1_141_vermogen (einde : Option Dag) (tijdvakken : List Verrekentijdvak) (peil : Dag) (eindvermogen bewezenAnders : Nat) : Nat :=
  if einde.any (nietNageleefd tijdvakken peil) then eindvermogen - bewezenAnders else 0

/-- **Een vergeten jaarlijkse verrekening wordt een finale**: zonder tegenbewijs wordt aan het einde al het vermogen gedeeld. Eén overgeslagen jaar is genoeg. Zolang er geen einde is, geldt het vermoeden niet. Wie elk jaar netjes
afrekende en halverwege het jaar gaat scheiden, heeft er geen last van (gekozen lezing). -/
theorem art1_141_vergeten (a b x p e : Nat) (t : Verrekentijdvak) (ts : List Verrekentijdvak) (h : t.afgerekend = false) (k : t.laatsteDag < p) (m : p ≤ e) (z : t.afrekenenVoor = none) :
    art1_135_betaling (art1_141_vermogen (some e) (t :: ts) p a 0) (art1_141_vermogen (some e) (t :: ts) p b 0) = art1_135_betaling a b ∧ art1_141_vermogen (some e) (ts ++ [t]) p a x = a - x ∧
      art1_141_vermogen none (t :: ts) p a x = 0 ∧ art1_141_vermogen (some e) [{ t with afgerekend := true }] p a x = 0 ∧
      art1_141_vermogen (some e) [{ t with afgerekend := true }, { t with laatsteDag := p }] p a x = 0 := by
  simp [art1_141_vermogen, nietNageleefd, h, k, z, Nat.lt_of_lt_of_le k m]

/-- Hoe een echtgenoot een onderneming heeft. -/
@[artikel "1:141" 4, artikel "1:141" 5]
inductive Ondernemingsbelang where
  | opEigenNaam
  /-- Niet op zijn naam, zoals in een bv; `beslistOverWinst`: hij is "in overwegende mate bij machte" te bepalen dat de winst hem "rechtstreeks of middellijk" ten goede komt. -/
  | nietOpEigenNaam (beslistOverWinst : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:141 lid 4 en 5: hoeveel niet uitgekeerde winst telt mee? Alleen als het beding "ook ondernemingswinsten omvat", en "voor zover in het maatschappelijk verkeer als redelijk beschouwd". -/
@[artikel "1:141" 4, artikel "1:141" 5]
def art1_141_lid4_winst (bedingOmvatWinst : Bool) (o : Ondernemingsbelang) (ingehouden redelijkDeel : Nat) : Nat :=
  if bedingOmvatWinst && o != .nietOpEigenNaam false then min ingehouden redelijkDeel else 0

/-- **Winst in de bv houden helpt de directeur met alle aandelen niet**, en de zelfstandige evenmin; wie een klein belang heeft en de winst niet kan sturen, hoeft er niets van te verrekenen. -/
theorem art1_141_lid4_bv (i r : Nat) :
    art1_141_lid4_winst true (.nietOpEigenNaam true) i r = min i r ∧ art1_141_lid4_winst true .opEigenNaam i r = min i r ∧ art1_141_lid4_winst true (.nietOpEigenNaam false) i r = 0 ∧ art1_141_lid4_winst false .opEigenNaam i r = 0 := by
  simp [art1_141_lid4_winst]

/-- Art. 1:141 lid 6: is de vordering tot verrekening verjaard? "Niet eerder dan drie jaren na de beëindiging van het huwelijk dan wel na de inschrijving van de beschikking tot scheiding van tafel en bed". `einde`: die dag; `none`: het huwelijk duurt nog.
Verkorten mag niet (`Afwijking.mag`). -/
@[artikel "1:141" 6]
def art1_141_lid6_verjaard (gewoneVerjaring : Dag) (einde : Option Dag) (op : Dag) : Bool := einde.any fun e => decide (max gewoneVerjaring (termijnEinde e 3) < op)

/-- **Tijdens het huwelijk verjaart een vergeten verrekening nooit, en daarna hebben zij nog drie jaar**, ook als de gewone termijn allang voorbij is. -/
theorem art1_141_lid6_drieJaar (g op : Dag) :
    art1_141_lid6_verjaard g none op = false ∧ art1_141_lid6_verjaard 0 (some (Datum.nr ⟨2024, 8, 1⟩)) (Datum.nr ⟨2027, 8, 1⟩) = false ∧ art1_141_lid6_verjaard 0 (some (Datum.nr ⟨2024, 8, 1⟩)) (Datum.nr ⟨2027, 8, 2⟩) = true ∧
      (op ≤ g → art1_141_lid6_verjaard g (some (Datum.nr ⟨2024, 8, 1⟩)) op = false) := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, fun h => ?_⟩
  simp only [art1_141_lid6_verjaard, Option.any_some, decide_eq_false_iff_not]
  exact Nat.not_lt.2 (Nat.le_trans h (Nat.le_max_left ..))

/-- **Eindigt het huwelijk op 28 februari 2021, dan kan de vordering ook op de schrikkeldag van 2024 nog**: drie jaar "na" die dag beginnen op 1 maart. -/
theorem art1_141_lid6_schrikkeldag : let einde := some (Datum.nr ⟨2021, 2, 28⟩)
    art1_141_lid6_verjaard 0 einde (Datum.nr ⟨2024, 2, 29⟩) = false ∧ art1_141_lid6_verjaard 0 einde (Datum.nr ⟨2024, 3, 1⟩) = true := by decide +kernel

/-! ### Beschrijving (art. 1:143) -/

/-- Art. 1:143 lid 1 en 3: kan deze verzoeker op dag `op` een beschrijving van het vermogen van de ander vragen? Vanaf het tijdstip van art. 1:142 lid 1; een afgesproken peildatum telt hier niet. Na een overlijden kunnen de erfgenamen het vragen, en kan het
van hen worden gevraagd. -/
@[artikel "1:143" 1, artikel "1:143" 2, artikel "1:143" 3]
def art1_143_beschrijving (e : Gemeenschapseinde) (verzoeker tegen : Verrekenpartij) (op : Dag) : Bool := verzoeker.telt && tegen.telt && decide (art1_142_peildatum e ≤ op)

vereist WetboekVanBurgerlijkeRechtsvordering art "671" voor art1_143_beschrijving omdat "art. 1:143 lid 2: de boedelbeschrijving volgens art. 671–676 en 679 Rv"

/-- Art. 1:141 lid 3, laatste zin: ook bij een niet nageleefde periodieke verrekening kan een beschrijving worden gevraagd. Of er een tijdvak openstaat,
hangt af van de afgesproken peildatum als die er is (zoals bij `art1_141_vermogen`), en van wat bij het einde van het huwelijk, of op dag `op` als dat eerder is, al had moeten zijn afgerekend; vanaf wanneer de beschrijving kan, volgt uit art. 1:143, waar de afspraak niet telt. -/
@[artikel "1:141" 3, artikel "1:142" 2, artikel "1:143" 1]
def art1_141_lid3_beschrijving (tijdvakken : List Verrekentijdvak) (e : Gemeenschapseinde) (verzoeker tegen : Verrekenpartij) (op : Dag) (afgesproken : Option (Afwijkingsvorm × Dag) := none) : Bool :=
  nietNageleefd tijdvakken (min op (art1_142_peildatum e afgesproken)) (min op e.huwelijkEindigtOp) && art1_143_beschrijving e verzoeker tegen op

/-- **De weduwe kan van de erfgenamen een beschrijving vragen, en zij van haar, vanaf het overlijden.** Een legataris kan het niet. Is elk jaar netjes afgerekend, dan valt er op grond van art. 1:141 niets te beschrijven. -/
theorem art1_143_lid3_erfgenamen (d op : Dag) (h : d ≤ op) (t : Verrekentijdvak) (l : t.laatsteDag < d) (z : t.afrekenenVoor = none) (v w : Verrekenpartij) :
    let e := Gemeenschapseinde.overlijden d
    art1_143_beschrijving e .echtgenoot (.rechtverkrijgende true) op = true ∧ art1_143_beschrijving e (.rechtverkrijgende true) .echtgenoot op = true ∧ art1_143_beschrijving e (.rechtverkrijgende false) .echtgenoot op = false ∧
      (0 < d → art1_143_beschrijving e v w (d - 1) = false) ∧ art1_141_lid3_beschrijving [{ t with afgerekend := false }] e v w op = art1_143_beschrijving e v w op ∧
      art1_141_lid3_beschrijving [{ t with afgerekend := true }] e v w op = false := by
  refine ⟨by simp [art1_143_beschrijving, Verrekenpartij.telt, art1_142_peildatum, Gemeenschapseinde.ontbondenOp, h], by simp [art1_143_beschrijving, Verrekenpartij.telt, art1_142_peildatum, Gemeenschapseinde.ontbondenOp, h],
    by simp [art1_143_beschrijving, Verrekenpartij.telt], fun k => ?_, by simp [art1_141_lid3_beschrijving, nietNageleefd, art1_142_peildatum, Gemeenschapseinde.ontbondenOp, Gemeenschapseinde.huwelijkEindigtOp, l, z, Nat.min_eq_right h], by simp [art1_141_lid3_beschrijving, nietNageleefd]⟩
  have n : ¬ d ≤ d - 1 := Nat.not_le.2 (Nat.sub_lt k Nat.one_pos)
  simp [art1_143_beschrijving, art1_142_peildatum, Gemeenschapseinde.ontbondenOp, n]

/-- **Mochten zij volgens de voorwaarden tot 1 juli 2024 over 2023 afrekenen en vraagt een van hen op 2 januari echtscheiding, dan hangt het van het einde van het huwelijk af of de verrekening finaal wordt**: eindigt het op 1 juli, dan
niet, eindigt het op 2 juli of 1 december zonder afrekening, dan wel. De beschrijving kan dan ook vanaf 2 juli. Zonder termijn in de voorwaarden was het op 2 januari al te laat. Het jaar 2024 telt nooit, ook niet als het huwelijk pas in
2025 eindigt, want het liep op de peildatum nog. -/
theorem art1_141_lid3_termijnLoopt (a : Nat) :
    let t : Verrekentijdvak := { laatsteDag := Datum.nr ⟨2023, 12, 31⟩, afrekenenVoor := some (Datum.nr ⟨2024, 7, 1⟩) }
    let verzoek := Datum.nr ⟨2024, 1, 2⟩
    let finaal (t : Verrekentijdvak) (einde : Datum) := art1_141_vermogen (some einde.nr) [t] verzoek a 0
    let beschrijving (op : Datum) := art1_141_lid3_beschrijving [t] (.verzoek verzoek (Datum.nr ⟨2024, 12, 1⟩)) .echtgenoot .echtgenoot op.nr
    finaal t ⟨2024, 7, 1⟩ = 0 ∧ finaal t ⟨2024, 7, 2⟩ = a ∧ finaal t ⟨2024, 12, 1⟩ = a ∧ finaal { t with afrekenenVoor := none } ⟨2024, 1, 3⟩ = a ∧
      finaal { laatsteDag := Datum.nr ⟨2024, 12, 31⟩ } ⟨2025, 2, 1⟩ = 0 ∧ [(⟨2024, 7, 1⟩ : Datum), ⟨2024, 7, 2⟩, ⟨2024, 12, 1⟩].map beschrijving = [false, true, true] := by
  have h (t : Verrekentijdvak) (p e : Dag) (b : Bool) (n : nietNageleefd [t] p e = b) : art1_141_vermogen (some e) [t] p a 0 = if b then a else 0 := by simp [art1_141_vermogen, n]
  exact ⟨h _ _ _ false (by decide +kernel), h _ _ _ true (by decide +kernel), h _ _ _ true (by decide +kernel), h _ _ _ true (by decide +kernel), h _ _ _ false (by decide +kernel), by decide +kernel⟩

/-- **Spraken zij een latere peildatum af, dan telt die ook voor de beschrijving bij een vergeten verrekening.** Verzoek op 15 december 2023, op schrift peildatum 1 februari 2024, over 2023 niet afgerekend: vanaf 1 januari 2024 kan de beschrijving, en in december nog
niet. Zonder de afspraak liep 2023 op de peildatum nog en is er niets vergeten. -/
theorem art1_141_lid3_afgesprokenPeildatum :
    let e := Gemeenschapseinde.verzoek (Datum.nr ⟨2023, 12, 15⟩) (Datum.nr ⟨2024, 6, 1⟩)
    let kan (op : Datum) (afspraak : Option (Afwijkingsvorm × Dag)) := art1_141_lid3_beschrijving [{ laatsteDag := Datum.nr ⟨2023, 12, 31⟩ }] e .echtgenoot .echtgenoot op.nr afspraak
    let afspraak := some (Afwijkingsvorm.geschrift, Datum.nr ⟨2024, 2, 1⟩)
    kan ⟨2024, 1, 1⟩ afspraak = true ∧ kan ⟨2024, 3, 1⟩ afspraak = true ∧ kan ⟨2023, 12, 20⟩ afspraak = false ∧ kan ⟨2024, 3, 1⟩ none = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
