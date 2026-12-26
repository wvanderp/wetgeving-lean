import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.H05.Commissies

/-!
# Provinciewet, hoofdstuk VA: geheimhouding (art. 84–86)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Over een besloten vergadering van provinciale staten geldt geheimhouding van rechtswege (art. 23 lid 4, `H02/Vergadering.lean`).
-/

namespace Wetgeving.Provinciewet

/-- Wie geheime informatie kan hebben of krijgen (art. 84 en 85). -/
@[artikel "84", artikel "85"]
inductive Informatiehouder where
  | orgaan (o : Orgaan)
  | commissie (c : Commissie)
  | rekenkamer
  | ander
  deriving DecidableEq, Repr

/-- Art. 84: provinciale staten, gedeputeerde staten, de commissaris en een commissie kunnen geheimhouding opleggen; de rekenkamer niet. -/
@[artikel "84"]
def Informatiehouder.kanOpleggen : Informatiehouder → Bool
  | .orgaan _ | .commissie _ => true
  | .rekenkamer | .ander => false

/-- Art. 84: opleggen kan alleen voor informatie die bij het orgaan zelf berust, wegens een belang van art. 5.1 lid 1 of 2 Wet open overheid. -/
@[artikel "84"]
def art84_mag (door : Informatiehouder) (berustBijOrgaan : Bool) (belang : WetOpenOverheid.Uitzonderingsgrond) : Bool :=
  door.kanOpleggen && berustBijOrgaan && WetOpenOverheid.art5_1_lid1_2_genoemd belang

/-- **"Onevenredige benadeling" is ook voor de provincie geen reden voor geheimhouding**, hoewel zij daarop wel een Woo-verzoek kan weigeren. -/
theorem art84_geenRestgrond (door : Informatiehouder) (b u : Bool) : art84_mag door b (.onevenredigeBenadeling u) = false ∧
    (WetOpenOverheid.Uitzonderingsgrond.onevenredigeBenadeling true).magWeigeren .gewoon false = true := by
  simp [art84_mag, WetOpenOverheid.art5_1_lid1_2_genoemd, WetOpenOverheid.Uitzonderingsgrond.lid, WetOpenOverheid.Uitzonderingsgrond.magWeigeren]

/-- Geheime informatie. -/
@[artikel "84", artikel "85", artikel "86"]
structure Geheim where
  /-- Wie de geheimhouding oplegde; bij art. 23 lid 4 provinciale staten. -/
  oplegger : Informatiehouder
  /-- De informatie is aan provinciale staten verstrekt. -/
  bijStaten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 85 lid 1–4: aan wie geeft de oplegger zijn eigen geheim? Lid 2 noemt de commissaris niet als ontvanger van gedeputeerde staten; als voorzitter en lid heeft hij de informatie al. -/
@[artikel "85" 1, artikel "85" 2, artikel "85" 3, artikel "85" 4]
def Informatiehouder.ontvangersEigenGeheim : Informatiehouder → List Informatiehouder
  | .orgaan .staten => [.orgaan .gedeputeerdeStaten, .orgaan .commissaris, .rekenkamer]
  | .orgaan .gedeputeerdeStaten => [.orgaan .staten, .rekenkamer]
  | .orgaan .commissaris => [.orgaan .staten, .orgaan .gedeputeerdeStaten, .rekenkamer]
  | .commissie _ => [.orgaan .staten, .orgaan .gedeputeerdeStaten, .orgaan .commissaris, .rekenkamer]
  | .rekenkamer | .ander => []

/-- Hoort een ontvanger tot de commissies van hoofdstuk V? De drie organen mogen aan elke commissie verstrekken, een commissie niet aan een andere. -/
@[artikel "85" 1, artikel "85" 2, artikel "85" 3]
def Informatiehouder.magAanCommissie : Informatiehouder → Bool
  | .orgaan _ => true
  | _ => false

/-- Art. 85 lid 1–4 en 6: mag `van` de informatie aan `naar` geven? Een ander geheim dan het eigen mogen alleen provinciale staten doorgeven, als zij het kregen, en dan aan iedereen. -/
@[artikel "85" 1, artikel "85" 2, artikel "85" 3, artikel "85" 4, artikel "85" 6]
def Geheim.magVerstrekken (g : Geheim) (van naar : Informatiehouder) : Bool :=
  if g.oplegger == van then van.ontvangersEigenGeheim.contains naar || (match naar with | .commissie _ => van.magAanCommissie | _ => false)
  else van == .orgaan .staten && g.bijStaten

/-- **Over eigen geheimen zijn provinciale staten strenger gebonden dan over die van een ander**: aan een buitenstaander mogen zij alleen geven wat zij van gedeputeerde staten kregen. -/
theorem Geheim.statenAanAnderen : (Geheim.mk (.orgaan .staten) true).magVerstrekken (.orgaan .staten) .ander = false ∧
    (Geheim.mk (.orgaan .gedeputeerdeStaten) true).magVerstrekken (.orgaan .staten) .ander = true ∧ (Geheim.mk (.orgaan .gedeputeerdeStaten) false).magVerstrekken (.orgaan .staten) .ander = false ∧
    (Geheim.mk (.orgaan .gedeputeerdeStaten) true).magVerstrekken (.orgaan .commissaris) .rekenkamer = false := by decide

/-- Art. 85 lid 5: geven gedeputeerde staten of de commissaris informatie aan een commissie met statenleden, dan ook aan provinciale staten. -/
@[artikel "85" 5]
def art85_lid5_ookAanStaten (van : Orgaan) (naar : Commissie) (statenledenInCommissie : Bool) : Bool := van != .staten && naar.magLidZijn .statenlid && statenledenInCommissie

/-- In een commissie van gedeputeerde staten zitten geen statenleden, dus daar speelt lid 5 niet. -/
theorem art85_lid5_alleenStatencommissies (v : Orgaan) (s : Bool) : art85_lid5_ookAanStaten v (.bestuurscommissie .gedeputeerdeStaten) s = false ∧
    art85_lid5_ookAanStaten .commissaris .statencommissie s = s ∧ art85_lid5_ookAanStaten .staten .statencommissie s = false := by cases v <;> cases s <;> decide

/-- Art. 86 lid 1: de geheimhouding staat op het stuk; bij andere informatie is zij passend kenbaar gemaakt. -/
@[artikel "86" 1]
def art86_lid1_kenbaar (schriftelijk vermeldOpStuk passendKenbaarGemaakt : Bool) : Bool := (schriftelijk && vermeldOpStuk) || (!schriftelijk && passendKenbaarGemaakt)

/-- Art. 86 lid 2: de plicht rust op ieder die de informatie kent. -/
@[artikel "86" 2]
def art86_lid2_gebonden (draagtKennis nogGeheim : Bool) : Bool := draagtKennis && nogGeheim

/-- Art. 86 lid 3 en 4: wie de geheimhouding kan opheffen: wie haar oplegde, of bij een commissie ook wie haar instelde. Zodra de informatie aan provinciale staten is verstrekt, alleen nog zij. -/
@[artikel "86" 3, artikel "86" 4]
def Geheim.kanOpheffen (g : Geheim) (door : Informatiehouder) : Bool :=
  if g.bijStaten then door == .orgaan .staten
  else door == g.oplegger || match g.oplegger with
    | .commissie c => door == .orgaan c.insteller.orgaan
    | _ => false

/-- **Lichten gedeputeerde staten provinciale staten in, dan zijn zij de zeggenschap over hun eigen geheim kwijt.** Er is altijd iemand die het kan opheffen. -/
theorem Geheim.zeggenschap (g : Geheim) (d : Informatiehouder) (h : g.bijStaten = true) : (g.kanOpheffen d = true ↔ d = .orgaan .staten) ∧
    ({ g with bijStaten := false } : Geheim).kanOpheffen g.oplegger = true ∧ ∀ c, (Geheim.mk (.commissie c) false).kanOpheffen (.orgaan c.insteller.orgaan) = true := by simp [kanOpheffen, h]

/-- Art. 86 lid 5: wie voor ten hoogste drie maanden van geheime informatie kan worden uitgesloten: een statenlid of een lid van een commissie van provinciale staten dat de geheimhouding schond. -/
@[artikel "86" 5]
def art86_lid5_uitgesloten (statenlid : Bool) (lidVan : Option Commissie) (geschonden : Bool) (maanden : Nat) : Bool :=
  geschonden && decide (maanden ≤ 3) && (statenlid || lidVan.any (·.insteller == .staten))

/-- Een lid van een commissie van gedeputeerde staten valt er niet onder, en langer dan drie maanden kan niet. -/
theorem art86_lid5_grenzen : art86_lid5_uitgesloten true none true 3 = true ∧ art86_lid5_uitgesloten true none true 4 = false ∧ art86_lid5_uitgesloten true none false 1 = false ∧
    art86_lid5_uitgesloten false (some .statencommissie) true 3 = true ∧ art86_lid5_uitgesloten false (some (.bestuurscommissie .gedeputeerdeStaten)) true 3 = false := by decide

end Wetgeving.Provinciewet
