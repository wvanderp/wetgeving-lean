import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen

/-!
# Waterschapswet, hoofdstuk VIIIa: geheimhouding (art. 55b–55d)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Wie geheime informatie kan hebben of krijgen (art. 55b en 55c). -/
@[artikel "55b", artikel "55c"]
inductive Informatiehouder where
  | orgaan (o : Orgaan)
  /-- Een commissie van het waterschap; `insteller`: het orgaan dat haar instelde. De wet regelt commissies verder niet. -/
  | commissie (insteller : Orgaan)
  | rekenkamer
  | ander
  deriving DecidableEq, Repr

/-- Art. 55b: de drie organen en een commissie kunnen geheimhouding opleggen; de rekenkamer niet. -/
@[artikel "55b"]
def Informatiehouder.kanOpleggen : Informatiehouder → Bool
  | .orgaan _ | .commissie _ => true
  | .rekenkamer | .ander => false

/-- Art. 55b: opleggen kan alleen voor informatie die bij het orgaan zelf berust, wegens een belang van art. 5.1 lid 1 of 2 Wet open overheid. -/
@[artikel "55b"]
def art55b_mag (door : Informatiehouder) (berustBijOrgaan : Bool) (belang : WetOpenOverheid.Uitzonderingsgrond) : Bool := door.kanOpleggen && berustBijOrgaan && WetOpenOverheid.art5_1_lid1_2_genoemd belang

/-- **"Onevenredige benadeling" is ook voor het waterschap geen reden voor geheimhouding**, hoewel het daarop wel een Woo-verzoek kan weigeren. -/
theorem art55b_geenRestgrond (d : Informatiehouder) (b u : Bool) : art55b_mag d b (.onevenredigeBenadeling u) = false ∧ (WetOpenOverheid.Uitzonderingsgrond.onevenredigeBenadeling true).magWeigeren .gewoon false = true ∧
    art55b_mag .rekenkamer true (.onevenredigeBenadeling u) = false ∧ (∀ g, art55b_mag d false g = false) ∧ (∀ g, art55b_mag (.orgaan .voorzitter) true g = WetOpenOverheid.art5_1_lid1_2_genoemd g) ∧ ∀ g, art55b_mag .rekenkamer true g = false := by
  simp [art55b_mag, WetOpenOverheid.art5_1_lid1_2_genoemd, WetOpenOverheid.Uitzonderingsgrond.lid, WetOpenOverheid.Uitzonderingsgrond.magWeigeren, Informatiehouder.kanOpleggen]

/-- Geheime informatie. -/
@[artikel "55b", artikel "55c", artikel "55d"]
structure Geheim where
  /-- Wie de geheimhouding oplegde; bij art. 35 lid 4 het algemeen bestuur. -/
  oplegger : Informatiehouder
  /-- De informatie is aan het algemeen bestuur verstrekt. -/
  bijAlgemeenBestuur : Bool := false
  deriving DecidableEq, Repr

/-- Art. 55c lid 1–4: mag de oplegger zijn eigen geheim aan `naar` geven? Lid 2 noemt de voorzitter niet: als lid van het dagelijks bestuur heeft hij de informatie al. De rekenkamer noemt geen enkel lid. -/
@[artikel "55c" 1, artikel "55c" 2, artikel "55c" 3, artikel "55c" 4]
def Informatiehouder.magEigenGeheimAan (van naar : Informatiehouder) : Bool :=
  match van, naar with
  | .orgaan .algemeenBestuur, .orgaan .dagelijksBestuur | .orgaan .algemeenBestuur, .orgaan .voorzitter => true
  | .orgaan .dagelijksBestuur, .orgaan .algemeenBestuur => true
  | .orgaan .voorzitter, .orgaan .algemeenBestuur | .orgaan .voorzitter, .orgaan .dagelijksBestuur => true
  | .orgaan _, .commissie _ => true
  | .commissie _, .orgaan _ => true
  | _, _ => false

/-- Art. 55c lid 1–5: mag `van` de informatie aan `naar` geven? Een ander geheim dan het eigen mag alleen het algemeen bestuur doorgeven, als het dat kreeg, en dan aan iedereen. -/
@[artikel "55c" 1, artikel "55c" 2, artikel "55c" 3, artikel "55c" 4, artikel "55c" 5]
def Geheim.magVerstrekken (g : Geheim) (van naar : Informatiehouder) : Bool := if g.oplegger == van then van.magEigenGeheimAan naar else van == .orgaan .algemeenBestuur && g.bijAlgemeenBestuur

/-- **Geen orgaan van het waterschap mag zijn geheimen aan de eigen rekenkamer geven.** In de Gemeentewet staat zij in elk van deze leden; hier niet, terwijl zij volgens art. 97b lid 2 wel alle inlichtingen moet krijgen die zij nodig vindt. Alleen een geheim
van een ander orgaan kan het algemeen bestuur aan haar doorgeven. -/
theorem rekenkamer_geenGeheimen (g : Geheim) (o i : Orgaan) : ({ g with oplegger := .orgaan o } : Geheim).magVerstrekken (.orgaan o) .rekenkamer = false ∧ ({ g with oplegger := .commissie i } : Geheim).magVerstrekken (.commissie i) .rekenkamer = false ∧
    (Geheim.mk (.orgaan .dagelijksBestuur) true).magVerstrekken (.orgaan .algemeenBestuur) .rekenkamer = true ∧ (Geheim.mk (.orgaan .dagelijksBestuur) false).magVerstrekken (.orgaan .algemeenBestuur) .rekenkamer = false := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> simp only [Geheim.magVerstrekken, beq_self_eq_true, ite_true] <;> first | (cases o <;> rfl) | rfl

/-- Binnen het bestuur kan elk geheim rond, behalve van commissie naar commissie; een ander orgaan geeft niets door. -/
theorem geheim_rondgang (i j o p : Orgaan) : (Geheim.mk (.commissie i) false).magVerstrekken (.commissie i) (.commissie j) = false ∧ (Geheim.mk (.orgaan o) false).magVerstrekken (.orgaan o) (.commissie i) = true ∧
    (Geheim.mk (.commissie i) false).magVerstrekken (.commissie i) (.orgaan o) = true ∧ (o ≠ p → (Geheim.mk (.orgaan o) false).magVerstrekken (.orgaan o) (.orgaan p) = !(o == .dagelijksBestuur && p == .voorzitter)) ∧
    (Geheim.mk (.orgaan .algemeenBestuur) true).magVerstrekken (.orgaan .voorzitter) (.commissie i) = false ∧ (Geheim.mk (.orgaan .algemeenBestuur) true).magVerstrekken (.orgaan .algemeenBestuur) .ander = false := by
  cases i <;> cases j <;> cases o <;> cases p <;> decide

/-- Art. 55d lid 1: de geheimhouding staat op het stuk; bij andere informatie is zij passend kenbaar gemaakt. -/
@[artikel "55d" 1]
def art55d_lid1_kenbaar (schriftelijk vermeldOpStuk passendKenbaarGemaakt : Bool) : Bool := if schriftelijk then vermeldOpStuk else passendKenbaarGemaakt

/-- Art. 55d lid 2: de plicht rust op ieder die de informatie kent. -/
@[artikel "55d" 2]
def art55d_lid2_gebonden (draagtKennis nogGeheim : Bool) : Bool := draagtKennis && nogGeheim

/-- Art. 55d lid 3 en 4: wie de geheimhouding kan opheffen: wie haar oplegde, of bij een commissie ook wie haar instelde. Zodra de informatie aan het algemeen bestuur is verstrekt, alleen nog dat bestuur. -/
@[artikel "55d" 3, artikel "55d" 4]
def Geheim.kanOpheffen (g : Geheim) (door : Informatiehouder) : Bool :=
  if g.bijAlgemeenBestuur then door == .orgaan .algemeenBestuur
  else door == g.oplegger || match g.oplegger with
    | .commissie insteller => door == .orgaan insteller
    | _ => false

/-- **Vertelt het dagelijks bestuur een geheim aan het algemeen bestuur, dan beslist dat voortaan.** -/
theorem Geheim.zeggenschap (g : Geheim) (d : Informatiehouder) (i : Orgaan) (k v p : Bool) (h : g.bijAlgemeenBestuur = true) : (g.kanOpheffen d = true ↔ d = .orgaan .algemeenBestuur) ∧ ({ g with bijAlgemeenBestuur := false } : Geheim).kanOpheffen g.oplegger = true ∧
    (Geheim.mk (.commissie i) false).kanOpheffen (.orgaan i) = true ∧ art55d_lid1_kenbaar true v p = v ∧ art55d_lid1_kenbaar false v p = p ∧ art55d_lid2_gebonden k v = (k && v) := by simp [kanOpheffen, h, art55d_lid1_kenbaar, art55d_lid2_gebonden]

/-- Art. 55d lid 5: wie voor ten hoogste drie maanden van geheime informatie kan worden uitgesloten: een lid van het algemeen bestuur dat de geheimhouding schond. -/
@[artikel "55d" 5]
def art55d_lid5_uitgesloten (lidAlgemeenBestuur geschonden : Bool) (maanden : Nat) : Bool := lidAlgemeenBestuur && geschonden && decide (maanden ≤ 3)

/-- **Een commissielid van buiten dat lekt, kan niet worden uitgesloten**; bij een gemeente kan dat wel. -/
theorem art55d_lid5_grenzen (l g : Bool) : art55d_lid5_uitgesloten l g 3 = (l && g) ∧ art55d_lid5_uitgesloten true true 4 = false := by cases l <;> cases g <;> decide

/-- Een geheim uit een besloten vergadering (art. 35 lid 4) is een geheim van het algemeen bestuur zelf: alleen dat bestuur heft het op. -/
theorem besloten_isGeheim (d : Informatiehouder) (o : Bool) : art35_lid4_geheimhouding (art35_besloten true true) o = !o ∧ ((Geheim.mk (.orgaan .algemeenBestuur) true).kanOpheffen d = true ↔ d = .orgaan .algemeenBestuur) := by
  cases o <;> simp [art35_lid4_geheimhouding, art35_besloten, Geheim.kanOpheffen]

end Wetgeving.Waterschapswet
