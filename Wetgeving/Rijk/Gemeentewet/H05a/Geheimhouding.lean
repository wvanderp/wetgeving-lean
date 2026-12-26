import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid

/-!
# Gemeentewet, hoofdstuk Va: geheimhouding (art. 87–89)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Over een besloten raadsvergadering geldt geheimhouding van rechtswege (art. 23 lid 4, `H02/Vergadering.lean`).
-/

namespace Wetgeving.Gemeentewet

/-- Wie geheime informatie kan hebben of krijgen (art. 87 en 88). -/
@[artikel "87", artikel "88"]
inductive Informatiehouder where
  | orgaan (o : Orgaan)
  | commissie (c : Commissie)
  | rekenkamer
  /-- Ieder ander. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 87: raad, college, burgemeester en commissies kunnen geheimhouding opleggen. De rekenkamer niet. -/
@[artikel "87"]
def Informatiehouder.kanOpleggen : Informatiehouder → Bool
  | .orgaan _ | .commissie _ => true
  | _ => false

/-- Art. 87: geheimhouding opleggen kan alleen voor informatie die bij het orgaan zelf berust, en wegens een belang van art. 5.1 lid 1
of 2 Wet open overheid. -/
@[artikel "87"]
def art87_mag (door : Informatiehouder) (berustBijOrgaan : Bool) (belang : WetOpenOverheid.Uitzonderingsgrond) : Bool :=
  door.kanOpleggen && berustBijOrgaan && WetOpenOverheid.art5_1_lid1_2_genoemd belang

/-- **"Onevenredige benadeling" is geen reden voor geheimhouding.** De restgrond van art. 5.1 lid 5 Woo kan een Woo-verzoek tegenhouden, maar art. 87
noemt alleen lid 1 en 2. -/
theorem art87_geenRestgrond (door : Informatiehouder) (b u : Bool) :
    art87_mag door b (.onevenredigeBenadeling u) = false ∧
      (WetOpenOverheid.Uitzonderingsgrond.onevenredigeBenadeling true).magWeigeren .gewoon false = true := by
  simp [art87_mag, WetOpenOverheid.art5_1_lid1_2_genoemd, WetOpenOverheid.Uitzonderingsgrond.lid, WetOpenOverheid.Uitzonderingsgrond.magWeigeren]

/-- **Met geheimhouding kan een gemeente gegevens achterhouden die zij volgens de Woo zou moeten geven.** Art. 87 vraagt alleen om een belang van
art. 5.1 en zondert uitstootgegevens niet uit. De bijlage bij de Woo noemt art. 87, zodat een verzoek dan op de geheimhouding stuit (art. 8.8 Woo). -/
theorem art87_uitstootgegevens (l : List WetOpenOverheid.Belang) :
    art87_mag (.orgaan .college) true (.vertrouwelijkeBedrijfsgegevens false) = true ∧
      ({ soort := .emissies, belangen := l } : WetOpenOverheid.Passage).moetOpenbaar = true ∧
      ({ soort := .emissies, belangen := l, bijlagebepaling := true } : WetOpenOverheid.Passage).moetOpenbaar = false :=
  ⟨by decide, WetOpenOverheid.emissies_openbaar l, rfl⟩

/-- Geheime informatie. -/
@[artikel "87", artikel "88", artikel "89"]
structure Geheim where
  /-- Wie de geheimhouding oplegde; bij art. 23 lid 4 de raad. -/
  oplegger : Informatiehouder
  /-- De informatie is aan de raad verstrekt. -/
  bijRaad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 88 lid 1–4 en 6: mag `van` de informatie aan `naar` geven? Een orgaan geeft alleen door wat het zelf geheim verklaarde. Heeft een
ander orgaan de raad ingelicht, dan mag de raad die informatie ook aan anderen geven. -/
@[artikel "88" 1, artikel "88" 2, artikel "88" 3, artikel "88" 4, artikel "88" 6]
def Geheim.magVerstrekken (g : Geheim) (van naar : Informatiehouder) : Bool :=
  if g.oplegger == van then
    van != naar && match van, naar with
      /- Lid 2 noemt de burgemeester niet als ontvanger van het college. Als voorzitter en lid heeft hij de informatie al. -/
      | .orgaan .college, .orgaan .burgemeester => false
      | .orgaan _, .orgaan _ | .orgaan _, .rekenkamer | .orgaan _, .commissie _ => true
      | .commissie _, .orgaan _ | .commissie _, .rekenkamer => true
      | _, _ => false
  else van == .orgaan .raad && g.bijRaad

/-- Over eigen geheimen is de raad strenger gebonden dan over die van een ander: aan een buitenstaander mag hij alleen informatie geven die
hij van het college kreeg. -/
theorem Geheim.raadAanAnderen :
    ({ oplegger := .orgaan .raad } : Geheim).magVerstrekken (.orgaan .raad) .ander = false ∧
    ({ oplegger := .orgaan .college, bijRaad := true } : Geheim).magVerstrekken (.orgaan .raad) .ander = true := by decide

/-- De ene commissie mag geheime informatie niet rechtstreeks aan de andere geven. -/
theorem Geheim.commissieAanCommissie (c d : Commissie) :
    ({ oplegger := .commissie c } : Geheim).magVerstrekken (.commissie c) (.commissie d) = false := by
  simp [magVerstrekken]

/-- Art. 88 lid 5: geeft het college of de burgemeester informatie aan een commissie met raadsleden, dan ook aan de raad. -/
@[artikel "88" 5]
def art88_lid5_ookAanRaad (van : Orgaan) (naar : Commissie) (raadsledenInCommissie : Bool) : Bool :=
  van != .raad && naar.magLidZijn .raadslid && raadsledenInCommissie

/-- Art. 89 lid 1: de geheimhouding staat op het stuk; bij andere informatie is zij passend kenbaar gemaakt. -/
@[artikel "89" 1]
def art89_lid1_kenbaar (schriftelijk vermeldOpStuk passendKenbaarGemaakt : Bool) : Bool :=
  if schriftelijk then vermeldOpStuk else passendKenbaarGemaakt

/-- Art. 89 lid 2: de plicht rust op ieder die de informatie kent, niet alleen op bestuurders. -/
@[artikel "89" 2]
def art89_lid2_gebonden (draagtKennis nogGeheim : Bool) : Bool := draagtKennis && nogGeheim

/-- Art. 89 lid 3 en 4: wie de geheimhouding kan opheffen. Zodra de informatie aan de raad is verstrekt, alleen nog de raad. -/
@[artikel "89" 3, artikel "89" 4]
def Geheim.kanOpheffen (g : Geheim) (door : Informatiehouder) : Bool :=
  if g.bijRaad then door == .orgaan .raad
  else door == g.oplegger || match g.oplegger with
    | .commissie c => door == .orgaan c.insteller
    | _ => false

/-- Licht het college de raad in, dan verliest het de zeggenschap over zijn eigen geheimhouding, en krijgt de raad die. -/
theorem Geheim.zeggenschapNaarRaad (g : Geheim) (h : g.bijRaad = true) (d : Informatiehouder) :
    g.kanOpheffen d = true ↔ d = .orgaan .raad := by
  simp [kanOpheffen, h]

/-- Er is altijd iemand die de geheimhouding kan opheffen. -/
theorem Geheim.altijdOpTeHeffen (g : Geheim) : ∃ d, g.kanOpheffen d = true := by
  by_cases h : g.bijRaad = true
  · exact ⟨.orgaan .raad, by simp [kanOpheffen, h]⟩
  · exact ⟨g.oplegger, by simp [kanOpheffen, h]⟩

/-- Art. 89 lid 5: wie door de raad kan worden uitgesloten van geheime informatie: een raadslid, of een lid van een commissie van de
raad, dat de geheimhouding schond, voor ten hoogste drie maanden. -/
@[artikel "89" 5]
def art89_lid5_uitgesloten (raadslid : Bool) (lidVan : Option Commissie) (geschonden : Bool) (maanden : Nat) : Bool :=
  (raadslid || lidVan.any (·.insteller == .raad)) && geschonden && decide (maanden ≤ 3)

end Wetgeving.Gemeentewet
