import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Kalender

/-!
# Grondwet, hoofdstuk 3 § 2 (art. 65–72): hoe de Staten-Generaal werken

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Art. 67 bepaalt wanneer een kamer iets heeft besloten. Andere artikelen eisen meer: "ten minste twee derden van het aantal
uitgebrachte stemmen". `Samenhang/Meerderheden.lean` geeft het overzicht.
-/

namespace Wetgeving.Grondwet

open Wetgeving.Kalender

/-! ## Art. 67: quorum en meerderheid -/

/-- Een stemming in een kamer of in de verenigde vergadering. -/
@[artikel "67"]
structure Stemming where
  /-- Het aantal zitting hebbende leden; opengevallen zetels tellen niet mee. -/
  zitting : Nat
  aanwezig : Nat
  voor : Nat
  tegen : Nat
  deriving DecidableEq, Repr

/-- Klopt de telling? Niet meer stemmen dan aanwezigen en niet meer aanwezigen dan leden. -/
def Stemming.klopt (s : Stemming) : Bool :=
  decide (s.voor + s.tegen ≤ s.aanwezig) && decide (s.aanwezig ≤ s.zitting)

/-- Het aantal uitgebrachte stemmen. Interpretatiekeuze: alleen stemmen voor en tegen. Een blanco stem, die bij een
stemming over personen kan voorkomen, telt hier niet; telt hij wel mee, dan is een meerderheid moeilijker te halen. -/
def Stemming.uitgebracht (s : Stemming) : Nat := s.voor + s.tegen

/-- Art. 67 lid 1: beraadslagen of besluiten mag alleen "indien meer dan de helft van het aantal zitting hebbende leden
ter vergadering aanwezig is". -/
@[artikel "67" 1]
def art67_lid1_quorum (s : Stemming) : Bool := decide (s.zitting < 2 * s.aanwezig)

/-- Art. 67 lid 2: "Besluiten worden genomen bij meerderheid van stemmen." Staken de stemmen, dan is er geen meerderheid. -/
@[artikel "67" 1, artikel "67" 2]
def art67_lid2_aangenomen (s : Stemming) : Bool := art67_lid1_quorum s && decide (s.tegen < s.voor)

/-- "met ten minste twee derden van het aantal uitgebrachte stemmen" (o.a. art. 29, 30, 91 en 137). Zonder één uitgebrachte
stem is er geen besluit, omdat art. 67 lid 2 een meerderheid van stemmen vraagt. -/
def tweederde (s : Stemming) : Bool :=
  art67_lid1_quorum s && decide (0 < s.uitgebracht) && decide (2 * s.uitgebracht ≤ 3 * s.voor)

theorem aangenomen_iff (s : Stemming) :
    art67_lid2_aangenomen s = true ↔ s.zitting < 2 * s.aanwezig ∧ s.tegen < s.voor := by
  simp [art67_lid2_aangenomen, art67_lid1_quorum]

theorem tweederde_iff (s : Stemming) :
    tweederde s = true ↔
      s.zitting < 2 * s.aanwezig ∧ 0 < s.voor + s.tegen ∧ 2 * (s.voor + s.tegen) ≤ 3 * s.voor := by
  have h : s.uitgebracht = s.voor + s.tegen := rfl
  rw [← h]
  simp [tweederde, art67_lid1_quorum, and_assoc]

/-- Wie twee derden haalt, heeft ook een gewone meerderheid. -/
theorem tweederde_gewoon (s : Stemming) (h : tweederde s = true) : art67_lid2_aangenomen s = true := by
  rw [tweederde_iff] at h
  rw [aangenomen_iff]
  omega

/-- Art. 51 lid 4: "Bij een verenigde vergadering worden de kamers als één beschouwd." De leden, de aanwezigen en de stemmen
worden dus opgeteld. -/
@[artikel "51" 4]
def verenigd (a b : Stemming) : Stemming :=
  ⟨a.zitting + b.zitting, a.aanwezig + b.aanwezig, a.voor + b.voor, a.tegen + b.tegen⟩

/-- Halen beide kamers afzonderlijk twee derden, dan haalt ook de verenigde vergadering dat. -/
theorem tweederde_verenigd (a b : Stemming) (ha : tweederde a = true) (hb : tweederde b = true) :
    tweederde (verenigd a b) = true := by
  rw [tweederde_iff] at *
  simp only [verenigd]
  omega

/-- Omgekeerd niet: 150 stemmen van de Tweede Kamer zijn twee derden van 225, ook als de hele Eerste Kamer tegenstemt. -/
theorem verenigd_zonderEersteKamer :
    tweederde (verenigd ⟨150, 150, 150, 0⟩ ⟨75, 75, 0, 75⟩) = true ∧ art67_lid2_aangenomen ⟨75, 75, 0, 75⟩ = false := by
  decide

/-- Het quorum van een volledig bezette Tweede Kamer, Eerste Kamer en verenigde vergadering. -/
theorem art67_lid1_volleBezetting (a v t : Nat) :
    (art67_lid1_quorum ⟨150, a, v, t⟩ = true ↔ 76 ≤ a) ∧ (art67_lid1_quorum ⟨75, a, v, t⟩ = true ↔ 38 ≤ a) ∧
      (art67_lid1_quorum ⟨225, a, v, t⟩ = true ↔ 113 ≤ a) := by
  simp only [art67_lid1_quorum, decide_eq_true_eq]
  omega

/-- Stemmen alle 150 leden van de Tweede Kamer, dan zijn er 100 nodig voor twee derden. 51 tegenstemmen houden zo'n besluit
dus tegen, 50 niet. In de Eerste Kamer zijn dat er 50 van 75, en 26 tegen. -/
theorem tweederde_volleKamer (v : Nat) (hv : v ≤ 150) :
    (tweederde ⟨150, 150, v, 150 - v⟩ = true ↔ 100 ≤ v) ∧
      (v ≤ 75 → (tweederde ⟨75, 75, v, 75 - v⟩ = true ↔ 50 ≤ v)) := by
  rw [tweederde_iff, tweederde_iff]
  dsimp only
  omega

/-- Het minimum als ieder aanwezig lid stemt: 51 voorstemmen in de Tweede Kamer en 26 in de Eerste Kamer. Meer dan de
helft van de leden is met die aantallen niet nodig, ook niet om de Grondwet te wijzigen. -/
theorem tweederde_minimum (z a v : Nat) (hv : v ≤ a) (h : tweederde ⟨z, a, v, a - v⟩ = true) :
    (z = 150 → 51 ≤ v) ∧ (z = 75 → 26 ≤ v) := by
  rw [tweederde_iff] at h
  dsimp only at h
  omega

example : tweederde ⟨150, 76, 51, 25⟩ = true ∧ tweederde ⟨75, 38, 26, 12⟩ = true := by decide

/-- Art. 67 lid 3: "De leden stemmen zonder last." Een afspraak of instructie bindt een lid niet: zijn stem telt zoals hij haar
uitbrengt. Ook art. 129 lid 6 zegt dit, voor staten en raad. -/
@[artikel "67" 3, artikel "129" 6]
def art67_lid3_stem (uitgebracht : Bool) (_last : Option Bool) : Bool := uitgebracht

/-- Art. 67 lid 4: over zaken wordt mondeling en hoofdelijk gestemd "wanneer één lid dit verlangt". Over personen niet. -/
@[artikel "67" 4]
def art67_lid4_hoofdelijk (overZaken : Bool) (verlangdDoor : Nat) : Bool := overZaken && decide (1 ≤ verlangdDoor)

/-! ## Art. 65: Prinsjesdag -/

/-- De derde dinsdag van september. -/
@[artikel "65"]
def art65_derdeDinsdag (jaar : Nat) : Dag :=
  let eerste := Datum.nr ⟨jaar, 9, 1⟩
  eerste + (8 - eerste % 7) % 7 + 14

/-- Het is een dinsdag, en altijd 15 tot en met 21 september. -/
theorem art65_derdeDinsdag_juist (jaar : Nat) :
    weekdag (art65_derdeDinsdag jaar) = .dinsdag ∧ Datum.nr ⟨jaar, 9, 15⟩ ≤ art65_derdeDinsdag jaar ∧
      art65_derdeDinsdag jaar ≤ Datum.nr ⟨jaar, 9, 21⟩ := by
  have h15 : Datum.nr ⟨jaar, 9, 15⟩ = Datum.nr ⟨jaar, 9, 1⟩ + 14 := by simp [Datum.nr]
  have h21 : Datum.nr ⟨jaar, 9, 21⟩ = Datum.nr ⟨jaar, 9, 1⟩ + 20 := by simp [Datum.nr]
  rw [h15, h21]
  unfold art65_derdeDinsdag
  generalize Datum.nr ⟨jaar, 9, 1⟩ = e
  revert e
  intro (e : Nat)
  change weekdag (e + (8 - e % 7) % 7 + 14) = _ ∧ (e + 14 : Nat) ≤ e + (8 - e % 7) % 7 + 14 ∧
    (e + (8 - e % 7) % 7 + 14 : Nat) ≤ e + 20
  refine ⟨?_, by omega, by omega⟩
  have h : (e + (8 - e % 7) % 7 + 14) % 7 = 1 := by omega
  simp [weekdag, h]

example : art65_derdeDinsdag 2023 = Datum.nr ⟨2023, 9, 19⟩ ∧ art65_derdeDinsdag 2024 = Datum.nr ⟨2024, 9, 17⟩ := by decide

/-- Art. 65: "of op een bij de wet te bepalen eerder tijdstip". De wet kan de dag vervroegen, niet uitstellen. -/
@[artikel "65"]
def art65_dag (jaar : Nat) (bijWetBepaald : Option Dag) : Dag :=
  match bijWetBepaald with
  | none => art65_derdeDinsdag jaar
  | some d => min d (art65_derdeDinsdag jaar)

theorem art65_nooitLater (jaar : Nat) (d : Option Dag) : art65_dag jaar d ≤ art65_derdeDinsdag jaar := by
  cases d with
  | none => exact Nat.le_refl _
  | some d => exact Nat.min_le_right _ _

/-! ## Art. 66: openbaarheid -/

/-- Art. 66 lid 2: "De deuren worden gesloten, wanneer een tiende deel van het aantal aanwezige leden het vordert of de
voorzitter het nodig oordeelt." -/
@[artikel "66" 2]
def art66_lid2_deurenDicht (aanwezig vorderen : Nat) (voorzitterNodig : Bool) : Bool :=
  voorzitterNodig || (decide (0 < vorderen) && decide (aanwezig ≤ 10 * vorderen))

/-- Art. 66 lid 1 en 3: na het sluiten beslist de vergadering zelf of zij in beslotenheid verder gaat. De vergadering is
openbaar tenzij de deuren dicht zijn én een meerderheid beslotenheid wil. -/
@[artikel "66" 1, artikel "66" 3]
def art66_openbaar (deurenDicht : Bool) (beslotenVerder : Stemming) : Bool :=
  !(deurenDicht && art67_lid2_aangenomen beslotenVerder)

/-- Een tiende van de aanwezigen kan de deuren laten sluiten, maar zonder meerderheid gaan zij weer open. -/
example : art66_lid2_deurenDicht 150 15 false = true ∧ art66_lid2_deurenDicht 150 14 false = false ∧
    art66_openbaar true ⟨150, 150, 15, 135⟩ = true := by decide

/-! ## Art. 68–72: inlichtingen, toegang, enquête, onschendbaarheid en reglement -/

/-- Art. 68: ministers en staatssecretarissen geven "de door een of meer leden verlangde inlichtingen waarvan het verstrekken
niet in strijd is met het belang van de staat". Eén lid is genoeg; een meerderheid is niet nodig. -/
@[artikel "68"]
def art68_moetVerstrekken (verlangdDoor : Nat) (strijdMetBelangStaat : Bool) : Bool :=
  decide (1 ≤ verlangdDoor) && !strijdMetBelangStaat

/-- De deelnemers aan een vergadering van de Staten-Generaal. -/
@[artikel "69", artikel "71"]
inductive Deelnemer where
  | lid | minister | staatssecretaris
  /-- Wie een bewindspersoon bijstaat (art. 69 lid 3) of anders aan de beraadslaging deelneemt. -/
  | anderePersoon
  deriving DecidableEq, Repr

/-- Art. 69 lid 1 en 3: wie toegang heeft. Een helper komt binnen als een bewindspersoon hem heeft aangewezen. -/
@[artikel "69" 1, artikel "69" 3]
def art69_toegang (aangewezenDoorBewindspersoon : Bool) : Deelnemer → Bool
  | .lid | .minister | .staatssecretaris => true
  | .anderePersoon => aangewezenDoorBewindspersoon

/-- Art. 69 lid 2: de kamers kunnen een bewindspersoon uitnodigen. De tekst zegt "uitgenodigd", niet "verplicht". -/
@[artikel "69" 2]
def art69_lid2_uitnodigen : Deelnemer → Bool
  | .minister | .staatssecretaris => true
  | _ => false

/-- De vergaderingen waaraan de Grondwet rechten toekent: elke kamer apart en beide samen. -/
@[artikel "70", artikel "72"]
inductive Vergadering where
  | tweedeKamer | eersteKamer | verenigdeVergadering
  deriving DecidableEq, Repr

/-- Art. 70: het recht van onderzoek komt "zowel ieder afzonderlijk als in verenigde vergadering" toe aan de kamers. De wet
regelt het. `besluit` is de stemming over het instellen: de Grondwet geeft een minderheid geen enquêterecht. -/
@[artikel "70"]
def art70_enquete (_ : Vergadering) (regeling : Grondslag) (besluit : Stemming) : Bool :=
  Wetsterm.regelen.toegestaan regeling && art67_lid2_aangenomen besluit

vereist WetParlementaireEnquete2008 art "2" voor art70_enquete omdat "besluit tot een enquête op voorstel van een of meer leden"

/-- Wat iemand heeft gezegd of overgelegd, en waar. -/
@[artikel "71"]
structure Uitlating where
  /-- Lid, bewindspersoon of andere deelnemer aan de beraadslaging. -/
  deelnemerAanBeraadslaging : Bool
  /-- In een vergadering van de Staten-Generaal of van een commissie daaruit, of schriftelijk aan deze overgelegd. -/
  inVergaderingOfOvergelegd : Bool
  deriving DecidableEq, Repr

/-- Art. 71: de spreker kan niet in rechte worden vervolgd of aangesproken. Dat geldt ook voor een burgerlijke vordering. -/
@[artikel "71"]
def art71_onschendbaar (u : Uitlating) : Bool := u.deelnemerAanBeraadslaging && u.inVergaderingOfOvergelegd

/-- Dezelfde woorden buiten de vergadering, bijvoorbeeld in een interview, zijn niet beschermd. -/
example : art71_onschendbaar ⟨true, false⟩ = false := rfl

/-- Art. 72: elke vergadering stelt haar eigen reglement van orde vast; `vaststeller` moet dus de vergadering zelf zijn. -/
@[artikel "72"]
def art72_reglementGeldig (voor_ vaststeller : Vergadering) : Bool := voor_ == vaststeller

/-- De verenigde vergadering kan dus niet volstaan met het reglement van een van de kamers. -/
example : art72_reglementGeldig .verenigdeVergadering .eersteKamer = false := rfl

end Wetgeving.Grondwet
