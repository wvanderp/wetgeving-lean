import ApvNissewaard.Basis.Besluit
import ApvNissewaard.H1.Definities

/-!
# Hoofdstuk 2 — lokale hulpbegrippen

Begrippen die in hoofdstuk 2 vaak terugkomen maar (nog) niet in `Basis/` staan. Ze zijn hier
lokaal gedefinieerd zodat hoofdstuk 2 los van de andere hoofdstukken kan groeien.
**Kandidaten om naar `Basis/` te verhuizen**: `Plaats` (uit 1:1), `Tijdstip` (minuten sinds
een maandag 00.00 uur, met weekdag), `Datum`/`KalenderMoment` (voor de jaarwisseling),
`overtreding` (verbod ∧ geen uitzondering) en `Cm` (lengtematen).

Geen enkel begrip hier is een artikel; daarom heeft niets hier een `art2_…`-naam.
-/

namespace Apv.H2

open Apv

/-! ## Verboden en uitzonderingen -/

/-- Het patroon van bijna elk verbod in de APV: het verbod geldt **en** geen enkele uitzondering
(ontheffing, vergunning, buitentoepassingverklaring) is van toepassing. -/
def overtreding (verbod uitzondering : Prop) : Prop := verbod ∧ ¬ uitzondering

instance (v u : Prop) [Decidable v] [Decidable u] : Decidable (overtreding v u) := by
  unfold overtreding; infer_instance

theorem overtreding_vereist_verbod {v u : Prop} : overtreding v u → v := And.left

theorem uitzondering_sluit_overtreding_uit {v u : Prop} (h : u) : ¬ overtreding v u :=
  fun ⟨_, hu⟩ => hu h

/-! ## Plaatsen (APV 1:1, lokaal overgenomen)

APV 1:1 definieert onder meer "openbare plaats" en "weg". Voor hoofdstuk 2 volstaat een
plaats met een paar ja/nee-eigenschappen. Aanwijzingen door college of burgemeester zijn
**parameters** (`Aanwijzing`): de APV legt niet vast welke plaatsen worden aangewezen. -/

/-- Een plaats met de eigenschappen die hoofdstuk 2 gebruikt. -/
structure Plaats where
  /-- Openbare plaats in de zin van APV 1:1. -/
  openbaar : Bool := true
  /-- Weg in de zin van APV 1:1. -/
  weg : Bool := false
  /-- Binnen de bebouwde kom. -/
  bebouwdeKom : Bool := true
  deriving DecidableEq, Repr

/-- Evalueer de gedeelde definities van APV 1:1 voor de lokale beslisfuncties. -/
def Plaats.vanH1 (p : Apv.H1.Plaats) : Plaats where
  openbaar := decide (Apv.H1.art1_1_openbarePlaats p)
  weg := decide (Apv.H1.art1_1_weg p)
  bebouwdeKom := decide (Apv.H1.art1_1_bebouwdeKom p)

/-- Een aanwijzingsbesluit (van college of burgemeester): welke plaatsen zijn aangewezen. -/
abbrev Aanwijzing := Plaats → Bool

/-- Er is niets aangewezen. -/
def geenAanwijzing : Aanwijzing := fun _ => false

/-! ## Lengtes

Lengtes rekenen we in hele centimeters, zodat "2,2 meter" en "0,25 meter" exacte
natuurlijke getallen worden (220 en 25). -/

abbrev Cm := Nat

/-- `m` meter in centimeters. -/
def meter (m : Nat) : Cm := 100 * m

/-! ## Tijdstippen in een doorlopende week-telling

`Tijdstip` telt minuten vanaf een (willekeurige) maandag 00.00 uur. Daarmee kun je "48 uur
vóór" en "de werkdag die voorafgaat" uitrekenen. Dag `0` is een maandag. -/

abbrev Tijdstip := Nat

/-- Dagnummer van een tijdstip (dag 0 = maandag). -/
def Tijdstip.dag (t : Tijdstip) : Nat := t / 1440

/-- Minuut van de dag van een tijdstip. -/
def Tijdstip.minuut (t : Tijdstip) : Nat := t % 1440

/-- Weekdag-index van een dagnummer: 0 = maandag, …, 6 = zondag. -/
def weekdagIndex (d : Nat) : Nat := d % 7

/-- Begin (00.00 uur) van dag `d`. -/
def dagBegin (d : Nat) : Tijdstip := d * 1440

/-- Tijdstip op dag `d` om `h:m`. -/
def op (d h m : Nat) : Tijdstip := dagBegin d + hm h m

/-- Een kalender van feestdagen: welke dagnummers algemeen erkende feestdagen zijn.
De APV noemt "algemeen erkende feestdagen" (Algemene termijnenwet); welke dat zijn is hier
een parameter. -/
abbrev Feestdagen := Nat → Bool

def geenFeestdagen : Feestdagen := fun _ => false

/-- Een werkdag: maandag t/m vrijdag en geen feestdag. -/
def isWerkdag (f : Feestdagen) (d : Nat) : Bool := weekdagIndex d < 5 && !f d

/-- De laatste werkdag strikt vóór dag `d`. We zoeken hoogstens `fuel` dagen terug
(14 is ruim genoeg voor elke realistische feestdagenkalender). Geeft `none` als er geen
gevonden wordt. -/
def vorigeWerkdag (f : Feestdagen) : (d : Nat) → (fuel : Nat := 14) → Option Nat
  | 0, _ => none
  | _, 0 => none
  | d + 1, fuel + 1 => if isWerkdag f d then some d else vorigeWerkdag f d fuel

/-- `n` werkdagen vóór dag `d` (de dag zelf telt niet mee). -/
def werkdagenVoor (f : Feestdagen) (d : Nat) : Nat → Option Nat
  | 0 => some d
  | n + 1 => (vorigeWerkdag f d).bind (fun d' => werkdagenVoor f d' n)

/-- De vorige werkdag ligt echt eerder. -/
theorem vorigeWerkdag_lt (f : Feestdagen) :
    ∀ (d fuel d' : Nat), vorigeWerkdag f d fuel = some d' → d' < d := by
  intro d fuel
  induction fuel generalizing d with
  | zero => intro d' h; cases d <;> simp [vorigeWerkdag] at h
  | succ n ih =>
    intro d' h
    cases d with
    | zero => simp [vorigeWerkdag] at h
    | succ d =>
      simp only [vorigeWerkdag] at h
      split at h
      · simp at h; omega
      · have := ih d d' h; omega

/-- `n` werkdagen terug is ten minste `n` kalenderdagen terug. -/
theorem werkdagenVoor_le (f : Feestdagen) :
    ∀ (n d d' : Nat), werkdagenVoor f d n = some d' → d' + n ≤ d := by
  intro n
  induction n with
  | zero => intro d d' h; simp [werkdagenVoor] at h; omega
  | succ n ih =>
    intro d d' h
    simp only [werkdagenVoor] at h
    cases hv : vorigeWerkdag f d with
    | none => simp [hv] at h
    | some e =>
      simp [hv] at h
      have h1 := ih e d' h
      have h2 := vorigeWerkdag_lt f d 14 e hv
      omega

/-! ## Kalenderdatum (voor de jaarwisseling)

Voor 2:73a (carbidschieten tussen 31 december en 1 januari) is een echte datum nodig. -/

structure Datum where
  jaar : Nat
  maand : Nat
  dag : Nat
  deriving DecidableEq, Repr

/-- Een moment op de kalender: datum en minuut van de dag. -/
structure KalenderMoment where
  datum : Datum
  minuut : Nat
  deriving DecidableEq, Repr

/-- Sorteersleutel: lexicografisch op (jaar, maand, dag, minuut). Klopt voor geldige
waarden (maand ≤ 12, dag ≤ 31, minuut < 1440). -/
def KalenderMoment.sleutel (k : KalenderMoment) : Nat :=
  ((k.datum.jaar * 13 + k.datum.maand) * 32 + k.datum.dag) * 1440 + k.minuut

instance : LE KalenderMoment := ⟨fun a b => a.sleutel ≤ b.sleutel⟩
instance : LT KalenderMoment := ⟨fun a b => a.sleutel < b.sleutel⟩
instance (a b : KalenderMoment) : Decidable (a ≤ b) := Nat.decLe _ _
instance (a b : KalenderMoment) : Decidable (a < b) := Nat.decLt _ _

/-- Kort: `km j m d h mi` is `d-m-j h:mi`. -/
def km (j m d h mi : Nat) : KalenderMoment := ⟨⟨j, m, d⟩, hm h mi⟩

end Apv.H2
