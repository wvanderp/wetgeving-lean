import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdelingen 10.2.2 en 10.2.3: vernietiging en schorsing door een ander bestuursorgaan

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 10:33–10:45.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

open Kalender

/-! ## Schorsing (art. 10:43–10:45) -/

/-- Een schorsing in afwachting van een mogelijke vernietiging (art. 10:43 en 10:44). -/
@[artikel "10:43", artikel "10:44"]
structure Schorsing where
  begin_ : Dag
  /-- Art. 10:44 lid 1: het besluit bepaalt de duur; hier de laatste dag. -/
  tot : Dag
  /-- Lid 2: de laatste dag na de ene mogelijke verlenging. -/
  verlengdTot : Option Dag := none
  /-- Lid 4: er is bezwaar gemaakt of beroep ingesteld tegen het geschorste besluit. Dan de dag waarop daarop
  onherroepelijk is beslist, of `some none` als dat nog niet is gebeurd. -/
  rechtsmiddel : Option (Option Dag) := none
  /-- Lid 5: de dag waarop de schorsing is opgeheven. -/
  opgeheven : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 10:44 lid 1–3: de laatste dag volgens het besluit, ook na verlenging niet later dan een jaar na het begin. -/
@[artikel "10:44" 1, artikel "10:44" 2, artikel "10:44" 3]
def Schorsing.eindeZonderRechtsmiddel (s : Schorsing) : Dag := min (s.verlengdTot.getD s.tot) (jarenLater s.begin_ 1)

/-- Art. 10:44: het besluit is op deze dag geschorst. Bij bezwaar of beroep duurt de schorsing voort tot dertien weken
na de onherroepelijke beslissing (lid 4), ook langer dan een jaar. Opheffen kan altijd (lid 5). -/
@[artikel "10:44" 1, artikel "10:44" 2, artikel "10:44" 3, artikel "10:44" 4, artikel "10:44" 5]
def Schorsing.geldt (s : Schorsing) (dag : Dag) : Bool :=
  decide (s.begin_ ≤ dag) && s.opgeheven.all (fun d => decide (dag < d)) &&
    match s.rechtsmiddel with
    | none => decide (dag ≤ s.eindeZonderRechtsmiddel)
    | some none => true
    | some (some beslist) => decide (dag ≤ max s.eindeZonderRechtsmiddel (beslist + weken 13))

/-- Zonder bezwaar of beroep duurt een schorsing nooit langer dan een jaar. -/
theorem Schorsing.hooguitEenJaar (s : Schorsing) (dag : Dag) (h : s.rechtsmiddel = none) (hg : s.geldt dag = true) :
    dag ≤ jarenLater s.begin_ 1 := by
  simp only [Schorsing.geldt, h, Bool.and_eq_true, decide_eq_true_eq] at hg
  exact Nat.le_trans hg.2 (Nat.min_le_right _ _)

/-! ## Vernietiging (art. 10:33–10:42) -/

/-- Art. 10:33 en 10:34: de afdeling gaat over vernietiging buiten administratief beroep; de bevoegdheid daartoe geeft
alleen de wet, dus niet een lagere regeling. -/
@[artikel "10:33", artikel "10:34"]
def art10_34_bevoegd (inAdministratiefBeroep bijWetVerleend : Bool) : Bool := !inAdministratiefBeroep && bijWetVerleend

/-- Gronden voor vernietiging (art. 10:35). -/
@[artikel "10:35"]
inductive Vernietigingsgrond where
  /-- Strijd met het recht. `euVerplichting`: met verplichtingen uit de EU-verdragen of het Euratom-verdrag. -/
  | recht (euVerplichting : Bool)
  | algemeenBelang
  deriving DecidableEq, Repr

/-- Een besluit tot het verrichten van een privaatrechtelijke rechtshandeling (art. 10:39). -/
@[artikel "10:39"]
structure PrivaatrechtelijkBesluit where
  bekendgemaakt : Dag
  /-- Lid 3: is goedkeuring nodig, dan de dag waarop het goedkeuringsbesluit bekend is gemaakt. -/
  goedkeuringBekendgemaakt : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 10:39 lid 1 en 3: de laatste dag van de dertien weken. De termijn beperkt de vernietigende overheid. -/
@[artikel "10:39" 1, artikel "10:39" 3]
def PrivaatrechtelijkBesluit.laatsteDag (p : PrivaatrechtelijkBesluit) : Dag :=
  p.goedkeuringBekendgemaakt.getD p.bekendgemaakt + weken 13

/-- Het besluit dat men wil vernietigen. -/
@[artikel "10:37", artikel "10:38", artikel "10:39", artikel "10:40"]
structure TeVernietigen where
  /-- Art. 10:37: de rechter deed uitspraak over het besluit of het voert een onherroepelijke uitspraak uit, en de
  aangevoerde rechtsgrond is daarmee in strijd. -/
  strijdigMetUitspraak : Bool := false
  /-- Art. 10:38 lid 1. -/
  behoeftNogGoedkeuring : Bool := false
  /-- Art. 10:38 lid 2: bezwaar of beroep staat open of is aanhangig. -/
  bezwaarOfBeroepOpenOfAanhangig : Bool := false
  /-- Art. 10:39: het is een besluit tot een privaatrechtelijke rechtshandeling. -/
  privaatrechtelijk : Option PrivaatrechtelijkBesluit := none
  /-- Art. 10:43: het besluit is geschorst. -/
  schorsing : Option Schorsing := none
  deriving DecidableEq, Repr

/-- Art. 10:39 lid 1, 2 en 4: de dertien weken staan niet in de weg: zij lopen nog, er is binnen die tijd geschorst en
de schorsing duurt nog, of het gaat om EU-verplichtingen. -/
@[artikel "10:39" 1, artikel "10:39" 2, artikel "10:39" 4]
def TeVernietigen.opTijd (t : TeVernietigen) (g : Vernietigingsgrond) (dag : Dag) : Bool :=
  match t.privaatrechtelijk with
  | none => true
  | some p => g == .recht true || decide (dag ≤ p.laatsteDag) ||
      t.schorsing.any fun s => decide (s.begin_ ≤ p.laatsteDag) && s.geldt dag

/-- Art. 10:40: is een schorsing geëindigd, dan kan het besluit niet meer worden vernietigd. -/
@[artikel "10:40"]
def TeVernietigen.schorsingVoorbij (t : TeVernietigen) (dag : Dag) : Bool :=
  t.schorsing.any fun s => decide (s.begin_ ≤ dag) && !s.geldt dag

/-- Art. 10:35 en 10:37–10:40: vernietiging op deze grond kan op deze dag nog. Art. 10:37 beperkt alleen rechtsgronden,
niet het algemeen belang. -/
@[artikel "10:35", artikel "10:37", artikel "10:38" 1, artikel "10:38" 2, artikel "10:40"]
def TeVernietigen.kan (t : TeVernietigen) (g : Vernietigingsgrond) (dag : Dag) : Bool :=
  !(t.strijdigMetUitspraak && g != .algemeenBelang) && !t.behoeftNogGoedkeuring && !t.bezwaarOfBeroepOpenOfAanhangig &&
    t.opTijd g dag && !t.schorsingVoorbij dag

/-- Wie schorst en de schorsing laat aflopen, is de bevoegdheid tot vernietigen kwijt, wat de grond ook is. -/
theorem TeVernietigen.naSchorsingNooit (t : TeVernietigen) (g : Vernietigingsgrond) (dag : Dag)
    (h : t.schorsingVoorbij dag = true) : t.kan g dag = false := by simp [TeVernietigen.kan, h]

/-- Een vernietigingsbesluit (art. 10:36, 10:41 en 10:42). -/
@[artikel "10:36", artikel "10:41", artikel "10:42"]
structure Vernietigingsbesluit where
  gedeeltelijk : Bool := false
  /-- Art. 10:36: gedeeltelijke instandhouding strookt met aard en inhoud van het besluit. -/
  strookt : Bool := false
  /-- Art. 10:41 lid 1 en 2. -/
  overlegGeboden : Bool
  motiveringNoemtOverleg : Bool
  /-- Art. 10:42 lid 2: de rechtsgevolgen blijven (deels) in stand. -/
  rechtsgevolgenInStand : Bool := false
  /-- Art. 10:42 lid 3: bepaald is dat een al gesloten overeenkomst toch wordt uitgevoerd. -/
  overeenkomstUitvoeren : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:36 en 10:41: het vernietigingsbesluit is zorgvuldig genomen. -/
@[artikel "10:36", artikel "10:41" 1, artikel "10:41" 2]
def Vernietigingsbesluit.inOrde (v : Vernietigingsbesluit) : Bool :=
  (!v.gedeeltelijk || v.strookt) && v.overlegGeboden && v.motiveringNoemtOverleg

/-- Art. 10:42 lid 1 en 2: de rechtsgevolgen van het vernietigde (deel van het) besluit gelden nog. -/
@[artikel "10:42" 1, artikel "10:42" 2]
def Vernietigingsbesluit.rechtsgevolgen (v : Vernietigingsbesluit) : Bool := v.rechtsgevolgenInStand

/-- Art. 10:42 lid 3: een overeenkomst die al was gesloten, wordt niet (verder) uitgevoerd, tenzij anders bepaald. De
wederpartij houdt haar recht op schadevergoeding. -/
@[artikel "10:42" 3]
def Vernietigingsbesluit.overeenkomstUitgevoerd (v : Vernietigingsbesluit) (alGesloten : Bool) : Bool :=
  alGesloten && v.overeenkomstUitvoeren

/-- Bepalingen over vernietiging die ook bij schorsing gelden (art. 10:45). -/
@[artikel "10:45"]
inductive Vernietigingsbepaling where
  | gedeeltelijk                -- art. 10:36
  | rechterlijkeUitspraak       -- art. 10:37
  | goedkeuringNodig            -- art. 10:38 lid 1
  /-- Art. 10:38 lid 2: bezwaar of beroep staat open. -/
  | bezwaarOfBeroepOpen
  | dertienWeken                -- art. 10:39 lid 1 en 3
  | overleg                     -- art. 10:41
  | overeenkomst                -- art. 10:42 lid 3
  deriving DecidableEq, Repr

/-- Art. 10:45: schorsen kan dus ook als bezwaar of beroep openstaat, en zonder overleg vooraf. -/
@[artikel "10:45"]
def Vernietigingsbepaling.bijSchorsing : Vernietigingsbepaling → Bool
  | .bezwaarOfBeroepOpen | .overleg => false
  | .gedeeltelijk | .rechterlijkeUitspraak | .goedkeuringNodig | .dertienWeken | .overeenkomst => true

end Wetgeving.Awb
