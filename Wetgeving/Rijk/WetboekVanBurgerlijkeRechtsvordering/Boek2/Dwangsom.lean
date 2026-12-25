import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 611a–611h: de dwangsom

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>

Bedragen zijn in euro. De bestuursrechter gebruikt een deel van deze regels voor een dwangsom tegen een bestuursorgaan (art. 8:55c, 8:55d en
8:72 lid 6 Awb).
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-! ## Opleggen (art. 611a en 611b) -/

/-- Art. 611a lid 1 en 2: kan de rechter een dwangsom opleggen? Alleen op vordering, die ook pas in verzet of hoger beroep kan komen, en niet bij
een veroordeling tot betaling van een geldsom. -/
@[artikel "611a" 1, artikel "611a" 2]
def art611a_kanOpleggen (gevorderd totGeldsom : Bool) : Bool := gevorderd && !totGeldsom

/-- Hoe de dwangsom is vastgesteld (art. 611b). -/
@[artikel "611b"]
inductive Dwangsomvorm where
  | ineens (bedrag : Nat)
  | perTijdseenheid (bedrag : Nat) (maximum : Option Nat)
  | perOvertreding (bedrag : Nat) (maximum : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 611b: wat is verbeurd na zoveel tijdseenheden of overtredingen. Een bedrag ineens is na de eerste keer op. -/
@[artikel "611b"]
def Dwangsomvorm.verbeurd (keren : Nat) : Dwangsomvorm → Nat
  | .ineens b => if keren = 0 then 0 else b
  | .perTijdseenheid b m | .perOvertreding b m => m.elim (b * keren) (min (b * keren))

/-- **Boven het maximum kost doorgaan niets meer.** -/
theorem art611b_maximum (b m k : Nat) :
    (Dwangsomvorm.perTijdseenheid b (some m)).verbeurd k ≤ m ∧ (Dwangsomvorm.perOvertreding b (some m)).verbeurd k ≤ m :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- Zonder maximum telt elke volgende dag volledig mee. -/
theorem art611b_zonderMaximum (b k : Nat) :
    (Dwangsomvorm.perTijdseenheid b none).verbeurd (k + 1) = (Dwangsomvorm.perTijdseenheid b none).verbeurd k + b := by
  simp [Dwangsomvorm.verbeurd, Nat.mul_add]

/-- **Een bedrag ineens is na de eerste overtreding op**; daarna dwingt het nergens meer toe. -/
theorem art611b_ineens (b k : Nat) : (Dwangsomvorm.ineens b).verbeurd (k + 1) = b ∧ (Dwangsomvorm.ineens b).verbeurd 0 = 0 := by
  simp [Dwangsomvorm.verbeurd]

/-! ## Verbeuren (art. 611a lid 3 en 4, 611e en 611f) -/

/-- Een veroordeling met een dwangsom, en wat er met de veroordeelde gebeurt. -/
@[artikel "611a" 3, artikel "611a" 4, artikel "611e" 1, artikel "611e" 3, artikel "611f" 1]
structure Dwangsomveroordeling where
  vorm : Dwangsomvorm
  /-- Art. 611a lid 3: de dag van de betekening. -/
  betekend : Option Dag
  /-- Art. 611a lid 4: de rechter geeft tot deze dag de tijd; vanaf dan kan de dwangsom worden verbeurd. -/
  pasVanaf : Option Dag := none
  /-- Art. 611e lid 1: failliet van en met de eerste tot aan de tweede dag. -/
  faillissement : Option (Dag × Dag) := none
  /-- Art. 611e lid 3: in de schuldsanering, voor een vordering waarvoor die regeling werkt. -/
  schuldsanering : Option (Dag × Dag) := none
  /-- Art. 611f lid 1: de dag van overlijden, zonder nieuwe beslissing van de rechter. -/
  overleden : Option Dag := none
  deriving DecidableEq, Repr

/-- Ligt de dag in deze periode? -/
def inPeriode (p : Option (Dag × Dag)) (d : Dag) : Bool := p.any fun (a, b) => decide (a ≤ d) && decide (d < b)

/-- Art. 611a lid 3 en 4, 611e lid 1 en 3 en 611f lid 1: kan op deze dag een dwangsom worden verbeurd? Na overlijden stopt alleen een dwangsom per
tijdseenheid vanzelf; voor andere is een vordering van de erfgenamen nodig (art. 611f lid 2). -/
@[artikel "611a" 3, artikel "611a" 4, artikel "611e" 1, artikel "611e" 3, artikel "611f" 1]
def Dwangsomveroordeling.loopt (v : Dwangsomveroordeling) (d : Dag) : Bool :=
  v.betekend.any (fun b => decide (b ≤ d)) && v.pasVanaf.all (fun p => decide (p ≤ d)) && !inPeriode v.faillissement d &&
    !inPeriode v.schuldsanering d && (match v.vorm with | .perTijdseenheid _ _ => v.overleden.all fun o => decide (d ≤ o) | _ => true)

/-- **Zonder deurwaarder geen dwangsom.** Zolang de uitspraak niet is betekend, kost ongehoorzaamheid niets. -/
theorem art611a_betekening (v : Dwangsomveroordeling) (h : v.betekend = none) (d : Dag) : v.loopt d = false := by
  simp [Dwangsomveroordeling.loopt, h]

/-- **Tijd om te gehoorzamen kost niets.** Voor de dag die de rechter noemt wordt niets verbeurd, ook al is de uitspraak betekend. -/
theorem art611a_termijn (v : Dwangsomveroordeling) (p d : Dag) (h : v.pasVanaf = some p) (hd : d < p) : v.loopt d = false := by
  have : ¬ p ≤ d := Nat.not_le_of_lt hd
  simp [Dwangsomveroordeling.loopt, h, this]

/-- **Een faillissement zet de dwangsom stil**, hoe die ook is vastgesteld. -/
theorem art611e_faillissement (v : Dwangsomveroordeling) (a b d : Dag) (h : v.faillissement = some (a, b)) (h1 : a ≤ d) (h2 : d < b) :
    v.loopt d = false := by simp [Dwangsomveroordeling.loopt, inPeriode, h, h1, h2]

/-- **De dwangsom per dag sterft met de veroordeelde, die per overtreding niet.** -/
theorem art611f_overlijden (b : Nat) (m : Option Nat) (o d : Dag) (h : o < d) :
    Dwangsomveroordeling.loopt { vorm := .perTijdseenheid b m, betekend := some o, overleden := some o } d = false ∧
    Dwangsomveroordeling.loopt { vorm := .perOvertreding b m, betekend := some o, overleden := some o } d = true := by
  have h1 : ¬ d ≤ o := Nat.not_le_of_lt h
  have h2 : o ≤ d := Nat.le_of_lt h
  simp [Dwangsomveroordeling.loopt, inPeriode, h1, h2]

/-- Art. 611e lid 2: kan de verbeurde dwangsom in het faillissement worden ingediend? Wat vóór de faillietverklaring is verbeurd niet; tijdens het
faillissement wordt niets verbeurd. -/
@[artikel "611e" 2]
def art611e_lid2_toegelaten (verbeurdOp faillietOp : Dag) : Bool := !decide (verbeurdOp < faillietOp)

/-- **In een faillissement levert een dwangsom nooit iets op**: wat eerder is verbeurd wordt niet toegelaten, en nieuw komt er niet bij. -/
theorem art611e_nooitInBoedel (v : Dwangsomveroordeling) (a b d : Dag) (h : v.faillissement = some (a, b)) (h2 : d < b)
    (ht : art611e_lid2_toegelaten d a = true) : v.loopt d = false :=
  art611e_faillissement v a b d h (by simpa [art611e_lid2_toegelaten] using ht) h2

/-! ## Innen, herzien en verjaren (art. 611c, 611d, 611g en 611h) -/

/-- Wie de verbeurde dwangsom kan krijgen. -/
@[artikel "611c"]
inductive Dwangsomontvanger where
  | wieDeVeroordelingKreeg
  | staat
  deriving DecidableEq, Repr

/-- Art. 611c: de dwangsom komt ten volle toe aan wie de veroordeling kreeg. Die kan haar innen met de uitspraak zelf. -/
@[artikel "611c"]
def Dwangsomontvanger.krijgt (verbeurd : Nat) : Dwangsomontvanger → Nat
  | .wieDeVeroordelingKreeg => verbeurd
  | .staat => 0

/-- Art. 611d: kan de rechter de dwangsom die op deze dag is verbeurd, opheffen of verminderen? Alleen als de veroordeelde toen al niet kon
voldoen (oordeel). -/
@[artikel "611d" 1, artikel "611d" 2]
def art611d_herzienbaar (onmogelijkVanaf : Option Dag) (verbeurdOp : Dag) : Bool := onmogelijkVanaf.any fun o => decide (o ≤ verbeurdOp)

/-- **Onmacht achteraf wist oude dwangsommen niet uit.** -/
theorem art611d_eerderVerbeurd (o d : Dag) : art611d_herzienbaar (some o) d = false ↔ d < o := by simp [art611d_herzienbaar]

/-- Art. 611g: de laatste dag waarop een op dag `verbeurd` verbeurde dwangsom nog niet is verjaard. `geschorst`: het aantal dagen van
faillissement, schuldsanering, een ander wettelijk beletsel (lid 2), of waarin de schuldeiser het verbeuren niet kon kennen (lid 3). -/
@[artikel "611g" 1, artikel "611g" 2, artikel "611g" 3]
def art611g_laatsteDag (verbeurd : Dag) (geschorst : Nat := 0) : Dag := Kalender.maandenLater verbeurd 6 + geschorst

/-- Art. 611g: de dwangsom is op deze dag verjaard. -/
@[artikel "611g" 1, artikel "611g" 2, artikel "611g" 3]
def art611g_verjaard (verbeurd nu : Dag) (geschorst : Nat := 0) : Bool := decide (art611g_laatsteDag verbeurd geschorst < nu)

/-- **Een zondag geeft hier geen uitstel.** De Algemene termijnenwet verlengt termijnen van meer dan drie maanden niet (art. 4 onder a), dus ook deze
zes maanden niet. -/
theorem art611g_geenUitstel (d : Dag) : AlgemeneTermijnenwet.einddag d (.maanden 6) = some (art611g_laatsteDag d) := rfl

/-- **Elke dag verjaart apart.** Een dwangsom per dag vanaf 1 maart 2026, geïnd op 15 september 2026: die van 1 maart is weg, die van 15 maart nog
niet. -/
theorem art611g_perDag : art611g_verjaard (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2026, 9, 15⟩) = true ∧
    art611g_verjaard (Datum.nr ⟨2026, 3, 15⟩) (Datum.nr ⟨2026, 9, 15⟩) = false := by decide +kernel

/-- **Een schuldenaar kan de verjaring niet uitzitten in een faillissement**: elke geschorste dag komt erbij. -/
theorem art611g_schorsing (d n : Nat) : art611g_verjaard d (art611g_laatsteDag d + n) n = false ∧
    art611g_verjaard d (art611g_laatsteDag d + n + 1) n = true := by
  exact ⟨decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self _)⟩

/-- Art. 611h: voor de vraag of hoger beroep openstaat telt alleen de hoofdvordering. -/
@[artikel "611h"]
def art611h_appellabel (hoofdvordering : Beloop) (_dwangsom : Dwangsomvorm) : Bool := art332_lid1_appellabel hoofdvordering

/-- **Een hoge dwangsom opent geen hoger beroep.** Bij een vordering die duidelijk hooguit € 1750 waard is blijft het bij één rechter, wat er ook aan
dwangsom op staat. -/
theorem art611h_kleineZaak (d : Dwangsomvorm) : art611h_appellabel (.onbepaald true) d = false := rfl

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
