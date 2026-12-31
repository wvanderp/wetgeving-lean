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

/-! ## De gevolgen vóór de opeisbaarheid (art. 6:80) -/

/-- Art. 6:80 lid 1: waarom de gevolgen van niet-nakoming al vóór de opeisbaarheid intreden. Onder a, blijvende onmogelijkheid, volgt uit `Onmogelijkheid`. -/
@[artikel "6:80" 1]
inductive Vervroeging where
  /-- Onder b. -/
  | mededeling (ontvangen : Dag)
  /-- Onder c: goede gronden voor vrees en een schriftelijke aanmaning met die gronden om zich tot en met `uiterlijk` bereid te verklaren. -/
  | vrees (goedeGronden schriftelijkMetGronden termijnRedelijk : Bool) (uiterlijk : Dag) (bereidVerklaard : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 6:80 lid 1: de dag waarop de gevolgen vervroegd intreden. -/
@[artikel "6:80" 1]
def Vervroeging.vanaf : Vervroeging → Option Dag
  | .mededeling d => some d
  | .vrees gronden schriftelijk redelijk uiterlijk bereid => if gronden && schriftelijk && redelijk && !bereid.any (· ≤ uiterlijk) then some (uiterlijk + 1) else none

/-! ## Eén verbintenis die niet goed gaat -/

/-- Nakoming is blijvend onmogelijk geworden. -/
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

/-- De eerste dag van verzuim door één grond: niet voordat de prestatie opeisbaar is. -/
def begin_ (t : Tekortkoming) (g : Verzuimgrond) : Option Dag := g.vanaf.map (max t.opeisbaar)

/-- Art. 6:81 en 6:61, nog zonder te letten op onmogelijkheid: opeisbaar, niet nagekomen, aan art. 6:82 of 6:83 voldaan, toerekenbaar en geen schuldeisersverzuim. -/
@[artikel "6:81", artikel "6:61"]
def verzuimLoopt (t : Tekortkoming) (d : Dag) : Bool :=
  t.oorzaak.toerekenbaar && t.openstaand d && t.gronden.any fun g => (t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)

/-- Nakoming is op dag `d` blijvend onmogelijk. -/
def isOnmogelijk (t : Tekortkoming) (d : Dag) : Bool := t.onmogelijk.any fun o => decide (o.sinds ≤ d)

/-- Art. 6:81: de schuldenaar is op dag `d` in verzuim. Is nakoming blijvend onmogelijk, dan is er geen verzuim meer: het is er ook niet meer voor nodig. -/
@[artikel "6:81"]
def inVerzuim (t : Tekortkoming) (d : Dag) : Bool := t.verzuimLoopt d && !t.isOnmogelijk d

/-- Art. 6:80 lid 1 onder b en c: de gevolgen zijn vervroegd ingetreden. -/
@[artikel "6:80" 1]
def vervroegd (t : Tekortkoming) (d : Dag) : Bool := t.openstaand d && t.vervroeging.any fun v => v.vanaf.any (· ≤ d)

/-- Art. 6:64, 6:75 en 6:84: komt de blijvende onmogelijkheid voor rekening van de schuldenaar? Tijdens zijn eigen verzuim altijd, tenzij zij aan de schuldeiser is toe te rekenen. Tijdens verzuim van de schuldeiser alleen als hij slecht voor de prestatie zorgde.
Art. 6:80 lid 2: het verzuim van art. 6:84 volgt de oorspronkelijke opeisbaarheid. -/
@[artikel "6:64", artikel "6:84", artikel "6:80" 2]
def onmogelijkheidToegerekend (t : Tekortkoming) (o : Onmogelijkheid) : Bool :=
  if t.schuldeiser.any (·.op o.sinds) then o.zorgTekort else o.oorzaak.toerekenbaar || (t.verzuimLoopt o.sinds && !o.aanSchuldeiser)

/-- Art. 6:74: moet de schuldenaar op dag `d` schade vergoeden omdat de prestatie uitblijft? Bij blijvende onmogelijkheid direct (art. 6:80 lid 1 onder a: ook vóór de opeisbaarheid), anders pas bij verzuim (lid 2) of vervroeging. Zonder toerekening nooit.
Vertragingsschade over dagen die al voorbij zijn, staat bij `verzuimdagen`. -/
@[artikel "6:74" 1, artikel "6:74" 2, artikel "6:80" 1]
def schadeplichtig (t : Tekortkoming) (d : Dag) : Bool := match t.onmogelijk.filter (·.sinds ≤ d) with
  | some o => t.openstaand d && t.onmogelijkheidToegerekend o
  | none => t.inVerzuim d || (t.oorzaak.toerekenbaar && t.vervroegd d)

/-- Art. 6:85: het aantal dagen vóór dag `tot` waarover vertragingsschade is verschuldigd: alleen de dagen van verzuim. -/
@[artikel "6:85", artikel "6:80" 2]
def verzuimdagen (t : Tekortkoming) (tot : Dag) : Nat := ((List.range (tot - t.opeisbaar)).filter fun i => t.inVerzuim (t.opeisbaar + i)).length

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
    cases hg : g.vanaf with
    | none => simp [begin_, hg]
    | some v =>
      have : ¬ max t.opeisbaar v ≤ d := fun hh => absurd (Nat.le_trans (Nat.le_max_left _ _) hh) (Nat.not_le.mpr h)
      simp [begin_, hg, this]
  have hn : (t.gronden.any fun g => (t.begin_ g).any fun b => decide (b ≤ d) && t.schuldeiser.all (·.laatVerzuimToe b d)) = false := by
    simp only [aux, List.any_eq_false]; simp
  simp [inVerzuim, verzuimLoopt, hn]

/-- **Een schuldeiser die zelf in verzuim is, kan zijn schuldenaar niets verwijten** (art. 6:61). Op zo'n dag is de schuldenaar nooit in verzuim. -/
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

/-- **Wie binnen de termijn van de aanmaning alsnog nakomt, is nooit in verzuim geweest.** -/
theorem art6_82_opTijdAlsnog (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (u n d : Dag) (r : Bool) (hg : t.gronden = [.ingebrekestelling (.aanmaning v b u r)])
    (hn : t.nagekomen = some n) (h : n ≤ u) : t.inVerzuim d = false := by
  simp only [inVerzuim, verzuimLoopt, openstaand, begin_, hg, hn, Verzuimgrond.vanaf, Ingebrekestelling.verzuimVanaf, List.any_cons, List.any_nil, Bool.or_false]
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

/-- **"Ik ga het niet doen" telt meteen, ook als de leverdatum nog moet komen** (art. 6:80 lid 1 onder b). Verzuim is er dan nog niet, dus ook geen vertragingsschade (lid 2). -/
theorem art6_80_aankondiging (o m : Dag) (h : m < o) : let t : Tekortkoming := { opeisbaar := o, oorzaak := { schuld := true }, gronden := [.mededeling m], vervroeging := some (.mededeling m) }
    t.schadeplichtig m = true ∧ t.inVerzuim m = false ∧ t.verzuimdagen o = 0 ∧ t.inVerzuim o = true := by
  refine ⟨?_, art6_81_nietEerder _ m h, ?_, ?_⟩
  · simp [schadeplichtig, vervroegd, openstaand, Vervroeging.vanaf, Oorzaak.toerekenbaar]
  · simp [verzuimdagen]
  · simp [inVerzuim, verzuimLoopt, isOnmogelijk, openstaand, begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_of_lt h⟩

/-- **Wie op tijd zegt dat hij wel zal leveren, voorkomt de vervroeging** (art. 6:80 lid 1 onder c); een dag te laat niet. -/
theorem art6_80_c_bereid (u : Dag) : (Vervroeging.vrees true true true u (some u)).vanaf = none ∧ (Vervroeging.vrees true true true u (some (u + 1))).vanaf = some (u + 1) := by
  simp [Vervroeging.vanaf]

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
      decide (0 < art6_78_vergoeding false schade voordeel 0 redelijkMaximum verminderingen) &&
      overdrachtVoordeel.geldig
  | _ => false

/-- Alleen de geldige overdracht van de vordering kan bevrijden. Een akte voor een cessie
die mededeling vereist, volstaat zolang geen mededeling is gedaan nog niet. -/
theorem art6_78_lid2_cessie :
    let cessie : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling }
    art6_78_voldaanDoorOverdracht false 500 800 cessie = true ∧
    art6_78_voldaanDoorOverdracht false 500 800 { cessie with levering := .akte } = false ∧
    art6_78_voldaanDoorOverdracht true 500 800 cessie = false ∧
    art6_78_voldaanDoorOverdracht false 500 800 cessie (some 0) = false := by decide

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

/-- **Na omzetting is er altijd schadevergoeding verschuldigd**: op de dag van de mededeling is de schuldenaar schadeplichtig (art. 6:74). -/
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

/-- Art. 6:88 lid 1: welke middelen overblijven als de schuldenaar een redelijke termijn stelde om te kiezen. Zwijgt de schuldeiser, dan alleen schadevergoeding, bij een geldschuld ook het geld zelf, en ontbinding alleen als de schuldenaar
zich op overmacht beroept. -/
@[artikel "6:88" 1]
def art6_88_beschikbaar (opTijdGekozen geldschuld beroeptOpOvermacht : Bool) : Middel → Bool
  | .schadevergoeding => true
  | .nakoming => opTijdGekozen || geldschuld
  | .ontbinding => opTijdGekozen || beroeptOpOvermacht

/-- **Wie niet kiest, raakt nakoming en ontbinding kwijt, maar nooit alles.** -/
theorem art6_88_zwijgen (m : Middel) : art6_88_beschikbaar false false false m = true ↔ m = .schadevergoeding := by cases m <;> decide

/-- Art. 6:88 lid 2: na een vergeefs verstreken redelijke termijn voor de gevraagde
nakoming keren de rechten van de schuldeiser terug. Als de schuldenaar daarna opnieuw
een redelijke keuzetermijn stelt, geldt lid 1 opnieuw. De nieuwe keuze wordt alleen
meegegeven als die nieuwe termijn al verstreken is. -/
@[artikel "6:88" 2]
def art6_88_lid2_beschikbaar (nakomingGevraagd : Bool) (laatsteNakoming vandaag : Dag)
    (alsnogNagekomen : Bool) (vorigeKeuze geldschuld beroeptOpOvermacht : Bool)
    (nieuweKeuze : Option Bool) (middel : Middel) : Bool :=
  if nakomingGevraagd && decide (laatsteNakoming < vandaag) && !alsnogNagekomen then
    nieuweKeuze.all fun gekozen => art6_88_beschikbaar gekozen geldschuld beroeptOpOvermacht middel
  else art6_88_beschikbaar vorigeKeuze geldschuld beroeptOpOvermacht middel

/-- Nadat de termijn voor de verlangde nakoming verstreek, mag de schuldeiser weer
ontbinden voor zover hij die bevoegdheid inhoudelijk heeft. Na een tweede onbeantwoorde
keuzetermijn verliest hij die mogelijkheid opnieuw als de schuldenaar geen overmacht inroept. -/
theorem art6_88_lid2_opnieuwKiezen (uiterste : Dag) :
    art6_88_lid2_beschikbaar true uiterste uiterste false false false false none .ontbinding = false ∧
    art6_88_lid2_beschikbaar true uiterste (uiterste + 1) false false false false none .ontbinding = true ∧
    art6_88_lid2_beschikbaar true uiterste (uiterste + 1) false false false false (some false) .ontbinding = false ∧
    art6_88_lid2_beschikbaar true uiterste (uiterste + 1) true false false false none .ontbinding = false := by
  simp [art6_88_lid2_beschikbaar, art6_88_beschikbaar]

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
plaats van de zaak in. De rechten wegens een eerdere tekortkoming blijven behouden. -/
@[artikel "6:90" 2]
def Tekortkoming.gevolgNoodverkoop (t : Tekortkoming) (d : Dag) (verkoopBevoegd : Bool)
    (opbrengst kosten : Nat) : Option Nat × Bool :=
  (if verkoopBevoegd then some (opbrengst - kosten) else none, t.schadeplichtig d)

/-- Het verzoek van de schuldeiser verplicht tot verkoop als bewaring onredelijk is.
Alleen de netto-opbrengst vervangt de zaak, zonder verlies van schadevergoeding. -/
theorem art6_90_netto (t : Tekortkoming) (d : Dag) :
    let verkoop := art6_90_verkoop true false true false true
    (art6_90_verkoop true false false false true).2 = false ∧ verkoop.2 = true ∧
    t.gevolgNoodverkoop d verkoop.1 1200 250 = (some 950, t.schadeplichtig d) := by
  simp [art6_90_verkoop, Tekortkoming.gevolgNoodverkoop]

end Wetgeving.BurgerlijkWetboek
