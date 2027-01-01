import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoonbetaling

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: loon zonder arbeid (art. 7:628)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Het loon bij ziekte staat in `ArbeidZiekteloon.lean`, de oproepovereenkomst in `ArbeidOproep.lean`.

**Lezingen.**
1. *Zes maanden (lid 5).* Het tijdvak begint op de eerste dag van de arbeidsovereenkomst zelf en loopt zoals een loontijdvak (`maandenVanaf`): wie op 31 augustus begint, heeft zes maanden tot en met 28 februari.
2. *In totaal zes maanden (lid 6).* Alleen de tijd telt waarover eerder een geldige uitsluiting was afgesproken; tussenpozen en tijd zonder uitsluiting tellen niet. Stukken die direct op elkaar aansluiten, zijn samen één stuk. Van elk stuk gaan eerst de hele maanden af, geteld vanaf zijn eigen begin. Losse dagen die
   overblijven, gaan af van de volgende maand, die zo lang is als de maand waarin het stuk ophield (`resterend`).
   Een eerder stuk maakt het einde nooit later dan het zonder dat stuk zou zijn, en losse dagen maken het nooit later dan het zonder die dagen zou zijn. De wet zegt niet hoe losse dagen uit verschillende stukken samen een maand worden. Zijn er in twee of meer stukken losse dagen, dan kan een dag meer het einde daarom nog een of twee dagen verschuiven: dat hoort bij deze telling. Andere lezingen: alles in dagen, zodat zes maanden in de ene tijd van het jaar langer zijn dan in de andere; of alleen de eerste zes maanden van de hele keten komen in aanmerking, ook als daarin niets was uitgesloten.
3. *Opvolging (lid 6).* Van art. 7:668a gebruiken wij de tussenpoos van ten hoogste zes maanden (lid 1) en de opvolgende werkgever (lid 2). De rest doet niet mee: of de overeenkomsten voor bepaalde tijd zijn, de 36 maanden en het aantal van drie, en de uitzonderingen en afwijkingen van lid 3 en verder.
   Andere lezing: "als bedoeld in artikel 668a" sluit alles uit waarop dat artikel niet van toepassing is, zoals overeenkomsten voor onbepaalde tijd of een kortere tussenpoos uit de cao. Een baan bij een ander, die geen opvolger is, breekt de keten niet.
   Een uitsluiting bij een uitzendkracht volgens 7:691 lid 7 is geen "afwijking als bedoeld in lid 5" en telt niet mee voor de zes maanden. Een eerder begonnen overeenkomst die een andere in de reeks overlapt, ook met een dag of helemaal daarbinnen, hoort er ook bij: er is dan geen tussenpoos. De overlappende dagen tellen een keer. Ook dan moet de werkgever van de andere overeenkomst de opvolger zijn, niet andersom. Andere lezing: overlappende overeenkomsten volgen elkaar niet op.
4. *Verlenging (lid 7).* De cao verlengt de tijd waarin mag worden afgeweken; de uitsluiting zelf moet nog steeds op de manier van lid 5 zijn afgesproken. De langere periode geldt ook voor het totaal van lid 6, omdat dat over "een afwijking als bedoeld in lid 5" gaat. Andere
   lezingen: de cao sluit het loon zelf uit; en het totaal van lid 6 blijft zes maanden. Een grens aan de verlenging noemt de wet niet.
5. *Te lange uitsluiting (lid 5 en 10).* Alleen nietig voor de tijd na de grens; de rest blijft. Andere lezing: het hele beding is nietig.
6. *Verzekering of fonds (lid 2).* "waarin de deelneming is overeengekomen" hoort bij verzekering en bij fonds. Andere lezing: alleen bij fonds, zodat elke verzekeringsuitkering het loon verlaagt.
7. *Lid 8.* Zet de minister lid 5 opzij, dan kan er niets worden uitgesloten, want lid 6 en 7 bouwen daarop voort. Zet hij alleen lid 6 opzij, dan begint de periode bij elke overeenkomst opnieuw.
8. *Geheel of gedeeltelijk (lid 1).* `NietGewerkt` gaat over uren met één oorzaak. Komt een deel voor rekening van de werknemer en een deel niet, dan zijn dat twee gevallen.

**Invoer.** Wat "in redelijkheid voor rekening van de werknemer" komt, het gemiddelde loon van lid 3 (de wet zegt niet over welke tijd), en de ministeriële regelingen van lid 8 en 9. Die zijn niet gezocht.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Om welk loon het gaat (art. 7:628 lid 1 en 3) -/

/-- Hoe het loon is vastgesteld. -/
@[artikel "7:628" 1, artikel "7:628" 3]
inductive Loonbasis where
  /-- "naar tijdruimte vastgesteld": het loon over de niet gewerkte tijd. -/
  | naarTijdruimte (loon : Nat)
  /-- "op andere wijze": `gemiddeld` is "het gemiddelde loon dat de werknemer, wanneer hij niet verhinderd was geweest, gedurende die tijd had kunnen verdienen". -/
  | anders (gemiddeld : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 1 en 3: het loon over de tijd waarin niet is gewerkt. -/
@[artikel "7:628" 1, artikel "7:628" 3]
def Loonbasis.loon : Loonbasis → Nat
  | .naarTijdruimte l | .anders l => l

/-! ## Uitkeringen die van het loon afgaan (art. 7:628 lid 2) -/

/-- Waar een uitkering uit komt. -/
@[artikel "7:628" 2, artikel "7:629" 5]
inductive Uitkeringsbron where
  /-- "enige wettelijk voorgeschreven verzekering" -/
  | wettelijkeVerzekering
  /-- Een andere verzekering of een fonds. `volgtUitArbeidsovereenkomst`: de deelneming "is overeengekomen bij of voortvloeit uit de arbeidsovereenkomst". `neemtDeel`: de werknemer neemt erin deel (art. 7:629 lid 5). -/
  | verzekeringOfFonds (volgtUitArbeidsovereenkomst neemtDeel : Bool)
  /-- Iets anders, zoals een gift. -/
  | anders
  deriving DecidableEq, Repr

/-- Een geldelijke uitkering die de werknemer toekomt, ook als hij haar nog niet heeft ontvangen. -/
@[artikel "7:628" 2, artikel "7:629" 5]
structure Loonuitkering where
  bron : Uitkeringsbron
  bedrag : Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 2: gaat deze uitkering van het loon af? -/
@[artikel "7:628" 2]
def Uitkeringsbron.verlaagtLoon628 : Uitkeringsbron → Bool
  | .wettelijkeVerzekering => true
  | .verzekeringOfFonds uitArbeid _ => uitArbeid
  | .anders => false

/-- Art. 7:628 lid 2: het bedrag waarmee het loon wordt verminderd. -/
@[artikel "7:628" 2]
def art7_628_lid2_vermindering (u : List Loonuitkering) : Nat := ((u.filter (·.bron.verlaagtLoon628)).map (·.bedrag)).sum

/-! ## Overeenkomsten die elkaar opvolgen (art. 7:628 lid 6 en 7:628a lid 5 tot en met 7) -/

/-- Een arbeidsovereenkomst van een werknemer, met de uitsluiting van het loon die daarin stond. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
structure Dienstverband where
  van : Dag
  /-- De laatste dag; `none`: zij loopt nog. -/
  totEnMet : Option Dag := none
  /-- De werkgever, als nummer. -/
  werkgever : Nat := 1
  /-- De eerdere werkgevers van wie deze "ten aanzien van de verrichte arbeid redelijkerwijze geacht moet … worden" de opvolger te zijn. Of hij wist wat hij aan de werknemer had, telt niet. -/
  opvolgerVan : List Nat := []
  /-- Tot en met welke dag het loon zonder arbeid in deze overeenkomst was uitgesloten; `none`: niet. -/
  uitgeslotenTotEnMet : Option Dag := none
  /-- Waar die uitsluiting stond. -/
  uitsluitingIn : Afspraakbron := .schriftelijk
  /-- Hoeveel maanden er toen mochten worden uitgesloten: zes, of de langere periode die toen volgens art. 7:628 lid 7 gold. -/
  toegestaneMaanden : Nat := 6
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 5 en 6 (en 7:668a lid 1): volgt een overeenkomst die op dag `nieuw` begint, een die op dag `einde` eindigde, op "met tussenpozen van ten hoogste zes maanden"? De tussenpoos begint op de dag na `einde`. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:668a" 1]
def binnenZesMaanden (einde nieuw : Dag) : Bool := decide (einde < nieuw) && decide (nieuw ≤ termijnEindeMaanden einde 6 + 1)

/-- Hoort een eerdere overeenkomst bij dezelfde reeks: bij dezelfde werkgever, of bij een werkgever van wie deze de opvolger is (art. 7:628a lid 7, 7:668a lid 2)? -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.zelfdeReeks (nieuw oud : Dienstverband) : Bool := nieuw.werkgever == oud.werkgever || nieuw.opvolgerVan.contains oud.werkgever

/-- Volgt deze overeenkomst op de eerdere: in dezelfde reeks, en met een tussenpoos van ten hoogste zes maanden of een overlap (lezing 3)? -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.sluitAanOp (nieuw oud : Dienstverband) : Bool := nieuw.zelfdeReeks oud && (oud.totEnMet.any (binnenZesMaanden · nieuw.van) || (oud.totEnMet.all (nieuw.van ≤ ·) && nieuw.totEnMet.all (oud.van ≤ ·)))

/-- Alles uit een lijst dat aansluit op `nu`, of op iets uit de lijst dat er zelf al bij hoort, in `stappen` stappen. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def reeksVan {α : Type} (sluitAan : α → α → Bool) (nu : α) (lijst : List α) : (stappen : Nat) → List α
  | 0 => []
  | n + 1 => let gevonden := nu :: reeksVan sluitAan nu lijst n; lijst.filter fun e => gevonden.any (sluitAan · e)

/-- **Een extra band maakt een reeks nooit korter.** Sluit er meer op elkaar aan, dan blijft alles erbij wat er al bij was. -/
theorem reeksVan_groeit {α : Type} (s s' : α → α → Bool) (h : ∀ a b, s a b = true → s' a b = true) (nu : α) (l : List α) (n : Nat) : ∀ x ∈ reeksVan s nu l n, x ∈ reeksVan s' nu l n := by
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    simp only [reeksVan, List.mem_filter, List.any_eq_true] at hx ⊢
    obtain ⟨hl, y, hy, hs⟩ := hx
    refine ⟨hl, y, ?_, h _ _ hs⟩
    rcases List.mem_cons.mp hy with e | e
    · exact e ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih y e)

/-- De eerdere overeenkomsten in dezelfde reeks. `eerdere`: geordend naar hun begin, de laatst begonnen eerst. Een overeenkomst die eerder begon dan deze, hoort erbij als zij met een tussenpoos van ten hoogste zes maanden of een overlap aansluit op een overeenkomst die er al bij hoort. Werk bij een ander, die geen opvolger is, telt niet mee en breekt niets. -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.voorgangers (nu : Dienstverband) (eerdere : List Dienstverband) : List Dienstverband :=
  let l := eerdere.filter (·.van < nu.van); reeksVan Dienstverband.sluitAanOp nu l l.length

/-- Loopt de overeenkomst op dag `op`? -/
@[artikel "7:628a" 8]
def Dienstverband.loopt (d : Dienstverband) (op : Dag) : Bool := decide (d.van ≤ op) && d.totEnMet.all (op ≤ ·)

/-- Een tijd die meetelt; `totEnMet := none`: zonder einde. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
structure Tijdstuk where
  van : Dag
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Stukken die direct op elkaar aansluiten of elkaar overlappen, samen. `stukken`: op volgorde. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def samengevoegd (stukken : List Tijdstuk) : List Tijdstuk := (stukken.foldl (fun gedaan s => match gedaan with
  | [] => [s]
  | l :: rest => if l.totEnMet.all (s.van ≤ · + 1) then ⟨l.van, l.totEnMet.bind fun a => s.totEnMet.map (max a)⟩ :: rest else s :: gedaan) []).reverse

/-- De laatste dag van `maanden` maanden vanaf dag `van`; bij nul maanden de dag ervoor. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def eindeMaanden (van : Dag) (maanden : Nat) : Dag := if maanden = 0 then van - 1 else maandenVanaf van maanden

/-- Hoeveel hele maanden, ten hoogste `maanden`, er passen vanaf `van` tot en met `totEnMet`. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def volleMaanden (van totEnMet : Dag) : (maanden : Nat) → Nat
  | 0 => 0
  | n + 1 => if eindeMaanden van (n + 1) ≤ totEnMet then n + 1 else volleMaanden van totEnMet n

/-- Wat na een stuk nog nodig is, in maanden en dagen. Eerst gaan de hele maanden eraf. Zijn er meer losse dagen over dan nodig zijn, dan wordt een maand aangesproken, zo lang als de onvolledige maand van dit stuk. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def resterend (van totEnMet : Dag) (nodig : Nat × Nat) : Nat × Nat :=
  let k := volleMaanden van totEnMet nodig.1
  let los := totEnMet - eindeMaanden van k
  if los ≤ nodig.2 then (nodig.1 - k, nodig.2 - los) else (nodig.1 - k - 1, nodig.2 + (eindeMaanden van (k + 1) - eindeMaanden van k) - los)

/-- Wat na een stuk nog nodig is als alleen zijn hele maanden tellen. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def zonderLosseDagen (van totEnMet : Dag) (nodig : Nat × Nat) : Nat × Nat := (nodig.1 - volleMaanden van totEnMet nodig.1, nodig.2)

/-- De vroegste van twee dagen, voor zover zij er zijn. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def vroegste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- De dag waarop in deze stukken, op volgorde en samengevoegd, zoveel maanden en dagen voorbij zijn; `none`: zover komt het niet. Een stuk, en de losse dagen van een stuk, tellen alleen mee als zij de dag vervroegen. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def eindeInStukken : (nodig : Nat × Nat) → List Tijdstuk → Option Dag
  | _, [] => none
  | nodig, s :: rest =>
    let einde := eindeMaanden s.van nodig.1 + nodig.2
    let met := match s.totEnMet.filter (· < einde) with
      | some t => vroegste (eindeInStukken (resterend s.van t nodig) rest) (eindeInStukken (zonderLosseDagen s.van t nodig) rest)
      | none => some einde
    vroegste met (eindeInStukken nodig rest)

theorem vroegste_keuze (a b : Option Dag) (d : Dag) (h : vroegste a b = some d) : a = some d ∨ b = some d := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      simp only [vroegste, Option.some.injEq] at h ⊢
      rcases Nat.le_total x y with hxy | hxy
      · left; rw [← h]; exact (Nat.min_eq_left hxy).symm
      · right; rw [← h]; exact (Nat.min_eq_right hxy).symm

/-- **Een extra stuk vooraan maakt het einde nooit later.** Wie eerder al een dag werkte, is niet later aan zijn maanden dan wie dat niet deed. -/
theorem eindeInStukken_nooitLater (nodig : Nat × Nat) (s : Tijdstuk) (rest : List Tijdstuk) (e : Dag) (h : eindeInStukken nodig rest = some e) : ∃ d, eindeInStukken nodig (s :: rest) = some d ∧ d ≤ e := by
  simp only [eindeInStukken, h]
  split
  · cases vroegste (eindeInStukken (resterend s.van _ nodig) rest) (eindeInStukken (zonderLosseDagen s.van _ nodig) rest) with
    | none => exact ⟨e, rfl, Nat.le_refl _⟩
    | some x => exact ⟨min x e, rfl, Nat.min_le_right _ _⟩
  · exact ⟨_, rfl, Nat.min_le_right _ _⟩

theorem volleMaanden_grenzen (v t : Dag) (m : Nat) : volleMaanden v t m ≤ m ∧ (volleMaanden v t m = 0 ∨ eindeMaanden v (volleMaanden v t m) ≤ t) ∧ (volleMaanden v t m < m → t < eindeMaanden v (volleMaanden v t m + 1)) := by
  induction m with
  | zero => simp [volleMaanden]
  | succ n ih =>
    simp only [volleMaanden]
    split
    · rename_i h; exact ⟨Nat.le_refl _, Or.inr h, fun h' => absurd h' (Nat.lt_irrefl _)⟩
    · rename_i h
      refine ⟨Nat.le_succ_of_le ih.1, ih.2.1, fun _ => ?_⟩
      rcases Nat.lt_or_ge (volleMaanden v t n) n with h' | h'
      · exact ih.2.2 h'
      · have he : volleMaanden v t n = n := Nat.le_antisymm ih.1 h'
        rw [he]; exact Nat.lt_of_not_le h

/-- Is een stuk te kort, dan blijft er altijd iets nodig. -/
theorem resterend_nietNul (v t : Dag) (nodig : Nat × Nat) (hv : v ≤ t) (h : t < eindeMaanden v nodig.1 + nodig.2) : resterend v t nodig ≠ (0, 0) := by
  obtain ⟨h1, h2, h3⟩ := volleMaanden_grenzen v t nodig.1
  have h0 : eindeMaanden v 0 ≤ t := by simp only [eindeMaanden, ite_true]; exact Nat.le_trans (Nat.sub_le _ _) hv
  have h2' : eindeMaanden v (volleMaanden v t nodig.1) ≤ t := by
    rcases h2 with e | e
    · rw [e]; exact h0
    · exact e
  unfold resterend
  generalize volleMaanden v t nodig.1 = k at *
  intro hc
  dsimp only at hc
  split at hc <;> simp only [Prod.mk.injEq] at hc
  · rename_i hl
    have hk : k = nodig.1 := Nat.le_antisymm h1 (Nat.le_of_sub_eq_zero hc.1)
    subst hk
    have hl' : nodig.2 ≤ t - eindeMaanden v nodig.1 := Nat.le_of_sub_eq_zero hc.2
    exact absurd h (Nat.not_lt.mpr (by have := Nat.add_le_add_left hl' (eindeMaanden v nodig.1); rwa [Nat.add_sub_cancel' h2'] at this))
  · rename_i hl
    have hl := Nat.lt_of_not_le hl
    rcases Nat.lt_or_ge k nodig.1 with hk | hk
    · have h4 := h3 hk
      have h5 := Nat.le_of_sub_eq_zero hc.2
      have h6 : t - eindeMaanden v k < eindeMaanden v (k + 1) - eindeMaanden v k := Nat.sub_lt_sub_right h2' h4
      exact absurd h5 (Nat.not_le.mpr (Nat.lt_of_lt_of_le h6 (Nat.le_add_left _ _)))
    · have hk : k = nodig.1 := Nat.le_antisymm h1 hk
      subst hk
      have h7 := Nat.add_lt_add_left hl (eindeMaanden v nodig.1)
      rw [Nat.add_sub_cancel' h2'] at h7
      exact absurd h (Nat.lt_asymm h7)

theorem zonderLosseDagen_nietNul (v t : Dag) (nodig : Nat × Nat) (hv : v ≤ t) (h : t < eindeMaanden v nodig.1 + nodig.2) : zonderLosseDagen v t nodig ≠ (0, 0) := by
  obtain ⟨h1, h2, _⟩ := volleMaanden_grenzen v t nodig.1
  have h0 : eindeMaanden v 0 ≤ t := by simp only [eindeMaanden, ite_true]; exact Nat.le_trans (Nat.sub_le _ _) hv
  have h2' : eindeMaanden v (volleMaanden v t nodig.1) ≤ t := by
    rcases h2 with e | e
    · rw [e]; exact h0
    · exact e
  intro hc
  simp only [zonderLosseDagen, Prod.mk.injEq] at hc
  have hk : volleMaanden v t nodig.1 = nodig.1 := Nat.le_antisymm h1 (Nat.le_of_sub_eq_zero hc.1)
  rw [hk] at h2'
  rw [hc.2, Nat.add_zero] at h
  exact Nat.not_lt.mpr h2' h

/-- **Het einde valt altijd in een van de stukken zelf**, nooit ervoor of in een tussenpoos. Aangenomen is alleen dat een maand of meer vanaf het begin van een stuk niet voor dat begin eindigt (`hm`), en dat geen stuk leeg is. -/
theorem eindeInStukken_inStuk (stukken : List Tijdstuk) (d : Dag) (hs : ∀ s ∈ stukken, 0 < s.van ∧ s.totEnMet.all (s.van ≤ ·) = true) (hm : ∀ s ∈ stukken, ∀ m, 0 < m → s.van ≤ maandenVanaf s.van m) :
    ∀ nodig, nodig ≠ (0, 0) → eindeInStukken nodig stukken = some d → ∃ s ∈ stukken, s.van ≤ d ∧ s.totEnMet.all (d ≤ ·) = true := by
  induction stukken with
  | nil => intro nodig _ h; simp [eindeInStukken] at h
  | cons s rest ih =>
    intro nodig hn h
    have hs1 := hs s (List.mem_cons_self ..)
    simp only [eindeInStukken] at h
    rcases vroegste_keuze _ _ _ h with h | h
    case inr =>
      obtain ⟨x, hx, hx'⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) _ hn h
      exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
    split at h
    · rename_i t ht
      have ht' := Option.filter_eq_some_iff.mp ht
      have hv : s.van ≤ t := by simpa [ht'.1] using hs1.2
      have hk : ∀ m, m ≠ (0, 0) → eindeInStukken m rest = some d → ∃ x ∈ s :: rest, x.van ≤ d ∧ x.totEnMet.all (d ≤ ·) = true := fun m hm' hd => by
        obtain ⟨x, hx, hx'⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) m hm' hd
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
      rcases vroegste_keuze _ _ _ h with h | h
      · exact hk _ (resterend_nietNul _ _ _ hv (by simpa using ht'.2)) h
      · exact hk _ (zonderLosseDagen_nietNul _ _ _ hv (by simpa using ht'.2)) h
    · rename_i ht
      refine ⟨s, List.mem_cons_self .., ?_, ?_⟩
      · rw [← Option.some.inj h]
        obtain ⟨m, r⟩ := nodig
        simp only [eindeMaanden]
        split
        · rename_i h0
          have hr : 0 < r := Nat.pos_of_ne_zero fun e => hn (by simp_all)
          exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel hs1.1).symm) (Nat.add_le_add_left hr _)
        · rename_i h0
          exact Nat.le_trans (hm s (List.mem_cons_self ..) m (Nat.pos_of_ne_zero h0)) (Nat.le_add_right _ _)
      · cases hc : s.totEnMet with
        | none => rfl
        | some t =>
          rw [← Option.some.inj h]
          simp only [hc, Option.filter] at ht
          simp only [Option.all]
          by_cases hlt : t < eindeMaanden s.van nodig.1 + nodig.2
          · simp [hlt] at ht
          · simpa using Nat.le_of_not_lt hlt

/-- **Zoveel maanden zijn altijd zoveel maanden, in welk deel van het jaar ook en met welke tussenpoos ook.** Voor begindagen rond de maandeinden: na `k` maanden en een tussenpoos van 1 of 30 dagen zijn er nog `6 - k` nodig vanaf het nieuwe begin. Zonder tussenpoos telt alles als één stuk. -/
theorem eindeInStukken_raster : ([(⟨2026, 1, 1⟩ : Datum), ⟨2026, 1, 15⟩, ⟨2026, 1, 31⟩, ⟨2026, 2, 28⟩, ⟨2026, 8, 31⟩, ⟨2027, 11, 30⟩, ⟨2028, 2, 29⟩].all fun b => (List.range 6).all fun i => [0, 1, 30].all fun p =>
      let tot := maandenVanaf b.nr (i + 1); let nu := tot + 1 + p
      eindeInStukken (6, 0) (samengevoegd [⟨b.nr, some tot⟩, ⟨nu, none⟩]) == some (if p = 0 || i = 5 then maandenVanaf b.nr 6 else maandenVanaf nu (5 - i))) = true := by decide +kernel

/-- **Losse dagen brengen het einde nooit voor het nieuwe begin**, en een lange tussenpoos verandert niets aan de maat. Elf maanden en dertig dagen in 2026 is een dag te weinig voor een jaar: met een contract vanaf 1 februari 2027 is het jaar op 1 februari vol. Loopt het werk zonder tussenpoos door, dan telt het als één geheel:
zes maanden vanaf 15 januari eindigen op 14 juli, ook als er op 1 maart een nieuw contract begon. Eén losse dag in januari maakt het einde niet later: zes maanden vanaf 1 september zijn hoe dan ook op 28 februari om. -/
theorem eindeInStukken_losseDagen : let e (m : Nat) (a b c : Datum) := (eindeInStukken (m, 0) (samengevoegd [⟨a.nr, some b.nr⟩, ⟨c.nr, none⟩])).map Kalender.datumVan
    e 12 ⟨2026, 1, 1⟩ ⟨2026, 12, 30⟩ ⟨2027, 2, 1⟩ = some ⟨2027, 2, 1⟩ ∧ e 6 ⟨2026, 8, 1⟩ ⟨2027, 1, 30⟩ ⟨2027, 2, 1⟩ = some ⟨2027, 2, 1⟩ ∧ e 6 ⟨2026, 1, 15⟩ ⟨2026, 2, 28⟩ ⟨2026, 3, 1⟩ = some ⟨2026, 7, 14⟩ ∧ e 6 ⟨2026, 1, 1⟩ ⟨2026, 1, 10⟩ ⟨2026, 5, 1⟩ = some ⟨2026, 10, 21⟩ ∧
    e 6 ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 9, 1⟩ = some ⟨2027, 2, 28⟩ ∧ e 12 ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 3, 1⟩ = some ⟨2027, 2, 28⟩ ∧ e 24 ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 3, 1⟩ = some ⟨2028, 2, 29⟩ ∧
    ([(⟨2026, 1, 15⟩ : Datum), ⟨2026, 1, 31⟩, ⟨2026, 2, 28⟩, ⟨2028, 2, 29⟩].all fun b => [1, 20, 30, 45, 170, 180].all fun lengte => [0, 1, 30].all fun p => let tot := b.nr + lengte - 1; let nu := tot + 1 + p
      (eindeInStukken (6, 0) (samengevoegd [⟨b.nr, some tot⟩, ⟨nu, none⟩])).any fun d => decide (nu ≤ d) && decide (d ≤ maandenVanaf nu 6)) = true ∧
    samengevoegd [⟨1, some 900⟩, ⟨50, some 60⟩, ⟨700, some 800⟩, ⟨902, some 910⟩, ⟨911, none⟩, ⟨950, some 960⟩] = [⟨1, some 900⟩, ⟨902, none⟩] := by decide +kernel

/-- **Met één eerder stuk maken losse dagen het einde niet later**, bij deze voorbeelden. Na juni en een of meer losse dagen in juli zijn de zes maanden vanaf 1 oktober op zijn laatst op 28 februari om. Na november en een losse dag in december is het jaar vanaf 1 april ook op 28 februari vol. -/
theorem eindeInStukken_dagLanger : let e (m : Nat) (a b c : Datum) := (eindeInStukken (m, 0) (samengevoegd [⟨a.nr, some b.nr⟩, ⟨c.nr, none⟩])).map Kalender.datumVan
    [30, 31, 32, 33].map (fun n => (eindeInStukken (6, 0) (samengevoegd [⟨Datum.nr ⟨2026, 6, 1⟩, some (Datum.nr ⟨2026, 6, 1⟩ + n - 1)⟩, ⟨Datum.nr ⟨2026, 10, 1⟩, none⟩])).map Kalender.datumVan) = List.replicate 4 (some ⟨2027, 2, 28⟩) ∧
    e 12 ⟨2025, 11, 1⟩ ⟨2025, 11, 30⟩ ⟨2026, 4, 1⟩ = some ⟨2027, 2, 28⟩ ∧ e 12 ⟨2025, 11, 1⟩ ⟨2025, 12, 1⟩ ⟨2026, 4, 1⟩ = some ⟨2027, 2, 28⟩ ∧
    ([(⟨2026, 6, 1⟩ : Datum), ⟨2026, 1, 31⟩, ⟨2027, 11, 15⟩].all fun b => [(⟨2028, 10, 1⟩ : Datum), ⟨2029, 1, 31⟩].all fun n => [0, 27, 28, 29, 30, 58, 59, 60].all fun l =>
      let e (t : Dag) := (eindeInStukken (6, 0) [⟨b.nr, some t⟩, ⟨n.nr, none⟩]).getD 0; decide (e (b.nr + l + 1) ≤ e (b.nr + l))) = true := by decide +kernel

/-- **Precies zes maanden ertussen is nog een opvolging, een dag meer niet.** Eindigt het werk op 31 maart, dan kan het tot en met 1 oktober weer beginnen. Eindigt het op 31 augustus, dan tot en met 1 maart. -/
theorem binnenZesMaanden_grens : let b (e n : Datum) := binnenZesMaanden e.nr n.nr
    b ⟨2026, 3, 31⟩ ⟨2026, 10, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 10, 2⟩ = false ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = true ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 2⟩ = false ∧ b ⟨2026, 3, 31⟩ ⟨2026, 4, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 3, 31⟩ = false := by decide +kernel

/-- **Een andere werkgever telt alleen mee als hij de opvolger is**, en één te lange onderbreking breekt de keten, ook voor alles wat ervoor lag. Een eerder begonnen overeenkomst die nog loopt of een dag overlapt, hoort erbij; een die tegelijk of later begon niet. -/
theorem Dienstverband.voorgangers_keten : let d (v t : Nat) (w : Nat) (o : List Nat) : Dienstverband := { van := v, totEnMet := some t, werkgever := w, opvolgerVan := o }
    let a := d 1 100 1 []; let b := d 110 200 1 []
    (d 210 300 1 []).voorgangers [b, a] = [b, a] ∧ (d 210 300 2 []).voorgangers [b, a] = [] ∧ (d 210 300 2 [1]).voorgangers [b, a] = [b, a] ∧ (d 500 600 1 []).voorgangers [b, a] = [] ∧
    (d 510 600 1 []).voorgangers [d 410 500 1 [], a] = [d 410 500 1 []] ∧ (d 210 300 1 []).voorgangers [{ van := 1 }] = [{ van := 1 }] ∧ (d 210 300 1 []).voorgangers [d 110 210 1 []] = [d 110 210 1 []] ∧ (d 210 300 1 []).voorgangers [d 210 220 1 []] = [] ∧ (d 210 300 1 []).voorgangers [{ van := 210 }] = [] ∧ (d 210 300 1 []).voorgangers [d 110 210 2 []] = [] := by decide +kernel

/-- **Een baantje ergens anders ertussen maakt niets uit.** Wie na een contract even bij een ander werkt en binnen zes maanden terugkomt, begint niet opnieuw. De zes maanden lopen vanaf het einde van het eerste contract, niet van het baantje. -/
theorem Dienstverband.voorgangers_tussenbaan : let d (v t : Nat) (w : Nat) : Dienstverband := { van := v, totEnMet := some t, werkgever := w }
    (d 210 300 1).voorgangers [d 110 200 2, d 1 100 1] = [d 1 100 1] ∧ (d 310 400 1).voorgangers [d 110 300 2, d 1 100 1] = [] := by decide +kernel

/-- **Een kort contract dat binnen een lang contract viel, telt mee via dat lange contract**, ook als het zelf al meer dan zes maanden voorbij is, en in welke volgorde zij ook staan. Was er in dat korte contract drie maanden loon uitgesloten, dan zijn die op. -/
theorem Dienstverband.voorgangers_binnenAnder : let d (v t : Datum) : Dienstverband := { van := v.nr, totEnMet := some t.nr }
    let lang := d ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩; let kort := { d ⟨2026, 2, 1⟩ ⟨2026, 4, 30⟩ with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 4, 30⟩) }; let nu := d ⟨2027, 1, 1⟩ ⟨2027, 12, 31⟩
    nu.voorgangers [kort, lang] = [kort, lang] ∧ nu.voorgangers [lang, kort] = [lang, kort] ∧ nu.voorgangers [kort] = [] ∧
    lang.sluitAanOp (d ⟨2026, 12, 31⟩ ⟨2028, 12, 31⟩) = true ∧ lang.sluitAanOp (d ⟨2027, 1, 1⟩ ⟨2028, 12, 31⟩) = false ∧ lang.sluitAanOp { van := Datum.nr ⟨2027, 1, 1⟩ } = false := by decide +kernel

/-- **Heen en weer tussen twee werkgevers.** Werkgever 1 van januari tot en met juni, werkgever 2 in juli en augustus, en weer werkgever 1 vanaf september: is 1 de opvolger van 2, dan tellen alle drie. Zonder die band telt alleen het eerste contract mee. Was 1 al te lang geleden, dan loopt de reeks alleen
via werkgever 2 als die ook de opvolger van 1 is. -/
theorem Dienstverband.voorgangers_heenEnWeer : let d (v t : Nat) (w : Nat) (o : List Nat) : Dienstverband := { van := v, totEnMet := some t, werkgever := w, opvolgerVan := o }
    let een := d 1 180 1 []
    (d 244 400 1 [2]).voorgangers [d 181 243 2 [], een] = [d 181 243 2 [], een] ∧ (d 244 400 1 []).voorgangers [d 181 243 2 [], een] = [een] ∧
    (d 500 600 1 [2]).voorgangers [d 181 450 2 [], een] = [d 181 450 2 []] ∧ (d 500 600 1 [2]).voorgangers [d 181 450 2 [1], een] = [d 181 450 2 [1], een] := by decide +kernel

/-! ## Afwijken: het loon uitsluiten (art. 7:628 lid 5 tot en met 8 en lid 10) -/

/-- Een verlenging van de periode van lid 5 (art. 7:628 lid 7). -/
@[artikel "7:628" 7]
structure Periodeverlenging where
  bron : Afspraakbron := .cao
  /-- De functie staat in die cao of regeling: "voor bij die overeenkomst of regeling te bepalen functies". -/
  functieAangewezen : Bool := true
  /-- "incidenteel van aard" -/
  incidenteel : Bool := true
  /-- "geen vaste omvang" -/
  geenVasteOmvang : Bool := true
  /-- Hoe lang de periode wordt, in maanden vanaf het begin. -/
  maanden : Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 7: mag de periode zo worden verlengd? -/
@[artikel "7:628" 7]
def Periodeverlenging.mag (p : Periodeverlenging) : Bool := collectieveBronnen.contains p.bron && p.functieAangewezen && p.incidenteel && p.geenVasteOmvang

/-- Een regeling van de minister voor een bedrijfstak of een deel daarvan (art. 7:628 lid 8). -/
@[artikel "7:628" 8]
structure Sectorregeling where
  /-- "op verzoek van de Stichting van de Arbeid" -/
  opVerzoekStichting : Bool := true
  /-- De leden die zij niet van toepassing verklaart. -/
  leden : List Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 8: zet deze regeling dit lid opzij? Dat kan alleen met "lid 5, 6 of 7". -/
@[artikel "7:628" 8]
def Sectorregeling.sluitUit (s : Sectorregeling) (lid : Nat) : Bool := s.opVerzoekStichting && [5, 6, 7].contains lid && s.leden.contains lid

/-- Art. 7:628 lid 5: afwijken van lid 1 "bij schriftelijke overeenkomst of bij regeling door of namens een daartoe bevoegd bestuursorgaan". Lid 10: elk ander beding is nietig. Een cao staat niet in lid 5. -/
@[artikel "7:628" 5, artikel "7:628" 10]
def art7_628_lid5_dwang : Arbeidsdwang := .tenNadeleAlleen [.schriftelijk, .bestuursorgaan] (some .nietig)

/-- Art. 7:628 lid 10: "Elk beding dat ten nadele van de werknemer afwijkt van dit artikel is nietig". Zo is het bij de andere leden dan lid 1, en bij lid 1 buiten de periode van lid 5 tot en met 7. -/
@[artikel "7:628" 10]
def art7_628_lid10_dwang : Arbeidsdwang := .tenNadeleAlleen [] (some .nietig)

/-- Een beding dat de werkgever geen loon betaalt als er niet wordt gewerkt, met wat daarvoor telt. -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7, artikel "7:628" 8]
structure Loonuitsluiting where
  bron : Afspraakbron := .schriftelijk
  /-- De arbeidsovereenkomst waarin het beding staat. Geen uitzendovereenkomst waarvoor art. 7:691 geldt en geen payrollovereenkomst: daarvoor zijn de andere wegen van `Loonuitsluitingsweg`. Een uitzendovereenkomst binnen een groep wel (art. 7:691 lid 6). -/
  contract : Dienstverband
  /-- Eerdere arbeidsovereenkomsten, de laatste eerst. -/
  eerdere : List Dienstverband := []
  /-- Tot en met welke dag de uitsluiting is afgesproken; `none`: zonder einde. -/
  totEnMet : Option Dag := none
  verlenging : Option Periodeverlenging := none
  sector : Option Sectorregeling := none
  deriving DecidableEq, Repr

/-- Zet de sectorregeling dit lid opzij? -/
@[artikel "7:628" 8]
def Loonuitsluiting.ligtStil (u : Loonuitsluiting) (lid : Nat) : Bool := u.sector.any (·.sluitUit lid)

/-- Art. 7:628 lid 5 en 7: hoeveel maanden er mag worden uitgesloten: zes, of de langere periode van lid 7. -/
@[artikel "7:628" 5, artikel "7:628" 7]
def Loonuitsluiting.maanden (u : Loonuitsluiting) : Nat := match u.verlenging with
  | some p => if p.mag && !u.ligtStil 7 then max 6 p.maanden else 6
  | none => 6

/-- De laatste dag waarop het loon in de overeenkomst `nu` kan zijn uitgesloten, als `stukken` de eerdere uitsluitingen in de reeks zijn, op volgorde. Zijn de maanden al op, dan ligt die dag voor haar begin. Nooit later dan `maanden` maanden vanaf haar eigen begin: lid 5 gaat over "de eerste" maanden van de arbeidsovereenkomst. -/
@[artikel "7:628" 5, artikel "7:628" 6]
def Dienstverband.uitsluitingsgrens (nu : Dienstverband) (maanden : Nat) (stukken : List Tijdstuk) : Dag :=
  let zelf := eindeMaanden nu.van maanden
  min zelf ((eindeInStukken (maanden, 0) (samengevoegd (stukken ++ [⟨nu.van, none⟩]))).getD zelf)

/-- De eerdere uitsluitingen in de reeks van `nu`, op volgorde. -/
@[artikel "7:628" 6]
def Dienstverband.uitgeslotenVoor (nu : Dienstverband) (eerdere : List (Dienstverband × Option Tijdstuk)) : List Tijdstuk :=
  let l := eerdere.filter (·.1.van < nu.van); ((reeksVan (fun a b => a.1.sluitAanOp b.1) (nu, none) l l.length).filterMap (·.2)).reverse

/-- Art. 7:628 lid 5, 6 en 10: elke overeenkomst met het deel van haar uitsluiting dat toen geldig was. Een mondelinge uitsluiting, of een die alleen in een cao stond, was nietig, en een te lange was dat voorbij wat toen mocht. Wat nietig was, telt later niet als gebruikt. -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 10]
def geldigUitgesloten : List Dienstverband → List (Dienstverband × Option Tijdstuk)
  | [] => []
  | e :: rest =>
    let ouder := geldigUitgesloten rest
    let stuk := if art7_628_lid5_dwang.beding e.uitsluitingIn true == .geldig then e.uitgeslotenTotEnMet.bind fun x =>
        let tot := min (min x (e.totEnMet.getD x)) (e.uitsluitingsgrens e.toegestaneMaanden (e.uitgeslotenVoor ouder))
        if e.van ≤ tot then some ⟨e.van, some tot⟩ else none
      else none
    (e, stuk) :: ouder

/-- Art. 7:628 lid 6: de tijd waarover het loon al geldig was uitgesloten in de overeenkomsten die aan deze voorafgaan. -/
@[artikel "7:628" 6, artikel "7:628" 8]
def Loonuitsluiting.alGebruikt (u : Loonuitsluiting) : List Tijdstuk := if u.ligtStil 6 then [] else u.contract.uitgeslotenVoor (geldigUitgesloten u.eerdere)

/-- Art. 7:628 lid 5, 6 en 7: de laatste dag waarop het loon in deze overeenkomst kan zijn uitgesloten (lezing 2). -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7]
def Loonuitsluiting.grens (u : Loonuitsluiting) : Dag := u.contract.uitsluitingsgrens u.maanden u.alGebruikt

/-- Art. 7:628 lid 5 tot en met 8 en lid 10: hoe staat de uitsluiting ervoor voor dag `op`? -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7, artikel "7:628" 8, artikel "7:628" 10]
def Loonuitsluiting.geldigheid (u : Loonuitsluiting) (op : Dag) : Geldigheid :=
  (if decide (op ≤ u.grens) && !u.ligtStil 5 then art7_628_lid5_dwang else art7_628_lid10_dwang).beding u.bron true

/-- Heeft de werknemer op dag `op` door dit beding "geen recht … op het naar tijdruimte vastgestelde loon, indien hij de overeengekomen arbeid niet heeft verricht" (de woorden van art. 7:628a lid 9 onder b)? Alleen zolang de overeenkomst loopt. -/
@[artikel "7:628" 5, artikel "7:628" 7, artikel "7:628a" 9]
def Loonuitsluiting.werkt (u : Loonuitsluiting) (op : Dag) : Bool := u.contract.loopt op && u.totEnMet.all (op ≤ ·) && u.geldigheid op == .geldig

/-- **Zes maanden, op papier.** Wie op 1 januari 2026 begint, kan zonder loon zitten tot en met 30 juni; op 1 juli niet meer, ook niet als het contract dat zegt, en niet na het einde van het contract. Mondeling of alleen in een cao is het beding nietig, niet vernietigbaar. -/
theorem art7_628_lid5_zesMaanden : let u (b : Afspraakbron) : Loonuitsluiting := { bron := b, contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }
    (u .schriftelijk).werkt (Datum.nr ⟨2026, 6, 30⟩) = true ∧ (u .schriftelijk).geldigheid (Datum.nr ⟨2026, 7, 1⟩) = .nietig ∧ (u .schriftelijk).werkt (Datum.nr ⟨2026, 7, 1⟩) = false ∧ (u .bestuursorgaan).werkt (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    (u .cao).geldigheid (Datum.nr ⟨2026, 1, 1⟩) = .nietig ∧ (u .mondeling).geldigheid (Datum.nr ⟨2026, 1, 1⟩) = .nietig ∧ (u .schriftelijk).werkt (Datum.nr ⟨2025, 12, 31⟩) = false ∧
    { u .schriftelijk with totEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }.werkt (Datum.nr ⟨2026, 4, 1⟩) = false ∧ { u .schriftelijk with totEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }.werkt (Datum.nr ⟨2026, 3, 31⟩) = true ∧
    (let kort := { u .schriftelijk with contract := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩) } }; kort.werkt (Datum.nr ⟨2026, 3, 31⟩) = true ∧ kort.werkt (Datum.nr ⟨2026, 4, 1⟩) = false) ∧
    { u .schriftelijk with contract := { van := Datum.nr ⟨2026, 8, 31⟩ } }.grens = Datum.nr ⟨2027, 2, 28⟩ := by decide +kernel

/-- **Een nieuw contract geeft geen nieuwe zes maanden.** Was het loon eerst al drie maanden uitgesloten (januari tot en met maart), dan blijven er in een contract vanaf 1 mei nog drie over, tot en met 31 juli. Liep er zonder uitsluiting een contract, of meer dan zes maanden geen, dan
begint de telling opnieuw. Bij een andere werkgever telt het eerdere alleen als hij de opvolger is. Waren er tien losse dagen gebruikt, dan eindigt het tien dagen eerder. -/
theorem art7_628_lid6_samen : let eerst (x : Option Datum) : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩), uitgeslotenTotEnMet := x.map Datum.nr }
    let grens (x : Option Datum) (van : Datum) (w : Nat) (o : List Nat) := Kalender.datumVan (Loonuitsluiting.grens { contract := { van := van.nr, werkgever := w, opvolgerVan := o }, eerdere := [eerst x] })
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 7, 31⟩ ∧ grens (some ⟨2026, 6, 30⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 7, 31⟩ ∧ grens none ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 10, 2⟩ 1 [] = ⟨2027, 4, 1⟩ ∧
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 [] = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 [1] = ⟨2026, 7, 31⟩ ∧ grens (some ⟨2026, 1, 10⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 10, 21⟩ := by decide +kernel

/-- **Wat er ook aan voorafging, de uitsluiting werkt nooit na de eerste zes maanden van de overeenkomst zelf**, of de langere periode uit de cao (lid 5 en 7). -/
theorem art7_628_lid5_eigenPeriode (u : Loonuitsluiting) (op : Dag) (h : u.werkt op = true) : op ≤ eindeMaanden u.contract.van u.maanden := by
  have hg : op ≤ u.grens := by
    refine Decidable.byContradiction fun hn => ?_
    have hb : art7_628_lid10_dwang.beding u.bron true = .nietig := by cases u.bron <;> rfl
    simp [Loonuitsluiting.werkt, Loonuitsluiting.geldigheid, hn, hb] at h
  exact Nat.le_trans hg (Nat.min_le_left _ _)

/-- **Drie maanden uitsluiting in een kort contract binnen een lang contract tellen mee.** Een contract dat op dezelfde dag begint als het nieuwe, is geen eerder contract. In 2026 liep een contract zonder uitsluiting, en daarbinnen van februari tot en met april een tweede met uitsluiting. Vanaf 1 januari 2027 blijven er drie maanden over, geen zes. -/
theorem art7_628_lid6_binnenAnder : let lang : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 12, 31⟩) }
    let kort : Dienstverband := { van := Datum.nr ⟨2026, 2, 1⟩, totEnMet := some (Datum.nr ⟨2026, 4, 30⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 4, 30⟩) }
    (Loonuitsluiting.grens { contract := { van := Datum.nr ⟨2027, 1, 1⟩ }, eerdere := [kort, lang] }) = Datum.nr ⟨2027, 3, 31⟩ ∧
    (Loonuitsluiting.grens { contract := { van := Datum.nr ⟨2026, 1, 1⟩ }, eerdere := [{ lang with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 2, 28⟩) }] }) = Datum.nr ⟨2026, 6, 30⟩ := by decide +kernel

/-- **Een uitgesloten dag in januari geeft in september geen extra dagen**: de grens is 28 februari 2027, net als zonder die dag. -/
theorem art7_628_lid6_losseDag : let g (l : List Dienstverband) := Loonuitsluiting.grens { contract := { van := Datum.nr ⟨2026, 9, 1⟩ }, eerdere := l }; let d (a b : Datum) : Dienstverband := { van := a.nr, totEnMet := some b.nr, uitgeslotenTotEnMet := some b.nr }
    g [] = Datum.nr ⟨2027, 2, 28⟩ ∧ g [d ⟨2026, 4, 1⟩ ⟨2026, 4, 1⟩] = Datum.nr ⟨2027, 2, 28⟩ ∧ g [{ d ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩ with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 1, 1⟩) }] = Datum.nr ⟨2027, 2, 28⟩ ∧
    g [d ⟨2026, 8, 1⟩ ⟨2026, 9, 1⟩] = Datum.nr ⟨2027, 1, 31⟩ := by decide +kernel

/-- **Alleen de geldige maanden van toen zijn op** (lid 6 en 10). Was er zonder cao tien maanden uitgesloten, dan golden er zes; laat de cao nu twaalf maanden toe, dan zijn er nog zes over, tot en met 31 mei 2027. Mocht het toen al twaalf maanden, dan zijn er tien op en blijven er twee. -/
theorem art7_628_lid6_nietigDeel : let eerst (m : Nat) : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 10, 31⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 10, 31⟩), toegestaneMaanden := m }
    let u (l : List Dienstverband) : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 12, 1⟩ }, eerdere := l, verlenging := some { maanden := 12 } }
    (u [eerst 6]).alGebruikt = [⟨Datum.nr ⟨2026, 1, 1⟩, some (Datum.nr ⟨2026, 6, 30⟩)⟩] ∧ (u [eerst 6]).grens = Datum.nr ⟨2027, 5, 31⟩ ∧ (u [eerst 12]).grens = Datum.nr ⟨2027, 1, 31⟩ ∧ (u [{ eerst 6 with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 1, 1⟩) }]).alGebruikt = [⟨Datum.nr ⟨2026, 1, 1⟩, some (Datum.nr ⟨2026, 1, 1⟩)⟩] ∧
    (let twee : Dienstverband := { van := Datum.nr ⟨2026, 8, 1⟩, totEnMet := some (Datum.nr ⟨2026, 11, 30⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 11, 30⟩) };
      (u [twee, { eerst 6 with totEnMet := some (Datum.nr ⟨2026, 7, 31⟩) }]).grens = Datum.nr ⟨2027, 5, 31⟩) := by decide +kernel

/-- **Doorlopen zonder tussenpoos is één tijd.** Uitgesloten van 15 januari tot en met 28 februari en een nieuw contract op 1 maart: tot en met 14 juli. Uitgesloten van 1 augustus tot en met 30 januari en een nieuw contract op 1 februari: alleen die ene dag nog. -/
theorem art7_628_lid6_aansluitend : let w (a b c op : Datum) := ({ contract := { van := c.nr }, eerdere := [{ van := a.nr, totEnMet := some b.nr, uitgeslotenTotEnMet := some b.nr }] } : Loonuitsluiting).werkt op.nr
    w ⟨2026, 1, 15⟩ ⟨2026, 2, 28⟩ ⟨2026, 3, 1⟩ ⟨2026, 7, 14⟩ = true ∧ w ⟨2026, 1, 15⟩ ⟨2026, 2, 28⟩ ⟨2026, 3, 1⟩ ⟨2026, 7, 15⟩ = false ∧ w ⟨2026, 8, 1⟩ ⟨2027, 1, 30⟩ ⟨2027, 2, 1⟩ ⟨2027, 2, 1⟩ = true ∧ w ⟨2026, 8, 1⟩ ⟨2027, 1, 30⟩ ⟨2027, 2, 1⟩ ⟨2027, 2, 2⟩ = false := by decide +kernel

/-- **Februari tot en met juli is zes maanden**, al zijn het maar 181 dagen: een contract vanaf 1 september geeft meteen loon. Ook twee stukken van drie maanden maken het vol. Een mondelinge uitsluiting was nietig, heeft niets gekost en telt dus niet mee. -/
theorem art7_628_lid6_korteMaanden : let stuk (a b : Datum) (bron : Afspraakbron) : Dienstverband := { van := a.nr, totEnMet := some b.nr, uitgeslotenTotEnMet := some b.nr, uitsluitingIn := bron }
    let w (l : List Dienstverband) := ({ contract := { van := Datum.nr ⟨2026, 9, 1⟩ }, eerdere := l } : Loonuitsluiting).werkt (Datum.nr ⟨2026, 9, 1⟩)
    w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .schriftelijk] = false ∧ w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 15⟩ .schriftelijk] = true ∧ w [stuk ⟨2026, 5, 1⟩ ⟨2026, 7, 31⟩ .schriftelijk, stuk ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩ .schriftelijk] = false ∧
    w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .mondeling] = true ∧ w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .cao] = true := by decide +kernel

/-- **Was alles al opgebruikt, dan is er vanaf de eerste dag recht op loon.** -/
theorem art7_628_lid6_op : let eerst : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 6, 30⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 6, 30⟩) }
    let u : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 8, 1⟩ }, eerdere := [eerst] }
    u.werkt (Datum.nr ⟨2026, 8, 1⟩) = false ∧ { u with eerdere := [] }.werkt (Datum.nr ⟨2026, 8, 1⟩) = true := by decide +kernel

/-- **Langer dan zes maanden alleen in een cao of regeling, voor aangewezen los werk zonder vaste omvang.** Alle eisen zijn nodig. Een cao die de periode op vier maanden zet, maakt haar niet korter. -/
theorem art7_628_lid7_eisen : let u (p : Periodeverlenging) : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 1, 1⟩ }, verlenging := some p }; let p : Periodeverlenging := { maanden := 12 }
    (u p).grens = Datum.nr ⟨2026, 12, 31⟩ ∧ (u { p with bron := .bestuursorgaan }).maanden = 12 ∧ (u { p with bron := .schriftelijk }).maanden = 6 ∧ (u { p with functieAangewezen := false }).maanden = 6 ∧
    (u { p with incidenteel := false }).maanden = 6 ∧ (u { p with geenVasteOmvang := false }).maanden = 6 ∧ (u { p with maanden := 4 }).maanden = 6 ∧ ({ u p with bron := .cao }).werkt (Datum.nr ⟨2026, 2, 1⟩) = false := by decide +kernel

/-- **De minister kan een bedrijfstak de uitsluiting helemaal afnemen, of alleen de verlenging**, maar alleen op verzoek van de Stichting van de Arbeid. Zonder lid 6 telt een eerder contract niet mee. Andere leden kan hij niet opzijzetten. -/
theorem art7_628_lid8_bedrijfstak : let eerst : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }
    let u (s : Sectorregeling) : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 5, 1⟩ }, eerdere := [eerst], verlenging := some { maanden := 12 }, sector := some s }; let mei := Datum.nr ⟨2026, 5, 1⟩
    (u ⟨true, [5]⟩).geldigheid mei = .nietig ∧ (u ⟨false, [5]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [7]⟩).maanden = 6 ∧ (u ⟨true, [7]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [6]⟩).alGebruikt = [] ∧ (u ⟨true, [7]⟩).alGebruikt = [⟨Datum.nr ⟨2026, 1, 1⟩, some (Datum.nr ⟨2026, 3, 31⟩)⟩] ∧
    (Sectorregeling.mk true [1, 2, 4, 10]).sluitUit 2 = false := by decide +kernel

/-- De weg waarlangs het loon zonder arbeid is uitgesloten. Zij gaan niet samen: is art. 7:691 op de uitzendovereenkomst van toepassing, dan is "Artikel 628, leden 5, 6 en 7, … niet van toepassing" (art. 7:691 lid 7), en voor een payrollovereenkomst gelden lid 5 en 6 niet (art. 7:692a lid 1). Binnen een groep geldt art. 7:691 niet (lid 6 van dat artikel), en dan is de gewone weg open. Welke weg geldt, zegt `Uitzendgeval.loonuitsluitingsweg`. -/
@[artikel "7:628" 5, artikel "7:691" 7, artikel "7:692a" 2]
inductive Loonuitsluitingsweg where
  /-- Art. 7:628 lid 5 tot en met 7. -/
  | gewoon (u : Loonuitsluiting)
  /-- Art. 7:691 lid 7. `totEnMet`: een dag tot en met welke het loon volgens dat lid is uitgesloten; `van`: de ingang van de overeenkomst. Beide vallen binnen haar looptijd (`Uitzendgeval.uitzendweg`). -/
  | uitzendkracht (totEnMet : Dag) (van : Dag := 0)
  /-- Art. 7:692a lid 2. De eerste en de laatste dag waarop het loon volgens dat lid is uitgesloten (`Payrollgeval.weg`). -/
  | payroll (van totEnMet : Dag)
  deriving DecidableEq, Repr

/-- Is het loon op dag `op` langs deze weg uitgesloten? -/
@[artikel "7:628" 5, artikel "7:691" 7, artikel "7:692a" 2]
def Loonuitsluitingsweg.sluitLoonUit (op : Dag) : Loonuitsluitingsweg → Bool
  | .gewoon u => u.werkt op
  | .uitzendkracht tot van | .payroll van tot => decide (van ≤ op) && decide (op ≤ tot)

/-- Art. 7:628a lid 9 onder b: is het loon op dag `op` uitgesloten "op grond van artikel 628, lid 5 of lid 7, of artikel 691, lid 7"? Art. 7:692a lid 2 staat daar niet bij. -/
@[artikel "7:628a" 9]
def Loonuitsluitingsweg.werkt (op : Dag) : Loonuitsluitingsweg → Bool
  | .payroll .. => false
  | w => w.sluitLoonUit op

/-! ## Hoeveel loon er is verschuldigd (art. 7:628 lid 1 tot en met 4 en lid 9) -/

/-- De regeling van de minister voor buitengewone omstandigheden (art. 7:628 lid 9), zoals zij dit geval raakt. -/
@[artikel "7:628" 9]
structure Calamiteitenregeling where
  /-- Het niet werken "het gevolg is van bij die regeling te bepalen buitengewone omstandigheden". -/
  gevolgVanOmstandigheid : Bool := true
  /-- "aan bij die regeling te bepalen voorwaarden wordt voldaan" -/
  voorwaardenVervuld : Bool := true
  /-- Het deel van het loon waarvoor de verplichting niet geldt; `none`: "geheel". -/
  vrijgesteld : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 9: wat er van de verplichting overblijft. -/
@[artikel "7:628" 9]
def Calamiteitenregeling.rest (c : Calamiteitenregeling) (loon : Nat) : Nat := if c.gevolgVanOmstandigheid && c.voorwaardenVervuld then c.vrijgesteld.elim 0 (loon - ·) else loon

/-- Tijd op dag `op` waarin de overeengekomen arbeid door één oorzaak niet is verricht. -/
@[artikel "7:628" 1]
structure NietGewerkt where
  op : Dag
  basis : Loonbasis
  /-- Het niet werken behoort "in redelijkheid voor rekening van de werknemer … te komen" (open norm). Lid 1 maakt dit de uitzondering: blijft het in het midden, dan is er recht op loon. -/
  voorRekeningWerknemer : Bool := false
  uitsluiting : Option Loonuitsluitingsweg := none
  calamiteit : Option Calamiteitenregeling := none
  uitkeringen : List Loonuitkering := []
  /-- Lid 4: "de onkosten die de werknemer zich door het niet-verrichten van de arbeid heeft bespaard". -/
  bespaard : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:628: hoeveel loon is verschuldigd over tijd waarin niet is gewerkt? -/
@[artikel "7:628" 1, artikel "7:628" 2, artikel "7:628" 3, artikel "7:628" 4, artikel "7:628" 5, artikel "7:628" 9]
def NietGewerkt.loon (n : NietGewerkt) : Nat :=
  if n.voorRekeningWerknemer || n.uitsluiting.any (·.sluitLoonUit n.op) then 0
  else n.calamiteit.elim n.basis.loon (·.rest n.basis.loon) - art7_628_lid2_vermindering n.uitkeringen - n.bespaard

/-- **Geen werk, wel loon, tenzij het aan de werknemer ligt.** Ligt de machine stil, dan is het hele loon verschuldigd. Voor stukloon is dat het gemiddelde dat hij had kunnen verdienen. -/
theorem art7_628_lid1_lid3 (d l : Nat) : ({ op := d, basis := .naarTijdruimte l } : NietGewerkt).loon = l ∧ ({ op := d, basis := .anders l } : NietGewerkt).loon = l ∧
    ({ op := d, basis := .naarTijdruimte l, voorRekeningWerknemer := true } : NietGewerkt).loon = 0 := by
  simp [NietGewerkt.loon, Loonbasis.loon, art7_628_lid2_vermindering]

/-- **Een WW-uitkering en de bespaarde reiskosten gaan van het loon af.** Van € 200 loon blijft bij een uitkering van € 50 en € 10 reiskosten € 140 over. Een uitkering uit een fonds telt alleen als de deelneming uit het werk volgt; wat iemand zelf verzekerde, houdt hij. -/
theorem art7_628_lid2_lid4 : let n (b : Uitkeringsbron) : NietGewerkt := { op := 1, basis := .naarTijdruimte 20000, uitkeringen := [⟨b, 5000⟩], bespaard := 1000 }
    (n .wettelijkeVerzekering).loon = 14000 ∧ (n (.verzekeringOfFonds true true)).loon = 14000 ∧ (n (.verzekeringOfFonds false true)).loon = 19000 ∧ (n .anders).loon = 19000 ∧
    { n .wettelijkeVerzekering with bespaard := 20000 }.loon = 0 ∧ { n .wettelijkeVerzekering with uitkeringen := [⟨.wettelijkeVerzekering, 5000⟩, ⟨.anders, 1⟩, ⟨.wettelijkeVerzekering, 100⟩] }.loon = 13900 := by decide

/-- **Een oproepkracht zonder oproep krijgt de eerste zes maanden niets en daarna zijn loon.** Bij een uitzendkracht telt niet die grens, maar die van art. 7:691 lid 7. -/
theorem art7_628_lid5_gevolg : let n (d : Datum) : NietGewerkt := { op := d.nr, basis := .naarTijdruimte 20000, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    (n ⟨2026, 6, 30⟩).loon = 0 ∧ (n ⟨2026, 7, 1⟩).loon = 20000 ∧ { n ⟨2026, 7, 1⟩ with uitsluiting := some (.uitzendkracht (Datum.nr ⟨2026, 7, 1⟩)) }.loon = 0 ∧ { n ⟨2026, 7, 2⟩ with uitsluiting := some (.uitzendkracht (Datum.nr ⟨2026, 7, 1⟩)) }.loon = 20000 := by decide +kernel

/-- **Bij extreem weer kan een regeling de werkgever vrijstellen, geheel of voor een deel.** Beide eisen van lid 9 gelden. Een uitkering gaat af van wat dan nog verschuldigd is. -/
theorem art7_628_lid9_weer : let n (c : Calamiteitenregeling) : NietGewerkt := { op := 1, basis := .naarTijdruimte 20000, calamiteit := some c }
    (n {}).loon = 0 ∧ (n { vrijgesteld := some 15000 }).loon = 5000 ∧ (n { gevolgVanOmstandigheid := false }).loon = 20000 ∧ (n { voorwaardenVervuld := false }).loon = 20000 ∧
    { n { vrijgesteld := some 15000 } with uitkeringen := [⟨.wettelijkeVerzekering, 2000⟩] }.loon = 3000 := by decide

/-- **Andere nadelige afspraken over dit artikel zijn nietig, in welke vorm ook**: bijvoorbeeld dat ook een eigen verzekering van het loon afgaat. Daarvoor hoeft de werknemer niets te vernietigen (art. 7:614). Beter dan de wet mag altijd. -/
theorem art7_628_lid10_nietig (b : Afspraakbron) (beroep : Option Dag) : art7_628_lid10_dwang.beding b true = .nietig ∧ art7_614_grond art7_628_lid10_dwang b true beroep = none ∧ art7_628_lid10_dwang.beding b false = .geldig ∧ art7_628_lid5_dwang.beding b false = .geldig := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Ook dit loon moet op tijd worden betaald**: de wettelijke verhoging van art. 7:625 loopt over wat na lid 2 en 4 overblijft. -/
theorem art7_628_naast_625 : let n : NietGewerkt := { op := Datum.nr ⟨2026, 6, 15⟩, basis := .naarTijdruimte 20000, uitkeringen := [⟨.wettelijkeVerzekering, 5000⟩], bespaard := 1000 }
    ({ betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := n.loon } : Loonachterstand).verhoging (Datum.nr ⟨2026, 7, 7⟩) = 5 * 14000 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
