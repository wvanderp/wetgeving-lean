import ApvNissewaard.H3.Uitoefening
import wetgeving.AlgemeneWetBestuursrecht

/-!
# Hoofdstuk 3, afdeling 2 — Vergunning seksbedrijf (3:3 t/m 3:11)

Brontekst: `bron/tekst/H3.md`.

Wat hier staat:
* 3:3 vergunningplicht, beslistermijn (≤ 24 weken), niet overdraagbaar, hoogstens twee keer
  verlengen;
* 3:4 aanwijzing van gebieden;
* 3:5 maxima en het verbod op een vergunning voor raamprostitutie;
* 3:6 de aanvraag (welke gegevens wanneer nodig zijn);
* 3:7 weigeringsgronden, met de leeftijdsgrens, de vijfjaarstermijn (lid 3 en 4) en de
  gelijkstellingen van lid 2;
* 3:8 inhoud van de vergunning; 3:8a sluiting; 3:9 intrekking; 3:10 melding; 3:11 verlenging.

Open normen ("redelijkerwijs moet worden aangenomen", "slecht levensgedrag", "gevaar voor de
openbare orde") zijn velden van een oordeel-structuur: het bestuursorgaan stelt ze vast. Ze zijn
`Bool`, zodat een concrete situatie met `decide` doorgerekend kan worden.

**Interpretatiekeuze (vijf jaar).** Er is nog geen echte kalender (`Basis/Tijd.lean`). "Vijf
jaar" is hier `vijfJaar = 5 · 365 + 1` dagen (vijf jaar met één schrikkeldag). Alle stellingen
behalve de rekenvoorbeelden gelden voor elke waarde.
-/

namespace Apv.H3

open Wetgeving

open Apv

/-- Vijf jaar in dagen (interpretatiekeuze, zie boven). -/
def vijfJaar : Nat := 5 * 365 + 1

/-! ## APV 3:3 Vergunning -/

/-- De gegevens die volgens APV 3:8 lid 1 in de vergunning staan (onder a t/m i). Personen en
adressen zijn nummers. -/
structure art3_8_Gegevens where
  /-- a. de (naam van de) exploitant -/
  exploitant : Nat
  /-- b. indien van toepassing, de beheerder -/
  beheerder : Option Nat
  /-- c. voor welke activiteit de vergunning is verleend -/
  activiteit : Activiteit
  /-- d. het adres waar het seksbedrijf wordt uitgeoefend -/
  adres : Nat
  /-- e. het vaste telefoonnummer voor advertenties -/
  telefoon : Nat
  /-- f. indien van toepassing, het adres van de seksinrichting waarvoor de vergunning mede is
  verleend. Eén adres: 3:3 lid 5 ("mede voor één seksinrichting"). -/
  inrichting : Option Nat
  /-- g. de voorschriften en beperkingen -/
  voorschriften : List Nat
  /-- h. indien van toepassing, de geldigheidsduur (einddatum) -/
  geldigTot : Option Dag
  /-- i. het nummer van de vergunning -/
  nummer : Nat
  deriving DecidableEq, Repr

/-- Een verleende vergunning (APV 3:3 lid 5 t/m 8, 3:8 lid 1). -/
structure art3_3_Vergunning where
  gegevens : art3_8_Gegevens
  verleend : Dag
  /-- 3:3 lid 6: "De vergunning wordt voor bepaalde tijd verleend". -/
  geldigTot : Dag
  /-- 3:8 lid 1 onder h vermeldt de geldigheidsduur. Door 3:3 lid 6 is die er altijd. -/
  duurVermeld : gegevens.geldigTot = some geldigTot
  /-- Hoe vaak de vergunning al verlengd is. -/
  verlengingen : Nat
  /-- 3:3 lid 8: "De vergunning kan ten hoogste tweemaal worden verlengd." -/
  hoogstensTwee : verlengingen ≤ 2
  /-- Actuele dossierstatus op het toetsmoment, inclusief eventuele intrekking of schorsing. -/
  ongeschorstEnNietIngetrokken : Bool := true
  /-- Afgegeven door het in 3:2 bevoegde bestuursorgaan. -/
  bevoegdVerleend : Bool := true

/-- 3:11 lid 2. Het dossier levert de aanvraagdatum en de datum van het eventuele besluit. -/
def art3_11_lid2_verlengdeWerking (v : art3_3_Vergunning) (aanvraag besluit : Option Dag)
    (t : Dag) : Bool :=
  aanvraag.any (fun a => decide (a + weken 12 ≤ v.geldigTot)) &&
    !besluit.any (fun b => decide (b ≤ t))

/-- Dekt vergunning `v` de uitoefening van activiteit `a` door persoon `p` op dag `t`?
3:3 lid 6 en 7: de vergunning staat op naam van de exploitant en is niet overdraagbaar;
3:3 lid 6: voor bepaalde tijd. -/
def art3_3_Vergunning.dekt (v : art3_3_Vergunning) (p : Nat) (a : Activiteit)
    (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  v.gegevens.exploitant == p && (v.gegevens.activiteit == a && v.gegevens.adres == adres &&
    inrichting.all (fun locatie => v.gegevens.inrichting == some locatie)) &&
    decide (v.verleend ≤ t) &&
    (decide (t < v.geldigTot) || art3_11_lid2_verlengdeWerking v aanvraag besluit t) &&
    v.ongeschorstEnNietIngetrokken && v.bevoegdVerleend

/-- APV 3:3 lid 1: "Het is verboden een seksbedrijf uit te oefenen zonder vergunning van het
bevoegde bestuursorgaan." Persoon `p` oefent op dag `t` activiteit `a` uit; `vs` zijn alle
verleende vergunningen. -/
def art3_3_lid1_overtreding (vs : List art3_3_Vergunning) (p : Nat) (a : Activiteit)
    (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (verlengingsdossier : art3_3_Vergunning → Option Dag × Option Dag := fun _ => (none, none)) :
    Prop :=
  art3_2_seksbedrijf a ∧ vs.any (fun v =>
    let (aanvraag, besluit) := verlengingsdossier v
    v.dekt p a adres inrichting t aanvraag besluit) = false

instance (vs p a adres inrichting t dossier) :
    Decidable (art3_3_lid1_overtreding vs p a adres inrichting t dossier) := by
  unfold art3_3_lid1_overtreding; infer_instance

/-- APV 3:3 lid 7 ("niet overdraagbaar"): wie het bedrijf overneemt, valt niet onder de
vergunning van de vorige exploitant en overtreedt dus 3:3 lid 1. -/
theorem art3_3_lid7_overname_is_overtreding (vs : List art3_3_Vergunning) (p : Nat)
    (a : Activiteit) (adres : Nat) (inrichting : Option Nat) (t : Dag) (hs : art3_2_seksbedrijf a)
    (hp : ∀ v ∈ vs, v.gegevens.exploitant ≠ p) :
    art3_3_lid1_overtreding vs p a adres inrichting t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hv
  simp [art3_3_Vergunning.dekt, hp v hv]

/-- APV 3:3 lid 2: de zorgplicht bij verdeling van beschikbare vergunningen. -/
def art3_3_lid2_nageleefd (beschikbareVergunningen onpartijdig transparant : Bool) : Bool :=
  !beschikbareVergunningen || (onpartijdig && transparant)

/-- Verlenging van de beslistermijn (APV 3:3 lid 3): "met ten hoogste twaalf weken". -/
structure art3_3_Verlenging where
  dagen : Nat
  maximaal : dagen ≤ weken 12

def art3_3_geenVerlenging : art3_3_Verlenging := ⟨0, by decide⟩

/-- APV 3:3 lid 3: "Op een aanvraag om een vergunning wordt binnen twaalf weken beslist. Deze
termijn kan met ten hoogste twaalf weken worden verlengd." De uiterste beslisdatum. -/
def art3_3_lid3_uitersteBeslisdatum (ontvangen : Dag)
    (v : art3_3_Verlenging := art3_3_geenVerlenging) : Dag :=
  ontvangen + weken 12 + v.dagen

/-- APV 3:3 lid 3 en Awb 4:15: beslisdeadline met opschorting, voor zover
bereikt op de peildag. Een kalendercorrectie kan afzonderlijk worden toegepast. -/
def art3_3_lid3_uitersteBeslisdatumMetOpschorting (ontvangen : Dag) (v : art3_3_Verlenging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) : Option Dag :=
  Awb.art4_15_einddag ontvangen (art3_3_lid3_uitersteBeslisdatum ontvangen v - ontvangen)
    opschortingen peildag

/-- De beslistermijn zonder opschorting bedraagt ten hoogste 24 weken na ontvangst. -/
theorem art3_3_lid3_hoogstens_24_weken (d : Dag) (v : art3_3_Verlenging) :
    art3_3_lid3_uitersteBeslisdatum d v ≤ d + weken 24 := by
  have := v.maximaal
  simp only [art3_3_lid3_uitersteBeslisdatum, weken, Dag] at *
  omega

/-- De termijn is altijd minstens twaalf weken. -/
theorem art3_3_lid3_minstens_12_weken (d : Dag) (v : art3_3_Verlenging) :
    d + weken 12 ≤ art3_3_lid3_uitersteBeslisdatum d v := by
  exact Nat.le_add_right _ _

/-- Waarom 3:1 artikel 1:2 moet uitschakelen: 1:2 staat hoogstens 8 + 8 = 16 weken toe, 3:3
lid 3 tot 24 weken. Zonder 3:1 zouden de twee bepalingen botsen. -/
theorem art3_3_lid3_ruimer_dan_1_2 (d : Dag) :
    ∃ v : art3_3_Verlenging, art3_3_lid3_uitersteBeslisdatum d v > d + weken 16 :=
  ⟨⟨weken 12, Nat.le_refl _⟩, by simp only [art3_3_lid3_uitersteBeslisdatum, weken, Dag]; omega⟩

/-- Gevolg van niet tijdig beslissen. -/
inductive Termijnoverschrijding where
  /-- Awb § 4.1.3.3: de vergunning is van rechtswege verleend (positieve fictieve beschikking). -/
  | vergunningVanRechtswege
  /-- De termijnoverschrijding zelf verleent geen vergunning. -/
  | geenVergunning
  deriving DecidableEq, Repr

/-- APV 3:3 lid 4: § 4.1.3.3 Awb is uitgesloten voor de vergunning. -/
def art3_3_lid4_lexSilentioPositivo : Bool := false

/-- APV 3:3 lid 4 en Awb 4:20b: ook na het verstrijken van de termijn ontstaat
geen vergunning van rechtswege. -/
def art3_3_lid4_gevolg : Termijnoverschrijding :=
  if art3_3_lid4_lexSilentioPositivo then .vergunningVanRechtswege else .geenVergunning

theorem art3_3_lid4_geen_vergunning_van_rechtswege :
    art3_3_lid4_gevolg ≠ .vergunningVanRechtswege := by decide

theorem art3_3_lid4_geen_fictieve_beschikking (uiterste nu : Dag) (bekendgemaakt : Option Dag) :
    Awb.art4_20b_beschikking art3_3_lid4_lexSilentioPositivo uiterste nu bekendgemaakt = none :=
  rfl

/-- APV 3:3 lid 8 (en 3:11): verlengen tot `nieuwTot`, alleen als er nog geen twee
verlengingen zijn geweest. -/
def art3_3_lid8_verleng (v : art3_3_Vergunning) (nieuwTot : Dag) : Option art3_3_Vergunning :=
  if h : v.verlengingen < 2 ∧ v.geldigTot < nieuwTot then
    some { v with
           gegevens := { v.gegevens with geldigTot := some nieuwTot }
           geldigTot := nieuwTot
           duurVermeld := rfl
           verlengingen := v.verlengingen + 1
           hoogstensTwee := by omega }
  else none

/-- Elke verlenging telt één op. -/
theorem art3_3_lid8_teller (v w : art3_3_Vergunning) (d : Dag)
    (h : art3_3_lid8_verleng v d = some w) : w.verlengingen = v.verlengingen + 1 := by
  unfold art3_3_lid8_verleng at h
  split at h
  · cases h; rfl
  · cases h

/-- Na twee verlengingen kan het niet meer. -/
theorem art3_3_lid8_niet_na_twee (v : art3_3_Vergunning) (d : Dag) (h : v.verlengingen = 2) :
    art3_3_lid8_verleng v d = none := by
  unfold art3_3_lid8_verleng
  simp [h]

/-- APV 3:3 lid 8: drie keer achter elkaar verlengen lukt nooit, hoe vaak de vergunning ook al
verlengd was. Een vergunning loopt dus over hoogstens drie perioden. -/
theorem art3_3_lid8_nooit_drie_keer (v : art3_3_Vergunning) (d₁ d₂ d₃ : Dag) :
    ((art3_3_lid8_verleng v d₁).bind (art3_3_lid8_verleng · d₂)).bind
      (art3_3_lid8_verleng · d₃) = none := by
  cases h₁ : art3_3_lid8_verleng v d₁ with
  | none => rfl
  | some w₁ =>
    cases h₂ : art3_3_lid8_verleng w₁ d₂ with
    | none => simp [h₂]
    | some w₂ =>
      have e₁ := art3_3_lid8_teller _ _ _ h₁
      have e₂ := art3_3_lid8_teller _ _ _ h₂
      have := w₂.hoogstensTwee
      simp only [Option.bind, h₂]
      exact art3_3_lid8_niet_na_twee w₂ d₃ (by omega)

/-- 3:8 lid 1 onder h zegt "indien van toepassing, de geldigheidsduur", maar door 3:3 lid 6
(bepaalde tijd) is die altijd van toepassing. -/
theorem art3_8_lid1_h_altijd_van_toepassing (v : art3_3_Vergunning) :
    v.gegevens.geldigTot.isSome := by
  rw [v.duurVermeld]; rfl

/-! ## APV 3:4 Concentratie seksinrichtingen -/

/-- APV 3:4: "Het college kan delen van de gemeente aanwijzen waarbinnen voor het vestigen van
seksinrichtingen een vergunning wordt verleend." -/
structure art3_4_Aanwijzing where
  /-- Ligt een adres binnen de aangewezen delen? -/
  binnen : Nat → Bool

/-- APV 3:4: het **college** wijst aan (niet het "bevoegd bestuursorgaan" uit 3:2). -/
def art3_4_bevoegd : Bestuursorgaan := .college

/-- APV 3:4: een aanwijzing beperkt de locaties waarvoor een vestigingsvergunning kan worden
verleend. Bij een activiteit zonder vestiging van een seksinrichting geldt de beperking niet. -/
def art3_4_vestigingToegestaan (aanwijzing : Option art3_4_Aanwijzing)
    (inrichtingsadres : Option Nat) : Bool :=
  inrichtingsadres.all (fun adres => aanwijzing.all (fun gebied => gebied.binnen adres))

/-! ## APV 3:5 Maximum aantal vergunningen -/

/-- APV 3:5 lid 1 en 2: de maxima. `none`: niet vastgesteld. Lid 1 en 2 zeggen "stelt … een
maximum" (verplicht), maar 3:7 lid 1 onder j zegt "er een maximum … is vastgesteld" (alsof het
kan ontbreken). We laten beide toe. -/
structure art3_5_Maxima where
  /-- lid 1: seksinrichtingen van seksbedrijven, niet zijnde raamprostitutiebedrijven -/
  inrichtingen : Option Nat
  /-- lid 2: prostitutiebedrijven -/
  prostitutiebedrijven : Option Nat
  deriving DecidableEq, Repr

/-- APV 3:5 leden 1 en 2 verplichten het vaststellen van beide maxima. -/
def art3_5_maximaVastgesteld (m : art3_5_Maxima) : Bool :=
  m.inrichtingen.isSome && m.prostitutiebedrijven.isSome

/-- Hoeveel vergunningen er al zijn, per maximum. -/
structure art3_5_Stand where
  inrichtingen : Nat
  prostitutiebedrijven : Nat
  deriving DecidableEq, Repr

/-- Onder welk maximum een aanvraag valt. -/
structure art3_5_Soort where
  heeftInrichting : Bool
  prostitutie : Bool
  deriving DecidableEq, Repr

/-- APV 3:5 (en 3:7 lid 1 onder j): is een voor deze soort geldend maximum al bereikt?
Interpretatie: "bereikt" = het aantal is gelijk aan of groter dan het maximum. -/
def art3_5_maximumBereikt (m : art3_5_Maxima) (s : art3_5_Stand) (k : art3_5_Soort) : Bool :=
  (k.heeftInrichting && m.inrichtingen.any (fun n => decide (n ≤ s.inrichtingen))) ||
  (k.prostitutie && m.prostitutiebedrijven.any (fun n => decide (n ≤ s.prostitutiebedrijven)))

/-- Een vergunning verlenen telt mee in de stand, maar alleen als het maximum niet bereikt is
(3:7 lid 1 onder j). -/
def art3_5_verleen (m : art3_5_Maxima) (s : art3_5_Stand) (k : art3_5_Soort) :
    Option art3_5_Stand :=
  if art3_5_maximumBereikt m s k then none
  else some ⟨s.inrichtingen + (if k.heeftInrichting then 1 else 0),
             s.prostitutiebedrijven + (if k.prostitutie then 1 else 0)⟩

/-- **Invariant** van 3:5 lid 1 met 3:7 lid 1 onder j: als het aantal seksinrichtingen binnen
het maximum ligt, blijft dat zo na elke verlening. -/
theorem art3_5_lid1_maximum_blijft (m : art3_5_Maxima) (s s' : art3_5_Stand) (k : art3_5_Soort)
    (n : Nat) (hm : m.inrichtingen = some n) (hs : s.inrichtingen ≤ n)
    (h : art3_5_verleen m s k = some s') : s'.inrichtingen ≤ n := by
  unfold art3_5_verleen at h
  split at h
  · cases h
  · rename_i hb
    cases h
    obtain ⟨i, p⟩ := k
    cases i <;> simp_all [art3_5_maximumBereikt] <;> omega

/-- Idem voor het maximum aan prostitutiebedrijven (3:5 lid 2). -/
theorem art3_5_lid2_maximum_blijft (m : art3_5_Maxima) (s s' : art3_5_Stand) (k : art3_5_Soort)
    (n : Nat) (hm : m.prostitutiebedrijven = some n) (hs : s.prostitutiebedrijven ≤ n)
    (h : art3_5_verleen m s k = some s') : s'.prostitutiebedrijven ≤ n := by
  unfold art3_5_verleen at h
  split at h
  · cases h
  · rename_i hb
    cases h
    obtain ⟨i, p⟩ := k
    cases p <;> simp_all [art3_5_maximumBereikt] <;> omega

/-- APV 3:5 lid 3: "Voor het uitoefenen van een raamprostitutiebedrijf wordt geen vergunning
verleend." -/
def art3_5_lid3_verleenbaar (a : Activiteit) : Bool := !a.raam

/-- Gevolg van 3:3 lid 1 en 3:5 lid 3: raamprostitutie kan nooit rechtmatig worden
uitgeoefend. Als alle verleende vergunningen aan lid 3 voldoen, is elke uitoefening van een
raamprostitutiebedrijf een overtreding van 3:3 lid 1. (3:18 onder a verbiedt de prostituee het
daarbij horende gedrag ook nog zelf.) -/
theorem art3_5_raamprostitutie_altijd_overtreding (vs : List art3_3_Vergunning) (p : Nat)
    (a : Activiteit) (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (hs : art3_2_seksbedrijf a) (hr : a.raam = true)
    (hv : ∀ v ∈ vs, art3_5_lid3_verleenbaar v.gegevens.activiteit = true) :
    art3_3_lid1_overtreding vs p a adres inrichting t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hmem hd
  have h1 := hv v hmem
  simp only [art3_3_Vergunning.dekt, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨⟨_, ⟨⟨ha, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩ := hd
  simp [art3_5_lid3_verleenbaar, ha, hr] at h1

/-! ## APV 3:6 Aanvraag -/

/-- De gegevens en bescheiden van APV 3:6 lid 2, onder a t/m l. -/
inductive art3_6_Gegeven where
  | a  -- persoonsgegevens exploitant
  | b  -- KvK-nummer
  | c  -- weigering/intrekking in de vijf jaar ervoor
  | d  -- adres seksbedrijf
  | e  -- adres seksinrichting
  | f  -- vast telefoonnummer voor advertenties
  | g  -- geldig identiteitsbewijs
  | h  -- indien van toepassing, verblijfstitel
  | i  -- verklaring betalingsgedrag Belastingdienst
  | j  -- bewijs gebruiksrecht ruimtes
  | k  -- indien van toepassing, situatieschets
  | l  -- indien van toepassing, plattegrond
  deriving DecidableEq, Repr

def art3_6_Gegeven.alle : List art3_6_Gegeven := [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l]

/-- APV 3:6 lid 2: welke gegevens nodig zijn. "Indien van toepassing" (h, k, l) lezen we als: er
is een seksinrichting (k, l) of de persoon heeft een verblijfstitel nodig (h). Onder e staat
geen "indien van toepassing", maar een escortbedrijf heeft geen inrichting; we lezen e daarom
ook als "indien er een inrichting is" (interpretatiekeuze). -/
def art3_6_lid2_vereist (heeftInrichting verblijfstitelNodig : Bool) : art3_6_Gegeven → Bool
  | .e | .k | .l => heeftInrichting
  | .h => verblijfstitelNodig
  | _ => true

/-- APV 3:6 lid 3: "Als er een beheerder is aangesteld, is het tweede lid, onder a, b, c, g en h,
van overeenkomstige toepassing op de beheerder." -/
def art3_6_lid3_beheerder : List art3_6_Gegeven := [.a, .b, .c, .g, .h]

/-- Een aanvraag om een vergunning (APV 3:6). -/
structure art3_6_Aanvraag where
  /-- lid 1: op het vastgestelde formulier -/
  opFormulier : Bool
  /-- lid 2 aanhef: voor welke activiteit -/
  activiteitVermeld : Bool
  heeftInrichting : Bool
  verblijfstitelNodig : Bool
  /-- Wat over de exploitant (en het bedrijf) is overgelegd. -/
  overgelegd : art3_6_Gegeven → Bool
  /-- lid 3: is er een beheerder, en wat is over hem overgelegd? -/
  beheerder : Bool := false
  beheerderVerblijfstitelNodig : Bool := false
  overgelegdBeheerder : art3_6_Gegeven → Bool := fun _ => false
  /-- lid 4: aanvullend verlangde gegevens zijn geleverd (open norm). -/
  aanvullendGeleverd : Bool := true
  /-- 3:15 lid 3: bij een prostitutiebedrijf het bedrijfsplan. -/
  prostitutie : Bool := false
  bedrijfsplanOvergelegd : Bool := false

/-- Is de aanvraag volledig volgens 3:6 (en 3:15 lid 3)? -/
def art3_6_gegevensVolledig (r : art3_6_Aanvraag) : Bool :=
  r.opFormulier && r.activiteitVermeld && r.aanvullendGeleverd &&
  art3_6_Gegeven.alle.all (fun gegeven =>
    !art3_6_lid2_vereist r.heeftInrichting r.verblijfstitelNodig gegeven || r.overgelegd gegeven) &&
  (!r.beheerder || art3_6_lid3_beheerder.all (fun gegeven =>
      !art3_6_lid2_vereist r.heeftInrichting r.beheerderVerblijfstitelNodig gegeven
      || r.overgelegdBeheerder gegeven))

def art3_6_volledig (r : art3_6_Aanvraag) : Bool :=
  art3_6_gegevensVolledig r && art3_15_lid3_nageleefd r.prostitutie r.bedrijfsplanOvergelegd

/-- De onderdelen die lid 3 op de beheerder toepast, zijn allemaal onderdelen van lid 2 die
geen seksinrichting veronderstellen. -/
theorem art3_6_lid3_los_van_inrichting :
    ∀ gegeven ∈ art3_6_lid3_beheerder, ∀ v,
      art3_6_lid2_vereist false v gegeven = art3_6_lid2_vereist true v gegeven := by
  decide

/-- Voorbeeld: een escortbedrijf (geen inrichting, geen verblijfstitel nodig) hoeft geen
inrichtingsadres, situatieschets of plattegrond over te leggen, maar wel een bedrijfsplan. -/
def voorbeeldEscortAanvraag : art3_6_Aanvraag where
  opFormulier := true
  activiteitVermeld := true
  heeftInrichting := false
  verblijfstitelNodig := false
  overgelegd := fun gegeven => !(gegeven == .e || gegeven == .h || gegeven == .k || gegeven == .l)
  prostitutie := true
  bedrijfsplanOvergelegd := true

example : art3_6_volledig voorbeeldEscortAanvraag = true := by decide
example : art3_6_volledig { voorbeeldEscortAanvraag with bedrijfsplanOvergelegd := false } = false := by
  decide
example : art3_6_volledig { voorbeeldEscortAanvraag with heeftInrichting := true } = false := by
  decide

/-! ## APV 3:9 Intrekkingsgronden (onderdelen; nodig voor 3:7 lid 5 en 3:8a) -/

/-- De onderdelen van 3:9 lid 1 (a t/m g). -/
inductive art3_9_lid1_Onderdeel where
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

/-- De onderdelen van 3:9 lid 2 (a t/m i). Er is **geen** onderdeel j (zie 3:8a lid 1). -/
inductive art3_9_lid2_Onderdeel where
  | a | b | c | d | e | f | g | h | i
  deriving DecidableEq, Repr

/-- Op welke grond een vergunning eerder is ingetrokken. -/
inductive art3_9_Grond where
  | lid1 (o : art3_9_lid1_Onderdeel)
  | lid2 (o : art3_9_lid2_Onderdeel)
  /-- Artikel 3 van de Wet Bibob (genoemd in 3:7 lid 5 onder a). -/
  | bibob
  deriving DecidableEq, Repr

/-! ## APV 3:7 Weigeringsgronden -/

/-- Een strafrechtelijke afdoening (voor 3:7 lid 1 onder h en i, en lid 2). Bedragen in euro,
straffen in maanden. -/
inductive Afdoening where
  /-- onvoorwaardelijke vrijheidsstraf -/
  | vrijheidsstraf (maanden : Nat)
  /-- lid 2 a: bevel tot tenuitvoerlegging van een voorwaardelijke vrijheidsstraf -/
  | tenuitvoerlegging (maanden : Nat)
  /-- lid 2 b: vrijwillige betaling (transactie, art. 74 Sr / art. 76 AWR) -/
  | transactie (euro : Nat)
  /-- onvoorwaardelijke geldboete -/
  | geldboete (euro : Nat)
  /-- taakstraf (ook een hoofdstraf van art. 9 lid 1 onder a Sr) -/
  | taakstraf
  deriving DecidableEq, Repr

/-- Een veroordeling of daarmee gelijkgestelde afdoening. -/
structure Veroordeling where
  /-- Datum van de uitspraak (interpretatie: niet de datum waarop zij onherroepelijk werd). -/
  datum : Dag
  onherroepelijk : Bool
  /-- wegens een misdrijf (lid 1 onder h) -/
  misdrijf : Bool
  /-- (mede) wegens Alcoholwet, Opiumwet, Vreemdelingenwet 2000, Wet arbeid vreemdelingen of
  hoofdstuk 3 APV (lid 1 onder i) -/
  bijzondereWet : Bool
  afdoening : Afdoening
  /-- Dagen onvoorwaardelijke detentie binnen de periode van deze afdoening tot de peildatum. -/
  detentieDagen : Nat := 0
  deriving DecidableEq, Repr

/-- Een exploitant of beheerder, met de feiten die 3:7 lid 1 onder a t/m d, h en i gebruikt. -/
structure Persoon where
  leeftijd : Nat
  onderCuratele : Bool := false
  /-- ontzet uit het ouderlijk gezag of de voogdij -/
  ontzet : Bool := false
  /-- onherroepelijk veroordeeld voor een gewelds- of zedendelict of mensenhandel (zonder
  termijn!) -/
  veroordeeldGeweldZeden : Bool := false
  /-- "in enig ander opzicht van slecht levensgedrag" (open norm, oordeel bestuursorgaan) -/
  slechtLevensgedrag : Bool := false
  veroordelingen : List Veroordeling := []
  deriving DecidableEq, Repr

/-- APV 3:7 lid 1 onder h/i met lid 3 en 4: de veroordeling is "minder dan vijf jaar geleden"
vóór de peildatum, waarbij de tijd in detentie niet meetelt (lid 4). -/
def art3_7_binnenVijfJaar (peildatum detentie : Dag) (v : Veroordeling) : Bool :=
  decide (v.datum < peildatum) && decide (peildatum < v.datum + vijfJaar + detentie)

/-- APV 3:7 lid 3: "De periode van vijf jaar … wordt bij de intrekking van een vergunning
teruggerekend vanaf de datum van de intrekking". Anders: de dag van de aanvraag (lid 1 h, i). -/
def art3_7_lid3_peildatum (aanvraag : Dag) (intrekking : Option Dag) : Dag :=
  intrekking.getD aanvraag

/-- APV 3:7 lid 1 onder h met lid 2: telt de afdoening als "onvoorwaardelijke vrijheidsstraf
van meer dan zes maanden" (of daarmee gelijkgesteld)? -/
def art3_7_lid1_h_zwaar : Afdoening → Bool
  | .vrijheidsstraf m => decide (6 < m)
  | .tenuitvoerlegging m => decide (6 < m)       -- lid 2 a: "zodanige voorwaardelijke straf"
  | .transactie e => decide (375 ≤ e)            -- lid 2 b: "tenzij … minder dan € 375"
  | _ => false

/-- APV 3:7 lid 1 onder i, **bedoelde** lezing: "onvoorwaardelijke geldboete van € 500 [of] meer
of … een andere hoofdstraf" = geldboete van ten minste € 500, of een vrijheids- of taakstraf. -/
def art3_7_lid1_i_telt : Afdoening → Bool
  | .geldboete e => decide (500 ≤ e)
  | .vrijheidsstraf _ => true
  | .taakstraf => true
  | _ => false

/-- APV 3:7 lid 1 onder i, **letterlijke** lezing: art. 9 lid 1 onder a Sr noemt als
hoofdstraffen gevangenisstraf, hechtenis, taakstraf **en geldboete**. Een kleine geldboete is
dus ook "een andere hoofdstraf als bedoeld in artikel 9, eerste lid, onder a". -/
def art3_7_lid1_i_teltLetterlijk : Afdoening → Bool
  | .geldboete _ => true
  | .vrijheidsstraf _ => true
  | .taakstraf => true
  | _ => false

/-- In de letterlijke lezing doet de grens van € 500 niets: elke geldboete telt. -/
theorem art3_7_lid1_i_letterlijk_drempel_zinloos (e : Nat) :
    art3_7_lid1_i_teltLetterlijk (.geldboete e) = true := rfl

/-- De twee lezingen verschillen: een boete van € 100 telt alleen letterlijk mee. -/
theorem art3_7_lid1_i_lezingen_verschillen :
    art3_7_lid1_i_telt (.geldboete 100) = false ∧
    art3_7_lid1_i_teltLetterlijk (.geldboete 100) = true := by decide

/-- APV 3:7 lid 1 onder h: "minder dan vijf jaar geleden voor de dag dat de vergunning wordt
aangevraagd, wegens een misdrijf onherroepelijk is veroordeeld tot een onvoorwaardelijke
vrijheidsstraf van meer dan zes maanden" (met lid 2, 3 en 4). -/
def art3_7_lid1_h (peildatum : Dag) (p : Persoon) : Bool :=
  p.veroordelingen.any fun v =>
    v.onherroepelijk && v.misdrijf && art3_7_lid1_h_zwaar v.afdoening &&
      art3_7_binnenVijfJaar peildatum v.detentieDagen v

/-- APV 3:7 lid 1 onder i: "bij meer dan één rechterlijke uitspraak of strafbeschikking
onherroepelijk veroordeeld …" (bedoelde lezing van het bedrag). -/
def art3_7_lid1_i (peildatum : Dag) (p : Persoon) : Bool :=
  decide (2 ≤ (p.veroordelingen.filter fun v =>
    v.onherroepelijk && v.bijzondereWet && art3_7_lid1_i_telt v.afdoening &&
      art3_7_binnenVijfJaar peildatum v.detentieDagen v).length)

/-- Een (beoogde) medewerker, voor 3:7 lid 1 onder g. -/
structure Medewerker where
  leeftijd : Nat
  prostituee : Bool
  slachtofferMensenhandel : Bool := false
  strijdVreemdelingenwet : Bool := false
  deriving DecidableEq, Repr

/-- APV 3:7 lid 1 onder g: is er bij deze medewerker een bezwaar? "als het prostituees betreft,
nog niet de leeftijd van 21 jaar …, als het overige personen betreft, nog niet de leeftijd van
18 jaar …, slachtoffer zijn van mensenhandel of verblijven of werken in strijd met … de
Vreemdelingenwet 2000". -/
def art3_7_lid1_g_bezwaar (m : Medewerker) : Bool :=
  (m.prostituee && decide (m.leeftijd < 21)) || (!m.prostituee && decide (m.leeftijd < 18)) ||
    m.slachtofferMensenhandel || m.strijdVreemdelingenwet

/-- De open normen van 3:7 (oordeel van het bevoegd bestuursorgaan). -/
structure art3_7_Oordeel where
  /-- lid 1 e: de feitelijke toestand zal niet met de aanvraag overeenstemmen -/
  feitelijkeToestandAfwijkend : Bool := false
  /-- lid 1 f: de aanvrager zal in strijd met beperkingen of voorschriften handelen -/
  zalVoorschriftenOvertreden : Bool := false
  /-- lid 1 k: strijd met het omgevingsplan of een bekendgemaakte ontwerpwijziging -/
  strijdOmgevingsplan : Bool := false
  /-- lid 5 c: eerder ingetrokken of zonder vergunning gebruikte seksinrichting -/
  besmetteInrichting : Bool := false
  /-- lid 5 d: nadelige invloed op openbare orde, woon- en leefomgeving, veiligheid of
  gezondheid -/
  nadeligeInvloed : Bool := false
  /-- lid 5 f: onvoldoende aannemelijk dat 3:17 nageleefd wordt -/
  naleving3_17Onaannemelijk : Bool := false
  deriving DecidableEq, Repr

/-- Een eerdere intrekking (voor 3:7 lid 5 onder a). -/
structure art3_7_Intrekking where
  datum : Dag
  grond : art3_9_Grond
  deriving DecidableEq, Repr

/-- Alles wat het bestuursorgaan bij een aanvraag (of bij intrekking, 3:9 lid 1 onder e) moet
weten om 3:7 toe te passen. -/
structure art3_7_Situatie where
  exploitant : Persoon
  beheerder : Option Persoon := none
  /-- dag van de aanvraag, of van de intrekking (lid 3) -/
  peildatum : Dag
  /-- personen over wie aanwijzingen bestaan dat zij er (gaan) werken (lid 1 g) -/
  medewerkers : List Medewerker := []
  maxima : art3_5_Maxima := ⟨none, none⟩
  stand : art3_5_Stand := ⟨0, 0⟩
  soort : art3_5_Soort
  /-- De actuele aanvraag na geboden gelegenheid om binnen de gestelde termijn aan te vullen. -/
  aanvraagNaAanvulgelegenheid : Option art3_6_Aanvraag := none
  bedrijfsplan : Option art3_15_Bedrijfsplan := none
  oordeel : art3_7_Oordeel := {}
  eerdereIntrekkingen : List art3_7_Intrekking := []

/-- De onderdelen van 3:7 lid 1 (a t/m k). -/
inductive art3_7_lid1_Onderdeel where
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq, Repr

def art3_7_lid1_Onderdeel.alle : List art3_7_lid1_Onderdeel :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k]

/-- De personen voor wie lid 1 onder a t/m d, h en i gelden: "de exploitant of de beheerder". -/
def art3_7_Situatie.personen (s : art3_7_Situatie) : List Persoon :=
  s.exploitant :: s.beheerder.toList

/-- APV 3:7 lid 1: geldt onderdeel `o`? ("Een vergunning wordt geweigerd als: …") -/
def art3_7_lid1_geldt (s : art3_7_Situatie) : art3_7_lid1_Onderdeel → Bool
  | .a => s.personen.any (·.onderCuratele)
  | .b => s.personen.any (·.ontzet)
  | .c => s.personen.any (fun p => p.veroordeeldGeweldZeden || p.slechtLevensgedrag)
  | .d => s.personen.any (fun p => decide (p.leeftijd < 21))
  | .e => s.oordeel.feitelijkeToestandAfwijkend
  | .f => s.oordeel.zalVoorschriftenOvertreden
  | .g => s.medewerkers.any art3_7_lid1_g_bezwaar
  | .h => s.personen.any (art3_7_lid1_h s.peildatum)
  | .i => s.personen.any (art3_7_lid1_i s.peildatum)
  | .j => art3_5_maximumBereikt s.maxima s.stand s.soort
  | .k => s.oordeel.strijdOmgevingsplan

/-- APV 3:7 lid 1: de vergunning **moet** geweigerd worden. -/
def art3_7_lid1_weigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid1_Onderdeel.alle.any (art3_7_lid1_geldt s)

/-- De onderdelen van 3:7 lid 5 (a t/m f). -/
inductive art3_7_lid5_Onderdeel where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def art3_7_lid5_Onderdeel.alle : List art3_7_lid5_Onderdeel := [.a, .b, .c, .d, .e, .f]

/-- APV 3:7 lid 5 onder a: welke eerdere intrekkingen tellen? "op grond van artikel 3:9, eerste
lid, aanhef en onder a tot en met f, of tweede lid, aanhef onder a tot en met g, of … artikel 3
van de Wet Bibob". -/
def art3_7_lid5_a_relevant : art3_9_Grond → Bool
  | .lid1 o => o != .g
  | .lid2 o => o != .h && o != .i
  | .bibob => true

/-- APV 3:7 lid 5: geldt onderdeel `o`? ("Een vergunning kan in ieder geval worden geweigerd") -/
def art3_7_lid5_geldt (s : art3_7_Situatie) : art3_7_lid5_Onderdeel → Bool
  | .a => s.eerdereIntrekkingen.any fun i =>
      art3_7_lid5_a_relevant i.grond && decide (i.datum ≤ s.peildatum) &&
        decide (s.peildatum < i.datum + vijfJaar)
  | .b => s.aanvraagNaAanvulgelegenheid.any (fun aanvraag => !art3_6_gegevensVolledig aanvraag)
  | .c => s.oordeel.besmetteInrichting
  | .d => s.oordeel.nadeligeInvloed
  | .e => s.soort.prostitutie && !art3_15_planVoldoet s.bedrijfsplan
  | .f => s.oordeel.naleving3_17Onaannemelijk

/-- APV 3:7 lid 5: de vergunning **mag** geweigerd worden (de lijst is niet uitputtend: "in
ieder geval"). -/
def art3_7_lid5_magWeigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid5_Onderdeel.alle.any (art3_7_lid5_geldt s)

/-- Een schone situatie: exploitant van 30, niets aan de hand. -/
def basisSituatie : art3_7_Situatie where
  exploitant := { leeftijd := 30 }
  peildatum := 10000
  soort := ⟨true, false⟩

example : art3_7_lid1_weigeren basisSituatie = false := by decide
example : art3_7_lid5_magWeigeren basisSituatie = false := by decide

/-- APV 3:7 lid 1 onder d: een exploitant **of beheerder** jonger dan 21 → verplicht weigeren. -/
theorem art3_7_lid1_d_te_jong (s : art3_7_Situatie) (p : Persoon) (hp : p ∈ s.personen)
    (h : p.leeftijd < 21) : art3_7_lid1_weigeren s = true := by
  simp only [art3_7_lid1_weigeren, List.any_eq_true]
  refine ⟨.d, by decide, ?_⟩
  simp only [art3_7_lid1_geldt, List.any_eq_true, decide_eq_true_eq]
  exact ⟨p, hp, h⟩

/-- Voorbeeld lid 1 onder d: een beheerder van 20 is te jong, van 21 niet. -/
example : art3_7_lid1_weigeren { basisSituatie with beheerder := some { leeftijd := 20 } } = true := by
  decide
example : art3_7_lid1_weigeren { basisSituatie with beheerder := some { leeftijd := 21 } } = false := by
  decide

/-- APV 3:7 lid 4: tijd in detentie verlengt de periode; wat binnen vijf jaar valt, blijft
binnen vijf jaar als er meer detentie meetelt. -/
theorem art3_7_lid4_detentie_verlengt (peil d e : Dag) (v : Veroordeling)
    (h : art3_7_binnenVijfJaar peil d v = true) : art3_7_binnenVijfJaar peil (d + e) v = true := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_true, decide_eq_true_eq, Dag] at *
  omega

/-- APV 3:7 lid 1 onder h/i: een veroordeling telt na vijf jaar (plus detentie) niet meer. -/
theorem art3_7_lid1_vijf_jaar_voorbij (peil d : Dag) (v : Veroordeling)
    (h : v.datum + vijfJaar + d ≤ peil) : art3_7_binnenVijfJaar peil d v = false := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_lt.mpr h)

/-- Een afdoening op of na de peildatum telt niet mee voor 3:7 lid 1 onder h en i. -/
theorem art3_7_lid1_niet_vooruit (peil d : Dag) (v : Veroordeling) (h : peil ≤ v.datum) :
    art3_7_binnenVijfJaar peil d v = false := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inl (Nat.not_lt.mpr h)

/-- APV 3:7 lid 1 onder i: "meer dan één" uitspraak is nodig. Met maar één veroordeling geldt
onder i nooit. -/
theorem art3_7_lid1_i_een_uitspraak_niet_genoeg (peil : Dag) (p : Persoon)
    (h : p.veroordelingen.length ≤ 1) : art3_7_lid1_i peil p = false := by
  simp only [art3_7_lid1_i, decide_eq_false_iff_not]
  have := List.length_filter_le (fun v => v.onherroepelijk && v.bijzondereWet &&
    art3_7_lid1_i_telt v.afdoening && art3_7_binnenVijfJaar peil v.detentieDagen v)
    p.veroordelingen
  omega

/-- Rekenvoorbeeld lid 1 onder h met lid 4: veroordeling tot 12 maanden op dag 1000, aanvraag op
dag 1000 + vijfJaar + 100. Zonder detentie is het te lang geleden, maar met 200 dagen detentie
telt de veroordeling nog. -/
def voorbeeldVeroordeling : Veroordeling :=
  ⟨1000, true, true, false, .vrijheidsstraf 12, 0⟩

example : art3_7_lid1_h (1000 + vijfJaar + 100)
    { leeftijd := 40, veroordelingen := [voorbeeldVeroordeling] } = false := by decide
example : art3_7_lid1_h (1000 + vijfJaar + 100)
    { leeftijd := 40
      veroordelingen := [{ voorbeeldVeroordeling with detentieDagen := 200 }] } = true := by decide

/-- APV 3:7 lid 2 onder b: een transactie van € 375 wordt gelijkgesteld met een
**vrijheidsstraf van meer dan zes maanden**; een geldboete van € 10.000 (zonder lid 2) niet.
Zie de bevinding: de gelijkstelling past beter bij onder i dan bij onder h. -/
theorem art3_7_lid2_b_transactie_zwaarder_dan_boete :
    art3_7_lid1_h_zwaar (.transactie 375) = true ∧
    art3_7_lid1_h_zwaar (.geldboete 10000) = false := by decide

/-- APV 3:7 lid 1 onder j hangt alleen af van het maximum van 3:5: is het voor de soort bereikt,
dan moet geweigerd worden. -/
theorem art3_7_lid1_j_maximum (s : art3_7_Situatie)
    (h : art3_5_maximumBereikt s.maxima s.stand s.soort = true) :
    art3_7_lid1_weigeren s = true := by
  simp only [art3_7_lid1_weigeren, List.any_eq_true]
  exact ⟨.j, by decide, h⟩

/-- APV 3:7 lid 5 onder a: ook een intrekking **op eigen verzoek** (3:9 lid 1 onder f) geeft
vijf jaar lang een weigeringsgrond. Wie zijn vergunning vrijwillig inlevert, kan dus vijf jaar
geweigerd worden. -/
theorem art3_7_lid5_a_ook_na_eigen_verzoek (s : art3_7_Situatie) (d : Dag)
    (h1 : d ≤ s.peildatum) (h2 : s.peildatum < d + vijfJaar)
    (hi : ⟨d, .lid1 .f⟩ ∈ s.eerdereIntrekkingen) : art3_7_lid5_magWeigeren s = true := by
  simp only [art3_7_lid5_magWeigeren, List.any_eq_true]
  refine ⟨.a, by decide, ?_⟩
  simp only [art3_7_lid5_geldt, List.any_eq_true]
  exact ⟨_, hi, by simp [art3_7_lid5_a_relevant, h1, h2]⟩

/-- Na vijf jaar telt een eerdere intrekking niet meer (3:7 lid 5 onder a). -/
example : art3_7_lid5_magWeigeren { basisSituatie with
    eerdereIntrekkingen := [⟨10000 - vijfJaar, .lid1 .a⟩] } = false := by decide
example : art3_7_lid5_magWeigeren { basisSituatie with
    eerdereIntrekkingen := [⟨10000 - vijfJaar + 1, .lid1 .a⟩] } = true := by decide

/-! ## APV 3:8 Eisen met betrekking tot de vergunning -/

/-- APV 3:8 lid 2: de vergunning (of een afschrift) is zichtbaar aanwezig in de seksinrichting
**en** aan de buitenzijde is zichtbaar dat er een vergunning is. Alleen van belang als de
vergunning mede voor een seksinrichting is verleend. -/
def art3_8_lid2_nageleefd (v : art3_3_Vergunning) (afschriftBinnen zichtbaarBuiten : Bool) : Bool :=
  v.gegevens.inrichting.isNone || (afschriftBinnen && zichtbaarBuiten)

/-- APV 3:13 a en b gebruiken het telefoon- en vergunningnummer uit 3:8 lid 1. Een advertentie
voor een onvergund seksbedrijf mist de wettelijk vereiste vermelding onder a. -/
def art3_13_overtreding (ad : art3_13_Advertentie) (a : Activiteit)
    (vergunningsgegevens : Option art3_8_Gegevens) : Bool :=
  decide (art3_2_seksbedrijf a) &&
    (vergunningsgegevens.isNone ||
      vergunningsgegevens.any (fun v =>
        art3_13_a_overtreding ad v.telefoon v.nummer || art3_13_b_overtreding ad v.telefoon) ||
      art3_13_c_overtreding ad a)

/-! ## APV 3:8a Sluiten van een seksinrichting -/

inductive Sluitingsbereik where
  | voorPubliek | algeheel
  deriving DecidableEq, Repr

/-- Een sluitingsbevel (APV 3:8a). -/
structure art3_8a_Sluiting where
  bereik : Sluitingsbereik
  /-- lid 2: "De sluiting treedt in werking op het moment dat bedoeld afschrift is
  aangebracht." De tijdstippen gebruiken doorlopende minuten. -/
  aangebracht : Nat
  /-- Einde: tijdelijke sluiting (lid 1) of opheffing (lid 6). `none`: onbepaalde tijd. -/
  tot : Option Nat := none
  deriving DecidableEq, Repr

/-- APV 3:8a lid 1: gronden voor sluiting: "als het seksbedrijf wordt geëxploiteerd zonder
geldige vergunning dan wel een van de in artikel 3:9, tweede lid onder f, h en j genoemde
situaties zich voor doet". Onder **j bestaat niet** (zie `art3_verwijzingen_kapot`); we nemen
alleen f en h op. -/
def art3_8a_lid1_grond (zonderGeldigeVergunning : Bool) (lid2 : art3_9_lid2_Onderdeel → Bool) :
    Bool :=
  zonderGeldigeVergunning || lid2 .f || lid2 .h
  -- De bron biedt geen inhoud voor onderdeel j.

/-- APV 3:8a lid 2: het bevoegde orgaan maakt het bevel bekend op of nabij de toegang(en). -/
def art3_8a_lid2_bekendgemaakt (afschriftBevelOpOfNabijToegangen : Bool) : Bool :=
  afschriftBevelOpOfNabijToegangen

def art3_8a_vanKracht (s : art3_8a_Sluiting) (t : Nat) : Prop :=
  s.aangebracht ≤ t ∧ ∀ e, s.tot = some e → t < e

instance (s : art3_8a_Sluiting) (t : Nat) : Decidable (art3_8a_vanKracht s t) := by
  unfold art3_8a_vanKracht
  cases s.tot with
  | none => exact if h : s.aangebracht ≤ t then isTrue ⟨h, fun _ h' => by cases h'⟩
                  else isFalse (fun ⟨h', _⟩ => h h')
  | some e => exact if h : s.aangebracht ≤ t ∧ t < e
                  then isTrue ⟨h.1, fun _ h' => by cases h'; exact h.2⟩
                  else isFalse (fun ⟨h1, h2⟩ => h ⟨h1, h2 e rfl⟩)

/-- APV 3:8a lid 3: aanbrengen moet worden toegelaten en het afschrift moet kunnen blijven. -/
def art3_8a_lid3_overtreding (s : art3_8a_Sluiting) (t : Nat)
    (verhindertAanbrengen verhindertAangeplaktBlijven : Bool) : Prop :=
  verhindertAanbrengen = true ∨
    (art3_8a_vanKracht s t ∧ verhindertAangeplaktBlijven = true)

/-- APV 3:8a lid 4: de exploitant of beheerder laat bezoekers toe of laat ze verblijven terwijl
de sluiting van kracht is. -/
def art3_8a_lid4_overtreding (s : art3_8a_Sluiting) (t : Nat) (laatBezoekerToeOfVerblijven : Bool) :
    Prop :=
  art3_8a_vanKracht s t ∧ laatBezoekerToeOfVerblijven = true

/-- APV 3:8a lid 5: iemand bezoekt een gesloten seksinrichting of verblijft er als bezoeker. -/
def art3_8a_lid5_overtreding (s : art3_8a_Sluiting) (t : Nat) (alsBezoekerBinnen : Bool) : Prop :=
  art3_8a_vanKracht s t ∧ alsBezoekerBinnen = true

/-- APV 3:8a lid 6: het bevoegde orgaan kan een sluiting op aanvraag opheffen. -/
def art3_8a_lid6_magOpheffen (aanvraagBelanghebbende laterBekendeFeitenGevenAanleiding
    voldoendeGarantiesTegenHerhaling : Bool) : Bool :=
  aanvraagBelanghebbende && laterBekendeFeitenGevenAanleiding && voldoendeGarantiesTegenHerhaling

/-- APV 3:8a lid 2: vóór het aanbrengen van het afschrift is de sluiting niet van kracht, en
dus kan lid 4 of lid 5 dan niet overtreden worden. -/
theorem art3_8a_lid2_niet_voor_aanbrengen (s : art3_8a_Sluiting) (t : Nat) (b : Bool)
    (h : t < s.aangebracht) :
    ¬ art3_8a_lid4_overtreding s t b ∧ ¬ art3_8a_lid5_overtreding s t b := by
  constructor <;> (intro ⟨⟨h1, _⟩, _⟩; omega)

/-- Lid 4 en lid 5 gelden in precies dezelfde periode: als een bezoeker lid 5 overtreedt, dan
overtreedt de exploitant die hem binnen laat lid 4. -/
theorem art3_8a_lid5_dan_lid4 (s : art3_8a_Sluiting) (t : Nat) :
    art3_8a_lid5_overtreding s t true ↔ art3_8a_lid4_overtreding s t true := Iff.rfl

/-! ## APV 3:9 Intrekkingsgronden -/

/-- Waarvoor gevaar dreigt (voor 3:9 lid 1 onder d en lid 2 onder f). -/
inductive Gevaar where
  | openbareOrde | veiligheid | overig
  deriving DecidableEq, Repr

/-- De onderdelen van 3:9 lid 1 c met elk hun eigen toepassingsfeiten. -/
structure art3_9_Kernbepalingen where
  meldingGewijzigdeOmstandighedenTeLaatOfOntbreekt : Bool := false
  advertentieMistVerplichteVermelding : Bool := false
  exploitantLaatProstitueeWerkenInStrijdMet3_14 : Bool := false
  bedrijfsplanregelsOvertreden : Bool := false
  exploitantEnBeheerderAfwezigTijdensUitoefening : Bool := false
  administratieMistActueleWerkzameProstituees : Bool := false

def art3_9_lid1_c (k : art3_9_Kernbepalingen) : Bool :=
  k.meldingGewijzigdeOmstandighedenTeLaatOfOntbreekt || k.advertentieMistVerplichteVermelding ||
    k.exploitantLaatProstitueeWerkenInStrijdMet3_14 || k.bedrijfsplanregelsOvertreden ||
    k.exploitantEnBeheerderAfwezigTijdensUitoefening || k.administratieMistActueleWerkzameProstituees

/-- Open normen van 3:9. -/
structure art3_9_Oordeel where
  /-- lid 1 a: gegevens zo onjuist of onvolledig dat anders beslist zou zijn -/
  onjuisteGegevens : Bool := false
  /-- lid 1 b: in strijd met een wettelijk voorschrift gegeven -/
  onrechtmatigVerleend : Bool := false
  /-- lid 1 c: gehandeld in strijd met 3:10, 3:13 a, 3:14 lid 1, 3:15, 3:17 lid 1 of lid 2 b 1° -/
  kernbepalingen : art3_9_Kernbepalingen := {}
  /-- lid 1 d en lid 2 f: feiten wettigen de vrees voor gevaar voor … -/
  vreesVoorGevaar : Gevaar → Bool := fun _ => false
  /-- lid 1 f -/
  opVerzoek : Bool := false
  /-- lid 1 g (eerste deel) -/
  strijdOmgevingsplan : Bool := false
  /-- lid 2 a–e, g–i. Bij b is ook de aanleiding voor de herbeoordeling vastgesteld. -/
  voorschriftOfBeperkingOvertreden : Bool := false
  wijzigingMaaktBeschermdeBelangenZwaarder : Bool := false
  nieuweExploitantOfBeheerderOntbreektInVergunning : Bool := false
  andereRegelBijOfKrachtensHoofdstukOvertreden : Bool := false
  bedrijfsplanmaatregelOvertreden : Bool := false
  exploitantOfBeheerderBelemmertOfBemoeilijktToezicht : Bool := false
  tewerkgesteldeOnherroepelijkVeroordeeldVoorGeweldZedenOfMensenhandel : Bool := false
  vergunningTenMinsteZesMaandenOngebruikt : Bool := false

/-- APV 3:9 lid 1 onder d: "feiten … die de vrees wettigen, dat het van kracht blijven van de
vergunning gevaar oplevert voor de openbare orde of veiligheid". -/
def art3_9_lid1_d (o : art3_9_Oordeel) : Bool :=
  o.vreesVoorGevaar .openbareOrde || o.vreesVoorGevaar .veiligheid

/-- APV 3:9 lid 2 onder f: "… gevaar oplevert" (zonder te zeggen waarvoor). -/
def art3_9_lid2_f (o : art3_9_Oordeel) : Bool :=
  o.vreesVoorGevaar .openbareOrde || o.vreesVoorGevaar .veiligheid || o.vreesVoorGevaar .overig

def art3_9_lid2_grond (o : art3_9_Oordeel) : art3_9_lid2_Onderdeel → Bool
  | .a => o.voorschriftOfBeperkingOvertreden
  | .b => o.wijzigingMaaktBeschermdeBelangenZwaarder
  | .c => o.nieuweExploitantOfBeheerderOntbreektInVergunning
  | .d => o.andereRegelBijOfKrachtensHoofdstukOvertreden || art3_9_lid1_c o.kernbepalingen
  | .e => o.bedrijfsplanmaatregelOvertreden
  | .f => art3_9_lid2_f o
  | .g => o.exploitantOfBeheerderBelemmertOfBemoeilijktToezicht
  | .h => o.tewerkgesteldeOnherroepelijkVeroordeeldVoorGeweldZedenOfMensenhandel
  | .i => o.vergunningTenMinsteZesMaandenOngebruikt

/-- APV 3:8a lid 1 hergebruikt de beschikbare gronden uit 3:9 lid 2. -/
def art3_8a_lid1_magSluiten (zonderGeldigeVergunning : Bool) (o : art3_9_Oordeel) : Bool :=
  art3_8a_lid1_grond zonderGeldigeVergunning (art3_9_lid2_grond o)

/-- Lid 2 onder f is ruimer dan lid 1 onder d: als intrekken verplicht is op grond van lid 1
onder d, dan is schorsen of intrekken op grond van lid 2 onder f ook mogelijk. Lid 2 onder f
voegt alleen iets toe voor ander gevaar dan voor openbare orde of veiligheid. -/
theorem art3_9_lid1_d_dan_lid2_f (o : art3_9_Oordeel) :
    art3_9_lid1_d o = true → art3_9_lid2_f o = true := by
  simp only [art3_9_lid1_d, art3_9_lid2_f, Bool.or_eq_true]
  intro h; exact Or.inl h

/-- APV 3:9 lid 1 onder e: "zich een omstandigheid voordoet als bedoeld in artikel 3:7, eerste
lid, onder a tot en met i". De peildatum is de dag van intrekking (3:7 lid 3). -/
def art3_9_lid1_e (s : art3_7_Situatie) : Bool :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_7_lid1_geldt s)

/-- APV 3:9 lid 1 onder g: strijd met het omgevingsplan of met een aanwijzing (3:4). -/
def art3_9_lid1_g (o : art3_9_Oordeel) (aanwijzing : Option art3_4_Aanwijzing) (adres : Option Nat) :
    Bool :=
  o.strijdOmgevingsplan || !art3_4_vestigingToegestaan aanwijzing adres

/-- APV 3:9 lid 1: de vergunning **moet** worden ingetrokken. -/
def art3_9_lid1_intrekken (o : art3_9_Oordeel) (s : art3_7_Situatie)
    (aanwijzing : Option art3_4_Aanwijzing) (adres : Option Nat) : Bool :=
  o.onjuisteGegevens || o.onrechtmatigVerleend || art3_9_lid1_c o.kernbepalingen || art3_9_lid1_d o ||
    art3_9_lid1_e s || o.opVerzoek || art3_9_lid1_g o aanwijzing adres

/-- De discretionaire keuze van lid 2 wijkt voor de verplichte intrekking van lid 1. -/
def art3_9_lid2_magSchorsenOfIntrekken (o : art3_9_Oordeel) (s : art3_7_Situatie)
    (aanwijzing : Option art3_4_Aanwijzing) (adres : Option Nat) : Bool :=
  !art3_9_lid1_intrekken o s aanwijzing adres &&
    [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_9_lid2_grond o)

/-- 3:9 lid 1 onder e neemt 3:7 lid 1 onder j (maximum bereikt) niet over: een volle
gemeente is geen reden om bestaande vergunningen in te trekken. -/
theorem art3_9_lid1_e_zonder_maximum :
    let s := { basisSituatie with maxima := ⟨some 0, some 0⟩ }
    art3_7_lid1_weigeren s = true ∧ art3_9_lid1_e s = false := by decide

/-- De gebiedsbeperking volgt uit 3:4 zelf. De opsomming van 3:7 lid 1 bevat deze grond niet.
3:9 lid 1 g verplicht intrekking bij strijd met de aanwijzing. -/
theorem art3_4_buiten_gebied_niet_weigeren_wel_intrekken :
    art3_7_lid1_weigeren basisSituatie = false ∧
    art3_4_vestigingToegestaan (some ⟨fun _ => false⟩) (some 0) = false ∧
    art3_9_lid1_intrekken {} basisSituatie (some ⟨fun _ => false⟩) (some 0) = true := by decide

/-! ## APV 3:10 Melding gewijzigde omstandigheden -/

/-- APV 3:10: de vergunninghouder moet melden als het bedrijf "niet langer in overeenstemming is
met de op grond van artikel 3:8, eerste lid, in de vergunning opgenomen gegevens". -/
def art3_10_meldplichtig (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens) : Prop :=
  feitelijk ≠ v.gegevens

/-- APV 3:10: de vergunninghouder meldt zo spoedig mogelijk aan het bevoegde orgaan. -/
def art3_10_overtreding (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens)
    (zoSpoedigMogelijkAanBevoegdOrgaanGemeld : Bool) : Prop :=
  art3_10_meldplichtig v feitelijk ∧ zoSpoedigMogelijkAanBevoegdOrgaanGemeld = false

instance (v f) : Decidable (art3_10_meldplichtig v f) := by
  unfold art3_10_meldplichtig; infer_instance

/-- 3:9 lid 2 onder c ("een niet in de vergunning vermelde persoon [is] exploitant of beheerder
geworden") is altijd ook een meldplichtige wijziging onder 3:10. Wie niet meldt, handelt
daarnaast in strijd met 3:10, en dat is een verplichte intrekkingsgrond (3:9 lid 1 onder c). -/
theorem art3_9_lid2_c_dan_meldplicht (v : art3_3_Vergunning) (f : art3_8_Gegevens)
    (h : f.exploitant ≠ v.gegevens.exploitant ∨ f.beheerder ≠ v.gegevens.beheerder) :
    art3_10_meldplichtig v f := by
  intro heq
  subst heq
  cases h <;> contradiction

/-- APV 3:10 tweede zin: "Deze verleent een gewijzigde vergunning, als het seksbedrijf aan de
vereisten voldoet." Nummer en geldigheidsduur blijven gelijk. -/
def art3_10_gewijzigd (v : art3_3_Vergunning) (f : art3_8_Gegevens) (voldoet : Bool) :
    Option art3_3_Vergunning :=
  if voldoet && f.exploitant == v.gegevens.exploitant then
    some { v with
      gegevens := { f with geldigTot := some v.geldigTot, nummer := v.gegevens.nummer }
      duurVermeld := rfl }
  else none

/-- Na een gewijzigde vergunning is er voor dezelfde gegevens geen meldplicht meer. -/
theorem art3_10_na_wijziging_geen_meldplicht (v w : art3_3_Vergunning) (f : art3_8_Gegevens)
    (hf : f.geldigTot = some v.geldigTot) (hn : f.nummer = v.gegevens.nummer)
    (h : art3_10_gewijzigd v f true = some w) : ¬ art3_10_meldplichtig w f := by
  unfold art3_10_gewijzigd at h
  split at h
  · cases h
    intro hne
    apply hne
    cases f; simp_all
  · contradiction

/-! ## APV 3:11 Verlenging vergunning -/

/-- APV 3:11 lid 1: actuele stukken die het bevoegde orgaan al heeft voldoen ook voor de
verlengingsaanvraag. Dezelfde toets van 3:6 en 3:15 lid 3 geldt daarna voor het dossier. -/
def art3_11_lid1_aanvraagVolledig (r : art3_6_Aanvraag)
    (actueelBijOrgaan actueelBeheerderBijOrgaan : art3_6_Gegeven → Bool)
    (actueelAanvullendBijOrgaan actueelPlanBijOrgaan : Bool) : Bool :=
  art3_6_volledig { r with
    overgelegd := fun gegeven => r.overgelegd gegeven || actueelBijOrgaan gegeven
    overgelegdBeheerder := fun gegeven => r.overgelegdBeheerder gegeven ||
      actueelBeheerderBijOrgaan gegeven
    aanvullendGeleverd := r.aanvullendGeleverd || actueelAanvullendBijOrgaan
    bedrijfsplanOvergelegd := r.bedrijfsplanOvergelegd || actueelPlanBijOrgaan }

/-- Verlenging onder de corresponderende vergunning- en weigeringsregels. Het dossier levert
het volledigheidsoordeel en de uitkomst van de discretionaire beoordeling. -/
def art3_11_lid1_verleng (v : art3_3_Vergunning) (s : art3_7_Situatie)
    (nieuwTot : Dag) (aanvraagVolledig discretionairGeweigerd : Bool) : Option art3_3_Vergunning :=
  if aanvraagVolledig && !discretionairGeweigerd && art3_5_lid3_verleenbaar v.gegevens.activiteit &&
      !art3_7_lid1_weigeren s then
    art3_3_lid8_verleng v nieuwTot
  else none

/-- APV 3:11 lid 2: "Als ten minste twaalf weken voorafgaand aan de vervaltermijn van de
vergunning verlenging van de vergunning is aangevraagd, blijft de vergunning van kracht totdat
op de aanvraag om verlenging is besloten." -/
def art3_11_lid2_vanKracht (v : art3_3_Vergunning) (aanvraag besluit : Option Dag) (t : Dag) :
    Prop :=
  v.verleend ≤ t ∧
    (t < v.geldigTot ∨
     ∃ a, aanvraag = some a ∧ a + weken 12 ≤ v.geldigTot ∧ ∀ b, besluit = some b → t < b)

/-- Wie op tijd verlenging vraagt en tijdig een besluit krijgt (3:3 lid 3, van overeenkomstige
toepassing via 3:11 lid 1), heeft hoogstens twaalf weken "verlengde werking" na de vervaldatum. -/
theorem art3_11_lid2_hoogstens_twaalf_weken_na_verval (v : art3_3_Vergunning) (a b t : Dag)
    (ver : art3_3_Verlenging) (htijdig : b ≤ art3_3_lid3_uitersteBeslisdatum a ver)
    (h : art3_11_lid2_vanKracht v (some a) (some b) t) : t < v.geldigTot + weken 12 := by
  have hm := ver.maximaal
  simp only [art3_3_lid3_uitersteBeslisdatum, weken, Dag] at htijdig hm ⊢
  obtain ⟨_, h | ⟨a', ha, hop, hb⟩⟩ := h
  · simp only [Dag] at h
    omega
  · cases ha
    have := hb b rfl
    simp only [weken, Dag] at hop this
    omega

/-- Zonder verdaging van de beslistermijn voegt 3:11 lid 2 niets toe als tijdig beslist wordt:
de vergunning vervalt dan nooit vóór het besluit. Lid 2 is alleen nodig bij verdaging of bij te
laat beslissen. -/
theorem art3_11_lid2_zonder_verdaging_overbodig (v : art3_3_Vergunning) (a b t : Dag)
    (htijdig : b ≤ art3_3_lid3_uitersteBeslisdatum a) (hop : a + weken 12 ≤ v.geldigTot)
    (ht : t < b) : t < v.geldigTot := by
  simp only [art3_3_lid3_uitersteBeslisdatum, art3_3_geenVerlenging, weken, Dag] at *
  omega

/-- Te laat aangevraagd (minder dan twaalf weken voor het verval): geen verlengde werking. -/
theorem art3_11_lid2_te_laat_aangevraagd (v : art3_3_Vergunning) (a t : Dag) (besluit : Option Dag)
    (hlaat : v.geldigTot < a + weken 12) (h : art3_11_lid2_vanKracht v (some a) besluit t) :
    t < v.geldigTot := by
  obtain ⟨_, h | ⟨a', ha, hop, _⟩⟩ := h
  · exact h
  · cases ha
    exact False.elim (Nat.not_lt.mpr hop hlaat)

/-- 3:11 lid 1 past 3:5 en 3:7 toe op een verlenging. Letterlijk gelezen telt de eigen,
nog lopende vergunning dan mee in de stand. Is het maximum precies vol, dan moet een
verlenging verplicht worden geweigerd (3:7 lid 1 onder j), ook al komt er geen bedrijf bij.
Zie BEVINDINGEN_H3.md. -/
theorem art3_11_verlenging_bij_vol_maximum_geweigerd (s : art3_7_Situatie) (n : Nat)
    (hm : s.maxima.prostitutiebedrijven = some n) (hs : s.stand.prostitutiebedrijven = n)
    (hp : s.soort.prostitutie = true) : art3_7_lid1_weigeren s = true := by
  apply art3_7_lid1_j_maximum
  simp [art3_5_maximumBereikt, hm, hs, hp]

end Apv.H3
