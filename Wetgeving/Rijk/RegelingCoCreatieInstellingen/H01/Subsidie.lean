import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Aanvraag

/-!
# Regeling Co-creatie Instellingen 2027–2028 (Fonds voor Cultuurparticipatie)

Bron: BWBR0053689, toestand 22 december 2026. <https://wetten.overheid.nl/BWBR0053689/2026-12-22>

Bedragen zijn hele euro's. De kwaliteit van een project (art. 2.2 lid 3) en de verenigbaarheid met het staatssteunrecht (art. 3.1) zijn
oordelen.
-/

namespace Wetgeving.RegelingCoCreatieInstellingen

open Wetgeving.Kalender

/-- Hoofdstuk 2: de twee soorten projecten. -/
@[artikel "2.3", artikel "2.5"]
inductive Paragraaf where
  | groeien | verdiepen
  deriving DecidableEq, Repr

/-- Waar de aanvrager is gevestigd. -/
@[artikel "1.1" 1]
inductive Vestiging where
  | europeesNederland
  /-- Aruba, Curaçao, Sint Maarten, Bonaire, Sint Eustatius en Saba. -/
  | caribisch
  deriving DecidableEq, Repr

/-! ## De twee fasen (art. 1.3 en 1.4) -/

/-- Art. 1.3 lid 2–4 en 1.4 lid 2: na de loting gaan ten hoogste zoveel aanvragen door, in de volgorde van de loting. -/
@[artikel "1.3" 3, artikel "1.3" 4, artikel "1.4" 2]
def art1_3_ingeloot {A : Type} (loting : List A) (maximum : Nat) : List A := loting.take maximum

/-- Nooit meer dan het maximum, en wie doorgaat was in Fase I door de toets gekomen. Is er plek voor iedereen, dan valt niemand af. -/
theorem art1_3_ingeloot_juist {A : Type} (l : List A) (m : Nat) :
    (art1_3_ingeloot l m).length ≤ m ∧ (∀ a ∈ art1_3_ingeloot l m, a ∈ l) ∧ (l.length ≤ m → art1_3_ingeloot l m = l) :=
  ⟨by simp [art1_3_ingeloot]; omega, fun _ h => List.mem_of_mem_take h, fun h => List.take_of_length_le h⟩

/-- Art. 1.3 lid 9: beslissing in Fase I uiterlijk twee weken na het sluiten van Fase I. -/
@[artikel "1.3" 9]
def art1_3_lid9_uitslagUiterlijk (sluitingI : Dag) : Dag := sluitingI + weken 2

/-- Art. 1.3 lid 10: Fase II sluit vier weken na de bekendmaking van de uitslag. -/
@[artikel "1.3" 10]
def art1_3_lid10_sluitingII (uitslag : Dag) : Dag := uitslag + weken 4

/-- Art. 1.3 lid 11: beslissing in Fase II uiterlijk dertien weken na het sluiten van Fase II. -/
@[artikel "1.3" 11]
def art1_3_lid11_beslistUiterlijk (sluitingII : Dag) : Dag := sluitingII + weken 13

/-- Art. 1.3 lid 5 onder c: het project start niet eerder dan 21 weken en uiterlijk een jaar na het sluiten van Fase I. -/
@[artikel "1.3" 5]
def art1_3_lid5_startGoed (sluitingI start : Dag) : Bool := decide (sluitingI + weken 21 ≤ start) && decide (start ≤ jarenLater sluitingI 1)

private theorem negentienWeken (s u start : Nat) (hu : u ≤ s + 7 * 2) (hs : s + 7 * 21 ≤ start) : u + 7 * 4 + 7 * 13 + 7 * 2 ≤ start := by omega

/-- **Beslist het Fonds op tijd, dan weet de aanvrager het voordat het project mag beginnen**, met ten minste twee weken over: 2 + 4 + 13 is
19 weken, en starten mag pas na 21. -/
theorem art1_3_beslistVoorStart (sluitingI uitslag start : Dag) (hu : uitslag ≤ art1_3_lid9_uitslagUiterlijk sluitingI)
    (hs : art1_3_lid5_startGoed sluitingI start = true) :
    art1_3_lid11_beslistUiterlijk (art1_3_lid10_sluitingII uitslag) + weken 2 ≤ start := by
  simp only [art1_3_lid5_startGoed, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact negentienWeken sluitingI uitslag start hu hs.1

/-- Art. 1.3 lid 5 onder c, iv: de looptijd in maanden. -/
@[artikel "1.3" 5]
def art1_3_lid5_looptijdGoed (p : Paragraaf) (maanden : Nat) : Bool :=
  match p with
  | .groeien => decide (9 ≤ maanden) && decide (maanden ≤ 18)
  | .verdiepen => decide (12 ≤ maanden) && decide (maanden ≤ 24)

/-- Een project van twaalf tot en met achttien maanden past in beide paragrafen; een ander niet. -/
theorem art1_3_lid5_beide (m : Nat) :
    (∀ p, art1_3_lid5_looptijdGoed p m = true) ↔ 12 ≤ m ∧ m ≤ 18 := by
  constructor
  · intro h
    have h1 := h .groeien; have h2 := h .verdiepen
    simp only [art1_3_lid5_looptijdGoed, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
  · rintro ⟨h1, h2⟩ p
    cases p <;> simp only [art1_3_lid5_looptijdGoed, Bool.and_eq_true, decide_eq_true_eq] <;> omega

/-- Hoe het toezicht bij de aanvrager is geregeld (art. 1.3 lid 7 onder b, ii). -/
@[artikel "1.3" 7]
inductive Toezicht where
  | raadVanToezicht (leden : Nat)
  | bestuursmodel (bestuurders : Nat)
  deriving DecidableEq, Repr

/-- Art. 1.3 lid 7 onder b en c: in het Europese deel van Nederland drie toezichthouders of drie bestuurders; in het Caribische deel volstaat
een toelichting op de scheiding. -/
@[artikel "1.3" 7]
def art1_3_lid7_governance (v : Vestiging) (t : Toezicht) (toegelicht : Bool) : Bool :=
  match v, t with
  | .caribisch, _ => toegelicht
  | .europeesNederland, .raadVanToezicht n | .europeesNederland, .bestuursmodel n => toegelicht && decide (3 ≤ n)

/-- Een stichting met twee bestuurders kan vanuit Bonaire aanvragen en vanuit Nissewaard niet. -/
theorem art1_3_lid7_tweeBestuurders :
    art1_3_lid7_governance .caribisch (.bestuursmodel 2) true = true ∧
      art1_3_lid7_governance .europeesNederland (.bestuursmodel 2) true = false := by decide

/-- Art. 1.5 lid 6: na 48 uur zonder aanvulling kan het Fonds de aanvraag buiten behandeling laten, op grond van art. 4:5 Awb. Die eist dat
dit binnen vier weken na de hersteltermijn wordt bekendgemaakt. -/
@[artikel "1.5" 6]
def art1_5_lid6_buitenBehandeling (uitgenodigd bekendgemaakt : Dag) (aangevuld : Bool) : Prop :=
  aangevuld = false ∧ Awb.art4_5_buitenbehandelingMogelijk (· = .wettelijkVereiste) True (uitgenodigd + 2) bekendgemaakt

/-- **Het Fonds heeft daarvoor precies vier weken.** Daarna moet het alsnog inhoudelijk beslissen. -/
theorem art1_5_lid6_venster (u b : Dag) : art1_5_lid6_buitenBehandeling u b false ↔ u + 2 ≤ b ∧ b ≤ u + 2 + 28 := by
  simp [art1_5_lid6_buitenBehandeling, Awb.art4_5_buitenbehandelingMogelijk, weken]

/-! ## Bedragen (art. 1.6, 1.8, 1.9, 2.2, 2.4 en 2.6) -/

/-- Art. 2.4 onder a en 2.6 onder a: het laagste en hoogste bedrag dat kan worden aangevraagd. -/
@[artikel "2.4", artikel "2.6"]
def grenzen : Paragraaf → Nat × Nat
  | .groeien => (25001, 35000)
  | .verdiepen => (50000, 100000)

/-- Art. 2.4 onder b en 2.6 onder b: het hoogste percentage van de projectkosten. -/
@[artikel "2.4", artikel "2.6"]
def percentage : Paragraaf → Vestiging → Nat
  | .groeien, .europeesNederland => 80
  | .groeien, .caribisch => 100
  | .verdiepen, .europeesNederland => 50
  | .verdiepen, .caribisch => 80

/-- Art. 2.4 en 2.6: is dit bedrag mogelijk bij deze projectkosten? -/
@[artikel "2.4", artikel "2.6"]
def magAanvragen (p : Paragraaf) (v : Vestiging) (kosten bedrag : Nat) : Bool :=
  decide ((grenzen p).1 ≤ bedrag) && decide (bedrag ≤ (grenzen p).2) && decide (100 * bedrag ≤ percentage p v * kosten)

theorem magAanvragen_grenzen {p : Paragraaf} {v : Vestiging} {k b : Nat} (h : magAanvragen p v k b = true) :
    (grenzen p).1 ≤ b ∧ b ≤ (grenzen p).2 ∧ 100 * b ≤ percentage p v * k := by simpa [magAanvragen, and_assoc] using h

/-- **Een klein project komt er niet in.** Zo duur moet het project ten minste zijn om iets te kunnen aanvragen. -/
theorem magAanvragen_minimaleKosten (p : Paragraaf) (v : Vestiging) (k b : Nat) (h : magAanvragen p v k b = true) :
    (match p, v with
      | .groeien, .europeesNederland => 31252
      | .groeien, .caribisch => 25001
      | .verdiepen, .europeesNederland => 100000
      | .verdiepen, .caribisch => 62500) ≤ k := by
  obtain ⟨h1, h2, h3⟩ := magAanvragen_grenzen h
  cases p <;> cases v <;> simp only [grenzen, percentage] at h1 h2 h3 ⊢ <;> omega

/-- Art. 1.8 lid 1: het voorschot is 90% bij een subsidie van meer dan € 25.000. -/
@[artikel "1.8" 1]
def art1_8_voorschot (subsidie : Nat) : Nat := if 25000 < subsidie then subsidie * 90 / 100 else 0

/-- Hoe de ontvanger verantwoording aflegt (art. 1.9 lid 2 en 3). -/
@[artikel "1.9"]
inductive Verantwoording where
  | steekproef | activiteitenverslagEnFinancieelVerslag
  deriving DecidableEq, Repr

@[artikel "1.9" 2, artikel "1.9" 3]
def art1_9_verantwoording (subsidie : Nat) : Verantwoording := if subsidie ≤ 25000 then .steekproef else .activiteitenverslagEnFinancieelVerslag

/-- **De steekproef van art. 1.9 lid 2 komt bij een aanvraag nooit aan bod.** Wat kan worden aangevraagd, is altijd meer dan € 25.000: er is
altijd een voorschot, en altijd een verslag. Alleen als het Fonds minder verleent dan gevraagd (art. 3.1 lid 4) kan dat anders zijn. -/
theorem art1_9_nooitSteekproef (p : Paragraaf) (v : Vestiging) (k b : Nat) (h : magAanvragen p v k b = true) :
    art1_9_verantwoording b = .activiteitenverslagEnFinancieelVerslag ∧ 0 < art1_8_voorschot b := by
  have hb : 25001 ≤ b := by
    obtain ⟨h1, _, _⟩ := magAanvragen_grenzen h
    cases p <;> simp only [grenzen] at h1 <;> omega
  constructor
  · simp [art1_9_verantwoording]; omega
  · have h' : 25000 < b := by omega
    simp only [art1_8_voorschot, h', ite_true]; omega

/-- Wie het Fonds adviseert (art. 2.2 lid 2). -/
@[artikel "2.2" 2]
inductive Commissie where
  | intern | extern
  deriving DecidableEq, Repr

@[artikel "2.2" 2]
def art2_2_lid2_commissie (bedrag : Nat) : Commissie := if bedrag ≤ 35000 then .intern else .extern

/-- **De grens van € 35.000 is de grens tussen de paragrafen.** Groeien gaat altijd naar de interne commissie, verdiepen altijd naar de externe. -/
theorem art2_2_perParagraaf (p : Paragraaf) (v : Vestiging) (k b : Nat) (h : magAanvragen p v k b = true) :
    art2_2_lid2_commissie b = .extern ↔ p = .verdiepen := by
  obtain ⟨h1, h2, _⟩ := magAanvragen_grenzen h
  cases p <;> simp only [grenzen] at h1 h2 <;> simp [art2_2_lid2_commissie] <;> omega

/-- Bijkomende kosten met een eigen maximum (art. 1.6 lid 2). -/
@[artikel "1.6" 2]
inductive Bijkomend where
  | materieleInvestering | advies | vertaling
  deriving DecidableEq, Repr

/-- Art. 1.6 lid 2 onder a, c en d: het maximum, in procenten van het aangevraagde bedrag. -/
@[artikel "1.6" 2]
def art1_6_lid2_maximum (v : Vestiging) : Bijkomend → Nat
  | .materieleInvestering => match v with | .europeesNederland => 10 | .caribisch => 20
  | .advies | .vertaling => 5

/-- Samen maken deze posten in Europees Nederland hooguit een vijfde van de aanvraag uit, in het Caribische deel hooguit drie tiende. -/
theorem art1_6_lid2_samen (v : Vestiging) :
    art1_6_lid2_maximum v .materieleInvestering + art1_6_lid2_maximum v .advies + art1_6_lid2_maximum v .vertaling =
      match v with | .europeesNederland => 20 | .caribisch => 30 := by cases v <;> rfl

/-- Art. 3.1 lid 2 onder b: de-minimissteun: ten hoogste € 300.000 per onderneming in drie jaar. -/
@[artikel "3.1" 2]
def art3_1_deMinimis (alOntvangen bedrag : Nat) : Bool := decide (alOntvangen + bedrag ≤ 300000)

/-- Eén subsidie past altijd onder de de-minimisgrens als de aanvrager nog geen steun kreeg. -/
theorem art3_1_eersteSubsidie (p : Paragraaf) (v : Vestiging) (k b : Nat) (h : magAanvragen p v k b = true) : art3_1_deMinimis 0 b = true := by
  obtain ⟨_, h2, _⟩ := magAanvragen_grenzen h
  cases p <;> simp only [grenzen] at h2 <;> simp [art3_1_deMinimis] <;> omega

/-- Art. 1.5 lid 3 onder a: het grootste aantal woorden van het projectplan. -/
@[artikel "1.5" 3]
def art1_5_lid3_woorden : Paragraaf → Nat
  | .groeien => 3000
  | .verdiepen => 5000

/-- Wie meer vraagt, mag meer schrijven, maar per euro is het minder: verdiepen heeft een dubbel zo hoge ondergrens en geen dubbel plan. -/
theorem art1_5_lid3_perEuro :
    art1_5_lid3_woorden .groeien < art1_5_lid3_woorden .verdiepen ∧
      art1_5_lid3_woorden .verdiepen * (grenzen .groeien).1 < art1_5_lid3_woorden .groeien * (grenzen .verdiepen).1 := by decide

end Wetgeving.RegelingCoCreatieInstellingen
