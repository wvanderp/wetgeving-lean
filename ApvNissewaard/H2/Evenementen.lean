import ApvNissewaard.H2.Lokaal

/-!
# Hoofdstuk 2, afdeling 3 — Evenementen (2:24–2:26)

Brontekst: `bron/tekst/H2.md`, artikelen 2:24, 2:25 en 2:26.

Bewezen:
* de aanvraagtermijnen van 2:25 lid 5 en de weigeringsgrond van lid 7 zeggen hetzelfde;
* een tijdige aanvraag geeft (zonder verlenging) altijd een beslissing vóór het evenement;
* lid 7 maakt 1:8 lid 2 (drie weken) voor A/B/C-evenementen overbodig;
* een melding 10 werkdagen vooraf laat het verbod van lid 3 (binnen 5 dagen) altijd vóór het
  evenement vallen;
* 2:24 en 5:22 definiëren "evenement" en "snuffelmarkt" in termen van elkaar (circulair):
  er zijn twee consistente uitkomsten.
-/

namespace Apv.H2

open Apv

/-! ## APV 2:24 Definities -/

/-- APV 2:24 lid 1 a–g: wat **niet** onder evenement valt. -/
inductive Art2_24_Uitzondering where
  /-- a: bioscoop, theater, muziek in een daarvoor bestemd gebouw. -/
  | voorstellingInGebouw
  /-- b: vermaak in een openbare inrichting met vergunning, binnen de besloten ruimte. -/
  | inOpenbareInrichting
  /-- c: markten (art. 160 Gemw en 5:22). -/
  | markt
  /-- d: kansspelen. -/
  | kansspel
  /-- e: betogingen, samenkomsten en vergaderingen (Wom). -/
  | womManifestatie
  /-- f: activiteiten als bedoeld in 2:9 en 2:39. -/
  | vertoningOfSpeelgelegenheid
  /-- g: sportwedstrijden (geen vechtsport). -/
  | sportwedstrijd
  deriving DecidableEq, Repr

/-- APV 2:24 lid 2 a–f: wat **mede** onder evenement valt. -/
inductive Art2_24_Mede where
  | herdenking | braderie | optochtGeenBetoging | feestOfWedstrijdOpWeg | straatfeest
  | aangewezenVechtsport
  deriving DecidableEq, Repr

/-- APV 2:24 lid 3: risicoklassen. -/
inductive Art2_24_Categorie where
  | nul | A | B | C
  deriving DecidableEq, Repr

/-- Een activiteit, beschreven met de kenmerken die 2:24 gebruikt. -/
structure Art2_24_Activiteit where
  vermaak : Bool := true
  publiekToegankelijk : Bool := true
  uitzondering : Option Art2_24_Uitzondering := none
  mede : Option Art2_24_Mede := none
  deriving DecidableEq, Repr

/-- APV 2:24, lezing "lid 2 gaat voor": wat onder lid 2 valt, is altijd een evenement. -/
def art2_24_isEvenement (a : Art2_24_Activiteit) : Bool :=
  a.mede.isSome || (a.vermaak && a.publiekToegankelijk && a.uitzondering.isNone)

/-- APV 2:24, lezing "lid 1 gaat voor": een uitzondering uit lid 1 wint ook van lid 2. -/
def art2_24_isEvenement_lid1Voor (a : Art2_24_Activiteit) : Bool :=
  a.uitzondering.isNone && (a.mede.isSome || (a.vermaak && a.publiekToegankelijk))

/-- APV 2:24 leden 3 en 4: de risicoklasse berust op activiteit, publiek en ruimte,
volgens beleidsregels van de burgemeester. De beleidsregels leveren de classificatie. -/
def art2_24_lid3_risicoklasse {α β γ : Type} (beleid : α → β → γ → Art2_24_Categorie)
    (activiteit : α) (publiek : β) (ruimte : γ) : Art2_24_Categorie :=
  beleid activiteit publiek ruimte

/-- **Bevinding (interpretatie):** een sportwedstrijd op de weg valt onder lid 1 g
(uitgezonderd) én onder lid 2 d ("wedstrijd op of aan de weg", mede evenement). De twee
lezingen geven een verschillend antwoord. Wij kiezen "lid 2 gaat voor" (`art2_24_isEvenement`):
"mede" is de specifiekere regel. -/
theorem art2_24_lid1g_botst_met_lid2d :
    let a : Art2_24_Activiteit :=
      { uitzondering := some .sportwedstrijd, mede := some .feestOfWedstrijdOpWeg }
    art2_24_isEvenement a = true ∧ art2_24_isEvenement_lid1Voor a = false := by
  decide

/-- Zonder botsing tussen lid 1 en lid 2 zijn de twee lezingen gelijk. -/
theorem art2_24_lezingen_gelijk_zonder_botsing (a : Art2_24_Activiteit)
    (h : a.uitzondering = none ∨ a.mede = none) :
    art2_24_isEvenement a = art2_24_isEvenement_lid1Voor a := by
  obtain ⟨v, p, u, m⟩ := a
  rcases h with h | h <;> simp at h <;> subst h <;>
    cases v <;> cases p <;> (try cases u) <;> (try cases m) <;> rfl

/-! ### Circulaire definitie met 5:22 (snuffelmarkt)

2:24 lid 1 c sluit "markten als bedoeld in … artikel 5:22" uit van evenement. Maar 5:22 lid 2 b
sluit "een evenement als bedoeld in artikel 2:24" uit van snuffelmarkt. Voor een activiteit die
aan beide basisomschrijvingen voldoet (publiek vermaak **en** een markt met tweedehands goederen
in een publiek gebouw) bepalen de twee definities elkaar niet: er zijn twee consistente
oplossingen. -/

/-- Een paar (is evenement, is snuffelmarkt) is consistent met 2:24 lid 1 c en 5:22 lid 2 b,
gegeven de basisomschrijvingen (`vermaak`: valt onder de hoofdregel van 2:24 lid 1;
`markt`: valt onder 5:22 lid 1). -/
def art2_24_consistentMet5_22 (vermaak markt : Bool) (ev snuf : Bool) : Bool :=
  (ev == (vermaak && !snuf)) && (snuf == (markt && !ev))

/-- **Bevinding:** de definities van evenement (2:24) en snuffelmarkt (5:22) zijn circulair.
Een "rommelmarkt-met-vermaak" kan consistent een evenement zijn (geen snuffelmarkt) of een
snuffelmarkt (geen evenement). -/
theorem art2_24_circulair_met_5_22 :
    art2_24_consistentMet5_22 true true true false = true ∧
    art2_24_consistentMet5_22 true true false true = true := by
  decide

/-- Is maar één van de basisomschrijvingen van toepassing, dan is de uitkomst wel uniek. -/
theorem art2_24_uniek_zonder_overlap (v m e s e' s' : Bool) (h : !(v && m))
    (h1 : art2_24_consistentMet5_22 v m e s) (h2 : art2_24_consistentMet5_22 v m e' s') :
    e = e' ∧ s = s' := by
  cases v <;> cases m <;> cases e <;> cases s <;> cases e' <;> cases s' <;> simp_all [art2_24_consistentMet5_22]

/-! ## APV 2:25 Evenementen -/

/-- APV 2:25 lid 5 (en lid 6, lid 7): de termijn in weken per categorie. Categorie 0 heeft
geen vergunning en dus geen termijn. -/
def art2_25_termijnWeken : Art2_24_Categorie → Option Nat
  | .nul => none
  | .A => some 8
  | .B => some 13
  | .C => some 26

/-- APV 2:25 lid 5: de aanvraag (ontvangen op dag `ontvangen`) is tijdig voor een evenement
op dag `evenement`. -/
def art2_25_lid5_tijdig (c : Art2_24_Categorie) (ontvangen evenement : Dag) : Prop :=
  match art2_25_termijnWeken c with
  | some w => ontvangen + weken w ≤ evenement
  | none => True

/-- APV 2:25 lid 7: de weigeringsgrond "niet ten minste 8/13/26 weken voor aanvang
aangevraagd", hier apart uitgeschreven zoals in de tekst. -/
def art2_25_lid7_weigeringsgrond (c : Art2_24_Categorie) (ontvangen evenement : Dag) : Prop :=
  match c with
  | .A => ¬ (ontvangen + 7 * 8 ≤ evenement)
  | .B => ¬ (ontvangen + 7 * 13 ≤ evenement)
  | .C => ¬ (ontvangen + 7 * 26 ≤ evenement)
  | .nul => False

instance (c : Art2_24_Categorie) (o e : Dag) : Decidable (art2_25_lid5_tijdig c o e) := by
  unfold art2_25_lid5_tijdig; split <;> infer_instance
instance (c : Art2_24_Categorie) (o e : Dag) : Decidable (art2_25_lid7_weigeringsgrond c o e) := by
  unfold art2_25_lid7_weigeringsgrond; split <;> infer_instance

/-- Lid 5 en lid 7 zijn consistent: voor A/B/C mag precies geweigerd worden (lid 7) als de
aanvraag te laat is (lid 5). -/
theorem art2_25_lid7_iff_niet_lid5 (c : Art2_24_Categorie) (o e : Nat) (hc : c ≠ .nul) :
    art2_25_lid7_weigeringsgrond c o e ↔ ¬ art2_25_lid5_tijdig c o e := by
  cases c <;> simp_all [art2_25_lid7_weigeringsgrond, art2_25_lid5_tijdig, art2_25_termijnWeken,
    weken]

/-- APV 2:25 lid 6: de uiterste beslisdatum (zonder verlenging): termijn na ontvangst. -/
def art2_25_lid6_beslisdatum (c : Art2_24_Categorie) (ontvangen : Dag) : Option Dag :=
  (art2_25_termijnWeken c).map (fun w => ontvangen + weken w)

/-- Omdat lid 6 dezelfde termijnen gebruikt als lid 5, valt bij een tijdige aanvraag de
beslissing (zonder verlenging) uiterlijk op de dag van het evenement. -/
theorem art2_25_lid6_beslissing_tijdig (c : Art2_24_Categorie) (o e b : Nat)
    (ht : art2_25_lid5_tijdig c o e) (hb : art2_25_lid6_beslisdatum c o = some b) : b ≤ e := by
  cases c <;> simp_all [art2_25_lid6_beslisdatum, art2_25_lid5_tijdig, art2_25_termijnWeken]
  all_goals omega

/-- Lid 7 maakt de tijdsvoorwaarde van 1:8 lid 2 (minder dan drie weken vooraf) voor
A/B/C-evenementen overbodig: wie binnen drie weken aanvraagt, is ook te laat volgens lid 7,
en dan is geen oordeel over "behoorlijke behandeling" meer nodig. -/
theorem art2_25_lid7_omvat_1_8_lid2 (c : Art2_24_Categorie) (o e : Nat) (hc : c ≠ .nul)
    (h : o + weken 3 > e) : art2_25_lid7_weigeringsgrond c o e := by
  cases c <;> simp_all [art2_25_lid7_weigeringsgrond, weken] <;> omega

/-- APV 2:25 lid 2: de feiten voor de vrijstelling van een Categorie 0-evenement. -/
structure Art2_25_Cat0 where
  /-- a: aantal aanwezigen. -/
  aanwezigen : Nat
  /-- b: begin- en eindtijd in minuten na middernacht (zelfde dag). -/
  begin : Nat
  eind : Nat
  /-- c. -/
  muziek : Bool := false
  /-- d: op rijbaan, (brom)fietspad of parkeerplaats, of anderszins belemmerend. -/
  belemmering : Bool := false
  /-- e: oppervlakte van elk geplaatst object, in dm² (25 m² = 2500 dm²). -/
  objecten : List Nat := []
  /-- f. -/
  organisator : Bool := true
  /-- g: het aantal werkdagen waarmee de melding voorafging (`none`: geen melding). -/
  meldingWerkdagen : Option Nat
  deriving DecidableEq, Repr

/-- APV 2:25 lid 2 b: "tussen 11:00 uur en 23:00 uur plaatsvindt" — het hele evenement ligt
in `[11:00, 23:00]` (halfopen lezing van het tijdvak van het evenement zelf). -/
def art2_25_lid2b_binnenTijden (begin eind : Nat) : Bool :=
  hm 11 0 ≤ begin && begin ≤ eind && eind ≤ hm 23 0

/-- APV 2:25 lid 2: geen vergunning nodig voor een Categorie 0-evenement als aan **alle**
voorwaarden a–g is voldaan. -/
def art2_25_lid2_vrijgesteld (c : Art2_24_Categorie) (e : Art2_25_Cat0) : Bool :=
  c == .nul &&
  e.aanwezigen ≤ 150 &&
  art2_25_lid2b_binnenTijden e.begin e.eind &&
  !e.muziek && !e.belemmering &&
  e.objecten.all (· < 2500) &&
  e.organisator &&
  (match e.meldingWerkdagen with | some n => 10 ≤ n | none => false)

/-- APV 2:25 lid 1: een evenement organiseren zonder vergunning (en zonder vrijstelling). -/
def art2_25_lid1_verboden (c : Art2_24_Categorie) (e : Art2_25_Cat0) (vergunning : Bool) : Prop :=
  overtreding True (vergunning ∨ art2_25_lid2_vrijgesteld c e)

/-- APV 2:25 leden 1–3: voor een evenement geldt een vergunningplicht en kan
een afzonderlijk rechtsgeldig verbodsbesluit een gemeld categorie 0-evenement verhinderen. -/
def art2_25_verboden (a : Art2_24_Activiteit) (c : Art2_24_Categorie) (e : Art2_25_Cat0)
    (organiseert passendeVergunning : Bool) (geldigVerbodsbesluit : Prop) : Prop :=
  art2_24_isEvenement a ∧ organiseert ∧
    (art2_25_lid1_verboden c e passendeVergunning ∨ (c = .nul ∧ geldigVerbodsbesluit))

/-- Een buurtbarbecue met 150 gasten van 12.00 tot 22.00 uur, zonder muziek, 10 werkdagen
vooraf gemeld: vrijgesteld. Met 151 gasten of muziek niet. -/
example : art2_25_lid2_vrijgesteld .nul
    { aanwezigen := 150, begin := hm 12 0, eind := hm 22 0, meldingWerkdagen := some 10 } := by
  decide
example : art2_25_lid2_vrijgesteld .nul
    { aanwezigen := 151, begin := hm 12 0, eind := hm 22 0, meldingWerkdagen := some 10 } = false := by
  decide
example : art2_25_lid2_vrijgesteld .nul
    { aanwezigen := 20, begin := hm 12 0, eind := hm 22 0, muziek := true,
      meldingWerkdagen := some 10 } = false := by
  decide

/-- Een A-evenement is nooit vrijgesteld (lid 2 geldt alleen voor categorie 0). -/
theorem art2_25_lid2_alleen_cat0 (c : Art2_24_Categorie) (e : Art2_25_Cat0)
    (h : art2_25_lid2_vrijgesteld c e = true) : c = .nul := by
  simp only [art2_25_lid2_vrijgesteld, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1

/-- APV 2:25 lid 3: het verbod op een gemeld Categorie 0-evenement valt binnen 5 dagen na
ontvangst van de melding. -/
def art2_25_lid3_uitersteVerbodsdag (meldingOntvangen : Dag) : Dag := meldingOntvangen + 5

/-- APV 2:25 lid 3: tijdvak en grond voor het gemeentelijke verbodsbesluit. -/
def art2_25_lid3_kanVerbieden (c : Art2_24_Categorie) (ontvangst besluit : Dag)
    (vermoedenGevaarVoorOrdeVeiligheidGezondheidOfMilieu : Prop) : Prop :=
  c = .nul ∧ ontvangst ≤ besluit ∧ besluit ≤ art2_25_lid3_uitersteVerbodsdag ontvangst ∧
    vermoedenGevaarVoorOrdeVeiligheidGezondheidOfMilieu

/-- APV 2:25 lid 4: voor categorie A, B en C is het vastgestelde formulier vereist. -/
def art2_25_lid4_nageleefd (c : Art2_24_Categorie)
    (schriftelijk elektronisch vastgesteldFormulier : Prop) : Prop :=
  c ≠ .nul → (schriftelijk ∨ elektronisch) ∧ vastgesteldFormulier

/-- APV 2:25 lid 9: geen positieve fictieve beschikking. -/
def art2_25_lid9_lexSilentioPositivo : Bool := false

/-- Lid 2 g en lid 3 passen bij elkaar: wordt 10 werkdagen vooraf gemeld (lid 2 g), dan valt
de uiterste dag voor een verbod (lid 3) altijd vóór de dag van het evenement, wat de
feestdagenkalender ook is. -/
theorem art2_25_lid3_verbod_voor_evenement (f : Feestdagen) (evenement melding grens : Nat)
    (hg : werkdagenVoor f evenement 10 = some grens) (hmg : melding ≤ grens) :
    art2_25_lid3_uitersteVerbodsdag melding < evenement := by
  have := werkdagenVoor_le f 10 evenement grens hg
  exact (by omega : melding + 5 < evenement)

/-- APV 2:25 lid 8: aanvullende weigeringsgrond voor vechtsportevenementen (2:24 lid 2 f). -/
def art2_25_lid8_weigeringsgrond (a : Art2_24_Activiteit) (slechtLevensgedrag : Bool) : Bool :=
  a.mede == some .aangewezenVechtsport && slechtLevensgedrag

/-! ## APV 2:26 Ordeverstoring -/

/-- APV 2:26: de orde verstoren bij een evenement. "De orde verstoren" is een open norm. -/
def art2_26_verboden (a : Art2_24_Activiteit) (ordeVerstoord : Prop) : Prop :=
  art2_24_isEvenement a = true ∧ ordeVerstoord

end Apv.H2
