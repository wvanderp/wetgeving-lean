import ApvNissewaard.Basis.Besluit

/-!
# Hoofdstuk 2, afdeling 4 — APV 2:29 Sluitingstijden

Brontekst: `bron/tekst/H2.md`, artikel 2:29.

Het artikel noemt de sluitingstijden twee keer: als vaststelling (lid 1 en 2) en als verbod
(lid 5 en 6). De bewoording verschilt per lid ("op zaterdag en zondag" tegenover
"van zaterdag tot en met zondag", "01.00" tegenover "01:00"). Hieronder formaliseren we de leden
apart en **bewijzen** we dat ze hetzelfde zeggen.
-/

namespace Apv.H2

open Apv

/-- APV 2:29 lid 1: wanneer een openbare inrichting gesloten is. -/
def art2_29_lid1_inrichtingGesloten (t : Moment) : Prop :=
  if t.dag.isWeekend then tussen (hm 5 30) (hm 7 0) t.minuut
  else tussen (hm 1 0) (hm 6 0) t.minuut

/-- APV 2:29 lid 2: wanneer een terras gesloten is. -/
def art2_29_lid2_terrasGesloten (t : Moment) : Prop :=
  if t.dag.isWeekend then tussen (hm 2 0) (hm 7 0) t.minuut
  else tussen (hm 1 0) (hm 6 0) t.minuut

/-- APV 2:29 lid 5: verbod om een openbare inrichting geopend te hebben (tenzij er een
ontheffing geldt, lid 3). Zo opgeschreven als het opsommingsteken in de brontekst. -/
def art2_29_lid5_verbodenGeopend (t : Moment) : Prop :=
  match t.dag with
  | .maandag | .dinsdag | .woensdag | .donderdag | .vrijdag => tussen (hm 1 0) (hm 6 0) t.minuut
  | .zaterdag | .zondag => tussen (hm 5 30) (hm 7 0) t.minuut

/-- APV 2:29 lid 6: verbod om een terras geopend te hebben. -/
def art2_29_lid6_terrasVerboden (t : Moment) : Prop :=
  match t.dag with
  | .maandag | .dinsdag | .woensdag | .donderdag | .vrijdag => tussen (hm 1 0) (hm 6 0) t.minuut
  | .zaterdag | .zondag => tussen (hm 2 0) (hm 7 0) t.minuut

instance : DecidablePred art2_29_lid1_inrichtingGesloten := fun t => by
  unfold art2_29_lid1_inrichtingGesloten; infer_instance
instance : DecidablePred art2_29_lid2_terrasGesloten := fun t => by
  unfold art2_29_lid2_terrasGesloten; infer_instance
instance : DecidablePred art2_29_lid5_verbodenGeopend := fun t => by
  unfold art2_29_lid5_verbodenGeopend; split <;> infer_instance
instance : DecidablePred art2_29_lid6_terrasVerboden := fun t => by
  unfold art2_29_lid6_terrasVerboden; split <;> infer_instance

/-- Een ontheffing van de burgemeester (lid 3) of een tijdelijke afwijking (2:30). -/
structure Ontheffing where
  geldtOp : Moment → Prop

/-- Overtreding van lid 5: geopend in de verboden tijd zonder geldende ontheffing. -/
def art2_29_overtredingInrichting (o : Option Ontheffing) (t : Moment) : Prop :=
  art2_29_lid5_verbodenGeopend t ∧ ∀ ont, o = some ont → ¬ ont.geldtOp t

/-! ## Stellingen -/

/-- Lid 1 en lid 5 noemen dezelfde tijden. -/
theorem art2_29_lid1_iff_lid5 (t : Moment) :
    art2_29_lid1_inrichtingGesloten t ↔ art2_29_lid5_verbodenGeopend t := by
  obtain ⟨d, m, _⟩ := t
  cases d <;> simp [art2_29_lid1_inrichtingGesloten, art2_29_lid5_verbodenGeopend, Weekdag.isWeekend]

/-- Lid 2 en lid 6 noemen dezelfde tijden. -/
theorem art2_29_lid2_iff_lid6 (t : Moment) :
    art2_29_lid2_terrasGesloten t ↔ art2_29_lid6_terrasVerboden t := by
  obtain ⟨d, m, _⟩ := t
  cases d <;> simp [art2_29_lid2_terrasGesloten, art2_29_lid6_terrasVerboden, Weekdag.isWeekend]

/-- Is de inrichting dicht, dan is het terras ook dicht. Anders gezegd: een terras is nooit
open terwijl de inrichting zelf dicht moet zijn. -/
theorem art2_29_inrichting_dicht_dan_terras_dicht (t : Moment) :
    art2_29_lid1_inrichtingGesloten t → art2_29_lid2_terrasGesloten t := by
  obtain ⟨d, m, _⟩ := t
  cases d <;> simp [art2_29_lid1_inrichtingGesloten, art2_29_lid2_terrasGesloten,
    Weekdag.isWeekend, tussen, hm] <;> omega

/-- Omgekeerd geldt het niet: op zaterdag om 03.00 uur moet het terras dicht zijn, terwijl
de inrichting open mag zijn. -/
theorem art2_29_terras_dicht_inrichting_open :
    ∃ t, art2_29_lid2_terrasGesloten t ∧ ¬ art2_29_lid1_inrichtingGesloten t :=
  ⟨⟨.zaterdag, hm 3 0, by decide⟩, by decide, by decide⟩

/-- Op een doordeweekse dag zijn inrichting en terras precies even lang dicht. -/
theorem art2_29_doordeweeks_gelijk (t : Moment) (h : t.dag.isWeekend = false) :
    art2_29_lid1_inrichtingGesloten t ↔ art2_29_lid2_terrasGesloten t := by
  simp [art2_29_lid1_inrichtingGesloten, art2_29_lid2_terrasGesloten, h]

/-- Voorbeeld: in de nacht van vrijdag op zaterdag mag een café om 04.00 uur open zijn
(het is dan zaterdag). In de nacht van donderdag op vrijdag mag dat niet. -/
example : ¬ art2_29_lid1_inrichtingGesloten ⟨.zaterdag, hm 4 0, by decide⟩ := by decide
example : art2_29_lid1_inrichtingGesloten ⟨.vrijdag, hm 4 0, by decide⟩ := by decide

/-
Bevindingen bij dit artikel (zie ook BEVINDINGEN.md en H2/BEVINDINGEN_H2.md):
* Lid 9 zegt "Het eerste en zesde lid zijn niet van toepassing…". Geformaliseerd hieronder:
  letterlijk gelezen heeft lid 9 voor de inrichting **geen effect**, omdat lid 5 (niet
  uitgezonderd) hetzelfde verbiedt als lid 1 zegt (`art2_29_lid9_letterlijk_zonder_effect`).
* Lid 7 verwijst naar "artikel 2:28, vierde lid onder a". 2:28 lid 4 gaat over de Awb
  (positieve fictieve beschikking) en heeft geen onderdeel a. Bedoeld is 2:28 lid 2 onder a
  (openbare inrichting in een winkel). Zo geformaliseerd in `art2_29_lid7_gesloten`.
-/

/-! ## 2:29 lid 3, 7–10 -/

/-- APV 2:29 lid 3: de burgemeester kan **incidenteel** ontheffing verlenen. "Incidenteel" is
een open norm; de ontheffing zelf is een `Ontheffing` (zie boven). Lid 4: beleidsregels. -/
structure Art2_29_Lid3_Ontheffing extends Ontheffing where
  /-- Het oordeel "incidenteel" (open norm, parameter). -/
  incidenteel : Prop

/-- APV 2:29 lid 4: beleidsregels moeten gaan over incidentele ontheffingen. -/
def art2_29_lid4_nageleefd (beleidIncidenteleOntheffingVastgesteld : Prop) : Prop :=
  beleidIncidenteleOntheffingVastgesteld

/-- APV 2:29 lid 7 (met de herstelde verwijzing naar 2:28 lid 2 onder a): een openbare
inrichting in een winkel heeft de sluitingstijden van de winkel. De winkeltijden komen uit
de Winkeltijdenwet / hoofdstuk 4 en zijn hier een parameter. -/
def art2_29_lid7_gesloten (inWinkel : Bool) (winkelGesloten : Moment → Prop) (t : Moment) : Prop :=
  if inWinkel then winkelGesloten t else art2_29_lid1_inrichtingGesloten t

/-- Buiten een winkel verandert lid 7 niets aan lid 1. -/
theorem art2_29_lid7_buiten_winkel (w : Moment → Prop) (t : Moment) :
    art2_29_lid7_gesloten false w t ↔ art2_29_lid1_inrichtingGesloten t := by
  simp [art2_29_lid7_gesloten]

/-- APV 2:29 lid 9, letterlijk: in een situatie die de Wet milieubeheer regelt, gelden lid 1
en lid 6 niet, maar lid 2 en lid 5 wel. Overtreding van de sluitingstijd van de inrichting
loopt via het verbod van lid 5. -/
def art2_29_lid9_overtredingInrichting_letterlijk (wm : Bool) (o : Option Ontheffing)
    (t : Moment) : Prop :=
  -- lid 5 is door lid 9 niet uitgezonderd, dus `wm` speelt geen rol
  let _ := wm
  art2_29_overtredingInrichting o t

/-- APV 2:29 lid 9, vermoedelijk bedoeld: in een Wm-situatie gelden lid 1 en 5 (de
inrichting) niet. -/
def art2_29_lid9_overtredingInrichting_bedoeld (wm : Bool) (o : Option Ontheffing)
    (t : Moment) : Prop :=
  wm = false ∧ art2_29_overtredingInrichting o t

/-- APV 2:29 leden 3, 6 en 9: het bezoekersverbod voor het terras met de letterlijke uitzondering. -/
def art2_29_lid9_overtredingTerras (wm : Bool) (o : Option Ontheffing) (t : Moment)
    (geopendOfBezoekersToegelaten : Prop) : Prop :=
  geopendOfBezoekersToegelaten ∧ art2_29_lid6_terrasVerboden t ∧ wm = false ∧
    ∀ ont, o = some ont → ¬ ont.geldtOp t

/-- **Letterlijk heeft lid 9 voor de inrichting geen effect**: ook in een Wm-situatie is
geopend zijn op de tijden van lid 1 een overtreding (via lid 5, dat hetzelfde zegt als lid 1,
zie `art2_29_lid1_iff_lid5`). -/
theorem art2_29_lid9_letterlijk_zonder_effect (o : Option Ontheffing) (t : Moment) :
    art2_29_lid9_overtredingInrichting_letterlijk true o t ↔
      (art2_29_lid1_inrichtingGesloten t ∧ ∀ ont, o = some ont → ¬ ont.geldtOp t) := by
  simp only [art2_29_lid9_overtredingInrichting_letterlijk, art2_29_overtredingInrichting,
    art2_29_lid1_iff_lid5]

/-- Met de bedoelde lezing is er in een Wm-situatie nooit een overtreding. -/
theorem art2_29_lid9_bedoeld_vrij (o : Option Ontheffing) (t : Moment) :
    ¬ art2_29_lid9_overtredingInrichting_bedoeld true o t := by
  simp [art2_29_lid9_overtredingInrichting_bedoeld]

/-- De twee lezingen verschillen echt: vrijdag 03.00 uur in een Wm-situatie. -/
theorem art2_29_lid9_lezingen_verschillen :
    art2_29_lid9_overtredingInrichting_letterlijk true none ⟨.vrijdag, hm 3 0, by decide⟩ ∧
    ¬ art2_29_lid9_overtredingInrichting_bedoeld true none ⟨.vrijdag, hm 3 0, by decide⟩ := by
  refine ⟨⟨by decide, by simp⟩, by simp [art2_29_lid9_overtredingInrichting_bedoeld]⟩

/-- Overgang tussen zomer- en wintertijd (lid 8: "geldt de officiële tijd"). -/
inductive Art2_29_Overgang where
  | geen
  /-- Laatste zondag van maart: om 02.00 uur wordt het 03.00 uur (er verdwijnt een uur). -/
  | naarZomertijd
  /-- Laatste zondag van oktober: om 03.00 uur wordt het 02.00 uur (er komt een uur bij). -/
  | naarWintertijd
  deriving DecidableEq, Repr

/-- APV 2:29 lid 8: de **werkelijke** duur (in minuten) van de sluiting van een terras in de
nacht van zaterdag op zondag (lid 2: 02.00–07.00 uur officiële tijd). Omdat de klok
gevolgd wordt, duurt die sluiting bij een overgang een uur korter of langer. -/
def art2_29_lid8_duurTerrasZondag : Art2_29_Overgang → Nat
  | .geen => hm 7 0 - hm 2 0
  | .naarZomertijd => hm 7 0 - hm 2 0 - 60
  | .naarWintertijd => hm 7 0 - hm 2 0 + 60

example : art2_29_lid8_duurTerrasZondag .geen = 300 := by decide
example : art2_29_lid8_duurTerrasZondag .naarZomertijd = 240 := by decide
example : art2_29_lid8_duurTerrasZondag .naarWintertijd = 360 := by decide

/-- De sluiting van de inrichting op zondag (05.30–07.00 uur) ligt na beide klokwisselingen
(02.00/03.00 uur); daar heeft lid 8 dus geen invloed op. -/
theorem art2_29_lid8_inrichting_na_klokwissel : hm 3 0 ≤ hm 5 30 := by decide

/-- APV 2:29 lid 10: op de aanvraag tot ontheffing is de positieve fictieve beschikking
(Awb § 4.1.3.3) niet van toepassing. -/
def art2_29_lid10_lexSilentioPositivo : Bool := false

/-! ## APV 2:30 Afwijking sluitingstijd; tijdelijke sluiting -/

/-- Een besluit van de burgemeester op grond van 2:30 lid 1. -/
inductive Art2_30_Besluit where
  /-- Tijdelijk andere sluitingstijden (ruimer of strenger). -/
  | andereTijden (gesloten : Moment → Prop)
  /-- Tijdelijke sluiting. -/
  | sluiting

/-- De gronden van 2:30 lid 1 (open normen). -/
inductive Art2_30_Grond where
  | openbareOrde | veiligheid | zedelijkheid | gezondheid | bijzondereOmstandigheden
  deriving DecidableEq, Repr

/-- APV 2:30 leden 1–2: gronden voor een tijdelijk besluit, buiten door art. 13b
Opiumwet geregelde situaties. -/
def art2_30_kanBesluiten (orde veiligheid zedelijkheid gezondheid bijzonder opium13bVoorziet : Prop) :
    Prop :=
  (orde ∨ veiligheid ∨ zedelijkheid ∨ gezondheid ∨ bijzonder) ∧ ¬ opium13bVoorziet

/-- APV 2:30: wanneer de inrichting gesloten moet zijn, gegeven een eventueel besluit.
Lid 2: bij een sluiting op grond van art. 13b Opiumwet geldt 2:30 niet (`opium13b`); dan
blijven de gewone tijden van 2:29 van kracht (de 13b-sluiting zelf valt buiten de APV). -/
def art2_30_gesloten (b : Option Art2_30_Besluit) (opium13b : Bool) (t : Moment) : Prop :=
  if opium13b then art2_29_lid1_inrichtingGesloten t
  else match b with
    | none => art2_29_lid1_inrichtingGesloten t
    | some (.andereTijden g) => g t
    | some .sluiting => True

/-- Een tijdelijke sluiting (2:30) betekent: altijd gesloten. -/
theorem art2_30_sluiting_altijd (t : Moment) : art2_30_gesloten (some .sluiting) false t := by
  simp [art2_30_gesloten]

/-- 2:30 kan de sluitingstijden ook **verruimen**: met een besluit "nooit gesloten" mag een
café op vrijdag om 03.00 uur open zijn, wat 2:29 lid 1 verbiedt. -/
theorem art2_30_kan_verruimen :
    ¬ art2_30_gesloten (some (.andereTijden (fun _ => False))) false ⟨.vrijdag, hm 3 0, by decide⟩ ∧
    art2_29_lid1_inrichtingGesloten ⟨.vrijdag, hm 3 0, by decide⟩ := by
  refine ⟨by simp [art2_30_gesloten], by decide⟩

/-- Zonder besluit geeft 2:30 precies 2:29 lid 1. -/
theorem art2_30_zonder_besluit (o : Bool) (t : Moment) :
    art2_30_gesloten none o t ↔ art2_29_lid1_inrichtingGesloten t := by
  cases o <;> simp [art2_30_gesloten]

end Apv.H2
