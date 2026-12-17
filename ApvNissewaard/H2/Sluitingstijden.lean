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
Bevindingen bij dit artikel (zie ook BEVINDINGEN.md):
* Lid 9 zegt "Het eerste en zesde lid zijn niet van toepassing…". Dat koppelt de tijden van de
  inrichting (lid 1) aan het verbod voor het terras (lid 6). Bedoeld was waarschijnlijk
  "eerste en vijfde" of "eerste, tweede, vijfde en zesde". Nog niet geformaliseerd.
* Lid 7 verwijst naar "artikel 2:28, vierde lid onder a"; dat moet nog gecontroleerd worden.
-/

end Apv.H2
