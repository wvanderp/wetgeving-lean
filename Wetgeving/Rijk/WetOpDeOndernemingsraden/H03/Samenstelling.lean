import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtspersonen
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H01.Begrippen
import Basis.Kalender

/-!
# Wet op de ondernemingsraden, art. 6, 9, 12 en 13: wie zitten in de raad, en hoe lang?

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open Wetgeving.Kalender (jarenLater)

/-! ## Aantal leden (art. 6 lid 1 en 6) -/

/-- Art. 6 lid 1: het aantal leden bij `n` personen. "met 50 tot 100 personen" is hier 50 tot en met 99, zodat elke grens bij één groep hoort. Vanaf
duizend komen er per duizendtal twee bij, "tot ten hoogste 25 leden". -/
@[artikel "6" 1]
def art6_lid1_ledental (n : Nat) : Nat :=
  if n < 50 then 3 else if n < 100 then 5 else if n < 200 then 7 else if n < 400 then 9 else if n < 600 then 11
  else if n < 1000 then 13 else min 25 (15 + 2 * ((n - 1000) / 1000))

/-- **Het aantal is altijd oneven**, zodat een voltallige raad niet staakt. -/
theorem ledental_oneven (n : Nat) : art6_lid1_ledental n % 2 = 1 := by unfold art6_lid1_ledental; (repeat' split) <;> omega

/-- Meer personeel geeft nooit een kleinere raad. -/
theorem ledental_stijgt (a b : Nat) (h : a ≤ b) : art6_lid1_ledental a ≤ art6_lid1_ledental b := by unfold art6_lid1_ledental; (repeat' split) <;> omega

/-- **Vanaf zesduizend mensen groeit de raad niet meer.** -/
theorem ledental_maximum (n : Nat) : art6_lid1_ledental n ≤ 25 ∧ (art6_lid1_ledental n = 25 ↔ 6000 ≤ n) := by
  unfold art6_lid1_ledental; (repeat' split) <;> omega

/-- De tabel aan de randen van elke groep. -/
theorem ledental_tabel : [49, 50, 99, 100, 199, 200, 399, 400, 599, 600, 999, 1000, 1999, 2000, 5999, 6000, 50000].map art6_lid1_ledental =
    [3, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 15, 15, 17, 23, 25, 25] := by decide

/-- De omvang van een zittende raad (art. 6 lid 1 en 6). -/
@[artikel "6" 1, artikel "6" 6]
structure Raadsomvang where
  personenBijVerkiezing : Nat
  /-- Wijzigt tijdens de zittingsperiode (lid 6). -/
  personenNu : Nat
  /-- Lid 1: een afwijkend aantal in het reglement. -/
  afwijkend : Option Nat := none
  toestemmingOndernemer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 en 6: het aantal zetels. Het personeelsbestand van nu telt niet mee. -/
@[artikel "6" 1, artikel "6" 6]
def Raadsomvang.zetels (r : Raadsomvang) : Nat :=
  match r.afwijkend with
  | some n => if r.toestemmingOndernemer then n else art6_lid1_ledental r.personenBijVerkiezing
  | none => art6_lid1_ledental r.personenBijVerkiezing

/-- **Een inkrimping kost geen zetels tijdens de rit.** -/
theorem zetels_vast (r : Raadsomvang) (n : Nat) : { r with personenNu := n }.zetels = r.zetels := rfl

/-- Zonder toestemming van de ondernemer kan de raad zich niet groter of kleiner maken. -/
theorem zetels_toestemming (p q n : Nat) : (Raadsomvang.mk p q (some n) false).zetels = art6_lid1_ledental p := rfl

/-! ## Kiezen en gekozen worden (art. 6 lid 2, 3 en 5) -/

/-- Iemand uit het personeel, met zijn diensttijd. -/
@[artikel "6" 2, artikel "6" 3]
structure Personeelslid where
  werkende : Werkende
  /-- De volle maanden in dienst; voor een uitzendkracht staat zijn tijd in `Band.uitzendkracht`. -/
  maandenInDienst : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 6 lid 2 en 3: hoe lang hij al bij de in de onderneming werkzame personen hoort. Leeskeuze: een uitzendkracht hoort daar pas na vijftien maanden bij
(art. 1 lid 3), dus pas dan gaat zijn diensttijd lopen. In de andere lezing telt elke maand op de werkvloer en kan hij na vijftien maanden meteen kiezen. -/
@[artikel "6" 2, artikel "6" 3]
def Personeelslid.maandenWerkzaam (p : Personeelslid) : Nat :=
  match p.werkende.band with
  | .uitzendkracht m => m - art1_lid3_uitzendmaanden
  | _ => p.maandenInDienst

/-- De diensttijd voor kiezers en kandidaten: drie maanden, of wat het reglement bepaalt als dat bevorderlijk is voor een goede toepassing van de wet
(art. 6 lid 5; oordeel). -/
@[artikel "6" 2, artikel "6" 3, artikel "6" 5]
structure Diensttijdeis where
  /-- De afwijkende eis in het reglement, in maanden. -/
  reglement : Option Nat := none
  bevorderlijk : Bool := false
  deriving DecidableEq, Repr

@[artikel "6" 2, artikel "6" 3, artikel "6" 5]
def Diensttijdeis.maanden (e : Diensttijdeis) : Nat := if e.bevorderlijk then e.reglement.getD 3 else 3

/-- Art. 6 lid 2, 3 en 5: kiesgerechtigd, en met dezelfde eis verkiesbaar. -/
@[artikel "6" 2, artikel "6" 3]
def Personeelslid.kiesgerechtigd (p : Personeelslid) (e : Diensttijdeis := {}) : Bool :=
  p.werkende.werkzaam && decide (e.maanden ≤ p.maandenWerkzaam)

/-- **Een uitzendkracht stemt pas na anderhalf jaar mee**, een vaste kracht na drie maanden. -/
theorem uitzendkracht_achttienMaanden (m o : Nat) :
    (Personeelslid.mk ⟨.uitzendkracht m, ⟨false, false⟩, [o], o⟩ 0).kiesgerechtigd = true ↔ 18 ≤ m := by
  simp [Personeelslid.kiesgerechtigd, Personeelslid.maandenWerkzaam, Werkende.werkzaam, Zeggenschap.bestuurder, art1_lid3_uitzendmaanden, Diensttijdeis.maanden]
  have h : decide (15 ≤ m) = true ↔ 15 ≤ m := decide_eq_true_iff
  constructor
  · rintro ⟨a, b⟩; have := h.1 a; omega
  · intro a; exact ⟨h.2 (by omega), by omega⟩

/-- De bestuurder kiest niet mee, hoe lang hij er ook werkt. -/
theorem bestuurder_kiestNiet (p : Personeelslid) (h : p.werkende.zeggenschap = ⟨true, true⟩) (e : Diensttijdeis) : p.kiesgerechtigd e = false := by
  simp [Personeelslid.kiesgerechtigd, Werkende.werkzaam, Zeggenschap.bestuurder, h]

/-! ## Kandidatenlijsten (art. 9) -/

/-- Een vakbond, voor zover art. 9 lid 2 onder a en 36a eisen stellen. -/
@[artikel "9" 2, artikel "36a"]
structure Werknemersvereniging where
  organisatie : BurgerlijkWetboek.Organisatie
  /-- "krachtens haar statuten ten doel … de belangen van haar leden als werknemers te behartigen" -/
  statutairBelangenWerknemers : Bool
  /-- "als zodanig in de betrokken onderneming of bedrijfstak werkzaam" -/
  werkzaamInBedrijfstak : Bool
  /-- Sinds wanneer zij volledige rechtsbevoegdheid heeft. -/
  rechtsbevoegdSinds : Dag
  /-- Lid 2 onder a, slot: sinds wanneer een voorganger die had, als zij volgens haar statuten diens voortzetting is. -/
  voorgangerSinds : Option Dag := none
  /-- Haar leden in de onderneming. -/
  leden : List Personeelslid
  deriving Repr

/-- Volledige rechtsbevoegdheid: een vereniging met notariële statuten (art. 2:26 en 2:30 BW). -/
@[artikel "9" 2, artikel "36a"]
def Werknemersvereniging.volledigRechtsbevoegd (v : Werknemersvereniging) : Bool :=
  BurgerlijkWetboek.art2_26_vereniging v.organisatie && BurgerlijkWetboek.art2_30_volledigRechtsbevoegd v.organisatie

/-- De eisen die art. 9 lid 2 onder a en 36a delen, met een volledige rechtsbevoegdheid van twee jaar. -/
@[artikel "9" 2, artikel "36a"]
def Werknemersvereniging.erkend (v : Werknemersvereniging) (op : Dag) : Bool :=
  v.volledigRechtsbevoegd && v.statutairBelangenWerknemers && v.werkzaamInBedrijfstak &&
    decide (jarenLater (min v.rechtsbevoegdSinds (v.voorgangerSinds.getD v.rechtsbevoegdSinds)) 2 ≤ op)

/-- Wie een kandidatenlijst indient (art. 9 lid 2). -/
@[artikel "9" 2]
inductive Lijstindiener where
  /-- a. `overleg`: zij overlegde met haar leden in de onderneming over de lijst. -/
  | vereniging (v : Werknemersvereniging) (overleg : Bool)
  /-- b: een of meer personen. `lidVanIndiener`: per persoon of hij lid is van een vereniging die zelf een lijst indiende. -/
  | personen (ps : List (Personeelslid × Bool))
  deriving Repr

/-- Art. 9 lid 2: de lijst kan worden ingediend. -/
@[artikel "9" 2]
def Lijstindiener.toegestaan (i : Lijstindiener) (op : Dag) (e : Diensttijdeis := {}) : Bool :=
  match i with
  | .vereniging v overleg => v.erkend op && v.leden.any (·.kiesgerechtigd e) && overleg
  | .personen ps => !ps.isEmpty && ps.all fun (p, lid) => p.kiesgerechtigd e && !lid

/-- **Een vakbond die niemand in huis heeft, kan geen lijst indienen.** -/
theorem lijst_zonderLeden (v : Werknemersvereniging) (h : v.leden = []) (o : Bool) (op : Dag) (e : Diensttijdeis) :
    (Lijstindiener.vereniging v o).toegestaan op e = false := by simp [Lijstindiener.toegestaan, h]

/-- **Een personeelsclub zonder notaris telt niet als vakbond.** Haar leden kunnen wel zelf een lijst indienen. -/
theorem informeleClub (v : Werknemersvereniging) (h : v.organisatie.notarieleAkte = false) (op : Dag) (e : Diensttijdeis) (o : Bool)
    (hl : v.leden ≠ []) (hk : ∀ p ∈ v.leden, p.kiesgerechtigd e = true) :
    (Lijstindiener.vereniging v o).toegestaan op e = false ∧ (Lijstindiener.personen (v.leden.map (·, false))).toegestaan op e = true := by
  constructor
  · simp [Lijstindiener.toegestaan, Werknemersvereniging.erkend, Werknemersvereniging.volledigRechtsbevoegd, BurgerlijkWetboek.art2_30_volledigRechtsbevoegd, h]
  · simp only [Lijstindiener.toegestaan, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff, hl,
      not_false_eq_true, true_and, List.all_eq_true, List.mem_map]
    rintro ⟨p, l⟩ ⟨q, hq, he⟩
    cases he
    simp [hk p hq]

/-- Wie lid is van een vakbond met een eigen lijst, kan niet ook zelf een lijst indienen. -/
theorem geenDubbeleLijst (p : Personeelslid) (op : Dag) (e : Diensttijdeis) : (Lijstindiener.personen [(p, true)]).toegestaan op e = false := by
  simp [Lijstindiener.toegestaan]

/-- De verkiezing (art. 9 lid 1). -/
@[artikel "9" 1]
structure Verkiezing where
  geheim : Bool
  schriftelijk : Bool
  lijsten : List Lijstindiener
  deriving Repr

/-- Art. 9 lid 1 en 2: geheim, schriftelijk en met minstens één geldige lijst; ongeldige lijsten doen niet mee. -/
@[artikel "9" 1, artikel "9" 2]
def Verkiezing.geldig (v : Verkiezing) (op : Dag) (e : Diensttijdeis := {}) : Bool := v.geheim && v.schriftelijk && v.lijsten.any (·.toegestaan op e)

/-- Een lijst van een vakbond zonder leden in huis redt de verkiezing niet. -/
theorem verkiezing_lijstNodig (g s o : Bool) (v : Werknemersvereniging) (h : v.leden = []) (op : Dag) :
    (Verkiezing.mk g s [.vereniging v o]).geldig op = false := by simp [Verkiezing.geldig, lijst_zonderLeden v h]

/-- Art. 9 lid 3: heeft het reglement kiesgroepen, dan gelden de eisen van lid 2 per groep. `inGroep`: hoort dit lid tot de groep of het onderdeel? -/
@[artikel "9" 3]
def Werknemersvereniging.voorGroep (v : Werknemersvereniging) (inGroep : Personeelslid → Bool) : Werknemersvereniging :=
  { v with leden := v.leden.filter inGroep }

/-- **Met kiesgroepen moet een vakbond in elke groep een lid hebben**: leden op kantoor geven geen recht op een lijst voor de fabriek. -/
theorem kiesgroep_eigenLid (v : Werknemersvereniging) (g : Personeelslid → Bool) (h : ∀ p ∈ v.leden, g p = false) (o : Bool) (op : Dag)
    (e : Diensttijdeis) : (Lijstindiener.vereniging (v.voorGroep g) o).toegestaan op e = false :=
  lijst_zonderLeden _ (by simpa [Werknemersvereniging.voorGroep] using h) o op e

/-! ## Zittingstijd (art. 12) -/

/-- Wanneer de leden aftreden (art. 12 lid 1 en 2). -/
@[artikel "12" 1, artikel "12" 2]
inductive Aftreedschema where
  /-- Lid 1: om de drie jaren tegelijk. -/
  | drieJaar
  /-- Lid 2: om de twee jaren tegelijk. -/
  | tweeJaar
  /-- Lid 2: om de vier jaren tegelijk. -/
  | vierJaar
  /-- Lid 2: om de twee jaren de helft. `eersteHelft`: bij de start al na twee jaar. -/
  | halfOmHalf (eersteHelft : Bool)
  deriving DecidableEq, Repr

/-- Art. 12 lid 1 en 2: hoeveel jaar een lid zit. -/
@[artikel "12" 1, artikel "12" 2]
def Aftreedschema.jaren : Aftreedschema → Nat
  | .drieJaar => 3
  | .tweeJaar => 2
  | .vierJaar => 4
  | .halfOmHalf eersteHelft => if eersteHelft then 2 else 4

/-- Art. 12 lid 2: van de drie jaar afwijken kan alleen in het reglement. -/
@[artikel "12" 2]
def Aftreedschema.reglementNodig (s : Aftreedschema) : Bool := s != .drieJaar

/-- **Nooit langer dan vier jaar, en korter dan twee kan ook niet.** Alleen de termijn van drie jaar geldt vanzelf. -/
theorem zittingsjaren (s : Aftreedschema) : 2 ≤ s.jaren ∧ s.jaren ≤ 4 ∧ (s.reglementNodig = false ↔ s.jaren = 3) := by
  cases s with
  | halfOmHalf e => cases e <;> decide
  | _ => decide

/-- Een ontslagbrief (art. 12 lid 4). -/
@[artikel "12" 4]
structure Ontslagbrief where
  per : Dag
  aanVoorzitter : Bool
  aanOndernemer : Bool
  deriving DecidableEq, Repr

/-- Het lidmaatschap van de ondernemingsraad (art. 12). -/
@[artikel "12" 1, artikel "12" 3, artikel "12" 4]
structure Lidmaatschap where
  /-- Het begin van de zittingsperiode van deze zetel. -/
  begin_ : Dag
  schema : Aftreedschema
  /-- Lid 3: de dag waarop hij niet meer in de onderneming werkt. -/
  uitDienst : Option Dag := none
  ontslag : Option Ontslagbrief := none
  deriving DecidableEq, Repr

/-- Art. 12 lid 1–4: de dag waarop het lidmaatschap eindigt: de eerste van aftreden, vertrek en ontslag. Leeskeuze: ontslag werkt pas als voorzitter én
ondernemer het schriftelijk weten; in de andere lezing is die kennisgeving alleen een ordemaatregel. -/
@[artikel "12" 1, artikel "12" 2, artikel "12" 3, artikel "12" 4]
def Lidmaatschap.einde (l : Lidmaatschap) : Dag :=
  let vast := jarenLater l.begin_ l.schema.jaren
  let naVertrek := min vast (l.uitDienst.getD vast)
  match l.ontslag with
  | some o => if o.aanVoorzitter && o.aanOndernemer then min naVertrek o.per else naVertrek
  | none => naVertrek

/-- Art. 12 lid 5: wie een opengevallen plaats inneemt, zit de periode van zijn voorganger uit. -/
@[artikel "12" 5]
def Lidmaatschap.opvolger (l : Lidmaatschap) : Lidmaatschap := { begin_ := l.begin_, schema := l.schema }

/-- **Wie uit dienst gaat, is meteen uit de raad.** -/
theorem einde_uitDienst (l : Lidmaatschap) (d : Dag) (h : l.uitDienst = some d) : l.einde ≤ d := by
  unfold Lidmaatschap.einde
  simp only [h, Option.getD_some]
  split
  · split
    · exact Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..)
    · exact Nat.min_le_right ..
  · exact Nat.min_le_right ..

/-- **Tussentijds instappen geeft geen volle termijn.** De opvolger treedt af op de dag waarop de vaste termijn van zijn voorganger afliep, en die is niet
eerder dan het vertrek. -/
theorem opvolger_zitUit (l : Lidmaatschap) : l.opvolger.einde = jarenLater l.begin_ l.schema.jaren ∧ l.einde ≤ l.opvolger.einde := by
  have h : l.opvolger.einde = jarenLater l.begin_ l.schema.jaren := by simp [Lidmaatschap.opvolger, Lidmaatschap.einde]
  refine ⟨h, ?_⟩
  rw [h]; unfold Lidmaatschap.einde; simp only
  split
  · split
    · exact Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
    · exact Nat.min_le_left ..
  · exact Nat.min_le_left ..

/-- Een raad die op 1 maart 2024 begint, treedt op 1 maart 2027 af. -/
example : (Lidmaatschap.mk (Datum.nr ⟨2024, 3, 1⟩) .drieJaar none none).einde = Datum.nr ⟨2027, 3, 1⟩ := by decide +kernel

/-! ## Uitsluiting (art. 13) -/

/-- Wie om uitsluiting vraagt (art. 13 lid 1). -/
@[artikel "13" 1]
inductive Uitsluitingsverzoeker where
  | ondernemer | ondernemingsraad | ander
  deriving DecidableEq, Repr

/-- Wat het lid ernstig belemmert (art. 13 lid 1; oordeel). -/
@[artikel "13" 1]
inductive Belemmering where
  /-- Het overleg van de ondernemingsraad met de ondernemer. -/
  | overleg
  /-- De werkzaamheden van de ondernemingsraad. -/
  | raadswerk
  deriving DecidableEq, Repr

/-- Art. 13 lid 1 en 2: de kantonrechter kan het lid voor een bepaalde tijd uitsluiten. Elke verzoeker heeft zijn eigen grond, en hoort eerst het lid. -/
@[artikel "13" 1, artikel "13" 2]
def art13_uitsluitbaar (v : Uitsluitingsverzoeker) (b : Belemmering) (betrokkeneGehoord termijnBepaald : Bool) : Bool :=
  betrokkeneGehoord && termijnBepaald && match v, b with
    | .ondernemer, .overleg | .ondernemingsraad, .raadswerk => true
    | _, _ => false

/-- **De ondernemer gaat niet over ruzie binnen de raad**, en de raad kan een lid niet laten uitsluiten omdat de ondernemer last van hem heeft. -/
theorem art13_eigenGrond (b : Belemmering) (g t : Bool) :
    (art13_uitsluitbaar .ondernemer b g t && art13_uitsluitbaar .ondernemingsraad b g t) = false := by cases b <;> cases g <;> cases t <;> rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een vakbond die aan alle eisen voldoet. -/
def voorbeeldbond (g : Fin 6 → Bool) : Werknemersvereniging where
  organisatie :=
    { heeftLeden := true, meerzijdigOpgericht := g 0, notarieleAkte := g 1,
      statuten := some ⟨some "Bond", some "Utrecht", some "belangen van werknemers", true, true, true, true⟩ }
  statutairBelangenWerknemers := g 2
  werkzaamInBedrijfstak := g 3
  rechtsbevoegdSinds := Datum.nr ⟨2025, 1, 1⟩
  leden := [⟨⟨.inDienst false, ⟨false, false⟩, [1], 1⟩, if g 4 then 3 else 2⟩]

/-- Zes eisen voor een lijst van een vakbond: opgericht als vereniging, bij notariële akte, met het juiste doel, werkzaam in de bedrijfstak, met een lid dat al drie maanden werkt, en na overleg. -/
theorem vakbondslijst_elkeEis (g : Fin 6 → Bool) : (Lijstindiener.vereniging (voorbeeldbond g) (g 5)).toegestaan (Datum.nr ⟨2027, 1, 1⟩) = true ↔ ∀ i, g i = true := by
  have h : ∀ a b c d e f : Bool, (Lijstindiener.vereniging (voorbeeldbond fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f) f).toegestaan (Datum.nr ⟨2027, 1, 1⟩) =
      (a && b && c && d && e && f) := by decide +kernel
  have hg : g = fun i => match i with | 0 => g 0 | 1 => g 1 | 2 => g 2 | 3 => g 3 | 4 => g 4 | 5 => g 5 := by
    funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  have h2 := h (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
  rw [← hg] at h2
  rw [h2]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i
    match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  · exact fun h => ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

/-- Twee jaar rechtsbevoegdheid, op de dag af; de jaren van een voorganger tellen mee. -/
theorem vakbond_tweeJaar : (voorbeeldbond fun _ => true).erkend (Datum.nr ⟨2026, 12, 31⟩) = false ∧ (voorbeeldbond fun _ => true).erkend (Datum.nr ⟨2027, 1, 1⟩) = true ∧
    { voorbeeldbond (fun _ => true) with voorgangerSinds := some (Datum.nr ⟨2020, 1, 1⟩) }.erkend (Datum.nr ⟨2025, 2, 1⟩) = true := by decide +kernel

/-- De stemming is geheim én schriftelijk. -/
theorem verkiezing_elkeEis (g s : Bool) : (Verkiezing.mk g s [.vereniging (voorbeeldbond fun _ => true) true]).geldig (Datum.nr ⟨2027, 1, 1⟩) = (g && s) := by
  cases g <;> cases s <;> decide +kernel

/-- Een lijst van personeel heeft alleen kiesgerechtigden, en is niet leeg. -/
theorem personeelslijst (m n : Nat) (h : m < 3) (hn : 3 ≤ n) (op : Dag) : let p (k : Nat) : Personeelslid := ⟨⟨.inDienst false, ⟨false, false⟩, [1], 1⟩, k⟩
    (Lijstindiener.personen [(p n, false)]).toegestaan op = true ∧ (Lijstindiener.personen [(p n, false), (p m, false)]).toegestaan op = false ∧ (Lijstindiener.personen []).toegestaan op = false := by
  have h1 : ¬ 3 ≤ m := by omega
  simp [Lijstindiener.toegestaan, Personeelslid.kiesgerechtigd, Personeelslid.maandenWerkzaam, Werkende.werkzaam, Zeggenschap.bestuurder, Diensttijdeis.maanden, h1, hn]

/-- De raad kan de diensttijd verlagen, maar alleen als dat de toepassing van de wet bevordert. -/
theorem diensttijd_reglement (n : Nat) : (Diensttijdeis.mk (some n) true).maanden = n ∧ (Diensttijdeis.mk (some n) false).maanden = 3 ∧ (Diensttijdeis.mk none true).maanden = 3 := ⟨rfl, rfl, rfl⟩

/-- Ontslag nemen vraagt een brief aan voorzitter en ondernemer; dan is het lid weg op de gekozen dag. -/
theorem ontslag_tweeBrieven (v o : Bool) : (Lidmaatschap.mk (Datum.nr ⟨2024, 3, 1⟩) .drieJaar none (some ⟨Datum.nr ⟨2025, 3, 1⟩, v, o⟩)).einde =
    if v && o then Datum.nr ⟨2025, 3, 1⟩ else Datum.nr ⟨2027, 3, 1⟩ := by cases v <;> cases o <;> decide +kernel

/-- Zonder het lid te horen, of zonder bepaalde termijn, kan de kantonrechter niemand uitsluiten. -/
theorem uitsluiting_elkeEis (g t : Bool) : art13_uitsluitbaar .ondernemer .overleg g t = (g && t) ∧ art13_uitsluitbaar .ondernemingsraad .raadswerk g t = (g && t) := by
  cases g <;> cases t <;> decide

/-- Bij de helft-om-helftregeling zit de eerste groep twee jaar en de tweede vier. -/
theorem halfOmHalf_jaren : (Aftreedschema.halfOmHalf true).jaren = 2 ∧ (Aftreedschema.halfOmHalf false).jaren = 4 ∧ Aftreedschema.vierJaar.jaren = 4 ∧ Aftreedschema.tweeJaar.jaren = 2 := by decide

end Wetgeving.WetOpDeOndernemingsraden
