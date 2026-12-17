import ApvNissewaard.Basis.Besluit
import wetgeving.AlgemeneWetBestuursrecht

/-!
# Hoofdstuk 5 — gemeenschappelijke begrippen

Begrippen die meerdere artikelen van hoofdstuk 5 gebruiken, maar die (nog) niet in
`ApvNissewaard/Basis` staan. Ze zijn hier lokaal gedefinieerd; kandidaten om naar `Basis` te
verhuizen zijn gemarkeerd met **[Basis?]**.

* `Tijdstip`: absolute tijd in minuten sinds een vast nulpunt (dag 0, 00.00 uur, een maandag).
* `Periode`: een aaneengesloten tijdvak (bijv. de tijd dat een voertuig op de weg staat).
* `DagenLezing` en `langerDanDagen`: twee lezingen van "langer dan N (achtereenvolgende) dagen".
* `tussenCyclisch`: "tussen X uur en Y uur" waarbij het interval over middernacht mag lopen
  (art. 5:15: "tussen 20.00 uur en 08.00 uur").
* `Ligging` en `Verkoopactiviteit`: gedeeld feitenmodel voor venten (5:14), standplaatsen
  (5:17) en snuffelmarkten (5:22).
* `FictieveBeschikking`: of paragraaf 4.1.3.3 Awb (positieve fictieve beschikking) van
  toepassing is.
-/

namespace Apv.H5

open Wetgeving

open Apv

/-! ## Absolute tijd -/

/-- **[Basis?]** Absolute tijd in minuten sinds een vast nulpunt. Dag 0 begint om 00.00 uur en
is een maandag. Een echte kalender (data, zomertijd) is buiten scope. -/
abbrev Tijdstip := Nat

/-- Het aantal minuten in een etmaal. -/
def minutenPerEtmaal : Nat := 1440

/-- **[Basis?]** De kalenderdag (dagnummer) waarin een tijdstip valt. -/
def kalenderdag (t : Nat) : Nat := t / 1440

/-- **[Basis?]** De weekdag van een dagnummer; dag 0 is een maandag. -/
def weekdagVan (d : Dag) : Weekdag :=
  match d % 7 with
  | 0 => .maandag
  | 1 => .dinsdag
  | 2 => .woensdag
  | 3 => .donderdag
  | 4 => .vrijdag
  | 5 => .zaterdag
  | _ => .zondag

/-- **[Basis?]** Het `Moment` (weekdag + kloktijd) van een absoluut tijdstip. -/
def momentVan (t : Tijdstip) : Moment :=
  ⟨weekdagVan (kalenderdag t), t % 1440, Nat.mod_lt _ (by decide)⟩

/-- **[Basis?]** Een aaneengesloten tijdvak van `begin` tot en met `eind`. Het `eind` is het
laatste tijdstip waarop de toestand (bijv. "geparkeerd op de weg") nog bestaat. -/
structure Periode where
  /-- Begintijdstip (een `Tijdstip`). -/
  begin : Nat
  /-- Laatste tijdstip (een `Tijdstip`). -/
  eind : Nat
  geordend : begin ≤ eind

/-- Het aantal kalenderdagen waarop de periode (geheel of gedeeltelijk) valt. -/
def Periode.kalenderdagen (p : Periode) : Nat :=
  kalenderdag p.eind - kalenderdag p.begin + 1

/-- De duur van de periode in minuten. -/
def Periode.duur (p : Periode) : Nat := p.eind - p.begin

/-!
## Interpretatie van "langer dan drie achtereenvolgende dagen"

Art. 5:4, 5:6 lid 1 onder a, 5:8 lid 3 onder c (drie dagen) en 5:12 lid 2 (dertig dagen) zeggen
niet hoe dagen geteld worden. Twee redelijke lezingen:

* `kalenderdagen`: de periode valt op meer dan N kalenderdagen. Wie maandag 23.00 uur parkeert
  en donderdag 01.00 uur vertrekt, staat er op **vier** achtereenvolgende dagen.
* `etmalen`: de periode duurt langer dan N × 24 uur. Hetzelfde voorbeeld duurt 26 uur + 24 uur
  = 50 uur, dus **niet** langer dan drie dagen.

We kiezen niet, maar maken de lezing een parameter, en bewijzen dat de etmalen-lezing strenger
is voor de handhaver (ruimer voor de burger): wat volgens de etmalen-lezing te lang is, is dat
ook volgens de kalenderdagen-lezing (`langerDanDagen_etmalen_kalenderdagen`), maar niet
omgekeerd (`langerDanDagen_lezingen_verschillen`).
-/

/-- **[Basis?]** De lezing van "N (achtereenvolgende) dagen". -/
inductive DagenLezing where
  | kalenderdagen
  | etmalen
  deriving DecidableEq, Repr

/-- "langer dan `n` achtereenvolgende dagen", volgens lezing `l`. -/
def langerDanDagen : DagenLezing → Nat → Periode → Bool
  | .kalenderdagen, n, p => decide (p.kalenderdagen > n)
  | .etmalen, n, p => decide (p.duur > n * 1440)

/-- Wat volgens de etmalen-lezing langer dan `n` dagen is, is dat ook volgens de
kalenderdagen-lezing. -/
theorem langerDanDagen_etmalen_kalenderdagen (n : Nat) (p : Periode)
    (h : langerDanDagen .etmalen n p = true) : langerDanDagen .kalenderdagen n p = true := by
  unfold langerDanDagen at *
  simp only [decide_eq_true_eq] at *
  unfold Periode.duur at h
  unfold Periode.kalenderdagen kalenderdag
  omega

/-- De lezingen verschillen: maandag 23.00 uur tot donderdag 01.00 uur is volgens de
kalenderdagen-lezing langer dan drie dagen, volgens de etmalen-lezing niet. -/
theorem langerDanDagen_lezingen_verschillen :
    ∃ p, langerDanDagen .kalenderdagen 3 p = true ∧ langerDanDagen .etmalen 3 p = false :=
  ⟨⟨hm 23 0, 3 * 1440 + hm 1 0, by unfold hm; omega⟩, by decide, by decide⟩

/-- Wie langer dan `n` dagen staat, staat ook langer dan elke `m ≤ n` dagen. -/
theorem langerDanDagen_mono (l : DagenLezing) {m n : Nat} (p : Periode) (hmn : m ≤ n)
    (h : langerDanDagen l n p = true) : langerDanDagen l m p = true := by
  cases l with
  | kalenderdagen =>
    unfold langerDanDagen at *
    simp only [decide_eq_true_eq] at *
    omega
  | etmalen =>
    simp only [langerDanDagen, decide_eq_true_eq] at h ⊢
    have : m * 1440 ≤ n * 1440 := Nat.mul_le_mul_right 1440 hmn
    exact Nat.lt_of_le_of_lt this h

/-!
## "tussen X uur en Y uur" over middernacht

`Apv.tussen` (halfopen `[X, Y)`) is leeg als `Y ≤ X`. Voor "tussen 20.00 uur en 08.00 uur"
(art. 5:15) is dus een cyclische variant nodig: `[X, 24.00) ∪ [00.00, Y)`.
-/

/-- **[Basis?]** Het halfopen interval `[van, tot)` op de klok, waarbij het interval over
middernacht loopt als `tot < van`. Voor `van ≤ tot` is het gewoon `tussen`. -/
def tussenCyclisch (van tot t : Nat) : Prop :=
  if van ≤ tot then tussen van tot t else (van ≤ t ∨ t < tot)

instance (van tot t : Nat) : Decidable (tussenCyclisch van tot t) := by
  unfold tussenCyclisch; split <;> infer_instance

/-- Het gewone `tussen` is leeg als de eindtijd niet na de begintijd ligt. Een letterlijke
toepassing van `tussen` op "tussen 20.00 uur en 08.00 uur" zou het ventverbod dus nooit laten
gelden; daarom `tussenCyclisch`. -/
theorem tussen_leeg_als_omgekeerd {van tot : Nat} (h : tot ≤ van) (t : Nat) :
    ¬ tussen van tot t := by
  simp only [tussen]; omega

/-- Voor een gewoon interval (`van ≤ tot`) valt `tussenCyclisch` samen met `tussen`. -/
theorem tussenCyclisch_gewoon {van tot : Nat} (h : van ≤ tot) (t : Nat) :
    tussenCyclisch van tot t ↔ tussen van tot t := by
  simp [tussenCyclisch, h]

/-!
## Verkoopactiviteiten: venten, standplaatsen, snuffelmarkten

De definities in 5:14 (venten), 5:17 (standplaats) en 5:22 (snuffelmarkt) verwijzen naar elkaar.
Om ze te kunnen vergelijken gebruiken ze één feitenmodel.
-/

/-- Waar een activiteit plaatsvindt. Een plaats in een gebouw ligt per definitie niet in de open
lucht (modelkeuze, zie BEVINDINGEN_H5). -/
inductive Ligging where
  /-- Een openbare en in de open lucht gelegen plaats (5:14 lid 1, 5:17 lid 1). -/
  | openbaarOpenLucht
  /-- Een voor het publiek toegankelijk gebouw (5:22 lid 1). -/
  | publiekGebouw
  /-- Aan huis (5:14 lid 1: "of aan huis"). -/
  | aanHuis
  /-- Elders (besloten terrein, niet-openbaar gebouw, …). -/
  | elders
  deriving DecidableEq, Repr

/-- Feiten over een activiteit waarbij goederen of diensten worden aangeboden. -/
structure Verkoopactiviteit where
  /-- Te koop aanbieden, verkopen of afleveren van goederen, of aanbieden van diensten. -/
  aanbieden : Bool
  /-- In de uitoefening van de ambulante handel (5:14 lid 1). -/
  ambulanteHandel : Bool
  ligging : Ligging
  /-- Vanaf een vaste plaats (5:17 lid 1). -/
  vastePlaats : Bool
  /-- Met fysieke middelen zoals een kraam, wagen of tafel (5:17 lid 1). -/
  fysiekeMiddelen : Bool
  /-- Het is (onderdeel van) een markt: een bijeenkomst van aanbieders (5:22 lid 1). -/
  isMarkt : Bool
  /-- Hoofdzakelijk tweedehands en incourante goederen (5:22 lid 1). -/
  hoofdzakelijkTweedehands : Bool
  /-- Op de markt worden hoofdzakelijk diensten aangeboden (5:22 lid 1). -/
  hoofdzakelijkDiensten : Bool := false
  /-- Op een jaarmarkt of markt als bedoeld in art. 160 lid 1 onder h Gemeentewet. -/
  opGemeentewetMarkt : Bool
  /-- De activiteit vindt plaats op een afzonderlijk volgens art. 5:22 gekwalificeerde markt. -/
  opSnuffelmarkt : Bool := false
  /-- Op of als een evenement als bedoeld in art. 2:24, vastgesteld in het dossier. -/
  opEvenement : Bool
  /-- Aan huis afleveren in het kader van de exploitatie van een winkel (Winkeltijdenwet). -/
  winkelbezorging : Bool
  deriving DecidableEq, Repr

/-! ## Awb paragraaf 4.1.3.3 -/

/-- Of paragraaf 4.1.3.3 Awb (positieve fictieve beschikking bij niet tijdig
beslissen) van toepassing is op een vergunning of ontheffing. -/
inductive FictieveBeschikking where
  | vanToepassing
  | nietVanToepassing
  deriving DecidableEq, Repr

/-- Awb 4:20a–4:20b: pas de keuze van het bijzondere APV-artikel toe op de
beslistermijn van een vergunning of ontheffing. -/
def FictieveBeschikking.beschikking (f : FictieveBeschikking) (uiterste nu : Dag)
    (bekendgemaakt : Option Dag) : Option Awb.BeschikkingVanRechtswege :=
  Awb.art4_20b_beschikking (decide (f = .vanToepassing)) uiterste nu bekendgemaakt

end Apv.H5
