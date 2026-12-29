import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Kieswet, hoofdstukken C en F, art. J 1, Q 2–Q 5, T 1, Y 8 en Z 12: de verkiezingskalender

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

De wet wijst dagen aan als "de maandag in de periode van 30 januari tot en met 5 februari". Zo'n periode
telt altijd zeven dagen, zodat er precies één zo'n dag is (`weekdagIn_juist`, `weekdagIn_uniek`). De
hoofdstukken C, F en J sluiten op elkaar aan: tussen stemming en aftreden liggen steeds veertien dagen
(`art_C4_F1_J1_sluitAan`).

Art. Z 12 schuift een verrichting op een zaterdag, zondag of feestdag door naar de volgende werkdag, ook
bij terugrekening. De feestdagen komen uit art. 3 Algemene termijnenwet.
-/

namespace Wetgeving.Kieswet

open Wetgeving.Kalender

/-! ## Een weekdag in een periode van zeven dagen -/

/-- Volgnummer van een weekdag, met maandag als 0 (zoals `Kalender.weekdag`). -/
def weekdagnr : Weekdag → Nat
  | .maandag => 0 | .dinsdag => 1 | .woensdag => 2 | .donderdag => 3
  | .vrijdag => 4 | .zaterdag => 5 | .zondag => 6

theorem weekdag_iff (n : Nat) (w : Weekdag) : weekdag n = w ↔ n % 7 = weekdagnr w := by
  have h : n % 7 < 7 := Nat.mod_lt _ (by decide)
  unfold weekdag
  generalize n % 7 = r at h ⊢
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> simp [weekdagnr]

/-- De dag met weekdag `w` in de zeven dagen vanaf `van`. -/
def weekdagIn (w : Weekdag) (van : Nat) : Nat := van + (weekdagnr w + 7 - van % 7) % 7

theorem weekdagIn_juist (w : Weekdag) (van : Nat) :
    weekdag (weekdagIn w van) = w ∧ van ≤ weekdagIn w van ∧ weekdagIn w van ≤ van + 6 := by
  have hw : weekdagnr w < 7 := by cases w <;> decide
  refine ⟨(weekdag_iff _ _).2 ?_, ?_, ?_⟩ <;> unfold weekdagIn <;> omega

theorem weekdagIn_uniek (w : Weekdag) (van d : Nat) (h : weekdag d = w) (h1 : van ≤ d) (h2 : d ≤ van + 6) :
    d = weekdagIn w van := by
  have hw : weekdagnr w < 7 := by cases w <;> decide
  have h := (weekdag_iff _ _).1 h
  unfold weekdagIn; omega

/-! ## Art. Z 12: weekenden en feestdagen -/

/-- Art. Z 12 lid 1, 2 en 4: valt een verrichting op een zaterdag, zondag of algemeen erkende (of
gelijkgestelde) feestdag, dan geldt de eerstvolgende andere dag, ook bij terugrekening. -/
@[artikel "Z 12"]
def art_Z12_verschuif (d : Dag) : Dag := AlgemeneTermijnenwet.verschuif d

/-- Art. Z 12 lid 3: het openbaar gezag wijst zelf geen zaterdag, zondag of feestdag aan. -/
@[artikel "Z 12" 3]
def art_Z12_lid3_magAanwijzen (d : Dag) : Bool := AlgemeneTermijnenwet.teltMee d

/-- Een verrichting komt nooit eerder te liggen: ook een teruggerekende termijn schuift vooruit, naar de
stemming toe. -/
theorem art_Z12_nooitEerder (d : Dag) : d ≤ art_Z12_verschuif d :=
  (AlgemeneTermijnenwet.eersteVanaf_grens _ _ d).1

/-! ## Art. C 1 en C 4, Q 2: aftreden -/

/-- Art. C 1 lid 2 en C 4 lid 2: de woensdag in de periode van 29 maart tot en met 4 april. -/
@[artikel "C 1" 2, artikel "C 4" 2]
def art_C1_lid2_aftreden (jaar : Nat) : Dag := weekdagIn .woensdag (Datum.nr ⟨jaar, 3, 29⟩)

/-- Art. C 2 lid 2 en C 3 lid 1: de woensdag in de periode van 25 tot en met 31 mei. -/
@[artikel "C 3" 1]
def art_C3_lid1_meidag (jaar : Nat) : Dag := weekdagIn .woensdag (Datum.nr ⟨jaar, 5, 25⟩)

/-- Art. C 1 lid 1, C 4 lid 1, Q 2 lid 1 en Y 5 lid 1: de zittingsduur in jaren. -/
@[artikel "C 1" 1, artikel "C 4" 1, artikel "Q 2" 1, artikel "Y 5" 1]
def zittingsduur : Vertegenwoordiging → Nat
  | .europeesParlement => 5
  | _ => 4

/-- Gemeenteraadsverkiezingen (…, 2022, 2026, …), uitgaande van de vierjarige cyclus van art. C 4. -/
def raadsjaar (jaar : Nat) : Bool := jaar % 4 == 2

/-- Verkiezingen van provinciale staten (…, 2023, 2027, …). -/
def statenjaar (jaar : Nat) : Bool := jaar % 4 == 3

/-- Art. C 3 lid 1: in een jaar met staten- of raadsverkiezingen treedt de Tweede Kamer in mei af. -/
@[artikel "C 3" 1]
def art_C3_lid1_aftreden (jaar : Nat) : Dag :=
  if raadsjaar jaar || statenjaar jaar then art_C3_lid1_meidag jaar else art_C1_lid2_aftreden jaar

/-- Het eerste jaar waarin de woensdag van art. C 1 lid 2 op of na `d` valt. -/
def eersteAftreedjaar (d : Dag) : Nat :=
  let j := jaarVan d
  if d ≤ art_C1_lid2_aftreden j then j else j + 1

/-- Art. C 2: het jaar waarin een na ontbinding gekozen Tweede Kamer aftreedt. `zitting` is de zitting
van het centraal stembureau waarin de uitslag is bekendgemaakt. Lid 2 voorkomt een zittingsduur van bijna
vijf jaren: eindigen de vier jaren tussen eind maart en eind mei, dan telt men drie jaren. -/
@[artikel "C 2"]
def art_C2_jaar (zitting : Dag) : Nat :=
  let vier := jarenLater zitting 4
  let j := jaarVan vier
  if art_C1_lid2_aftreden j ≤ vier ∧ vier ≤ art_C3_lid1_meidag j then
    eersteAftreedjaar (jarenLater zitting 3)
  else eersteAftreedjaar vier

/-- Art. C 2 en C 3 lid 1 samen: de dag van aftreden na een ontbinding. -/
@[artikel "C 2", artikel "C 3" 1]
def art_C2_C3_aftreden (zitting : Dag) : Dag := art_C3_lid1_aftreden (art_C2_jaar zitting)

/-- Art. C 3 lid 2: de Tweede Kamer die volgt op een kamer die in mei aftrad, treedt af op de eerste
woensdag van art. C 1 lid 2 nadat drie jaren zijn verstreken, tenzij lid 1 opnieuw geldt. -/
@[artikel "C 3" 2]
def art_C3_lid2_aftreden (zitting : Dag) : Dag :=
  art_C3_lid1_aftreden (eersteAftreedjaar (jarenLater zitting 3))

/-- Art. C 5, E 20 lid 2 en Q 3: wie tussentijds is benoemd, treedt af met zijn voorganger. -/
@[artikel "C 5", artikel "Q 3", artikel "E 20" 2]
def art_C5_aftreden (aftredenVoorganger : Dag) : Dag := aftredenVoorganger

/-- Art. Q 2 lid 2: de dinsdag in de periode van 7 tot en met 13 juni, in een statenjaar. -/
@[artikel "Q 2" 2]
def art_Q2_lid2_aftreden (jaar : Nat) : Dag := weekdagIn .dinsdag (Datum.nr ⟨jaar, 6, 7⟩)

/-- Art. Q 2 lid 3: een na ontbinding gekozen Eerste Kamer die vóór het einde van de oude zittingsduur
bijeenkomt, maakt alleen die zittingsduur af. -/
@[artikel "Q 2" 3]
def art_Q2_lid3_aftreden (eersteSamenkomst eindeOudeZittingsduur gewoon : Dag) : Dag :=
  if eersteSamenkomst < eindeOudeZittingsduur then eindeOudeZittingsduur else gewoon

/-! ## Art. F 1–F 2, Q 4–Q 5 en Y 8: kandidaatstelling -/

/-- Art. F 1 lid 1: de maandag van 30 januari tot en met 5 februari, en in een schrikkeljaar van
31 januari tot en met 6 februari. -/
@[artikel "F 1" 1]
def art_F1_lid1_kandidaatstelling (jaar : Nat) : Dag :=
  weekdagIn .maandag (Datum.nr ⟨jaar, 1, if schrikkel jaar then 31 else 30⟩)

/-- Art. F 1 lid 2: in het geval van art. C 3 lid 1 de maandag van 28 maart tot en met 3 april. -/
@[artikel "F 1" 2]
def art_F1_lid2_kandidaatstelling (jaar : Nat) : Dag := weekdagIn .maandag (Datum.nr ⟨jaar, 3, 28⟩)

/-- Art. F 1 lid 3: bij koninklijk besluit kan de kandidaatstelling wegens zwaarwichtige redenen worden
vervroegd naar een maandag tot en met vrijdag ervóór. Interpretatiekeuze: bedoeld is de week ervoor
(maandag tot en met vrijdag, 7 tot en met 3 dagen eerder), want elke latere of vroegere week zou nodeloos
van de wettelijke dag afwijken; de tekst noemt geen grens. Het besluit verschijnt uiterlijk zes maanden
voor de wettelijke dag. -/
@[artikel "F 1" 3]
def art_F1_lid3_vervroegd (wettelijk : Dag) (dagenEerder : Nat) (zwaarwichtigeRedenen : Bool)
    (bekendgemaakt : Dag) : Option Dag :=
  if zwaarwichtigeRedenen ∧ 3 ≤ dagenEerder ∧ dagenEerder ≤ 7 ∧ maandenLater bekendgemaakt 6 ≤ wettelijk
  then some (wettelijk - dagenEerder) else none

/-- Art. Q 4: de dinsdag in de periode van 19 tot en met 25 april. -/
@[artikel "Q 4"]
def art_Q4_kandidaatstelling (jaar : Nat) : Dag := weekdagIn .dinsdag (Datum.nr ⟨jaar, 4, 19⟩)

/-- Art. Q 5: na ontbinding van de Eerste Kamer binnen veertig dagen na de dagtekening van het besluit.
Voor de Tweede Kamer noemt art. F 2 geen termijn. -/
@[artikel "Q 5", artikel "F 2"]
def art_Q5_binnenTermijn (dagtekening kandidaatstelling : Dag) : Bool :=
  decide (dagtekening < kandidaatstelling) && decide (kandidaatstelling ≤ dagtekening + 40)

/-! ## Art. J 1, T 1 en Y 8: de dag van de stemming -/

/-- Art. J 1 lid 1, eerste zin: de vierenveertigste dag na de kandidaatstelling. -/
@[artikel "J 1" 1]
def art_J1_lid1_stemming (kandidaatstelling : Dag) : Dag := art_Z12_verschuif (kandidaatstelling + 44)

/-- Art. J 1 lid 1, tweede zin: na een vervroegde kandidaatstelling kan de stemming later vallen, met
niet meer dagen dan de vervroeging. -/
@[artikel "J 1" 1]
def art_J1_lid1_toegestaan (vervroegdMet verschoven : Nat) : Bool := decide (verschoven ≤ vervroegdMet)

/-- Een vervroegde kandidaatstelling maakt de stemming nooit later dan de gewone dag. -/
theorem art_J1_nietLaterDanGewoon (wettelijk e v : Nat) (he : e ≤ wettelijk)
    (h : art_J1_lid1_toegestaan e v = true) : (wettelijk - e) + 44 + v ≤ wettelijk + 44 := by
  simp only [art_J1_lid1_toegestaan, decide_eq_true_eq] at h; omega

/-- Art. T 1 lid 1: de vierendertigste dag na de kandidaatstelling. -/
@[artikel "T 1" 1]
def art_T1_lid1_stemming (kandidaatstelling : Dag) : Dag := art_Z12_verschuif (kandidaatstelling + 34)

/-- Art. Y 8 lid 2: voor het Europees Parlement telt men terug vanaf de stemming op donderdag. -/
@[artikel "Y 8" 2]
def art_Y8_lid2_kandidaatstelling (stemming : Dag) : Dag := art_Z12_verschuif (stemming - 44)

/-! ## De kalender sluit -/

/-- Wie op maandag kandidaten stelt, stemt 44 dagen later op woensdag. -/
theorem art_J1_woensdag (k : Nat) (h : weekdag k = .maandag) : weekdag (k + 44) = .woensdag := by
  rw [weekdag_iff] at h ⊢; simp only [weekdagnr] at h ⊢; omega

/-- Staten, waterschap en raad: tussen de stemming en het aftreden liggen in elk jaar precies veertien
dagen. Daarom heeft art. F 1 lid 1 een aparte periode voor schrikkeljaren. -/
theorem art_C4_F1_J1_sluitAan (jaar : Nat) :
    art_C1_lid2_aftreden jaar = art_F1_lid1_kandidaatstelling jaar + 44 + 14 := by
  unfold art_C1_lid2_aftreden art_F1_lid1_kandidaatstelling weekdagIn Datum.nr
  show @Eq Nat _ _
  generalize beginJaar jaar = b
  cases h : schrikkel jaar <;> simp only [dagenVoorMaand, weekdagnr, h, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Ook bij verkiezingen in mei (art. C 3 lid 1 en F 1 lid 2) zijn het veertien dagen. -/
theorem art_C3_F1_J1_sluitAan (jaar : Nat) :
    art_C3_lid1_meidag jaar = art_F1_lid2_kandidaatstelling jaar + 44 + 14 := by
  unfold art_C3_lid1_meidag art_F1_lid2_kandidaatstelling weekdagIn Datum.nr
  show @Eq Nat _ _
  generalize beginJaar jaar = b
  cases h : schrikkel jaar <;> simp only [dagenVoorMaand, weekdagnr, h, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- De Eerste Kamer: vijftien dagen tussen de (onverschoven) stemming op maandag en het aftreden. -/
theorem art_Q2_Q4_T1_sluitAan (jaar : Nat) :
    art_Q2_lid2_aftreden jaar = art_Q4_kandidaatstelling jaar + 34 + 15 := by
  unfold art_Q2_lid2_aftreden art_Q4_kandidaatstelling weekdagIn Datum.nr
  show @Eq Nat _ _
  generalize beginJaar jaar = b
  cases h : schrikkel jaar <;> simp only [dagenVoorMaand, weekdagnr, h, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-! ## Toets aan gehouden verkiezingen -/

set_option maxRecDepth 8000 in
-- Raad 2022: kandidaatstelling 31 januari, stemming 16 maart, aftreden 30 maart.
example : datumVan (art_F1_lid1_kandidaatstelling 2022) = ⟨2022, 1, 31⟩ ∧
    datumVan (art_J1_lid1_stemming (art_F1_lid1_kandidaatstelling 2022)) = ⟨2022, 3, 16⟩ ∧
    datumVan (art_C1_lid2_aftreden 2022) = ⟨2022, 3, 30⟩ := by decide
set_option maxRecDepth 8000 in
-- Staten 2023: stemming 15 maart.
example : datumVan (art_J1_lid1_stemming (art_F1_lid1_kandidaatstelling 2023)) = ⟨2023, 3, 15⟩ := by decide
set_option maxRecDepth 8000 in
-- Eerste Kamer 2023: 34 dagen na 25 april is tweede pinksterdag; art. Z 12 maakt er 30 mei van.
example : datumVan (art_Q4_kandidaatstelling 2023) = ⟨2023, 4, 25⟩ ∧
    datumVan (art_Q4_kandidaatstelling 2023 + 34) = ⟨2023, 5, 29⟩ ∧
    datumVan (art_T1_lid1_stemming (art_Q4_kandidaatstelling 2023)) = ⟨2023, 5, 30⟩ ∧
    datumVan (art_Q2_lid2_aftreden 2023) = ⟨2023, 6, 13⟩ := by decide
set_option maxRecDepth 8000 in
-- De Tweede Kamer met uitslag op 1 december 2023 treedt zonder nieuwe ontbinding af op 29 maart 2028.
example : datumVan (art_C2_C3_aftreden (Datum.nr ⟨2023, 12, 1⟩)) = ⟨2028, 3, 29⟩ := by decide
set_option maxRecDepth 8000 in
-- Art. C 2 lid 2: vier jaren na 20 april 2020 valt tussen eind maart en eind mei; dus aftreden in 2024.
example : datumVan (art_C2_C3_aftreden (Datum.nr ⟨2020, 4, 20⟩)) = ⟨2024, 4, 3⟩ := by decide

/-- Bevinding: art. F 1 lid 2 kan de kandidaatstelling op tweede paasdag leggen, zoals in 2027 (29 maart).
Art. Z 12 verschuift haar dan naar dinsdag, en de vierenveertigste dag daarna is geen woensdag maar
donderdag. -/
theorem art_F1_lid2_tweedePaasdag2027 :
    datumVan (art_F1_lid2_kandidaatstelling 2027) = ⟨2027, 3, 29⟩ ∧
    datumVan (art_Z12_verschuif (art_F1_lid2_kandidaatstelling 2027)) = ⟨2027, 3, 30⟩ ∧
    weekdag (art_Z12_verschuif (art_F1_lid2_kandidaatstelling 2027) + 44) = .donderdag := by
  set_option maxRecDepth 8000 in decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Alleen het Europees Parlement zit vijf jaar**; elk ander orgaan vier. -/
theorem zittingsduur_perOrgaan (o : Vertegenwoordiging) : zittingsduur o = 5 ↔ o = .europeesParlement := by cases o <;> decide

theorem zittingsduur_vier (o : Vertegenwoordiging) (h : o ≠ .europeesParlement) : zittingsduur o = 4 := by cases o <;> first | rfl | exact absurd rfl h

set_option maxRecDepth 8000 in
/-- **In een jaar met raads- of statenverkiezingen gaat de Tweede Kamer pas in mei weg**: in 2026 en 2027 wel, in 2028 en 2029 niet. -/
theorem art_C3_perJaar : [2026, 2027, 2028, 2029].map art_C3_lid1_aftreden =
    [Datum.nr ⟨2026, 5, 27⟩, Datum.nr ⟨2027, 5, 26⟩, Datum.nr ⟨2028, 3, 29⟩, Datum.nr ⟨2029, 4, 4⟩] := by decide

set_option maxRecDepth 8000 in
/-- **Wie een kamer opvolgt die in mei 2027 aftrad, treedt zelf ook in mei af.** Drie jaar na de uitslag van 20 mei 2027 is het voorjaar van 2030 al voorbij; de eerstvolgende
woensdag valt in 2031, en dat is weer een statenjaar. Zo blijft de zittingsduur vier jaar. -/
theorem art_C3_lid2_na2027 : art_C3_lid2_aftreden (Datum.nr ⟨2027, 5, 20⟩) = Datum.nr ⟨2031, 5, 28⟩ := by decide

/-- De Eerste Kamer stemt vierendertig dagen na de kandidaatstelling, het Europees Parlement vierenveertig. Van woensdag 9 september is dat dinsdag 13 oktober 2026. -/
theorem stemdagen_europaEnSenaat : art_T1_lid1_stemming (Datum.nr ⟨2026, 9, 9⟩) = Datum.nr ⟨2026, 10, 13⟩ ∧
    art_Y8_lid2_kandidaatstelling (Datum.nr ⟨2024, 6, 6⟩) = Datum.nr ⟨2024, 4, 23⟩ := by decide

/-- De stemming verschuift ten hoogste even ver als de kandidaatstelling eerder viel. -/
theorem art_J1_verschuiving (n : Nat) : art_J1_lid1_toegestaan n n = true ∧ art_J1_lid1_toegestaan n (n + 1) = false := by
  simp [art_J1_lid1_toegestaan]

/-- Na ontbinding van de Eerste Kamer is de veertigste dag de laatste, en de dag van het besluit zelf te vroeg. -/
theorem art_Q5_veertigDagen (d : Nat) : art_Q5_binnenTermijn d (d + 40) = true ∧ art_Q5_binnenTermijn d (d + 41) = false ∧ art_Q5_binnenTermijn d d = false := by
  have h (a b : Nat) : art_Q5_binnenTermijn a b = (decide (a < b) && decide (b ≤ a + 40)) := rfl
  simp [h]

set_option maxRecDepth 8000 in
/-- Vervroegen kan naar maandag tot en met vrijdag van de week ervoor: van zeven tot drie dagen. Het besluit staat er een half jaar van tevoren. -/
theorem art_F1_lid3_dagen : let w := Datum.nr ⟨2026, 2, 2⟩
    ([2, 3, 7, 8].map fun n => (art_F1_lid3_vervroegd w n true (Datum.nr ⟨2025, 8, 2⟩)).isSome) = [false, true, true, false] ∧
      art_F1_lid3_vervroegd w 3 true (Datum.nr ⟨2025, 8, 3⟩) = none ∧ art_F1_lid3_vervroegd w 3 false (Datum.nr ⟨2025, 8, 2⟩) = none := by decide

/-- **Een dag die het gezag mag aanwijzen, verschuift nooit.** Art. Z 12 lid 3 en lid 1 sluiten op elkaar aan: wat niet in een weekend of op een feestdag valt, blijft staan. -/
theorem art_Z12_lid3_blijftStaan (d : Dag) (h : art_Z12_lid3_magAanwijzen d = true) : art_Z12_verschuif d = d := by
  have h' : AlgemeneTermijnenwet.teltMee d = true := h
  simp [art_Z12_verschuif, AlgemeneTermijnenwet.verschuif, AlgemeneTermijnenwet.zoekruimte, AlgemeneTermijnenwet.eersteVanaf, h']

end Wetgeving.Kieswet
