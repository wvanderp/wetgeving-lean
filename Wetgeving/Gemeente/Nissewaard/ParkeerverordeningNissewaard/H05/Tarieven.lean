import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H15.Parkeernaheffing

/-!
# Parkeer- en parkeerbelastingverordening Nissewaard, art. 5.3 en 5.9: tarieven en naheffing

Bron: CVDR431849, versie 17, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR431849/17>

Bedragen zijn centen en de parkeerduur is in hele uren; de verordening zegt niet hoe een deel van een uur telt.
-/

namespace Wetgeving.ParkeerverordeningNissewaard

/-- De tariefgebieden van art. 5.3 lid 1. -/
@[artikel "5.3" 1]
inductive Tariefgebied where
  /-- a: Centrum Kern. -/
  | kern
  /-- b: Centrum Noord, Oost en Zuid en Gildenwijk, buiten de langparkeerterreinen. -/
  | buitenKern
  /-- c: de langparkeerterreinen aan de Breestraat en de Van Houtenstraat. -/
  | langparkeren
  /-- e: de camperterreinen. -/
  | camper
  deriving DecidableEq, Repr

/-- Art. 5.3 lid 1 onder c: het maximum per kalenderdag aan de Breestraat en de Van Houtenstraat. -/
@[artikel "5.3" 1]
def art5_3_dagmaximum : Nat := 1040

/-- Art. 5.3 lid 1 onder d: het langparkeerterrein aan de Vredehofstraat kent alleen een dagtarief. -/
@[artikel "5.3" 1]
def art5_3_vredehofstraat : Nat := 270

/-- Art. 5.3 lid 1: de belasting voor zoveel uren op één dag. -/
@[artikel "5.3" 1]
def art5_3_lid1_tarief (g : Tariefgebied) (uren : Nat) : Nat :=
  match g with
  | .kern => 360 * min uren 2 + 720 * (uren - 2)
  | .buitenKern => 260 * min uren 2 + 130 * (uren - 2)
  | .langparkeren => min art5_3_dagmaximum (260 * min uren 2 + 130 * (uren - 2))
  | .camper => 65 * uren

/-- **In de Kern wordt lang staan duurder, erbuiten goedkoper.** Vanaf het derde uur betaalt u in de Kern het dubbele per uur, daarbuiten de
helft. -/
theorem art5_3_derdeUur (n : Nat) (h : 2 ≤ n) :
    art5_3_lid1_tarief .kern (n + 1) = art5_3_lid1_tarief .kern n + 2 * art5_3_lid1_tarief .kern 1 ∧
      2 * (art5_3_lid1_tarief .buitenKern (n + 1) - art5_3_lid1_tarief .buitenKern n) = art5_3_lid1_tarief .buitenKern 1 := by
  simp only [art5_3_lid1_tarief]; omega

/-- Op een langparkeerterrein is het dagmaximum na zes uur bereikt. Tot zes uur is er geen verschil met de straat ernaast. -/
theorem art5_3_dagmaximumNaZes (n : Nat) :
    (art5_3_lid1_tarief .langparkeren n = art5_3_dagmaximum ↔ 6 ≤ n) ∧
      (n ≤ 6 → art5_3_lid1_tarief .langparkeren n = art5_3_lid1_tarief .buitenKern n) := by
  simp only [art5_3_lid1_tarief, art5_3_dagmaximum]; omega

/-- **Aan de Vredehofstraat kost een hele dag bijna evenveel als elders het eerste uur.** Voor één uur is de straat nog tien cent goedkoper. -/
theorem art5_3_vredehofstraat_goedkoop (n : Nat) (h : 2 ≤ n) :
    art5_3_vredehofstraat < art5_3_lid1_tarief .buitenKern n ∧
      art5_3_lid1_tarief .buitenKern 1 + 10 = art5_3_vredehofstraat := by
  simp only [art5_3_lid1_tarief, art5_3_vredehofstraat]; omega

/-- Art. 5.3 lid 2: een meerdaagse vergunning op een langparkeerterrein, per kalenderjaar; `none` als die er niet is. -/
@[artikel "5.3" 2, artikel "2.5" 1]
def art5_3_lid2_meerdaags (breestraat : Bool) (dagenPerWeek : Nat) : Option Nat :=
  match breestraat, dagenPerWeek with
  | true, 2 => some 32730 | true, 3 => some 49095 | true, 4 => some 65460 | true, 5 => some 81825 | true, 6 => some 98190
  | false, 2 => some 10670 | false, 3 => some 16005 | false, 4 => some 21340 | false, 5 => some 26675 | false, 6 => some 32010
  | _, _ => none

/-- **Meer dagen geven geen korting**: elke dag per week kost € 163,65 per jaar aan de Breestraat en € 53,35 aan de Vredehofstraat. -/
theorem art5_3_lid2_evenredig (b : Bool) (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 6) :
    art5_3_lid2_meerdaags b n = some (n * if b then 16365 else 5335) := by
  match n, h1, h2 with
  | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => cases b <;> rfl

/-- Art. 5.3 lid 2: de bedrijfsvergunning per maand en per jaar. -/
@[artikel "5.3" 2]
def art5_3_lid2_bedrijf (perJaar : Bool) : Nat := if perJaar then 114600 else 9550

/-- Een jaar is precies twaalf maanden: ook hier geen korting. -/
theorem art5_3_lid2_bedrijf_twaalf : art5_3_lid2_bedrijf true = 12 * art5_3_lid2_bedrijf false := by decide

/-- Art. 5.9 lid 4: de kosten van een naheffingsaanslag. -/
@[artikel "5.9" 4]
def art5_9_lid4_kosten : Nat := 5440

/-- Art. 5.9 lid 3 en 4: de naheffingen voor één voertuig, volgens art. 234 Gemeentewet: per aanslag de dag en hoeveel minuten aannemelijk is
dat het onbetaald stond. Het uurtarief is dat van het eerste uur. `maximum`: het landelijke maximum voor de kosten. -/
@[artikel "5.9" 3, artikel "5.9" 4]
def art5_9_reeks (g : Tariefgebied) (maximum : Nat) (aanslagen : List (Dag × Nat)) : Gemeentewet.Naheffingsreeks where
  aanslagen := aanslagen.map fun a => (a.1, Gemeentewet.art234_lid3_uren a.2)
  uurtarief := art5_3_lid1_tarief g 1
  kosten := art5_9_lid4_kosten
  maximum := maximum

end Wetgeving.ParkeerverordeningNissewaard
