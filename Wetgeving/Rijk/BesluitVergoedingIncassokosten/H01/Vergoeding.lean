import Basis.Verwijzing
import Basis.Kalender
import Basis.Tijd

/-!
# Besluit vergoeding voor buitengerechtelijke incassokosten: art. 1–3

Bron: BWBR0031432, toestand 1 oktober 2024. <https://wetten.overheid.nl/BWBR0031432/2024-10-01>

Bedragen in centen. Het tarief rekent in duizendsten van een cent, zodat de percentages precies uitkomen; daarna ronden wij naar beneden op hele
centen af. Het besluit zegt niets over afronden.
-/

namespace Wetgeving.BesluitVergoedingIncassokosten

/-- Art. 1: waarvoor de vordering dient. -/
@[artikel "1"]
inductive Verbintenis where
  /-- Een geldsom uit een overeenkomst. -/
  | overeenkomst
  /-- Schadevergoeding, zonder meer. -/
  | schade
  /-- Schadevergoeding die in een vaststellingsovereenkomst staat. -/
  | schadeVastgesteld
  /-- Een geldsom uit een overeenkomst, omgezet in vervangende schadevergoeding (art. 6:87 BW). -/
  | vervangendeSchade
  /-- Een andere geldschuld, zoals een belasting of boete. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1: is het besluit van toepassing? -/
@[artikel "1"]
def art1_vanToepassing : Verbintenis → Bool
  | .overeenkomst | .schadeVastgesteld | .vervangendeSchade => true
  | .schade | .anders => false

/-- Art. 2 lid 1: het tarief in duizendsten van een cent: 15% over de eerste € 2.500, 10% over de volgende € 2.500, 5% over de volgende € 5.000,
1% over de volgende € 190.000 en 0,5% over de rest. -/
@[artikel "2" 1]
def art2_lid1_tarief (hoofdsom : Nat) : Nat :=
  150 * min hoofdsom 250000 + 100 * min (hoofdsom - 250000) 250000 + 50 * min (hoofdsom - 500000) 500000 +
    10 * min (hoofdsom - 1000000) 19000000 + 5 * (hoofdsom - 20000000)

/-- Art. 2 lid 1 en 2: de vergoeding: ten minste € 40 en ten hoogste € 6.775. -/
@[artikel "2" 1, artikel "2" 2]
def art2_vergoeding (hoofdsom : Nat) : Nat := max 4000 (min 677500 (art2_lid1_tarief hoofdsom / 1000))

/-- Art. 2 lid 3: verhoogd met het btw-percentage als de schuldeiser btw betaalt die hij niet kan verrekenen, en hij dat uitdrukkelijk verklaart. -/
@[artikel "2" 3]
def art2_lid3_metBtw (vergoeding btwProcent : Nat) (btwVerschuldigd kanVerrekenen verklaard : Bool) : Nat :=
  if btwVerschuldigd && !kanVerrekenen && verklaard then vergoeding + vergoeding * btwProcent / 100 else vergoeding

vereist WetOpDeOmzetbelasting1968 art "9" lid 1 voor art2_lid3_metBtw omdat "het btw-percentage"

/-- Art. 2a lid 1: termijnbetalingen waarvoor het laagste bedrag geldt: de eerste in zes maanden kost € 40, elke volgende € 20. -/
@[artikel "2a" 1]
def art2a_lid1_vergoeding (eerdereInZesMaanden : Nat) : Nat := if eerdereInZesMaanden = 0 then 4000 else 2000

/-- Art. 2a lid 2: één aanmaning voor meer termijnbetalingen, waarvan ten minste één met het laagste bedrag: het hoogste bedrag dat voor een
daarvan kan worden gerekend. -/
@[artikel "2a" 2]
def art2a_lid2_vergoeding (bedragen : List Nat) : Nat := bedragen.foldl max 0

/-- Art. 3: niet voor wie al in verzuim was voordat het besluit in werking trad, op 1 juli 2012. -/
@[artikel "3"]
def art3_geldt (verzuimVanaf inwerking : Dag) : Bool := decide (inwerking ≤ verzuimVanaf)

/-! ## Eigenschappen -/

/-- **De bedragen op de knikpunten.** € 1.000 kost € 150, € 2.500 kost € 375, € 5.000 kost € 625, € 10.000 kost € 875 en € 200.000 kost € 2.775. -/
theorem art2_knikpunten : [100000, 250000, 500000, 1000000, 20000000].map art2_vergoeding = [15000, 37500, 62500, 87500, 277500] := by
  decide +kernel

private theorem tarief_stijgt (a b : Nat) (h : a ≤ b) : art2_lid1_tarief a ≤ art2_lid1_tarief b := by
  have m (n k c : Nat) : n * min (a - k) c ≤ n * min (b - k) c := Nat.mul_le_mul_left n (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (m 150 0 250000) (m 100 250000 250000)) (m 50 500000 500000))
    (m 10 1000000 19000000)) (Nat.mul_le_mul_left 5 (Nat.sub_le_sub_right h 20000000))

/-- Een hogere schuld kost nooit minder. -/
theorem art2_stijgt (a b : Nat) (h : a ≤ b) : art2_vergoeding a ≤ art2_vergoeding b := by
  have hd : art2_lid1_tarief a / 1000 ≤ art2_lid1_tarief b / 1000 := Nat.div_le_div_right (tarief_stijgt a b h)
  unfold art2_vergoeding
  generalize art2_lid1_tarief a / 1000 = x at *
  generalize art2_lid1_tarief b / 1000 = y at *
  generalize 677500 = m
  omega

/-- De vergoeding is nooit lager dan € 40. -/
theorem art2_minstens (h : Nat) : 4000 ≤ art2_vergoeding h := by
  unfold art2_vergoeding
  exact Nat.le_max_left _ _

/-- De vergoeding is nooit hoger dan € 6.775. -/
theorem art2_hoogstens (h : Nat) : art2_vergoeding h ≤ 677500 :=
  Nat.max_le.mpr ⟨by decide +kernel, Nat.min_le_left _ _⟩

/-- **Het laagste bedrag geldt tot en met € 266,73, het hoogste vanaf een miljoen.** -/
theorem art2_grenzen (h : Nat) : (h ≤ 26673 → art2_vergoeding h = 4000) ∧ art2_vergoeding 26674 = 4001 ∧
    (100000000 ≤ h → art2_vergoeding h = 677500) ∧ art2_vergoeding 99999999 = 677499 := by
  refine ⟨fun hh => Nat.le_antisymm ?_ (Nat.le_max_left _ _), by decide +kernel, fun hh => Nat.le_antisymm ?_ ?_, by decide +kernel⟩
  · exact Nat.le_trans (art2_stijgt h 26673 hh) (by decide +kernel)
  · exact Nat.max_le.mpr ⟨by decide +kernel, Nat.min_le_left _ _⟩
  · exact Nat.le_trans (by decide +kernel) (art2_stijgt 100000000 h hh)

/-- Elke volgende schijf is goedkoper; dan is het tarief over een som nooit hoger dan de tarieven samen. -/
private theorem schijven_optellen (k1 c1 c2 c3 a b : Nat) :
    let f (x : Nat) := 150 * min x k1 + 100 * min (x - k1) c1 + 50 * min (x - (k1 + c1)) c2 + 10 * min (x - (k1 + c1 + c2)) c3 +
      5 * (x - (k1 + c1 + c2 + c3))
    f (a + b) ≤ f a + f b := by
  intro f
  have e (x : Nat) : f x = 50 * min x k1 + 50 * min x (k1 + c1) + 40 * min x (k1 + c1 + c2) + 5 * min x (k1 + c1 + c2 + c3) + 5 * x := by
    simp only [f]; omega
  rw [e, e, e]
  omega

/-- **Schulden optellen is nooit duurder voor de schuldenaar** (art. 6:96 lid 7 BW: één aanmaning, en de hoofdsommen bij elkaar). Afgezien van de
afronding is het tarief over de som niet hoger dan de tarieven samen. -/
theorem art2_optellen (a b : Nat) : art2_lid1_tarief (a + b) ≤ art2_lid1_tarief a + art2_lid1_tarief b :=
  schijven_optellen 250000 250000 500000 19000000 a b

/-- **Vier rekeningen van € 50** kosten in één aanmaning € 40, en los € 160. -/
theorem art2_vierRekeningen : art2_vergoeding (4 * 5000) = 4000 ∧ 4 * art2_vergoeding 5000 = 16000 := by decide +kernel

/-- **Btw komt er alleen bij als de schuldeiser haar niet terugkrijgt en dat ook zegt.** Bij 21% wordt € 40 dan € 48,40. Een webwinkel die btw kan verrekenen, mag
haar niet doorberekenen. -/
theorem art2_lid3_wanneer (v p : Nat) (verklaard : Bool) : art2_lid3_metBtw (art2_vergoeding 5000) 21 true false true = 4840 ∧
    art2_lid3_metBtw v p true true verklaard = v ∧ art2_lid3_metBtw v p true false false = v ∧ art2_lid3_metBtw v p false false verklaard = v := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;> simp [art2_lid3_metBtw]

/-- **Een schuld die op 30 juni 2012 al te laat was, valt erbuiten**; een dag later geldt het besluit. -/
theorem art3_juli2012 : let inwerking := Datum.nr ⟨2012, 7, 1⟩
    art3_geldt (Datum.nr ⟨2012, 6, 30⟩) inwerking = false ∧ art3_geldt (Datum.nr ⟨2012, 7, 1⟩) inwerking = true := by decide +kernel

/-- **Drie gemiste termijnen in een half jaar** kosten los € 40, € 20 en € 20. In één aanmaning kosten zij samen € 40. -/
theorem art2a_drieTermijnen : ([0, 1, 2].map art2a_lid1_vergoeding).sum = 8000 ∧ art2a_lid2_vergoeding ([0, 1, 2].map art2a_lid1_vergoeding) = 4000 := by
  decide

end Wetgeving.BesluitVergoedingIncassokosten
