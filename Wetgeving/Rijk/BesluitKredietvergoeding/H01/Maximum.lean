import Wetgeving.Rijk.BesluitWettelijkeRente.H01.Rente

/-!
# Besluit kredietvergoeding: art. 3, 4, 16 en 16a

Bron: BWBR0005233, toestand 1 juli 2024. <https://wetten.overheid.nl/BWBR0005233/2024-07-01>

Percentages in honderdsten van een procent.
-/

namespace Wetgeving.BesluitKredietvergoeding

open BesluitWettelijkeRente (art1_wettelijkeRente)

/-- Art. 3: mag de vergoeding over een tijdvak op dag `d` in rekening worden gebracht? Pas nadat de laatste dag ervan is verstreken. -/
@[artikel "3"]
def art3_magInRekening (laatsteDagTijdvak d : Dag) : Bool := decide (laatsteDagTijdvak < d)

/-- Art. 4: het hoogste effectieve percentage per jaar: "de wettelijke rente verhoogd met 8 procentpunten". -/
@[artikel "4"]
def art4_maximum (wettelijkeRente : Nat) : Nat := wettelijkeRente + 800

/-- Of de vergoeding vaststaat of kan wijzigen (art. 1 onder e en f en art. 16). -/
@[artikel "1", artikel "16"]
inductive Vergoedingsvorm where
  /-- a: vast; de dag waarop de overeenkomst is aangegaan. -/
  | vast (aangegaan : Dag)
  /-- b: variabel; de dag waarop de hoogte het laatst is gewijzigd, of anders die van het aangaan. -/
  | variabel (laatstGewijzigd : Dag)
  deriving DecidableEq, Repr

/-- Art. 16: de dag waarvan de wettelijke rente telt. -/
@[artikel "16"]
def Vergoedingsvorm.meetdag : Vergoedingsvorm → Dag
  | .vast d | .variabel d => d

/-- Art. 4 met art. 16: het hoogste percentage voor deze overeenkomst. -/
@[artikel "4", artikel "16"]
def Vergoedingsvorm.maximum (v : Vergoedingsvorm) : Nat := art4_maximum (art1_wettelijkeRente v.meetdag)

/-- Art. 16a: hoeft de vergoeding niet apart te worden getoetst, omdat het jaarlijks kostenpercentage al niet hoger is dan het maximum? -/
@[artikel "16a" 1, artikel "16a" 2]
def Vergoedingsvorm.toetsVervalt (v : Vergoedingsvorm) (jkp : Nat) : Bool := decide (jkp ≤ v.maximum)

/-- **In 2025 mocht een lening hoogstens 14% kosten, in 2026 hoogstens 12%.** Een vaste rente uit 2025 mag blijven; wie een variabele rente in 2026 wijzigt, valt onder het nieuwe maximum. -/
theorem art16_vastOfVariabel : (Vergoedingsvorm.vast (Datum.nr ⟨2025, 6, 1⟩)).maximum = 1400 ∧ (Vergoedingsvorm.vast (Datum.nr ⟨2026, 6, 1⟩)).maximum = 1200 ∧ (Vergoedingsvorm.variabel (Datum.nr ⟨2026, 6, 1⟩)).maximum = 1200 ∧
    (Vergoedingsvorm.vast (Datum.nr ⟨2025, 6, 1⟩)).toetsVervalt 1400 = true ∧ (Vergoedingsvorm.variabel (Datum.nr ⟨2026, 6, 1⟩)).toetsVervalt 1201 = false := by decide +kernel

/-- **Rente vooraf inhouden mag niet**, ook niet op de laatste dag van de maand waarover zij loopt. -/
theorem art3_nietVooraf (l d : Dag) (h : d ≤ l) : art3_magInRekening l d = false ∧ art3_magInRekening l (l + 1) = true := by
  simp [art3_magInRekening, Nat.not_lt.mpr h]

end Wetgeving.BesluitKredietvergoeding
