import Basis.Verwijzing

/-!
# Omgevingswet, art. 2.13 en 2.15: omgevingswaarden voor de veiligheid van waterkeringen

Bron: BWBR0037885, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0037885/2026-07-01>

Alleen wat de Waterwet nodig heeft: art. 2.13 lid 1 onder a en 2, en art. 2.15 lid 1 onder d en e en 3 tot en met 6.
-/

namespace Wetgeving.Omgevingswet

/-- De soorten waterkeringen waarvoor een omgevingswaarde verplicht is. -/
@[artikel "2.13" 1, artikel "2.15" 1]
inductive Waterkering where
  /-- Art. 2.15 lid 1 onder d. -/
  | primair
  /-- Art. 2.15 lid 1 onder e: een andere, in beheer bij het Rijk. -/
  | anderVanRijk
  /-- Art. 2.13 lid 1 onder a: een andere, niet van het Rijk en in de omgevingsverordening aangewezen. -/
  | anderAangewezen
  deriving DecidableEq, Repr

/-- Waarin een omgevingswaarde staat. -/
inductive Omgevingswaardebron where
  | algemeneMaatregelVanBestuur | omgevingsverordening
  deriving DecidableEq, Repr

/-- Art. 2.13 lid 1 en 2.15 lid 1: wie de veiligheid van de kering normeert. -/
@[artikel "2.13" 1, artikel "2.15" 1]
def Waterkering.omgevingswaardeIn : Waterkering → Omgevingswaardebron
  | .primair | .anderVanRijk => .algemeneMaatregelVanBestuur
  | .anderAangewezen => .omgevingsverordening

/-- Het lid van art. 2.13 of 2.15 dat over nadere regels gaat: hoe de overstromingskans of de sterkte wordt bepaald. -/
@[artikel "2.13" 2, artikel "2.15" 4, artikel "2.15" 5]
def Waterkering.nadereRegels : Waterkering → String × Nat
  | .primair => ("2.15", 4)
  | .anderVanRijk => ("2.15", 5)
  | .anderAangewezen => ("2.13", 2)

/-- Art. 2.15 lid 6: na hoeveel jaar de nadere regels uiterlijk worden herzien; `none`: er is geen termijn. -/
@[artikel "2.15" 6]
def Waterkering.herzienBinnenJaar : Waterkering → Option Nat
  | .primair => some 12
  | .anderVanRijk | .anderAangewezen => none

/-- Art. 2.15 lid 3: voldoet het beschermingsniveau achter een primaire waterkering? De kans om in 2050 door een overstroming te overlijden is hoogstens 1 op `kans` per jaar. `zwaarder`: grote groepen slachtoffers, substantiële schade of uitval van vitale infrastructuur; dan moet het
hoger zijn dan 1 op 100.000. -/
@[artikel "2.15" 3]
def art2_15_lid3_voldoet (kans : Nat) (zwaarder : Bool) : Bool := if zwaarder then decide (100000 < kans) else decide (100000 ≤ kans)

/-- **Iedereen achter een primaire kering krijgt dezelfde basisveiligheid: 1 op 100.000 per jaar.** Waar veel slachtoffers dreigen, is dat niet genoeg. Voor andere keringen bepaalt het Rijk of de provincie zelf hoe veilig zij zijn. -/
theorem waterkering_normen (k : Waterkering) : art2_15_lid3_voldoet 100000 false = true ∧ art2_15_lid3_voldoet 99999 false = false ∧ art2_15_lid3_voldoet 100000 true = false ∧ art2_15_lid3_voldoet 100001 true = true ∧
    (k.omgevingswaardeIn = .omgevingsverordening ↔ k = .anderAangewezen) ∧ (k.herzienBinnenJaar.isSome = true ↔ k = .primair) ∧ Waterkering.primair.herzienBinnenJaar = some 12 ∧
    (k.nadereRegels.1 = "2.15" ↔ k.omgevingswaardeIn = .algemeneMaatregelVanBestuur) := by cases k <;> decide

end Wetgeving.Omgevingswet
