import Basis.Kalender
import Basis.Verwijzing

/-!
# Kostenwet invordering rijksbelastingen, art. 2, 3 en 7: kosten van aanmaning en dwangbevel, en bezwaar daartegen

Bron: BWBR0002645, toestand 2026-01-01. Art. 2, 3 lid 1 en 7 lid 1.
<https://wetten.overheid.nl/BWBR0002645/2026-01-01>

De bedragen veranderen elk jaar op 1 januari (art. 8). Het tarief van een eerder jaar blijft nodig voor een aanmaning of dwangbevel uit
dat jaar; de bedragen van 2022 tot en met 2025 komen uit de toestand van 1 januari van dat jaar.
-/

namespace Wetgeving.KostenwetInvorderingRijksbelastingen

/-- De twee bedragen van art. 2, in euro. De grens van € 454 wordt niet aangepast (art. 8 lid 1). -/
@[artikel "2", artikel "8" 1]
structure Aanmaningstarief where
  /-- Bij een gevorderde som tot € 454. -/
  laag : Nat
  /-- Bij een gevorderde som van € 454 of meer. -/
  hoog : Nat
  deriving DecidableEq, Repr

@[artikel "2"] def tarief2022 : Aanmaningstarief := ⟨8, 18⟩
@[artikel "2"] def tarief2023 : Aanmaningstarief := ⟨8, 18⟩
@[artikel "2"] def tarief2024 : Aanmaningstarief := ⟨9, 19⟩
@[artikel "2"] def tarief2025 : Aanmaningstarief := ⟨9, 21⟩
@[artikel "2"] def tarief2026 : Aanmaningstarief := ⟨10, 22⟩

/-- Art. 2 en 8 lid 1: het tarief in een kalenderjaar; `none`: niet nagegaan. -/
@[artikel "2", artikel "8" 1]
def aanmaningstarief : Nat → Option Aanmaningstarief
  | 2022 => some tarief2022
  | 2023 => some tarief2023
  | 2024 => some tarief2024
  | 2025 => some tarief2025
  | 2026 => some tarief2026
  | _ => none

/-- Art. 2: de kosten van een aanmaning in euro; de gevorderde som is in eurocent. -/
@[artikel "2"]
def art2_aanmaningskosten (t : Aanmaningstarief) (gevorderdCent : Nat) : Nat :=
  if gevorderdCent < 45400 then t.laag else t.hoog

/-- De bedragen van art. 3 lid 1, in euro. De € 45 van de stappen wordt niet aangepast (art. 8 lid 1). -/
@[artikel "3" 1, artikel "8" 1]
structure Dwangbeveltarief where
  basis : Nat
  /-- Per geheel bedrag van € 45 boven de eerste € 45. -/
  perStap : Nat
  hoogstens : Nat
  deriving DecidableEq, Repr

/-- Art. 3 en 8 lid 1: het tarief in een kalenderjaar; `none`: niet nagegaan. -/
@[artikel "3" 1, artikel "8" 1]
def dwangbeveltarief : Nat → Option Dwangbeveltarief
  | 2022 => some ⟨45, 4, 13449⟩
  | 2023 => some ⟨46, 4, 13745⟩
  | 2024 => some ⟨49, 4, 14597⟩
  | 2025 => some ⟨53, 5, 15677⟩
  | 2026 => some ⟨56, 5, 16524⟩
  | _ => none

/-- Art. 3 lid 1: de kosten van het betekenen van een dwangbevel met bevel tot betaling, in euro; de gevorderde som is in eurocent. -/
@[artikel "3" 1]
def art3_lid1_dwangbevel (t : Dwangbeveltarief) (gevorderdCent : Nat) : Nat :=
  min (t.basis + t.perStap * ((gevorderdCent - 4500) / 4500)) t.hoogstens

/-- De kosten zijn nooit hoger dan het maximum en nooit lager dan de basis (als die onder het maximum ligt). -/
theorem art3_lid1_grenzen (t : Dwangbeveltarief) (som : Nat) (h : t.basis ≤ t.hoogstens) :
    t.basis ≤ art3_lid1_dwangbevel t som ∧ art3_lid1_dwangbevel t som ≤ t.hoogstens := by
  simp only [art3_lid1_dwangbevel]; omega

/-- **Wie € 500 schuldig blijft, betaalt in 2026 eerst € 22 en daarna nog € 106.** Zo'n schuld telt tien hele stappen van € 45 boven de
eerste. In 2024 was dat € 19 en € 89. -/
theorem kosten_vijfhonderd :
    (aanmaningstarief 2026).map (art2_aanmaningskosten · 50000) = some 22 ∧
    (dwangbeveltarief 2026).map (art3_lid1_dwangbevel · 50000) = some 106 ∧
    (aanmaningstarief 2024).map (art2_aanmaningskosten · 50000) = some 19 ∧
    (dwangbeveltarief 2024).map (art3_lid1_dwangbevel · 50000) = some 89 := by decide

/-- Elk bedrag gaat elk jaar omhoog of blijft gelijk, en het tarief van 2026 is hoger dan dat van 2025. -/
theorem tarieven_stijgen :
    (∀ j ∈ [2022, 2023, 2024, 2025], ∀ a ∈ aanmaningstarief j, ∀ b ∈ aanmaningstarief (j + 1), a.laag ≤ b.laag ∧ a.hoog ≤ b.hoog) ∧
    (∀ j ∈ [2022, 2023, 2024, 2025], ∀ a ∈ dwangbeveltarief j, ∀ b ∈ dwangbeveltarief (j + 1),
      a.basis < b.basis ∧ a.perStap ≤ b.perStap ∧ a.hoogstens < b.hoogstens) ∧
    tarief2025.laag < tarief2026.laag ∧ tarief2025.hoog < tarief2026.hoog := by decide

/-- Art. 7 lid 1: tegen in rekening gebrachte kosten staat bezwaar open bij de ontvanger voor degene van wie zij
worden gevorderd, behalve als zij voortvloeien uit de gerechtelijke tenuitvoerlegging van het dwangbevel. Op bezwaar
en beroep is hoofdstuk V AWR van overeenkomstige toepassing. -/
@[artikel "7" 1]
def art7_lid1_bezwaarMogelijk (vanHemGevorderd uitGerechtelijkeTenuitvoerlegging : Bool) : Bool :=
  vanHemGevorderd && !uitGerechtelijkeTenuitvoerlegging

/-- Art. 7 lid 2: de stelling dat de aanslag, aanmaning of het dwangbevel niet is ontvangen, helpt alleen als aannemelijk is dat de ontvangst
redelijkerwijs moet worden betwijfeld. -/
@[artikel "7" 2]
def art7_lid2_grondTelt (nietOntvangenGesteld twijfelAannemelijk : Bool) : Bool := !nietOntvangenGesteld || twijfelAannemelijk

/-- Alleen zeggen dat de aanmaning niet kwam, is niet genoeg, ook niet voor wie bezwaar mag maken. -/
theorem art7_nietOntvangen (betrokkene gerechtelijk twijfel : Bool) :
    (art7_lid1_bezwaarMogelijk betrokkene gerechtelijk && art7_lid2_grondTelt true twijfel) = true ↔
      betrokkene = true ∧ gerechtelijk = false ∧ twijfel = true := by
  cases betrokkene <;> cases gerechtelijk <;> cases twijfel <;> decide

end Wetgeving.KostenwetInvorderingRijksbelastingen
