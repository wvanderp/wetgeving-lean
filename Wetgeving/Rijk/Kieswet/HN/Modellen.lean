import Wetgeving.Rijk.Kieswet.HA.Begrippen

/-!
# Kieswet: wie de modellen voor formulieren en processen-verbaal vaststelt

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Sinds 1 januari 2026 stelt de Kiesraad de modellen vast voor alles wat een
uitkomst vastlegt; de minister moet ze goedkeuren (Stb. 2025, 270). De modellen zelf ontbreken.
-/

namespace Wetgeving.Kieswet

/-- Wie een model vaststelt. -/
inductive Modelgever where
  /-- Bij ministeriële regeling. -/
  | minister
  /-- Bij regeling van de Kiesraad; het model "behoeft de goedkeuring" van de minister. -/
  | kiesraadMetGoedkeuring
  /-- Bij regeling van de Kiesraad, zonder goedkeuring (art. Ea 6 lid 2). -/
  | kiesraad
  deriving DecidableEq, Repr

/-- De modellen voor de stukken waarin een uitkomst of opvolging staat, per artikel. -/
@[artikel "N 10" 3, artikel "N 29" 4, artikel "Na 14" 5, artikel "Na 31" 3, artikel "O 7" 3, artikel "O 15" 6, artikel "O 20" 3, artikel "P 1e" 7,
  artikel "P 1f" 6, artikel "P 22" 3, artikel "T 11" 5, artikel "W 1" 6, artikel "W 2" 3, artikel "W 4" 2, artikel "Ea 6" 2]
def modelgevers : List (String × Modelgever) :=
  ["N 10", "N 29", "Na 14", "Na 31", "O 7", "O 20", "P 1e", "P 1f", "P 22", "T 11", "W 1", "W 2", "W 4"].map (·, .kiesraadMetGoedkeuring) ++
    [("O 15", .minister), ("Ea 6", .kiesraad)]

/-- Mag dit model worden gebruikt? -/
@[artikel "N 10" 3]
def Modelgever.geldig (m : Modelgever) (vastgesteld goedgekeurd : Bool) : Bool :=
  vastgesteld && (goedgekeurd || m != .kiesraadMetGoedkeuring)

/-- **Eén proces-verbaal bleef bij de minister.** Laat het nationaal briefstembureau een briefstembureau opnieuw tellen, dan maakt de minister het
model (art. O 15 lid 6), terwijl het model van de eerste telling (N 29) en van de correctie (Na 14) van de Kiesraad komt. -/
theorem art_O15_bleefBijMinister :
    (modelgevers.filter (·.2 == .minister)).map (·.1) = ["O 15"] ∧ modelgevers.contains ("N 29", .kiesraadMetGoedkeuring) = true ∧
      modelgevers.contains ("Na 14", .kiesraadMetGoedkeuring) = true := by decide

/-- Zonder goedkeuring van de minister geldt van de Kiesraad alleen het model voor de verklaring over de apparatuur (art. Ea 6). -/
theorem modelgevers_zonderGoedkeuring :
    (modelgevers.filter fun m => m.2 != .minister && m.2.geldig true false).map (·.1) = ["Ea 6"] := by decide

end Wetgeving.Kieswet
