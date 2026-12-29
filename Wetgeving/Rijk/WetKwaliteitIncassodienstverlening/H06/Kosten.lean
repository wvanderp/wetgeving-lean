import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Toelating

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 6: wie de kosten betaalt (art. 20)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

De hoogte van het tarief staat in lagere regels, die nog niet zijn uitgewerkt.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-- Wie de kosten van een taak draagt. -/
@[artikel "20" 1]
inductive Kostendrager where
  /-- Onder a: alle ingeschreven bureaus. -/
  | ingeschrevenen
  /-- Onder b: degene die de aanvraag doet. -/
  | aanvrager
  deriving DecidableEq, Repr

/-- Art. 20 lid 1: de kostendrager voor de uitvoering van een artikel. Van art. 14, 15 en 16 gaat het om lid 1, het werk van de minister. `none`: niet doorberekend. -/
@[artikel "20" 1]
def art20_lid1_kostendrager (artikel : Nat) : Option Kostendrager :=
  if artikel ∈ [3, 8, 9, 10, 14, 15, 16, 17, 19] then some .ingeschrevenen else if artikel ∈ [5, 6, 7] then some .aanvrager else none

/-- Wat er gebeurt als de kosten niet worden betaald: de registratie vervalt (art. 3 lid 6), of de aanvraag blijft liggen (art. 6 lid 1 onder d). -/
@[artikel "20" 1]
def art20_nietBetaald : Kostendrager → Registerstand
  | .ingeschrevenen => art3_lid6_stand .geregistreerd false
  | .aanvrager => .nooitGeregistreerd

/-- **Wie niet betaalt, mag niet werken**, welke rekening het ook is: het verbod van art. 4 geldt dan. Een aanvraag blijft liggen zolang de kosten openstaan. -/
theorem art20_nietBetaaldNietWerken (k : Kostendrager) (as : List Antecedent) : art4_verboden true { stand := art20_nietBetaald k } = true ∧
    art6_lid1_buitenBehandeling as false = true := by
  refine ⟨by cases k <;> decide, by simp [art6_lid1_buitenBehandeling]⟩

/-- **Een nieuwe bestuurder toevoegen kost de aanvrager niets apart** (art. 8): alle ingeschrevenen betalen dat samen. De eerste inschrijving (art. 5) betaalt hij zelf. -/
theorem art20_wijziging : art20_lid1_kostendrager 8 = some .ingeschrevenen ∧ art20_lid1_kostendrager 5 = some .aanvrager ∧ art20_lid1_kostendrager 18 = none := by
  decide

end Wetgeving.WetKwaliteitIncassodienstverlening
