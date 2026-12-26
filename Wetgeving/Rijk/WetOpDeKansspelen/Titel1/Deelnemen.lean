import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel

/-!
# Wet op de kansspelen, art. 1: de verboden, en meespelen zonder vergunning

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`).
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>
-/

namespace Wetgeving.WetOpDeKansspelen

/-- De vier verboden van art. 1 lid 1. -/
@[artikel "1" 1]
inductive Verbod where
  /-- Onder a: gelegenheid geven zonder vergunning. -/
  | gelegenheidGeven
  /-- Onder b: deelneming bevorderen, ook aan een spel in het buitenland. -/
  | bevorderen
  /-- Onder c: meespelen, "wetende dat voor het geven daarvan geen vergunning ingevolge deze wet is verleend". -/
  | meespelen
  /-- Onder d: opzettelijk doen alsof er een vergunning is. -/
  | misleiden
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder c en lid 3: meespelen is verboden als het spel zonder vergunning wordt gegeven en de speler dat weet.
Een toezichthouder die een bevoegdheid van art. 34c rechtmatig gebruikt, valt erbuiten. -/
@[artikel "1" 1, artikel "1" 3]
def art1_lid1_c_meespelenVerboden (g : Gelegenheid) (vergunning wetend : Bool) (toezichthouder : Bool := false) : Bool :=
  art1_lid1_a_verboden g vergunning && wetend && !toezichthouder

/-- **Wie meespeelt in een spel met vergunning, overtreedt art. 1 niet.** -/
theorem art1_metVergunning (g : Gelegenheid) (wetend toezicht : Bool) :
    art1_lid1_a_verboden g true = false ∧ art1_lid1_c_meespelenVerboden g true wetend toezicht = false := by
  simp [art1_lid1_c_meespelenVerboden, art1_lid1_a_verboden]

/-- De speler is alleen in overtreding als de aanbieder dat ook is, en alleen als hij het weet. -/
theorem art1_c_vraagtWeten (g : Gelegenheid) (v w t : Bool) (h : art1_lid1_c_meespelenVerboden g v w t = true) :
    art1_lid1_a_verboden g v = true ∧ w = true := by
  simp only [art1_lid1_c_meespelenVerboden, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

end Wetgeving.WetOpDeKansspelen
