import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Deelnemen
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten

/-!
# Wet op de kansspelen, art. 35a en 36: boete en straf

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`), titel VIb en VIc.
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>

Beide artikelen noemen veel meer bepalingen. Hier staan alleen de overtredingen van art. 1 en 14.
-/

namespace Wetgeving.WetOpDeKansspelen

/-- Een overtreding van art. 1 of art. 14. -/
inductive Overtreding where
  | art1_lid1 (v : Verbod)
  /-- Art. 1 lid 2: handelen in strijd met de voorschriften van de vergunning. -/
  | vergunningvoorschrift
  /-- Art. 14: zonder machtiging beroepsmatig staatsloten verkopen. -/
  | lotenverkoop
  deriving DecidableEq, Repr

/-- Art. 35a lid 1: kan de Kansspelautoriteit een boete geven? Het artikel noemt "1, eerste lid, onder a, b en d, tweede lid"
en 14. -/
@[artikel "35a" 1]
def art35a_beboetbaar : Overtreding → Bool
  | .art1_lid1 .meespelen => false
  | _ => true

/-- Art. 36 leden 1 en 2: is de overtreding strafbaar, en als wat? Onder a is een misdrijf als het opzettelijk gebeurt;
onder b en d en art. 14 zijn overtredingen. -/
@[artikel "36" 1, artikel "36" 2]
def art36_strafbaar (o : Overtreding) (opzettelijk : Bool) : Option WetboekVanStrafrecht.Feitsoort :=
  match o with
  | .art1_lid1 .gelegenheidGeven => some (if opzettelijk then .misdrijf else .overtreding)
  | .art1_lid1 .bevorderen | .art1_lid1 .misleiden | .lotenverkoop => some .overtreding
  | .art1_lid1 .meespelen | .vergunningvoorschrift => none

/-- **Meespelen in een illegaal kansspel is verboden, maar deze wet verbindt er geen boete of straf aan.** Het is het enige verbod van
art. 1 lid 1 waarvoor dat geldt. -/
theorem meespelen_zonderSanctie (v : Verbod) :
    (art35a_beboetbaar (.art1_lid1 v) = false ∧ ∀ o, art36_strafbaar (.art1_lid1 v) o = none) ↔ v = .meespelen := by
  cases v <;> simp [art35a_beboetbaar, art36_strafbaar]

end Wetgeving.WetOpDeKansspelen
