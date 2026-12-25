import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Deelnemen
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten

/-!
# Wet op de kansspelen, art. 35a, 35b, 36 en 36a: boete en straf

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`), titel VIb en VIc.
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>

De artikelen noemen veel meer bepalingen. Hier staan alleen de overtredingen van art. 1 en 14. Meespelen heeft eigen, lichtere bepalingen:
art. 35b en 36a.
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

/-- Art. 35a lid 1: kan de Kansspelautoriteit een boete van de zesde categorie of een deel van de omzet opleggen? Het artikel noemt
"1, eerste lid, onder a, b en d, tweede lid" en 14. -/
@[artikel "35a" 1]
def art35a_beboetbaar : Overtreding → Bool
  | .art1_lid1 .meespelen => false
  | _ => true

/-- Art. 35b lid 2: voor "1, onder c" is de boete ten hoogste een bedrag van de derde categorie. -/
@[artikel "35b" 2]
def art35b_lid2_beboetbaar (o : Overtreding) : Bool := o == .art1_lid1 .meespelen

/-- Art. 35a lid 2 en 35b lid 2: de categorie van de hoogste bestuurlijke boete. Bij de zesde categorie mag het ook 10% van de omzet zijn,
als dat meer is. -/
@[artikel "35a" 2, artikel "35b" 2]
def hoogsteBoete (o : Overtreding) : Option WetboekVanStrafrecht.Boetecategorie :=
  if art35b_lid2_beboetbaar o then some .derde else if art35a_beboetbaar o then some .zesde else none

/-- Art. 36 leden 1 en 2: is de overtreding een economisch delict, en van welke soort? Onder a is een misdrijf als het opzettelijk gebeurt;
onder b en d en art. 14 zijn overtredingen. -/
@[artikel "36" 1, artikel "36" 2]
def art36_strafbaar (o : Overtreding) (opzettelijk : Bool) : Option WetboekVanStrafrecht.Feitsoort :=
  match o with
  | .art1_lid1 .gelegenheidGeven => some (if opzettelijk then .misdrijf else .overtreding)
  | .art1_lid1 .bevorderen | .art1_lid1 .misleiden | .lotenverkoop => some .overtreding
  | .art1_lid1 .meespelen | .vergunningvoorschrift => none

/-- Art. 36a leden 1 en 3: meespelen is een overtreding, met een geldboete van de derde categorie. -/
@[artikel "36a" 1, artikel "36a" 3]
def art36a_strafbaar (o : Overtreding) : Option WetboekVanStrafrecht.Feitsoort :=
  if o == .art1_lid1 .meespelen then some .overtreding else none

/-- Is de overtreding volgens art. 36 of 36a strafbaar? -/
def strafbaarAls (o : Overtreding) (opzettelijk : Bool) : Option WetboekVanStrafrecht.Feitsoort :=
  (art36_strafbaar o opzettelijk).or (art36a_strafbaar o)

/-- **Elk verbod van art. 1 lid 1 is te beboeten en strafbaar, ook meespelen.** De speler komt er lichter van af: hooguit de derde
categorie, en nooit een misdrijf. -/
theorem art1_altijdSanctie (v : Verbod) (opzet : Bool) :
    (hoogsteBoete (.art1_lid1 v)).isSome = true ∧ (strafbaarAls (.art1_lid1 v) opzet).isSome = true ∧
      (hoogsteBoete (.art1_lid1 v) = some .derde ↔ v = .meespelen) ∧
      (strafbaarAls (.art1_lid1 v) opzet = some .misdrijf ↔ v = .gelegenheidGeven ∧ opzet = true) := by
  cases v <;> cases opzet <;> decide

end Wetgeving.WetOpDeKansspelen
