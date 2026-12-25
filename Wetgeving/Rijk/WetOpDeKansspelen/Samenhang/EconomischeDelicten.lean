import Wetgeving.Rijk.WetOpDeKansspelen.Titel6.Sancties

/-!
# Samenhang: de strafbepaling van de Wet op de kansspelen en de Wet op de economische delicten

Art. 36 lid 3 noemt de strafbare gedragingen economische delicten "in de zin van artikel 1, aanhef en onder 3°" van de Wet op de
economische delicten. Beide wetten sommen de verboden zelf op, dus de lijsten kunnen uit elkaar lopen. Voor art. 1 en 14 doen zij dat niet.
De lijst van de WED is ook gelezen in de toestand van 10 november 2026; het deel over kansspelen luidt daar hetzelfde.
-/

namespace Wetgeving.WetOpDeKansspelen

open WetEconomischeDelicten (Voorschrift Nummer)

/-- De overtreding als voorschrift van de Wet op de economische delicten. -/
def Overtreding.alsVoorschrift : Overtreding → Voorschrift
  | .art1_lid1 v => { wet := .wetOpDeKansspelen, artikel := nr!"1", lid := some 1, onder := some (match v with
      | .gelegenheidGeven => 'a' | .bevorderen => 'b' | .meespelen => 'c' | .misleiden => 'd') }
  | .vergunningvoorschrift => { wet := .wetOpDeKansspelen, artikel := nr!"1", lid := some 2 }
  | .lotenverkoop => { wet := .wetOpDeKansspelen, artikel := nr!"14" }

/-- Art. 36 lid 3: de Wet op de economische delicten komt voor elke overtreding op hetzelfde uit als art. 36. Of iets een misdrijf is, laat
die wet onder 3° aan art. 36 over. -/
@[artikel "36" 3]
theorem art36_lid3_alsWed (o : Overtreding) (opzet : Bool) :
    o.alsVoorschrift.feitsoort opzet (art36_strafbaar o opzet == some .misdrijf) = art36_strafbaar o opzet := by
  cases o with
  | art1_lid1 v => cases v <;> cases opzet <;> decide +kernel
  | _ => cases opzet <;> decide +kernel

/-- **Meespelen is strafbaar, maar geen economisch delict.** De Wet op de economische delicten noemt art. 1 lid 1 onder c niet; de straf
staat in art. 36a. -/
theorem meespelen_geenEconomischDelict (opzet : Bool) :
    (Overtreding.art1_lid1 .meespelen).alsVoorschrift.feitsoort opzet = none ∧
      strafbaarAls (.art1_lid1 .meespelen) opzet = some .overtreding := by
  cases opzet <;> decide +kernel

end Wetgeving.WetOpDeKansspelen
