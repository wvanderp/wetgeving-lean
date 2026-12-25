import Basis.Verwijzing

/-!
# Besluit personenvervoer 2000, art. 52 en 53: orde in het openbaar vervoer

Bron: BWBR0011982, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0011982/2025-07-01>

Uitwerking van art. 72 en 73 van de Wet personenvervoer 2000.
-/

namespace Wetgeving.BesluitPersonenvervoer2000

/-- Art. 52 lid 1: gedrag dat de orde, rust, veiligheid of een goede bedrijfsgang verstoort. -/
@[artikel "52" 1]
inductive Art52_Gedraging where
  | a_bedieningOfPersoneelHinderen
  | b_voorzieningMisbruiken
  | c_ietsUitVoertuigWerpen
  /-- d: "zich in kennelijke staat van dronkenschap of onder kennelijke invloed van verdovende middelen bevinden". -/
  | d_kennelijkDronken
  | e_vuurwerkOfHinderlijkGeluid
  | f_beroepUitoefenen
  | g_reclameOfBedelen
  | h_hinderlijkeZakenMeenemen
  /-- i: roken waar de vervoerder dat niet toestaat. -/
  | i_roken (verbodenDoorVervoerder : Bool)
  | j_opGeslotenStation
  | k_andereWeg
  /-- l: andere hinder, gevaar, verontreiniging of beschadiging. -/
  | l_andereHinder
  /-- Niet genoemd: gewoon een drankje drinken. -/
  | drinken
  deriving DecidableEq, Repr

/-- Art. 52: verstoort dit de orde? Lid 2: niet als de vervoerder toestemming gaf. -/
@[artikel "52" 1, artikel "52" 2]
def art52_verstoring (g : Art52_Gedraging) (toestemming : Bool := false) : Bool :=
  !toestemming && match g with
    | .i_roken verboden => verboden
    | .drinken => false
    | _ => true

/-- Art. 53: ook borden, pictogrammen en teksten van de vervoerder zijn aanwijzingen, als zij kenbaar zijn gemaakt. -/
@[artikel "53"]
inductive Art53_Vorm where
  | mondeling | beeldOfGeschrift
  deriving DecidableEq, Repr

@[artikel "53"]
def art53_aanwijzing (_vorm : Art53_Vorm) (kenbaar : Bool) : Bool := kenbaar

/-- **Dronken zijn is altijd verboden in het openbaar vervoer, drinken op zich niet.** Voor een alcoholverbod is een aanwijzing van de
vervoerder nodig. -/
theorem art52_dronkenNietDrinken :
    art52_verstoring .d_kennelijkDronken = true ∧ art52_verstoring .drinken = false := by decide

end Wetgeving.BesluitPersonenvervoer2000
