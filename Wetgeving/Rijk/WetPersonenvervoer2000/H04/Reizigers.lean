import Wetgeving.Rijk.BesluitPersonenvervoer2000.H04.Orde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wet personenvervoer 2000, art. 72, 73 en 101: gedrag van reizigers

Bron: BWBR0011470, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0011470/2026-07-01>

Wat de orde verstoort, staat in art. 52 van het Besluit personenvervoer 2000; hoe een vervoerder aanwijzingen geeft in art. 53.
-/

namespace Wetgeving.WetPersonenvervoer2000

open BesluitPersonenvervoer2000

/-- Art. 72: waar de regel geldt. -/
@[artikel "72"]
inductive Art72_Plaats where
  /-- Auto, bus, trein, metro of tram. -/
  | voertuig
  /-- Station, halte of andere voorziening, met perrons, trappen, tunnels en liften. -/
  | station
  /-- "in de onmiddellijke nabijheid" daarvan (open norm). -/
  | vlakBijStation
  | elders
  deriving DecidableEq, Repr

/-- Art. 72: de orde verstoren in of vlak bij het openbaar vervoer. -/
@[artikel "72"]
def art72_verboden (p : Art72_Plaats) (g : Art52_Gedraging) (toestemming : Bool := false) : Bool :=
  p != .elders && art52_verstoring g toestemming

/-- Een aanwijzing van de vervoerder, zoals "geen alcohol" in de reisregels. -/
@[artikel "73"]
structure Aanwijzing where
  vorm : Art53_Vorm := .beeldOfGeschrift
  /-- Duidelijk kenbaar gemaakt. -/
  kenbaar : Bool
  /-- Zij gaat over orde, rust, veiligheid of een goede bedrijfsgang. -/
  overOrde : Bool := true
  deriving DecidableEq, Repr

/-- Art. 73: iedereen moet zulke aanwijzingen opvolgen. -/
@[artikel "73"]
def art73_verboden (a : Aanwijzing) (opgevolgd : Bool) : Bool :=
  art53_aanwijzing a.vorm a.kenbaar && a.overOrde && !opgevolgd

/-- Art. 101 lid 1: ten hoogste twee maanden hechtenis of een geldboete van de tweede categorie. -/
@[artikel "101" 1]
def art101_lid1_straf : WetboekVanStrafrecht.Strafbedreiging :=
  WetboekVanStrafrecht.hechtenisOfBoete (.maanden 2) .tweede

/-- **Een blikje bier in de metro is alleen verboden als de vervoerder dat duidelijk zegt.** Dan is het een overtreding met een boete
van ten hoogste € 5.500. -/
theorem blikjeBier (p : Art72_Plaats) (kenbaar : Bool) :
    art72_verboden p .drinken = false ∧ art73_verboden { kenbaar } false = kenbaar ∧
    art101_lid1_straf.maximumGeldboete .overtreding = 5500 := by
  refine ⟨?_, ?_, by decide⟩
  · simp [art72_verboden, art52_verstoring]
  · simp [art73_verboden, art53_aanwijzing]

/-- Kennelijk dronken zijn is verboden in elk voertuig, op elk station en er vlak bij, wat de reisregels ook zeggen. -/
theorem dronkenInHetOV (p : Art72_Plaats) : art72_verboden p .d_kennelijkDronken = (p != .elders) := by
  cases p <;> decide

end Wetgeving.WetPersonenvervoer2000
