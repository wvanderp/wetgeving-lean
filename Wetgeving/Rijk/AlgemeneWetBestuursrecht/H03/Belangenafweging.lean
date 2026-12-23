import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen

/-!
# Awb, art. 3:1 lid 2 en 3:4: belangenafweging, ook bij feitelijk handelen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 3:1 lid 2: "Op andere handelingen van bestuursorganen dan besluiten zijn de afdelingen 3.2 tot en
met 3.4 van overeenkomstige toepassing, voor zover de aard van de handelingen zich daartegen niet verzet." -/
@[artikel "3:1" 2]
def art3_1_lid2_overeenkomstig (f : Besluitfeiten) (aardVerzetZich : Prop) : Prop :=
  f.doorBestuursorgaan ∧ ¬ art1_3_besluit f ∧ ¬ aardVerzetZich

/-- Een afweging van belangen volgens art. 3:4. -/
@[artikel "3:4"]
structure Belangenafweging where
  /-- Lid 1: de rechtstreeks betrokken belangen zijn afgewogen. -/
  afgewogen : Bool
  /-- Lid 1, slot: een wettelijk voorschrift of de aard van de bevoegdheid beperkt de afweging, en wat
  overbleef is afgewogen. -/
  beperktEnAfgewogen : Bool := false
  /-- Lid 2: de nadelige gevolgen zijn onevenredig in verhouding tot de te dienen doelen (open norm). -/
  onevenredig : Bool
  deriving DecidableEq, Repr

/-- Art. 3:4 lid 1. -/
@[artikel "3:4" 1]
def art3_4_lid1_afgewogen (b : Belangenafweging) : Bool := b.afgewogen || b.beperktEnAfgewogen

/-- Art. 3:4 lid 2. -/
@[artikel "3:4" 2]
def art3_4_lid2_evenredig (b : Belangenafweging) : Bool := !b.onevenredig

/-- Art. 3:4: de afweging voldoet aan beide leden. -/
@[artikel "3:4"]
def art3_4_voldaan (b : Belangenafweging) : Bool := art3_4_lid1_afgewogen b && art3_4_lid2_evenredig b

end Wetgeving.Awb
