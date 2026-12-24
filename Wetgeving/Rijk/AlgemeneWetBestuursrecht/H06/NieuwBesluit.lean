import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.MedeBetrekking

/-!
# Awb, art. 6:19: een nieuw besluit tijdens bezwaar of beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Vergelijkbare regels voor bijkomende beschikkingen staan in `MedeBetrekking.lean`.
-/

namespace Wetgeving.Awb

/-- Een besluit dat het bestreden besluit intrekt, wijzigt of vervangt (art. 6:19). -/
@[artikel "6:19"]
structure NieuwBesluit where
  /-- Lid 1: het trekt het bestreden besluit in, wijzigt het of vervangt het. -/
  intrekkingWijzigingOfVervanging : Bool
  /-- Lid 1: partijen hebben onvoldoende belang (oordeel). -/
  onvoldoendeBelang : Bool := false
  /-- Lid 2: het bezwaar of beroep kwam pas na het nieuwe besluit. Dat maakt geen verschil. -/
  rechtsmiddelDaarna : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:19 lid 1, 2 en 5: het nieuwe besluit loopt van rechtswege mee, ook zonder dat iemand het betwist. De
bestuursrechter kan het beroep daartegen verwijzen als behandeling elders gewenst is; in bezwaar kan dat niet. -/
@[artikel "6:19" 1, artikel "6:19" 2, artikel "6:19" 5]
def NieuwBesluit.lot (p : Procedure) (behandelingElders : Bool) (b : NieuwBesluit) : Meelot :=
  medeBetrekking p (b.intrekkingWijzigingOfVervanging && !b.onvoldoendeBelang) behandelingElders

/-- Art. 6:19 lid 2: of het bezwaar vóór of na het nieuwe besluit is gemaakt, doet er niet toe. -/
theorem art6_19_lid2_volgorde (p : Procedure) (e r : Bool) (b : NieuwBesluit) :
    { b with rechtsmiddelDaarna := r }.lot p e = b.lot p e := rfl

/-- Wat er met het nieuwe besluit en een los rechtsmiddel daartegen moet gebeuren (art. 6:19 lid 3 en 4). -/
@[artikel "6:19" 3, artikel "6:19" 4]
structure Art6_19_Afhandeling where
  /-- Lid 3: er loopt een beroep; het nieuwe besluit is onverwijld naar dat orgaan gestuurd. -/
  beroepLoopt : Bool
  onverwijldGestuurd : Bool
  /-- Lid 4: een ander orgaan kreeg een bezwaar- of beroepschrift tegen het nieuwe besluit, en zond dat door. -/
  eldersIngediend : Bool := false
  doorgezonden : Bool := false
  deriving DecidableEq, Repr

@[artikel "6:19" 3, artikel "6:19" 4]
def Art6_19_Afhandeling.inOrde (a : Art6_19_Afhandeling) : Bool :=
  (!a.beroepLoopt || a.onverwijldGestuurd) && (!a.eldersIngediend || a.doorgezonden)

/-- Art. 6:19 lid 6: het oude besluit kan nog worden vernietigd, ook al is het ingetrokken of vervangen, als de indiener
daar belang bij heeft, bijvoorbeeld voor schadevergoeding. -/
@[artikel "6:19" 6]
def art6_19_lid6_vernietigingMogelijk (ingetrokkenOfVervangen belang : Bool) : Bool := !ingetrokkenOfVervangen || belang

end Wetgeving.Awb
