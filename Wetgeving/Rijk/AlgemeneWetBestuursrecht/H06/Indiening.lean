import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Rechtsbescherming

/-!
# Awb, art. 6:4: waar een bezwaar- of beroepschrift wordt ingediend

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 6:4: bezwaar bij het orgaan dat het besluit nam (lid 1), administratief beroep bij het beroepsorgaan (lid 2),
beroep bij de bestuursrechter zelf (lid 3). -/
@[artikel "6:4" 1, artikel "6:4" 2, artikel "6:4" 3]
def art6_4_indienenBij {O : Type} (genomenDoor beroepsorgaan : O) : Rechtsmiddel → Art1_5_GevraagdBij O
  | .bezwaar => .bestuursorgaan genomenDoor
  | .administratiefBeroep => .bestuursorgaan beroepsorgaan
  | .beroepBijBestuursrechter => .bestuursrechter

end Wetgeving.Awb
