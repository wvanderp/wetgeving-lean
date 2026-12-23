import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 332, 339 en 402: hoger beroep en cassatie

Bron: BWBR0001827, toestand 1 januari 2024 (`BWBR0001827_2024-01-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001827/2024-02-09>

De Algemene termijnenwet verschuift een einddag in het weekend of op een feestdag.
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

open AlgemeneTermijnenwet (Termijnduur einddag)

/-- Het beloop van de vordering in eerste aanleg. -/
@[artikel "332" 1]
inductive Beloop where
  | bepaald (centen : Nat)
  /-- Een vordering van onbepaalde waarde, zoals een gebod; met of zonder duidelijke aanwijzingen dat zij
  hooguit € 1750 waard is. -/
  | onbepaald (duidelijkHoogstens1750 : Bool)
  deriving DecidableEq, Repr

/-- Art. 332 lid 1: hoger beroep staat open. -/
@[artikel "332" 1]
def art332_lid1_appellabel : Beloop → Bool
  | .bepaald c => decide (175000 < c)
  | .onbepaald laag => !laag

/-- Art. 339 lid 1 en 2: drie maanden, bij een vonnis in kort geding vier weken. -/
@[artikel "339"]
def art339_termijn (kortGeding : Bool) : Termijnduur := if kortGeding then .weken 4 else .maanden 3

/-- Art. 339: het hoger beroep is op tijd ingesteld. -/
@[artikel "339"]
def art339_opTijd (kortGeding : Bool) (vonnis ingesteld : Dag) : Bool :=
  (einddag vonnis (art339_termijn kortGeding)).any fun e => decide (ingesteld ≤ e)

/-- Art. 402 lid 1 en 2: drie maanden, of het dubbele van een kortere termijn voor hoger beroep. -/
@[artikel "402"]
def art402_termijn (kortGeding : Bool) : Termijnduur := if kortGeding then .weken 8 else .maanden 3

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
