import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6, art. 6:162: onrechtmatige daad

Bron: BWBR0005289, toestand 1 januari 2024 (`BWBR0005289_2024-01-01_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0005289/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een doen of nalaten, met de gronden van art. 6:162 lid 2. -/
@[artikel "6:162" 2]
structure Gedraging where
  /-- "een inbreuk op een recht" -/
  inbreukOpRecht : Bool := false
  /-- "een doen of nalaten in strijd met een wettelijke plicht" -/
  strijdMetWettelijkePlicht : Bool := false
  /-- "of met hetgeen volgens ongeschreven recht in het maatschappelijk verkeer betaamt" (open norm) -/
  strijdMetOngeschrevenRecht : Bool := false
  /-- "behoudens de aanwezigheid van een rechtvaardigingsgrond" -/
  rechtvaardigingsgrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:162 lid 2: de gedraging is onrechtmatig. -/
@[artikel "6:162" 2]
def art6_162_lid2_onrechtmatig (g : Gedraging) : Bool :=
  (g.inbreukOpRecht || g.strijdMetWettelijkePlicht || g.strijdMetOngeschrevenRecht) &&
    !g.rechtvaardigingsgrond

/-- Art. 6:162 lid 3: toerekening aan de dader, door schuld of door een oorzaak die krachtens de wet of de
in het verkeer geldende opvattingen voor zijn rekening komt. -/
@[artikel "6:162" 3]
def art6_162_lid3_toerekenbaar (schuld voorZijnRekening : Bool) : Bool := schuld || voorZijnRekening

/-- Art. 6:162 lid 1: de verplichting de schade te vergoeden. Alleen deze verplichting vraagt toerekening en
schade; een gebod of verbod (art. 3:296) vraagt die niet. -/
@[artikel "6:162" 1]
def art6_162_lid1_schadevergoeding (g : Gedraging) (toerekenbaar schadeDientengevolge : Bool) : Bool :=
  art6_162_lid2_onrechtmatig g && toerekenbaar && schadeDientengevolge

end Wetgeving.BurgerlijkWetboek
