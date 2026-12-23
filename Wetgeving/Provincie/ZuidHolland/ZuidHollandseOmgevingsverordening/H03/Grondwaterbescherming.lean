import Basis.Verwijzing
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties

/-!
# Zuid-Hollandse Omgevingsverordening, afdeling 3.3: opslag en verbranding bij grondwaterwinning

Bron: CVDR703362 versie 1, art. 3.37, 3.44, 3.45, 3.50 en 3.51. Voor APV 4:13 lid 3 (opslag van
voertuigen, mest en afval) en 5:34 lid 5 (afval verbranden). De overige paragrafen van afdeling
3.3 raken geen APV-norm. De ligging van de gebieden staat op een kaart (art. 2.2).
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Handelingen die onder de APV vallen en die ook afdeling 3.3 noemt. -/
inductive Grondwateractiviteit where
  /-- Art. 3.37: vaste of vloeibare schadelijke stoffen (bijlage III, onder A1) opslaan. `gering`:
  een geringe, goed verpakte hoeveelheid voor normaal gebruik bij een gebouw (lid 3 onder a). -/
  | schadelijkeStoffenOpslaan (tijdensBodemactiviteit gering : Bool)
  /-- Art. 3.44 lid 1 onder a: meststoffen opslaan. -/
  | mestOpslaan (dierlijk opProductielocatie : Bool)
  /-- Art. 3.50: afvalstoffen opslaan. `uitgezonderd`: huishoudelijk afval op een gemeentelijke
  locatie of in vuilcontainers, of tijdelijk bedrijfsafval in containers (lid 2). -/
  | afvalOpslaan (uitgezonderd : Bool)
  /-- Art. 3.50 lid 1: autowrakken en wrakken van tweewielers inzamelen of demonteren. -/
  | wrakkenInzamelenOfDemonteren
  /-- Art. 3.50 lid 1: afvalstoffen verbranden. -/
  | afvalVerbranden
  deriving DecidableEq, Repr

/-- Een waterwingebied of grondwaterbeschermingszone. -/
def Grondwatergebied.streng : Grondwatergebied → Bool
  | .waterwingebied | .grondwaterbeschermingszone => true
  | _ => false

/-- **Koppelpunt APV 4:13 lid 3 en 5:34 lid 5.** De activiteit is aangewezen in art. 3.37, 3.44
of 3.50; daarmee gelden de zorgplicht en de verboden van afdeling 3.3. `none`: buiten elk
grondwaterbeschermingsgebied. -/
@[artikel "3.37"]
def art3_37_art3_50_aangewezen (g : Option Grondwatergebied) (a : Grondwateractiviteit) : Bool :=
  g.any fun g => match a with
    | .schadelijkeStoffenOpslaan bodem gering => !gering && (g.streng || bodem)
    | .mestOpslaan _ opProductielocatie => g.streng && !opProductielocatie
    | .afvalOpslaan uitgezonderd => g.streng && !uitgezonderd
    | .wrakkenInzamelenOfDemonteren | .afvalVerbranden => g.streng

/-- Art. 3.45 en 3.51: verboden zonder dat een vergunning mogelijk is. Afval nuttig toepassen in
grond-, weg- of waterbouw (art. 3.52) is hier niet gemodelleerd. -/
@[artikel "3.45"]
def art3_45_art3_51_verboden (g : Option Grondwatergebied) (a : Grondwateractiviteit) : Bool :=
  art3_37_art3_50_aangewezen g a && match a with
    | .mestOpslaan dierlijk _ => dierlijk && g == some .waterwingebied
    | .afvalOpslaan _ | .wrakkenInzamelenOfDemonteren | .afvalVerbranden => true
    | .schadelijkeStoffenOpslaan .. => false

/-- Buiten de grondwaterbeschermingsgebieden regelt de verordening geen vuur en geen opslag. Hout
stoken is ook daarbinnen niet geregeld; alleen het verbranden van afvalstoffen. APV 5:34 lid 5
heeft voor deze verordening dus alleen in die gebieden betekenis. -/
theorem art3_50_buiten_gebied (a : Grondwateractiviteit) :
    art3_37_art3_50_aangewezen none a = false := rfl

/-- In een boringsvrije zone is afval verbranden niet aangewezen, in een
grondwaterbeschermingszone is het verboden. -/
example : art3_37_art3_50_aangewezen (some .boringsvrijeZone) .afvalVerbranden = false ∧
    art3_45_art3_51_verboden (some .grondwaterbeschermingszone) .afvalVerbranden = true := by
  decide

end Wetgeving.ZuidHollandseOmgevingsverordening
