import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 13: haven van Den Helder

Bron en keuzes: zie `H01/Begrippen`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-- Art. 13.01: op de rede van Den Helder en in het havengebied zijn dreggen en zich met snorkel-,
duik- of soortgelijke uitrusting te water bevinden verboden, behoudens toestemming. -/
@[artikel "13.01"]
def art13_01_overtreding (dreggen duikuitrusting toestemming : Bool) : Bool :=
  (dreggen || duikuitrusting) && !toestemming

/-- Art. 13.02: in de marinehaven Willemsoord varen andere schepen dan die van de krijgsmacht
alleen voor de rechtstreekse doorvaart, behoudens toestemming. -/
@[artikel "13.02"]
def art13_02_overtreding (krijgsmacht rechtstreekseDoorvaart toestemming : Bool) : Bool :=
  !krijgsmacht && !rechtstreekseDoorvaart && !toestemming

/-- Art. 13.03 lid 1: het gebied van het tijdelijke vaarverbod: binnen 200 m aan weerszijden van de
lichtenlijn, op de rede binnen één zeemijl (1852 m) van de havenmond en in de haven. Lid 2: het
verbod blijkt uit A.1 op het Havencoördinatiecentrum Harssens. -/
@[artikel "13.03" 1]
def art13_03_inGebied (afstandLichtenlijn afstandHavenmond : Meter) (inHaven : Bool) : Bool :=
  decide (afstandLichtenlijn ≤ 200) && (inHaven || decide (afstandHavenmond ≤ 1852))

@[artikel "13.03"]
def art13_03_overtreding (aanwijzingGegevenEnA1 aangewezenSchip : Bool) (afstandLichtenlijn
    afstandHavenmond : Meter) (inHaven : Bool) : Bool :=
  aanwijzingGegevenEnA1 && !aangewezenSchip && art13_03_inGebied afstandLichtenlijn afstandHavenmond inHaven

end Wetgeving.Binnenvaartpolitiereglement
