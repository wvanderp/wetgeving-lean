import Basis.Verwijzing

/-!
# Handvest van de grondrechten van de EU, art. 47: doeltreffende voorziening in rechte

Bron: CELEX 12016P047, PbEU C 202 van 7 juni 2016, blz. 403. Lid 2 (eerlijk proces) en lid 3 (rechtsbijstand) staan er
niet in.
-/

namespace Wetgeving.HandvestGrondrechten

/-- Art. 47, eerste alinea: "Eenieder wiens door het recht van de Unie gewaarborgde rechten en vrijheden zijn
geschonden, heeft recht op een doeltreffende voorziening in rechte". Is het artikel in acht genomen? Wat doeltreffend is,
zegt het niet: dat is een open norm. -/
@[artikel "47" 1]
def art47_inAchtGenomen (doorUnierechtGewaarborgd geschonden doeltreffendeVoorziening : Bool) : Bool :=
  !(doorUnierechtGewaarborgd && geschonden) || doeltreffendeVoorziening

/-- Zonder door het Unierecht gewaarborgd recht vraagt art. 47 niets. -/
theorem art47_alleenUnierecht (g d : Bool) : art47_inAchtGenomen false g d = true := rfl

end Wetgeving.HandvestGrondrechten
