import Basis.Verwijzing

/-!
# Aanwijzing verlener universele postdienst 2009

Bron: BWBR0025765, toestand 1 april 2009. <https://wetten.overheid.nl/BWBR0025765/2009-04-01>
-/

namespace Wetgeving.AanwijzingVerlenerUniverselePostdienst2009

/-- Een rechtspersoon. Wie van naam verandert, blijft dezelfde rechtspersoon. -/
structure Rechtspersoon where
  naam : String
  eerdereNamen : List String := []
  deriving DecidableEq, Repr

/-- Art. 1: "Koninklijke TNT Post BV wordt aangewezen als de rechtspersoon, bedoeld in artikel 84 van de Postwet 2009". -/
@[artikel "1"]
def art1_aangewezen (r : Rechtspersoon) : Bool := (r.naam :: r.eerdereNamen).contains "Koninklijke TNT Post BV"

end Wetgeving.AanwijzingVerlenerUniverselePostdienst2009
