import Wetgeving.Rijk.AanwijzingVerlenerUniverselePostdienst2009.H01.Aanwijzing

/-!
# Postwet 2009, art. 15 lid 1 en 84: wie is aangewezen?

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

open AanwijzingVerlenerUniverselePostdienst2009 (Rechtspersoon art1_aangewezen)

/-- De grond waarop een postvervoerbedrijf voor de universele postdienst is aangewezen. -/
@[artikel "15" 1, artikel "84"]
inductive Aanwijzingsgrond where
  /-- Na "een transparante selectieprocedure". -/
  | art15_lid1
  /-- "In afwijking van artikel 15, eerste lid", bij de invoering van de wet. -/
  | art84
  deriving DecidableEq, Repr

/-- Een postvervoerbedrijf (art. 2 lid 1 onder e) met de grond van zijn aanwijzing. -/
@[artikel "2" 1]
structure Postvervoerbedrijf where
  aanwijzing : Option Aanwijzingsgrond
  deriving DecidableEq, Repr

/-- Art. 84: bij de invoering wees de minister zonder selectieprocedure een rechtspersoon aan. -/
@[artikel "84"]
def art84_bedrijf (r : Rechtspersoon) : Postvervoerbedrijf :=
  { aanwijzing := if art1_aangewezen r then some .art84 else none }

end Wetgeving.Postwet2009
