import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6: elektronisch in plaats van schriftelijk (art. 6:227a lid 1)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:227a lid 1: de eisen waaronder elektronisch even goed is als schriftelijk. Art. 1:15, 3:258 lid 2 en 6:267 lid 1 passen ze ook toe. -/
@[artikel "6:227a" 1]
structure ElektronischeVorm where
  /-- Onder a: raadpleegbaar door partijen. -/
  raadpleegbaar : Bool
  /-- Onder b: de authenticiteit is in voldoende mate gewaarborgd. -/
  authentiek : Bool
  /-- Onder c: het moment van totstandkoming staat met voldoende zekerheid vast. -/
  momentVast : Bool
  /-- Onder d: de identiteit van de partijen staat met voldoende zekerheid vast. -/
  partijenVast : Bool
  deriving DecidableEq, Repr

/-- Art. 6:227a lid 1: alle vier de eisen, onder a tot en met d. -/
@[artikel "6:227a" 1]
def ElektronischeVorm.alsSchriftelijk (e : ElektronischeVorm) : Bool := e.raadpleegbaar && e.authentiek && e.momentVast && e.partijenVast

end Wetgeving.BurgerlijkWetboek
