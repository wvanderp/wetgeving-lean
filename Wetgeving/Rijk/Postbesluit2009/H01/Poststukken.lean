import Wetgeving.Rijk.Postwet2009.H01.Stukken

/-!
# Postbesluit 2009, art. 1 en 2: andere poststukken dan brieven

Bron: BWBR0025577, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025577/2026-07-01>
-/

namespace Wetgeving.Postbesluit2009

open Postwet2009 (Stuk Traject)

/-- Art. 2: de stukken die naast de brief een poststuk zijn: een postpakket "tot 20 kilogram" binnen of vanuit Nederland en "tot 30
kilogram" vanuit het buitenland, tekst voor blinden, en een dagblad of tijdschrift. Een postpakket is geadresseerd en verpakt
(art. 1 onder e). "Tot" is hier zonder de grens zelf. -/
@[artikel "1", artikel "2"]
def art2_anderPoststuk (s : Stuk) (t : Traject) : Bool :=
  s.geadresseerd && match s.inhoud with
    | .mededelingen => false
    | .zaken verpakt => verpakt && decide (s.gram < if t = .uitBuitenland then 30000 else 20000)
    | .braille => s.fysiek
    | .dagbladOfTijdschrift => true

end Wetgeving.Postbesluit2009
