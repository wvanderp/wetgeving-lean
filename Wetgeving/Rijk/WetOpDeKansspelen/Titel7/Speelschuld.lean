import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.SpelEnWeddenschap
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel

/-!
# Wet op de kansspelen, art. 39: een prijs opeisen

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`).
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>
-/

namespace Wetgeving.WetOpDeKansspelen

/-- Art. 39: kan de winnaar zijn prijs bij de rechter opeisen? Art. 1825 van het Burgerlijk Wetboek (nu art. 7A:1825) "is niet van
toepassing op prijzen en premies, behaald in gelegenheden, gegeven met vergunning". -/
@[artikel "39"]
def art39_prijsOpeisbaar (vergunning : Bool) (s : BurgerlijkWetboek.Speelschuld) : Bool :=
  vergunning || BurgerlijkWetboek.art7A_1825_rechtsvordering s

/-- **De vergunning beslist of de winnaar een vordering heeft.** Zonder vergunning is de prijs een speelschuld. -/
theorem art39_vergunningBeslist (v : Bool) : art39_prijsOpeisbaar v { uitSpelOfWeddenschap := true } = v := by
  cases v <;> decide

end Wetgeving.WetOpDeKansspelen
