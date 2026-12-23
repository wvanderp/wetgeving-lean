import Basis.Verwijzing

/-!
# Grondwet, art. 112: berechting van geschillen

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-- Art. 112 lid 1: "Aan de rechterlijke macht is opgedragen de berechting van geschillen over burgerlijke
rechten en over schuldvorderingen." Beslissend is het recht waarop de eiser zich beroept: wie stelt dat de
Staat onrechtmatig tegenover hem handelt, roept een burgerlijk recht in. -/
@[artikel "112" 1]
def art112_lid1_rechterlijkeMacht (geschilOverBurgerlijkRecht geschilOverSchuldvordering : Prop) : Prop :=
  geschilOverBurgerlijkRecht ∨ geschilOverSchuldvordering

end Wetgeving.Grondwet
