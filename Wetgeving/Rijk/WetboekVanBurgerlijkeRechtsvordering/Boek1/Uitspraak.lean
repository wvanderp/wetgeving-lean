import Basis.Verwijzing
import Basis.Tijd

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 29a: mondelinge uitspraak

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Art. 29a lid 1 en 5: de rechter kan ter zitting mondeling uitspraak doen als alle partijen zijn
verschenen, of als een spoedeisend belang de schriftelijke uitspraak niet laat afwachten. -/
@[artikel "29a"]
def art29a_mondelingMogelijk (allePartijenVerschenen spoedeisendBelang : Bool) : Bool :=
  allePartijenVerschenen || spoedeisendBelang

/-- Art. 29a lid 4 en 6: uiterlijk twee weken na de mondelinge uitspraak hebben partijen het proces-verbaal
(lid 4) of de volledige schriftelijke uitwerking (lid 6). -/
@[artikel "29a" 6, artikel "29a" 4]
def art29a_uitersteUitwerking (uitspraak : Dag) : Dag := uitspraak + weken 2

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
