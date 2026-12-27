import Wetgeving.Rijk.Waterschapswet.H04.Vereisten
import Wetgeving.Rijk.Waterwet.H03.Deltacommissaris
import Wetgeving.Rijk.Waterwet.H07.Tarief

/-!
# De Waterwet naast de Waterschapswet: één lozing, één heffing, en wie de deltacommissaris niet mag zijn

Wat de Waterschapswet van de Waterwet nodig heeft, staat in `Samenhang/Waterwet.lean` van die wet.
-/

namespace Wetgeving.Waterwet

/-- De bestemming van afvalwater in de termen van de Waterschapswet, gelezen als bestemming in de Waterwet; `beheerder`: wie het oppervlaktewater beheert. -/
@[artikel "7.1" 1]
def alsBestemming (beheerder : Beheerder) : Waterschapswet.Bestemmingsplaats → Bestemming
  | .oppervlaktewater => .oppervlaktewater beheerder
  | .openbaarVuilwaterriool | .anderSysteem _ => .geenOppervlaktewater

/-- **Niemand betaalt twee keer voor hetzelfde afvalwater.** Wat in het riool gaat valt onder de zuiveringsheffing, wat op een sloot of rivier komt onder de verontreinigingsheffing. Er is wel een gat: een eigen systeem dat niet van het waterschap is, valt onder geen van beide. -/
theorem nooitDubbel (i : Nat → Bool) (b : Beheerder) (p : Waterschapswet.Bestemmingsplaats) : (p.isAfvoeren && ((alsBestemming b p).heffer i).isSome) = false ∧ (Waterschapswet.Bestemmingsplaats.anderSysteem false).isAfvoeren = false ∧ (alsBestemming b (.anderSysteem false)).heffer i = none := by
  refine ⟨?_, rfl, rfl⟩
  cases p <;> simp [Waterschapswet.Bestemmingsplaats.isAfvoeren, alsBestemming, Bestemming.heffer]

/-- **Een bedrijf op de sloot van zijn waterschap betaalt per eenheid evenveel als een buurman op het riool, maar niet over zware metalen.** Honderd gram kwik telt in het riool als één eenheid en op de sloot als nul. -/
theorem slootOfRiool (z : Nat → Nat) (w : Nat) : (Lozing.mk (.waterschap w) .rechtstreeks).tarief z = z w ∧ (Lozing.mk (.waterschap w) .rechtstreeks).heffing (stofEenheden .giftigeMetalen 100) z = 0 ∧ Waterschapswet.Stofregel.eenheden {} .giftigeMetalen 100 = 1000 := by
  refine ⟨(tarief_rechtstreeks z w .rijk).1, by simp [Lozing.heffing, stofEenheden, telt], by decide⟩

/-- **Dat de deltacommissaris geen waterschapsbestuurder kan zijn, staat alleen in de Waterwet.** De Waterschapswet verbiedt een ambtenaar van het Rijk niet om in het bestuur te zitten; zij noemt alleen de ambtenaar van provincie en waterschap. -/
theorem deltacommissaris_waterschapsbestuur : Terrein.waterbeheer.nevenfunctieMag = false ∧ Waterschapswet.onverenigbaar .bestuurslid .toezichtRijk = false ∧ Waterschapswet.onverenigbaar .bestuurslid .toezichtProvincie = true ∧ Waterschapswet.onverenigbaar .bestuurslid .ambtenaar = true := by decide

end Wetgeving.Waterwet
