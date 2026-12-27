import Wetgeving.Rijk.Waterwet.H07.HeffingDoorHetRijk
import Wetgeving.Rijk.Waterwet.H07.Tarief

/-!
# Scenario: een fabriek loost op de Oude Maas

Een fabriek in Spijkenisse loost haar afvalwater in 2026 rechtstreeks op de Oude Maas, een rivier van het Rijk. Zij meet elke dag: over het jaar 1000 kilo organische koolstof en 288 kilo zuurstofverbruik door stikstof. Op 15 oktober 2026 krijgt zij een voorlopige aanslag. Hoeveel moet zij betalen,
wanneer, en wat scheelt het als zij gezuiverd rioolwater van het waterschap als koelwater gebruikt?

De fabriek en de cijfers zijn verzonnen. Dat het Rijk de Oude Maas beheert, is als feit ingevoerd. Het scenario loopt door art. 7.2, 7.3, 7.5, 7.6, 7.12 en 7.13.
-/

namespace Wetgeving.Waterwet.Scenarios.FabriekLoostOpDeOudeMaas

/-- Het afvalwater gaat rechtstreeks de rivier in. -/
def lozing : Lozing := ⟨.rijk, .rechtstreeks⟩

/-- De meting over 2026, in gram. -/
def meting : Bepaling := .meting ⟨1000000, 288000, none⟩ true

/-- Waterschap 1 is Hollandse Delta. Het tarief van zijn zuiveringsheffing doet er op rijkswater niet toe; dit bedrag (€ 75) is verzonnen. -/
def zuiveringstarief : Nat → Nat := fun _ => 7500

/-- Koelwater uit de rioolwaterzuivering van het waterschap, dat even schoon op de rivier komt. -/
def koelwater : Lozing := ⟨.rijk, .hergebruik (.waterschap 1) true false⟩

/-- **De fabriek betaalt het Rijk € 2236,80 voor zestig vervuilingseenheden, in één keer op 15 december 2026.** Het waterschap krijgt niets, ook al ligt de fabriek in zijn gebied. Een aanslag van september had zij in drie delen kunnen betalen. Voor het koelwater betaalt zij niets, zolang het niet
vuiler wordt. De ambtenaar mag het terrein op om monsters te nemen. -/
theorem uitkomst : (Bestemming.oppervlaktewater lozing.water).heffer (fun _ => true) = some .rijk ∧ meting.eenheden 2026 = 60000 ∧ lozing.heffing (meting.eenheden 2026) zuiveringstarief = 223680 ∧ termijnen ⟨2026, 10, 15⟩ = [Datum.nr ⟨2026, 12, 15⟩] ∧ (termijnen ⟨2026, 9, 15⟩).length = 3 ∧
    koelwater.heffing 60000 zuiveringstarief = 0 ∧ controleMag (.betreden false) true false = true ∧ controleMag .monsters true false = true := by decide +kernel

end Wetgeving.Waterwet.Scenarios.FabriekLoostOpDeOudeMaas
