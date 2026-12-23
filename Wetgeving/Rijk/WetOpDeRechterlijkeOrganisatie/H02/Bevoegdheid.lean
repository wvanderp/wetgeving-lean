import Basis.Verwijzing

/-!
# Wet op de rechterlijke organisatie, art. 42 en 60: rechtbank en gerechtshof

Bron: BWBR0001830, toestand 1 juli 2023 (`BWBR0001830_2023-07-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Art. 42: de rechtbanken oordelen in eerste aanleg over alle burgerlijke zaken, behalve waar de wet een
uitzondering maakt. -/
@[artikel "42"]
def art42_rechtbank (burgerlijkeZaak wettelijkeUitzondering : Prop) : Prop :=
  burgerlijkeZaak ∧ ¬ wettelijkeUitzondering

/-- Art. 60 lid 1: de gerechtshoven oordelen in hoger beroep over de daarvoor vatbare vonnissen in
burgerlijke zaken, strafzaken en belastingzaken van de rechtbanken in hun ressort. -/
@[artikel "60" 1]
def art60_lid1_gerechtshof (vatbaarVoorHogerBeroep rechtbankInRessort : Bool) : Bool :=
  vatbaarVoorHogerBeroep && rechtbankInRessort

end Wetgeving.WetOpDeRechterlijkeOrganisatie
