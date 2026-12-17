-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Model-bouwverordening VNG

Verwijzingen en taken: `wetgeving/ModelBouwverordeningVNG/README.md`. Formalisering per hoofdstuk in
`wetgeving/ModelBouwverordeningVNG/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.ModelBouwverordeningVNG

def regeling : Regelingsgegevens where
  map := "ModelBouwverordeningVNG"
  naam := "Model-bouwverordening VNG"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.ModelBouwverordeningVNG
