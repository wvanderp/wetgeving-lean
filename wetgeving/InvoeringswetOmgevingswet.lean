-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.InvoeringswetOmgevingswet.H04.Omgevingsplan

/-!
# Invoeringswet Omgevingswet

Verwijzingen en taken: `wetgeving/InvoeringswetOmgevingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/InvoeringswetOmgevingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.InvoeringswetOmgevingswet

def regeling : Regelingsgegevens where
  map := "InvoeringswetOmgevingswet"
  naam := "Invoeringswet Omgevingswet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.InvoeringswetOmgevingswet
