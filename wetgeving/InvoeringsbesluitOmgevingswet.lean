-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Invoeringsbesluit Omgevingswet

Verwijzingen en taken: `wetgeving/InvoeringsbesluitOmgevingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/InvoeringsbesluitOmgevingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

def regeling : Regelingsgegevens where
  map := "InvoeringsbesluitOmgevingswet"
  naam := "Invoeringsbesluit Omgevingswet"
  id := none
  bron := some "https://zoek.officielebekendmakingen.nl/stb-2020-400.html"

end Wetgeving.InvoeringsbesluitOmgevingswet
