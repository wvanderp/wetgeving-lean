-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Besluit brandveilig gebruik bouwwerken

Verwijzingen en taken: `wetgeving/Gebruiksbesluit/README.md`. Formalisering per hoofdstuk in
`wetgeving/Gebruiksbesluit/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Gebruiksbesluit

def regeling : Regelingsgegevens where
  map := "Gebruiksbesluit"
  naam := "Besluit brandveilig gebruik bouwwerken"
  id := some "BWBR0023931"
  bron := some "https://wetten.overheid.nl/BWBR0023931/2024-02-09"

end Wetgeving.Gebruiksbesluit
