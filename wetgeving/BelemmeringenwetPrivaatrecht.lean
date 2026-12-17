-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Belemmeringenwet Privaatrecht

Verwijzingen en taken: `wetgeving/BelemmeringenwetPrivaatrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/BelemmeringenwetPrivaatrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BelemmeringenwetPrivaatrecht

def regeling : Regelingsgegevens where
  map := "BelemmeringenwetPrivaatrecht"
  naam := "Belemmeringenwet Privaatrecht"
  id := some "BWBR0001936"
  bron := some "https://wetten.overheid.nl/BWBR0001936/2023-12-31"

end Wetgeving.BelemmeringenwetPrivaatrecht
