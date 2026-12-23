-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetBibob.H01.Weigering

/-!
# Wet bevordering integriteitsbeoordelingen door het openbaar bestuur

Verwijzingen en taken: `wetgeving/WetBibob/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetBibob/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetBibob

def regeling : Regelingsgegevens where
  map := "WetBibob"
  naam := "Wet bevordering integriteitsbeoordelingen door het openbaar bestuur"
  id := some "BWBR0013798"
  bron := some "https://wetten.overheid.nl/BWBR0013798/2024-02-09"

end Wetgeving.WetBibob
