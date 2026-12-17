-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Veiligheidsbesluit Elektrische Schrikdraden

Verwijzingen en taken: `wetgeving/VeiligheidsbesluitElektrischeSchrikdraden/README.md`. Formalisering per hoofdstuk in
`wetgeving/VeiligheidsbesluitElektrischeSchrikdraden/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VeiligheidsbesluitElektrischeSchrikdraden

def regeling : Regelingsgegevens where
  map := "VeiligheidsbesluitElektrischeSchrikdraden"
  naam := "Veiligheidsbesluit Elektrische Schrikdraden"
  id := none
  bron := some "https://wetten.overheid.nl/zoeken"

end Wetgeving.VeiligheidsbesluitElektrischeSchrikdraden
