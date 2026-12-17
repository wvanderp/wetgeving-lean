-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Besluit Bibob

Verwijzingen en taken: `wetgeving/BesluitBibob/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitBibob/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitBibob

def regeling : Regelingsgegevens where
  map := "BesluitBibob"
  naam := "Besluit Bibob"
  id := none
  bron := some "https://zoek.officielebekendmakingen.nl/stb-2020-279.html"

end Wetgeving.BesluitBibob
