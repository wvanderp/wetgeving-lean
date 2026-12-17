-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Besluit landbouw milieubeheer

Verwijzingen en taken: `wetgeving/BesluitLandbouwMilieubeheer/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitLandbouwMilieubeheer/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitLandbouwMilieubeheer

def regeling : Regelingsgegevens where
  map := "BesluitLandbouwMilieubeheer"
  naam := "Besluit landbouw milieubeheer"
  id := none
  bron := some "https://zoek.officielebekendmakingen.nl/stb-2006-390.html"

end Wetgeving.BesluitLandbouwMilieubeheer
