-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Vuurwerkbesluit Wet milieugevaarlijke stoffen

Verwijzingen en taken: `wetgeving/VuurwerkbesluitWetMilieugevaarlijkeStoffen/README.md`. Formalisering per hoofdstuk in
`wetgeving/VuurwerkbesluitWetMilieugevaarlijkeStoffen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VuurwerkbesluitWetMilieugevaarlijkeStoffen

def regeling : Regelingsgegevens where
  map := "VuurwerkbesluitWetMilieugevaarlijkeStoffen"
  naam := "Vuurwerkbesluit Wet milieugevaarlijke stoffen"
  id := none
  bron := some "https://zoek.officielebekendmakingen.nl/stb-2002-33.html"

end Wetgeving.VuurwerkbesluitWetMilieugevaarlijkeStoffen
