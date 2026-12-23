-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.VerklaringBetalingsgedrag.H01.Verklaring

/-!
# Verklaring betalingsgedrag nakoming fiscale verplichtingen

Verwijzingen en taken: `wetgeving/VerklaringBetalingsgedrag/README.md`. Formalisering per hoofdstuk in
`wetgeving/VerklaringBetalingsgedrag/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VerklaringBetalingsgedrag

def regeling : Regelingsgegevens where
  map := "VerklaringBetalingsgedrag"
  naam := "Verklaring betalingsgedrag nakoming fiscale verplichtingen"
  id := none
  bron := some "https://www.belastingdienst.nl/wps/wcm/connect/nl/betalenenontvangen/content/verklaring-betalingsgedrag-nakoming-fiscale-verplichtingen"

end Wetgeving.VerklaringBetalingsgedrag
