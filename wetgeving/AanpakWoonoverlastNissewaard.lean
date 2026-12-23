-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AanpakWoonoverlastNissewaard.H01.Gedragsaanwijzing

/-!
# Beleidsregels gedragsaanwijzing ernstige woonoverlast

Verwijzingen en taken: `wetgeving/AanpakWoonoverlastNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/AanpakWoonoverlastNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AanpakWoonoverlastNissewaard

def regeling : Regelingsgegevens where
  map := "AanpakWoonoverlastNissewaard"
  naam := "Beleidsregels gedragsaanwijzing ernstige woonoverlast"
  id := some "CVDR489221"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR489221/1"

end Wetgeving.AanpakWoonoverlastNissewaard
