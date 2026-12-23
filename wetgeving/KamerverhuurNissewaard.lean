-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.KamerverhuurNissewaard.H01.Aanwijzing
import wetgeving.KamerverhuurNissewaard.H01.Beleidsregels
import wetgeving.KamerverhuurNissewaard.H01.NadereRegels

/-!
# Kamerverhuur Nissewaard: gebiedsaanwijzing, beleidsregels en nadere regels

Verwijzingen en taken: `wetgeving/KamerverhuurNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/KamerverhuurNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.KamerverhuurNissewaard

def regeling : Regelingsgegevens where
  map := "KamerverhuurNissewaard"
  naam := "Kamerverhuur Nissewaard: gebiedsaanwijzing, beleidsregels en nadere regels"
  id := none
  bron := none

end Wetgeving.KamerverhuurNissewaard
