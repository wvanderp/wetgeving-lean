-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitBouwwerkenLeefomgeving.H01.Begrippen
import wetgeving.BesluitBouwwerkenLeefomgeving.H02.DrijvendeBouwwerken

/-!
# Besluit bouwwerken leefomgeving

Verwijzingen en taken: `wetgeving/BesluitBouwwerkenLeefomgeving/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitBouwwerkenLeefomgeving/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitBouwwerkenLeefomgeving

def regeling : Regelingsgegevens where
  map := "BesluitBouwwerkenLeefomgeving"
  naam := "Besluit bouwwerken leefomgeving"
  id := some "BWBR0041297"
  bron := some "https://wetten.overheid.nl/BWBR0041297/2024-02-09"

end Wetgeving.BesluitBouwwerkenLeefomgeving
