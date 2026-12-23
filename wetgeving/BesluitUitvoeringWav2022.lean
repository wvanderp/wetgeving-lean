-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitUitvoeringWav2022.H02.Kennismigrant
import wetgeving.BesluitUitvoeringWav2022.H06.Asiel
import wetgeving.BesluitUitvoeringWav2022.H07.Aantekening
import wetgeving.BesluitUitvoeringWav2022.H08.Weigering

/-!
# Besluit uitvoering Wet arbeid vreemdelingen 2022

Verwijzingen en taken: `wetgeving/BesluitUitvoeringWav2022/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitUitvoeringWav2022/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitUitvoeringWav2022

def regeling : Regelingsgegevens where
  map := "BesluitUitvoeringWav2022"
  naam := "Besluit uitvoering Wet arbeid vreemdelingen 2022"
  id := some "BWBR0046078"
  bron := some "https://wetten.overheid.nl/BWBR0046078/2024-02-09"

end Wetgeving.BesluitUitvoeringWav2022
