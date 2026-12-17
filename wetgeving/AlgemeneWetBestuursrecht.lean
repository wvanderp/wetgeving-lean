-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AlgemeneWetBestuursrecht.H01.Begrippen
import wetgeving.AlgemeneWetBestuursrecht.H04.Aanvraag
import wetgeving.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege
import wetgeving.AlgemeneWetBestuursrecht.H04.Beslistermijn

/-!
# Algemene wet bestuursrecht

Verwijzingen en taken: `wetgeving/AlgemeneWetBestuursrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/AlgemeneWetBestuursrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AlgemeneWetBestuursrecht

def regeling : Regelingsgegevens where
  map := "AlgemeneWetBestuursrecht"
  naam := "Algemene wet bestuursrecht"
  id := some "BWBR0005537"
  bron := some "https://wetten.overheid.nl/BWBR0005537/2024-02-09"

end Wetgeving.AlgemeneWetBestuursrecht
