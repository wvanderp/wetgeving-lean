-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitActiviteitenLeefomgeving.H02.Zorgplicht
import wetgeving.BesluitActiviteitenLeefomgeving.H03.MilieubelastendeActiviteiten
import wetgeving.BesluitActiviteitenLeefomgeving.H06.Rijkswateren
import wetgeving.BesluitActiviteitenLeefomgeving.H08.Rijkswegen
import wetgeving.BesluitActiviteitenLeefomgeving.H11.Houtopstanden

/-!
# Besluit activiteiten leefomgeving

Verwijzingen en taken: `wetgeving/BesluitActiviteitenLeefomgeving/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitActiviteitenLeefomgeving/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

def regeling : Regelingsgegevens where
  map := "BesluitActiviteitenLeefomgeving"
  naam := "Besluit activiteiten leefomgeving"
  id := some "BWBR0041330"
  bron := some "https://wetten.overheid.nl/BWBR0041330/2024-02-09"

end Wetgeving.BesluitActiviteitenLeefomgeving
