-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetBasisregistratiePersonen.H01.Algemeen
import wetgeving.WetBasisregistratiePersonen.H02.Burger
import wetgeving.WetBasisregistratiePersonen.H02.Inschrijving
import wetgeving.WetBasisregistratiePersonen.H02.Mededelingen
import wetgeving.WetBasisregistratiePersonen.H02.NietIngezetenen
import wetgeving.WetBasisregistratiePersonen.H03.Verstrekking
import wetgeving.WetBasisregistratiePersonen.H04.Slotbepalingen
import wetgeving.WetBasisregistratiePersonen.H04.Toezicht

/-!
# Wet basisregistratie personen

Verwijzingen en taken: `wetgeving/WetBasisregistratiePersonen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetBasisregistratiePersonen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetBasisregistratiePersonen

def regeling : Regelingsgegevens where
  map := "WetBasisregistratiePersonen"
  naam := "Wet basisregistratie personen"
  id := some "BWBR0033715"
  bron := some "https://wetten.overheid.nl/BWBR0033715/2024-02-09"

end Wetgeving.WetBasisregistratiePersonen
