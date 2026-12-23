-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Omgevingswet.H01.Begrippen
import wetgeving.Omgevingswet.H02.Omgevingsplan
import wetgeving.Omgevingswet.H04.Voorzieningen
import wetgeving.Omgevingswet.H05.BevoegdGezag
import wetgeving.Omgevingswet.H05.Vergunning
import wetgeving.Omgevingswet.H10.Gedoogplichten
import wetgeving.Omgevingswet.H16.VoorbereidingOmgevingsplan
import wetgeving.Omgevingswet.H22.Overgangsrecht

/-!
# Omgevingswet

Verwijzingen en taken: `wetgeving/Omgevingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Omgevingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Omgevingswet

def regeling : Regelingsgegevens where
  map := "Omgevingswet"
  naam := "Omgevingswet"
  id := some "BWBR0037885"
  bron := some "https://wetten.overheid.nl/BWBR0037885/2024-02-09"

end Wetgeving.Omgevingswet
