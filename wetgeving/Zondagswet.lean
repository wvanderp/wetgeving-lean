-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Zondagswet.H01.Kalender
import wetgeving.Zondagswet.H01.Slotbepalingen
import wetgeving.Zondagswet.H01.Verboden

/-!
# Zondagswet

Verwijzingen en taken: `wetgeving/Zondagswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Zondagswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Zondagswet

def regeling : Regelingsgegevens where
  map := "Zondagswet"
  naam := "Zondagswet"
  id := some "BWBR0002120"
  bron := some "https://wetten.overheid.nl/BWBR0002120/2024-02-09"

end Wetgeving.Zondagswet
