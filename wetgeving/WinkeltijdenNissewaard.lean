-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WinkeltijdenNissewaard.H01.Begrippen
import wetgeving.WinkeltijdenNissewaard.H01.Ontheffing
import wetgeving.WinkeltijdenNissewaard.H01.Slotbepalingen
import wetgeving.WinkeltijdenNissewaard.H01.Sluitingstijd
import wetgeving.WinkeltijdenNissewaard.H01.Vrijstelling

/-!
# Verordening Winkeltijden Nissewaard 2021

Verwijzingen en taken: `wetgeving/WinkeltijdenNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/WinkeltijdenNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WinkeltijdenNissewaard

def regeling : Regelingsgegevens where
  map := "WinkeltijdenNissewaard"
  naam := "Verordening Winkeltijden Nissewaard 2021"
  id := some "CVDR656966"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR656966/1"

end Wetgeving.WinkeltijdenNissewaard
