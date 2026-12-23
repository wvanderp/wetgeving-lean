-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening

/-!
# Arbeidsomstandighedenwet

Verwijzingen en taken: `wetgeving/Arbeidsomstandighedenwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Arbeidsomstandighedenwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Arbeidsomstandighedenwet

def regeling : Regelingsgegevens where
  map := "Arbeidsomstandighedenwet"
  naam := "Arbeidsomstandighedenwet"
  id := some "BWBR0010346"
  bron := some "https://wetten.overheid.nl/BWBR0010346/2024-02-09"

end Wetgeving.Arbeidsomstandighedenwet
