-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import wetgeving.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking

/-!
# Algemene wet inzake rijksbelastingen

Verwijzingen en taken: `wetgeving/AlgemeneWetInzakeRijksbelastingen/README.md`. Formalisering per hoofdstuk in
`wetgeving/AlgemeneWetInzakeRijksbelastingen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

def regeling : Regelingsgegevens where
  map := "AlgemeneWetInzakeRijksbelastingen"
  naam := "Algemene wet inzake rijksbelastingen"
  id := some "BWBR0002320"
  bron := some "https://wetten.overheid.nl/BWBR0002320/2024-02-09"

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
