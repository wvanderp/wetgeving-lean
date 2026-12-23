-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.ActiviteitenbesluitMilieubeheer.H01.Begrippen
import wetgeving.ActiviteitenbesluitMilieubeheer.H02.Geluid
import wetgeving.ActiviteitenbesluitMilieubeheer.H03.Sportverlichting

/-!
# Activiteitenbesluit milieubeheer

Verwijzingen en taken: `wetgeving/ActiviteitenbesluitMilieubeheer/README.md`. Formalisering per hoofdstuk in
`wetgeving/ActiviteitenbesluitMilieubeheer/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.ActiviteitenbesluitMilieubeheer

def regeling : Regelingsgegevens where
  map := "ActiviteitenbesluitMilieubeheer"
  naam := "Activiteitenbesluit milieubeheer"
  id := some "BWBR0022762"
  bron := some "https://wetten.overheid.nl/BWBR0022762/2023-12-31"

end Wetgeving.ActiviteitenbesluitMilieubeheer
