-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen
import wetgeving.Binnenvaartpolitiereglement.H01.Begrippen
import wetgeving.Binnenvaartpolitiereglement.H02.Kentekens
import wetgeving.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import wetgeving.Binnenvaartpolitiereglement.H03.Tekens
import wetgeving.Binnenvaartpolitiereglement.H04.Geluidsseinen
import wetgeving.Binnenvaartpolitiereglement.H04.MarifoonRadarAis
import wetgeving.Binnenvaartpolitiereglement.H05.Verkeerstekens
import wetgeving.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht
import wetgeving.Binnenvaartpolitiereglement.H06.Vaarregels
import wetgeving.Binnenvaartpolitiereglement.H07.Ligplaats
import wetgeving.Binnenvaartpolitiereglement.H07.Voorziening
import wetgeving.Binnenvaartpolitiereglement.H08.AanvullendeBepalingen
import wetgeving.Binnenvaartpolitiereglement.H09.Rijksvaarwegen
import wetgeving.Binnenvaartpolitiereglement.H10.Zeehavens
import wetgeving.Binnenvaartpolitiereglement.H11.Maas
import wetgeving.Binnenvaartpolitiereglement.H12.Westerschelde
import wetgeving.Binnenvaartpolitiereglement.H13.DenHelder

/-!
# Binnenvaartpolitiereglement

Verwijzingen en taken: `wetgeving/Binnenvaartpolitiereglement/README.md`. Formalisering per hoofdstuk in
`wetgeving/Binnenvaartpolitiereglement/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Binnenvaartpolitiereglement

def regeling : Regelingsgegevens where
  map := "Binnenvaartpolitiereglement"
  naam := "Binnenvaartpolitiereglement"
  id := some "BWBR0003628"
  bron := some "https://wetten.overheid.nl/BWBR0003628/2024-02-09"

end Wetgeving.Binnenvaartpolitiereglement
