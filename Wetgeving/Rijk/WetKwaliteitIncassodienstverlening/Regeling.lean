import Basis.Regeling
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H01.Reikwijdte
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Registratie
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Toelating
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Handhaving
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Schuldenaar
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Uitvoering
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H05.Samenwerking
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H06.Kosten
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H08.Overgangsrecht
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.Samenhang.Persoonsgegevens
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.Samenhang.WetEconomischeDelicten
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.Scenarios.BriefVanOngeregistreerdBureau
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.Verwijzingen

/-! # Wet kwaliteit incassodienstverlening -/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

def regeling : Regelingsgegevens where
  naam := "Wet kwaliteit incassodienstverlening"
  soort := .wet
  id := some "BWBR0046685"
  toestand := some "2026-10-01"
  staatsblad := [{ jaar := 2022, nummer := "186", link := some "https://zoek.officielebekendmakingen.nl/stb-2022-186.html" }]

end Wetgeving.WetKwaliteitIncassodienstverlening
