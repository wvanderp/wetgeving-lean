import Basis.Regeling
import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.Kieswet.HA.Kiesraad
import Wetgeving.Rijk.Kieswet.HB.Kiesrecht
import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.Kieswet.HC.Zittingsduur
import Wetgeving.Rijk.Kieswet.HD.Registratie
import Wetgeving.Rijk.Kieswet.HE.Stembureaus
import Wetgeving.Rijk.Kieswet.HE.Uitslagprogrammatuur
import Wetgeving.Rijk.Kieswet.HG.Aanduiding
import Wetgeving.Rijk.Kieswet.HH.Kandidatenlijst
import Wetgeving.Rijk.Kieswet.HI.Onderzoek
import Wetgeving.Rijk.Kieswet.HJ.Briefstemmen
import Wetgeving.Rijk.Kieswet.HJ.Stemming
import Wetgeving.Rijk.Kieswet.HJ.Volmachtgever
import Wetgeving.Rijk.Kieswet.HN.Modellen
import Wetgeving.Rijk.Kieswet.HN.Programmatuur
import Wetgeving.Rijk.Kieswet.HN.Stemopneming
import Wetgeving.Rijk.Kieswet.HP.Kandidaten
import Wetgeving.Rijk.Kieswet.HP.Zetelverdeling
import Wetgeving.Rijk.Kieswet.HU.EersteKamer
import Wetgeving.Rijk.Kieswet.HV.Opvolging
import Wetgeving.Rijk.Kieswet.HY.Epidemie
import Wetgeving.Rijk.Kieswet.HY.EuropeesParlement
import Wetgeving.Rijk.Kieswet.HZ.RonselenTot2026
import Wetgeving.Rijk.Kieswet.HZ.Strafbepalingen
import Wetgeving.Rijk.Kieswet.Samenhang.Comptabiliteitswet
import Wetgeving.Rijk.Kieswet.Samenhang.Gemeentewet
import Wetgeving.Rijk.Kieswet.Samenhang.Grondwet
import Wetgeving.Rijk.Kieswet.Samenhang.GrondwetKamers
import Wetgeving.Rijk.Kieswet.Samenhang.Zittingsduur
import Wetgeving.Rijk.Kieswet.Verwijzingen

/-! # Kieswet -/

namespace Wetgeving.Kieswet

def regeling : Regelingsgegevens where
  naam := "Kieswet"
  soort := .wet
  id := some "BWBR0004627"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0004627/2026-10-01"
  staatsblad := [{ jaar := 1989, nummer := "423", link := some "https://zoek.officielebekendmakingen.nl/stb-1989-423.html" }]

end Wetgeving.Kieswet
