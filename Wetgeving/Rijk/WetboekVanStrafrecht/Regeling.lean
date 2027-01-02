import Basis.Regeling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.BijkomendeStraffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Deelneming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Jeugd
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Maatregelen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Ontzettingsvonnis
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Rechtsmacht
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Samenloop
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.SamenloopTot2026
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straftoemeting
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Ambtsmisdrijven
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Begunstiging
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Drank
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Gemeengevaar
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.LevenEnLichaam
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Samenhang
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Scheepvaart
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Valsheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vanaf2027
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vermogen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vernieling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden2024
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.GezagEnOverig
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.VeiligheidEnOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.Grondwet
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.Postzegels
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.VerbodenOrganisatie
import Wetgeving.Rijk.WetboekVanStrafrecht.Scenarios.CameraInDeKleedkamer
import Wetgeving.Rijk.WetboekVanStrafrecht.Scenarios.PencameraOpStraat
import Wetgeving.Rijk.WetboekVanStrafrecht.Scenarios.RegisseurScheeuwtTegenActeur
import Wetgeving.Rijk.WetboekVanStrafrecht.Scenarios.TelefoongesprekOpgenomen
import Wetgeving.Rijk.WetboekVanStrafrecht.Verwijzingen

/-! # Wetboek van Strafrecht -/

namespace Wetgeving.WetboekVanStrafrecht

def regeling : Regelingsgegevens where
  naam := "Wetboek van Strafrecht"
  soort := .wet
  id := some "BWBR0001854"
  toestand := some "2026-12-17"
  bron := some "https://wetten.overheid.nl/BWBR0001854/2026-12-17"
  staatsblad := [{ jaar := 1881, nummer := "35", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001091001:00345" }]

end Wetgeving.WetboekVanStrafrecht
