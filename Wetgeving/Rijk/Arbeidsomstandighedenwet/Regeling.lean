import Basis.Regeling
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H01.Begrippen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Beleid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Ongevallen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.ZwareOngevallen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Beschikking
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Raadpleging2026
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H04.Certificatie
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H04.NadereRegels
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Bevelen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Toezicht
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H06.Vrijstelling
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H07.Boeteprocedure
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H07.Overtredingen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.BurgerlijkWetboek
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Eis
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Gezondheidsgegevens
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Grondwet
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Handhaving
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Raadpleging
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Verwijzingen

/-! # Arbeidsomstandighedenwet -/

namespace Wetgeving.Arbeidsomstandighedenwet

def regeling : Regelingsgegevens where
  naam := "Arbeidsomstandighedenwet"
  soort := .wet
  id := some "BWBR0010346"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0010346/2026-07-01"
  staatsblad := [{ jaar := 1999, nummer := "184", link := some "https://zoek.officielebekendmakingen.nl/stb-1999-184.html" }]

end Wetgeving.Arbeidsomstandighedenwet
