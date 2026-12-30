import Basis.Regeling
import Wetgeving.Europa.RichtlijnConsumentenkrediet.H02.Informatie

/-! # Richtlijn 2008/48/EG inzake kredietovereenkomsten voor consumenten -/

namespace Wetgeving.RichtlijnConsumentenkrediet

def regeling : Regelingsgegevens where
  naam := "Richtlijn 2008/48/EG inzake kredietovereenkomsten voor consumenten"
  soort := .euRichtlijn
  id := some "CELEX:32008L0048"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A32008L0048"

end Wetgeving.RichtlijnConsumentenkrediet
