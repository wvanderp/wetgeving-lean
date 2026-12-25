import Basis.Regeling
import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling
import Wetgeving.Europa.Procedurerichtlijn.H05.Rechtsmiddel

/-! # Procedurerichtlijn (Richtlijn 2013/32/EU) -/

namespace Wetgeving.Procedurerichtlijn

def regeling : Regelingsgegevens where
  naam := "Richtlijn 2013/32/EU betreffende gemeenschappelijke procedures voor internationale bescherming (Procedurerichtlijn)"
  soort := .euRichtlijn
  id := some "CELEX:32013L0032"
  vervallen := some "2026-06-11"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A32013L0032"

end Wetgeving.Procedurerichtlijn
