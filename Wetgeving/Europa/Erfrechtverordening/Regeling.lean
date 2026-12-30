import Basis.Regeling

/-! # Verordening (EU) nr. 650/2012, erfrecht en Europese erfrechtverklaring -/

namespace Wetgeving.Erfrechtverordening

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) nr. 650/2012, erfrecht en Europese erfrechtverklaring"
  soort := .euVerordening
  id := some "CELEX:32012R0650"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02012R0650-20120705"

end Wetgeving.Erfrechtverordening
