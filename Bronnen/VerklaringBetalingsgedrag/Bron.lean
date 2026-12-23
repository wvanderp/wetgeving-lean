import Basis.Regeling
import Bronnen.VerklaringBetalingsgedrag.H01.Verklaring

/-! # Verklaring betalingsgedrag nakoming fiscale verplichtingen -/

namespace Bronnen.VerklaringBetalingsgedrag

open Wetgeving

def regeling : Regelingsgegevens where
  naam := "Verklaring betalingsgedrag nakoming fiscale verplichtingen"
  soort := .overig
  bron := some "https://www.belastingdienst.nl/wps/wcm/connect/nl/betalenenontvangen/content/verklaring-betalingsgedrag-nakoming-fiscale-verplichtingen"

end Bronnen.VerklaringBetalingsgedrag
