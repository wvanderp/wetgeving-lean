import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Energiewet, art. 2.66: handel met voorkennis en marktmanipulatie

Bron: BWBR0050714, toestand van 1 juli 2026.
-/

namespace Wetgeving.Energiewet

/-- De bepalingen van Verordening (EU) nr. 1227/2011 over de groothandelsmarkt voor energie waar art. 2.66 lid 1 naar verwijst. -/
@[artikel "2.66" 1]
inductive Remit where
  /-- Art. 3: verbod op handel met voorkennis. -/
  | voorkennis
  /-- Art. 4: plicht om voorwetenschap openbaar te maken. -/
  | openbaarmaking
  /-- Art. 5: verbod op marktmanipulatie. -/
  | marktmanipulatie
  deriving DecidableEq, Repr

/-- Art. 2.66 lid 2: "Overtreding van het eerste lid is een misdrijf." Opzet speelt geen rol. -/
@[artikel "2.66" 2]
def art2_66_lid2_soort (_ : Remit) : WetboekVanStrafrecht.Feitsoort := .misdrijf

end Wetgeving.Energiewet
