import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen

/-!
# Getuigen over wat in de raad of het college is gezegd

Art. 22 Gemeentewet maakt een uitzondering op de plicht om te getuigen van art. 165 lid 1 Wetboek van Burgerlijke Rechtsvordering.
-/

namespace Wetgeving.Gemeentewet

open WetboekVanBurgerlijkeRechtsvordering (Getuige)

/-- Art. 22 en 57 met art. 165 Rv: moet deze deelnemer aan de beraadslaging getuigen over wat hij daar zei? -/
@[artikel "22", artikel "57"]
def moetGetuigenOverBeraad (g : Getuige) (plaats : Uitlatingsplaats) : Bool := g.moetVerklaren && !onschendbaar true plaats .getuigenis

/-- **De rechter kan een raadslid niet over het raadsdebat laten getuigen, een wethouder wel over het collegeberaad.** Voor het college geldt de gewone
plicht van art. 165 Rv, met alleen de gewone verschoningsrechten. -/
theorem art22_getuigen (g : Getuige) : moetGetuigenOverBeraad g .raad = false ∧ moetGetuigenOverBeraad g .college = g.moetVerklaren := by
  simp [moetGetuigenOverBeraad, onschendbaar]

/-- Wie niemand kent en geen geheim bewaart, moet na een oproeping dus over het college verklaren, en over de raad niet. -/
theorem art22_gewoneGetuige : onschendbaar true .raad .getuigenis = true ∧ (Getuige.moetVerklaren { opgeroepen := true }) = true ∧
    moetGetuigenOverBeraad { opgeroepen := true } .college = true := by decide

end Wetgeving.Gemeentewet
