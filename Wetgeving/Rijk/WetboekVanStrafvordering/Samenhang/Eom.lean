import Wetgeving.Europa.VerordeningEOM.H04.Bevoegdheid
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging

/-!
# Het Wetboek van Strafvordering en de Verordening Europees Openbaar Ministerie: welke rechtbank

Vervolgt het Europees Openbaar Ministerie, dan wijst art. 2 van het wetboek vier rechtbanken aan. Of het vervolgt, hangt af van art. 22
en 25 van de verordening.
-/

namespace Wetgeving.WetboekVanStrafvordering

open WetOpDeRechterlijkeIndeling (Rechtbank)

/-- De competentie van art. 2 als het EOM elke zaak neemt die tot zijn taken hoort. Dat hoeft niet: art. 25 lid 3 en 27 van de verordening
laten zaken bij het nationale openbaar ministerie. -/
def competentieVoor (f : VerordeningEOM.Feit) : BijzondereCompetentie := if f.taakEOM then .europeesOpenbaarMinisterie else .geen

/-- **De schade bepaalt waar de verdachte terechtstaat.** Btw-fraude in twee landen, gepleegd in Limburg, komt onder de tien miljoen euro bij
de rechtbank Limburg. Vanaf dat bedrag is die niet bevoegd, en Oost-Brabant wel. -/
theorem btwFraude_rechtbank (zee : Rechtbank → Bool) :
    let zaak : Zaakligging := { pleegplaatsen := [.limburg] }
    zaak.bevoegd zee (competentieVoor ⟨.btwFraude 2, 9999999, false, false⟩) .limburg = true ∧
    zaak.bevoegd zee (competentieVoor ⟨.btwFraude 2, 10000000, false, false⟩) .limburg = false ∧
    zaak.bevoegd zee (competentieVoor ⟨.btwFraude 2, 10000000, false, false⟩) .oostBrabant = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [competentieVoor, VerordeningEOM.Feit.taakEOM, VerordeningEOM.Feit.bevoegd, VerordeningEOM.Feit.magOptreden, Zaakligging.bevoegd, alleBevoegdheidsgronden, Zaakligging.bevoegdOp,
      concentratierechtbanken]

end Wetgeving.WetboekVanStrafvordering
