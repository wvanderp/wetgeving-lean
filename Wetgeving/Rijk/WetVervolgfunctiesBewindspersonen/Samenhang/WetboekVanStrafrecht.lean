import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Advies
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat

/-!
# De wet en het Wetboek van Strafrecht: welk geheim telt?

Art. 2 lid 3 onder b noemt "de geheimhoudingsplicht van bewindspersonen, bedoeld in artikel 98 van het Wetboek van Strafrecht".
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

open WetboekVanStrafrecht (Staatsgeheim art98_toepasselijk art272_vervuld)

/-- Wat een oud-bewindspersoon weet. -/
structure Kennis where
  /-- Een geheim van art. 98, als het er een is. -/
  staatsgeheim : Option Staatsgeheim := none
  /-- Geheim te houden wegens het ambt. -/
  ambtsgeheim : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2 lid 3 onder b: het risico telt mee bij een geheim dat art. 98 Sr beschermt: wie het opzettelijk aan een onbevoegde geeft, is strafbaar. -/
@[artikel "2" 3]
def art2_lid3b_telt (k : Kennis) : Bool := k.staatsgeheim.any fun g => (art98_toepasselijk g true true true).isSome

/-- **Voor een gewoon ambtsgeheim wijst de wet naar het verkeerde misdrijf.** Een minister die iets vertelt wat wegens het ambt geheim is maar geen
staatsgeheim, overtreedt art. 272 Sr, ook na het ontslag. Onderdeel b noemt alleen art. 98. Zulke kennis telt dan hooguit mee onder a, als de
nieuwe werkgever er voordeel van heeft. -/
theorem gewoonAmbtsgeheim_buitenB (k : Kennis) (hs : k.staatsgeheim = none) (ha : k.ambtsgeheim = true) :
    art2_lid3b_telt k = false ∧ art272_vervuld k.ambtsgeheim true true true = true := by
  simp [art2_lid3b_telt, hs, ha, art272_vervuld]

/-- Elk staatsgeheim telt wel mee. -/
theorem staatsgeheim_telt (g : Staatsgeheim) : art2_lid3b_telt { staatsgeheim := some g } = true := by cases g <;> rfl

end Wetgeving.WetVervolgfunctiesBewindspersonen
