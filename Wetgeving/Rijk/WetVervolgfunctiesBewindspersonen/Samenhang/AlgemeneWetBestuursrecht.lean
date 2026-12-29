import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Beslistermijn
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Verboden

/-!
# De wet en de Awb: hoe snel komt er een besluit over een ontheffing?

Een ontheffing van art. 3 of 4 is een beschikking op aanvraag van de Minister-President. De wet noemt geen beslistermijn.
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

/-- **Over een ontheffing moet de Minister-President binnen een redelijke termijn beslissen, en die is na acht weken voorbij** (art. 4:13 Awb), als er dan geen
besluit en geen bericht is. De twee tot vier weken voor een gewoon advies gelden niet. -/
theorem ontheffing_achtWeken (redelijk : Nat) (einde nu : Dag) (h : einde < nu) :
    Awb.art4_13_beslisduur ontheffing_beslisweken redelijk = redelijk ∧
      Awb.art4_13_lid2_inIederGevalVerstreken ontheffing_beslisweken einde nu False False ∧ ontheffingsadvies_lidGeldt 8 = false :=
  ⟨rfl, ⟨rfl, h, id, id⟩, rfl⟩

end Wetgeving.WetVervolgfunctiesBewindspersonen
