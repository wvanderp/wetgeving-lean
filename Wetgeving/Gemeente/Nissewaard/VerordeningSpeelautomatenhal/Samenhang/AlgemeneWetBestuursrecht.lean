import Wetgeving.Gemeente.Nissewaard.VerordeningSpeelautomatenhal.H01.Speelautomatenhal
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege

/-!
# Verordening speelautomatenhal en Algemene wet bestuursrecht: te laat beslissen (art. 9 lid 10 en 10)
-/

namespace Wetgeving.VerordeningSpeelautomatenhal

/-- Beslist de burgemeester niet op tijd, dan ontstaat er geen vergunning van rechtswege: art. 9 lid 10 sluit paragraaf 4.1.3.3 Awb
uit. De gewone dwangsomregeling is daardoor niet uitgesloten (art. 4:20a Awb). -/
theorem art9_lid10_geenVergunningVanRechtswege (ontvangen nu : Dag) (verdaagd : Bool) (besluit : Option Dag) :
    Awb.art4_20b_beschikking art9_lid10_lexSilentioPositivo (art10_beslistermijn ontvangen verdaagd) nu besluit = none ∧
      Awb.art4_20a_sluitGewoneDwangsomUit art9_lid10_lexSilentioPositivo = false := by
  simp [Awb.art4_20b_beschikking, Awb.art4_20a_sluitGewoneDwangsomUit, art9_lid10_lexSilentioPositivo]

/-- Zonder art. 9 lid 10 zou de vergunning er op dag 29 na de ontvangst zijn, en na verdaging op dag 57. -/
theorem art10_zonderUitsluiting (ontvangen : Dag) :
    (Awb.art4_20b_beschikking true (art10_beslistermijn ontvangen false) (ontvangen + 29) none).map (·.gegeven) =
        some (ontvangen + 29) ∧
      Awb.art4_20b_beschikking true (art10_beslistermijn ontvangen false) (ontvangen + 28) none = none ∧
      (Awb.art4_20b_beschikking true (art10_beslistermijn ontvangen true) (ontvangen + 57) none).map (·.gegeven) =
        some (ontvangen + 57) ∧
      Awb.art4_20b_beschikking true (art10_beslistermijn ontvangen true) (ontvangen + 56) none = none := by
  simp [Awb.art4_20b_beschikking, art10_beslistermijn, Awb.BeschikkingVanRechtswege.gegeven, weken, Nat.add_assoc]

end Wetgeving.VerordeningSpeelautomatenhal
