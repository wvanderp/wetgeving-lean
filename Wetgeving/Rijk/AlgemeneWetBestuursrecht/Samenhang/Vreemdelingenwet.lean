import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Reikwijdte
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Bewaring

/-!
# Vreemdelingenbewaring: art. 1:6 onder b Awb naast art. 94 Vreemdelingenwet 2000
-/

namespace Wetgeving.Awb

/-- **De opsluiting valt buiten bezwaar en beroep van de Awb, de beslissing om op te sluiten niet.** Art. 1:6 onder b sluit alleen de tenuitvoerlegging uit; daarover blijft een klacht mogelijk (hoofdstuk 9). Over de
maatregel zelf oordeelt de rechter, en wel snel: bij elke soort maatregel wordt de vreemdeling uiterlijk op de twintigste dag gehoord als de kennisgeving op de dag van oplegging komt. -/
theorem art1_6_bewaring (m : Vreemdelingenwet2000.Vrijheidsmaatregel) (d : Nat) (u : Bool) : art1_6_nietUitgesloten (some .vrijheidsbenemingVreemdelingenwet) 7 = false ∧
    art1_6_nietUitgesloten (some .vrijheidsbenemingVreemdelingenwet) 8 = false ∧ art1_6_nietUitgesloten (some .vrijheidsbenemingVreemdelingenwet) 9 = true ∧ art1_6_nietUitgesloten none 8 = true ∧
    @LE.le Nat _ (Vreemdelingenwet2000.art94_zittingUiterlijk m d d u) (d + 20) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h : ∀ a b : Bool, @LE.le Nat _ (if a then d + 14 else d + (if b then 21 else 15) - 1) (d + 20) := by intro a b; cases a <;> cases b <;> simp <;> omega
  exact h m.oudeTermijnen u

end Wetgeving.Awb
