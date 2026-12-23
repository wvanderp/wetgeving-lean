import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities

/-!
# Hoofdstuk 2 — lokale hulpbegrippen

* `overtreding`: een verbod geldt en geen uitzondering is van toepassing;
* `rechthebbendeOp`: de definitie van APV 1:1 voor één persoon en één zaak;
* `Cm`: lengtematen.

Geen enkel begrip hier is een artikel; daarom heeft niets hier een `art2_…`-naam. Plaatsen komen uit
`H1/Definities.lean`, aanwijzingen uit `Aanwijzing.lean`, werkdagen uit `Werkdagen.lean`.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020

/-! ## Verboden en uitzonderingen -/

/-- Het patroon van bijna elk verbod in de APV: het verbod geldt **en** geen enkele uitzondering
(ontheffing, vergunning, buitentoepassingverklaring) is van toepassing. -/
def overtreding (verbod uitzondering : Prop) : Prop := verbod ∧ ¬ uitzondering

instance (v u : Prop) [Decidable v] [Decidable u] : Decidable (overtreding v u) := by
  unfold overtreding; infer_instance

theorem overtreding_vereist_verbod {v u : Prop} : overtreding v u → v := And.left

theorem uitzondering_sluit_overtreding_uit {v u : Prop} (h : u) : ¬ overtreding v u :=
  fun ⟨_, hu⟩ => hu h

/-! ## Rechthebbende -/

/-- Iemand met recht `r` op zaak `o` is rechthebbende in de zin van APV 1:1. `none`: alleen feitelijke
zeggenschap. Of het recht zeggenschap geeft, beslist het Burgerlijk Wetboek. -/
def rechthebbendeOp (r : Option Wetgeving.BurgerlijkWetboek.Recht)
    (o : Wetgeving.BurgerlijkWetboek.Object) : Bool :=
  (⟨(), (), o, r⟩ : H1.Zeggenschap Unit Unit).rechtsgrond.isSome

/-- Dit is de definitie van APV 1:1, voor één verhouding. -/
theorem rechthebbendeOp_iff (r : Option Wetgeving.BurgerlijkWetboek.Recht)
    (o : Wetgeving.BurgerlijkWetboek.Object) :
    rechthebbendeOp r o = true ↔ H1.art1_1_rechthebbende [⟨(), (), o, r⟩] () () := by
  simp [rechthebbendeOp, H1.art1_1_rechthebbende]

/-! ## Lengtes

Lengtes rekenen we in hele centimeters, zodat "2,2 meter" en "0,25 meter" exacte
natuurlijke getallen worden (220 en 25). -/

abbrev Cm := Nat

/-- `m` meter in centimeters. -/
def meter (m : Nat) : Cm := 100 * m

end Wetgeving.APVNissewaard2020.H2
