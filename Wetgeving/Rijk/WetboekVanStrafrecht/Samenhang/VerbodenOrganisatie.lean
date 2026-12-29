import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Corporatie
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde

/-!
# Het Wetboek van Strafrecht en het Burgerlijk Wetboek: de verboden organisatie

De burgerlijke rechter verbiedt een rechtspersoon (art. 2:20 BW) of verklaart dat een buitenlandse organisatie in strijd is met de openbare orde (art. 10:122 BW). Art. 184a
lid 2 en 140 lid 2 maken doorgaan strafbaar.
-/

namespace Wetgeving.WetboekVanStrafrecht

open BurgerlijkWetboek (Verbodsbevel Werkzaamheid art10_122_verklaring art10_122_lid2_werkt)

/-- **Er valt geen gat tussen het bevel en het verbod.** Loopt de zaak nog, dan is overtreding van het bevel strafbaar. Op de dag dat het verbod onherroepelijk wordt,
vervalt het bevel en neemt art. 140 lid 2 het over. -/
theorem verbod_zonderGat (b : Verbodsbevel) (d op : Dag) (r : Organisatierol) (hd : b.onherroepelijkOp = some d) :
    (b.geldt op = true → art184a_toepasselijk true none (b.geldt op) = some art184a_lid2 ∧ op < d) ∧
    (d ≤ op → art184a_toepasselijk true none (b.geldt op) = none ∧ (art140_lid2_toepasselijk true (decide (d ≤ op)) false false r).isSome = true) := by
  constructor
  · intro h
    refine ⟨by rw [h]; rfl, ?_⟩
    simp only [Verbodsbevel.geldt, hd, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · intro h
    have : b.geldt op = false := (BurgerlijkWetboek.art2_20_lid5_grenzen b op).2 d hd h
    refine ⟨by rw [this]; rfl, ?_⟩
    simp only [h, decide_true]
    cases r <;> rfl

/-- **Bij een buitenlandse organisatie werkt de verklaring al de volgende dag, maar doorgaan is pas strafbaar als zij onherroepelijk is.** Art. 10:122 lid 2 BW wacht niet
op een hoger beroep, art. 140 lid 2 wel. -/
theorem buitenlandseOrganisatie_later (w : Werkzaamheid) (h : w.bedreigtRechtsstaat = true) (uitspraak : Dag) (r : Organisatierol) :
    art10_122_lid2_werkt uitspraak (uitspraak + 1) = true ∧ art140_lid2_toepasselijk true false false (art10_122_verklaring true false w && false) r = none ∧
    (art140_lid2_toepasselijk true false false (art10_122_verklaring true false w && true) r).isSome = true := by
  have hv : art10_122_verklaring true false w = true := by simp [art10_122_verklaring, Werkzaamheid.inStrijdMetOpenbareOrde, h]
  refine ⟨by simp [art10_122_lid2_werkt], by rw [hv]; cases r <;> rfl, by rw [hv]; cases r <;> rfl⟩

end Wetgeving.WetboekVanStrafrecht
