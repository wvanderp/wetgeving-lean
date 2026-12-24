/-!
# Burgerlijk Wetboek Boek 3: verdelen naar evenredigheid

Hulpdefinities zonder eigen wetsartikel. Deelgenoten delen naar hun aandeel (art. 3:172 en 3:188), vruchtgebruikers bij aanwas (art. 3:203) en gelijke schuldeisers naar hun vordering (art. 3:277). Er wordt naar beneden afgerond, zodat er nooit meer uitgaat dan er is.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Verdeelt een bedrag naar evenredigheid van de delen. -/
def evenredig (bedrag : Nat) (delen : List Nat) : List Nat := delen.map fun d => bedrag * d / delen.sum

private theorem deling_som_le (a b t : Nat) : a / t + b / t ≤ (a + b) / t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · simp [h]
  · rw [Nat.le_div_iff_mul_le h, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a t) (Nat.div_mul_le_self b t)

private theorem som_delen_le (b t : Nat) (ds : List Nat) : (ds.map fun d => b * d / t).sum ≤ b * ds.sum / t := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (deling_som_le _ _ _)

/-- Er gaat nooit meer uit dan er te verdelen valt. -/
theorem evenredig_nietMeer (b : Nat) (ds : List Nat) : (evenredig b ds).sum ≤ b := by
  refine Nat.le_trans (som_delen_le b ds.sum ds) ?_
  rcases Nat.eq_zero_or_pos ds.sum with h | h
  · simp [h]
  · rw [Nat.mul_div_cancel _ h]; exact Nat.le_refl b

end Wetgeving.BurgerlijkWetboek
