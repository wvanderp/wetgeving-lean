import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H08.Personeel
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen

/-!
# Lopende zaken na een gemeentelijke herindeling: art. 18 en art. 75 Wet algemene regels herindeling

Beide artikelen houden een lopende zaak bij dezelfde rechter, maar zij leggen de grens op een andere dag.
-/

namespace Wetgeving.WetOpDeRechterlijkeIndeling

open WetAlgemeneRegelsHerindeling (datumVanHerindeling art75_zelfdeRechter)

/-- **De twee wetten verschillen één dag.** Voor een zaak van vóór de herindeling zeggen zij hetzelfde, en voor een zaak van erna ook. Begint de zaak op
1 januari zelf, dan houdt de oude rechtbank haar volgens art. 18, terwijl art. 75 haar niet noemt. -/
theorem art18_art75 (inwerkingtreding : Datum) (sinds : Dag) (voor na : Rechtbank) (hv : voor ≠ na) :
    (art18_rechtbank sinds (datumVanHerindeling inwerkingtreding).nr voor na = voor ↔
      art75_zelfdeRechter sinds (datumVanHerindeling inwerkingtreding).nr = true ∨ sinds = (datumVanHerindeling inwerkingtreding).nr) := by
  generalize (datumVanHerindeling inwerkingtreding).nr = h
  unfold art18_rechtbank art75_zelfdeRechter
  rw [decide_eq_true_eq]
  by_cases hs : sinds ≤ h
  · simp [hs, Nat.lt_or_eq_of_le hs]
  · have h1 : ¬ sinds < h := fun x => hs (Nat.le_of_lt x)
    have h2 : sinds ≠ h := fun x => hs (Nat.le_of_eq x)
    simp [hs, h1, h2, Ne.symm hv]

end Wetgeving.WetOpDeRechterlijkeIndeling
