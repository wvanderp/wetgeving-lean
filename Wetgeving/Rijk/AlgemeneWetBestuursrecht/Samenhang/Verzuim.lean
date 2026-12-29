import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.VerzuimEnRente
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Verzuim in de Awb (art. 4:97) en in het Burgerlijk Wetboek (art. 6:81 en 6:83)

De Awb heeft een eigen regel voor bestuursrechtelijke geldschulden. Zij komt neer op art. 6:83 onder a BW, een termijn die verstrijkt, maar kent geen beroep op overmacht.
-/

namespace Wetgeving.Awb

open BurgerlijkWetboek (Tekortkoming Oorzaak)

/-- Dezelfde geldschuld, gelezen met het Burgerlijk Wetboek: opeisbaar op de laatste betaaldag, met die dag als bepaalde termijn. -/
def alsBurgerlijk (laatsteDag : Dag) (betaald : Option Dag) (oorzaak : Oorzaak) : Tekortkoming :=
  { opeisbaar := laatsteDag, nagekomen := betaald, oorzaak := oorzaak, gronden := [.termijn laatsteDag] }

private theorem inVerzuim_iff (u d : Dag) (b : Option Dag) (o : Oorzaak) : (alsBurgerlijk u b o).inVerzuim d = (o.toerekenbaar && b.all (d < ·) && decide (u < d)) := by
  have : max u (u + 1) = u + 1 := Nat.max_eq_right (Nat.le_succ u)
  simp [alsBurgerlijk, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.isOnmogelijk, Tekortkoming.openstaand, Tekortkoming.begin_, BurgerlijkWetboek.Verzuimgrond.vanaf, this, Nat.succ_le_iff]

/-- **Zolang niet is betaald, geven beide wetten dezelfde dagen verzuim**, als de vertraging is toe te rekenen. -/
theorem art4_97_alsBW (u d : Dag) (o : Oorzaak) (h : o.toerekenbaar = true) : art4_97_inVerzuim u none d = (alsBurgerlijk u none o).inVerzuim d := by
  simp [inVerzuim_iff, art4_97_inVerzuim, h]

/-- **Overmacht helpt niet tegen de overheid.** Wie buiten zijn schuld te laat betaalt, is volgens de Awb in verzuim en volgens het BW niet. -/
theorem art4_97_overmacht (u : Dag) : art4_97_inVerzuim u none (u + 1) = true ∧ (alsBurgerlijk u none {}).inVerzuim (u + 1) = false := by
  refine ⟨by simp [art4_97_inVerzuim], ?_⟩
  simp [inVerzuim_iff, Oorzaak.toerekenbaar]

/-- **De rente begint in beide wetten op dezelfde dag** (art. 4:98 lid 1 Awb en 6:119 lid 1 BW): de dag na de laatste betaaldag. -/
theorem art4_98_zelfdeBegin (u : Dag) (b : Option Dag) (o : Oorzaak) (h : o.toerekenbaar = true) :
    ((Rentegrond.verzuim u).tijdvak b).map (·.van) = (alsBurgerlijk u b o).eersteVerzuimdag := by
  have : max u (u + 1) = u + 1 := Nat.max_eq_right (Nat.le_succ u)
  simp [Rentegrond.tijdvak, alsBurgerlijk, Tekortkoming.eersteVerzuimdag, Tekortkoming.begin_, BurgerlijkWetboek.Verzuimgrond.vanaf, BurgerlijkWetboek.eerste, h, this]

end Wetgeving.Awb
