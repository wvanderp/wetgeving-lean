import Wetgeving.Rijk.Gemeentewet.H09.OverlastBoete
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Inschrijving

/-!
# De Gemeentewet en de Wet basisregistratie personen: de boete die niet aankomt

Is een boete voor overlast onbestelbaar op het opgegeven adres, dan gaat zij naar het adres in de basisregistratie personen (art. 154e). Dat is
het adres van art. 1.1 onder q van de Wet basisregistratie personen: het woonadres of het briefadres.
-/

namespace Wetgeving.Gemeentewet

open WetBasisregistratiePersonen (art1_1_q_adres art2_23_briefadres)

/-- De bezorging bij iemand met dit woonadres en briefadres. `beschermd`: hij koos een briefadres wegens zijn instelling of veiligheid
(art. 2.40 en 2.41 Wet brp). -/
@[artikel "154e"]
def Bezorging.vanIngeschrevene {A : Type} (opgegeven : A) (woonadres briefadres : Option A) (beschermd : Bool)
    (onbestelbaarOpgegeven onbestelbaarBrp : Bool) : Bezorging A :=
  { opgegevenAdres := opgegeven, brpAdres := art1_1_q_adres woonadres briefadres beschermd, onbestelbaarOpgegeven, onbestelbaarBrp }

/-- **Ook wie dakloos is, geldt als bekend met de boete.** Zonder woonadres schrijft het college hem ambtshalve in op een briefadres, zo nodig
dat van de gemeente (art. 2.23 Wet brp). Komt de boete ook daar niet aan, dan is zij toch bekend (art. 154e). -/
theorem boete_zonderWoonadres {A : Type} [DecidableEq A] (z : Bezorging A) (gever gemeentehuis : A) (stemtIn : Bool)
    (h : z.brpAdres = art1_1_q_adres none
      ((art2_23_briefadres true false false stemtIn).map fun | .gemeentehuis => gemeentehuis | _ => gever) false) : z.bekend = true := by
  cases stemtIn <;> exact z.ingeschrevenIsBekend _ h

/-- **De boete gaat naar het briefadres, niet naar het geheime woonadres.** Wie om veiligheid een briefadres kreeg, wordt daar aangeschreven;
bij ieder ander gaat het woonadres voor. -/
theorem boete_briefadres (opgegeven woon brief : Nat) (hw : woon ≠ opgegeven) (hb : brief ≠ opgegeven) (b : Bool) :
    (Bezorging.vanIngeschrevene opgegeven (some woon) (some brief) true true b).adressen = [opgegeven, brief] ∧
    (Bezorging.vanIngeschrevene opgegeven (some woon) (some brief) false true b).adressen = [opgegeven, woon] := by
  simp [Bezorging.vanIngeschrevene, Bezorging.adressen, art1_1_q_adres, Option.filter, hw, hb]

end Wetgeving.Gemeentewet
