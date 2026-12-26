import Wetgeving.Europa.AVG.H03.Inzage
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Inzage

/-! # Inzage in een civiele zaak en inzage in de eigen persoonsgegevens (art. 15 AVG) -/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- **Wie zijn eigen gegevens wil zien, vraagt dat met de AVG en niet met art. 194.** Art. 194 lid 4 geeft daar niets, hoe groot het belang ook is. Art. 15
AVG vraagt geen belang: worden de gegevens verwerkt, dan is een antwoord zonder kopie niet genoeg. -/
theorem art194_lid4_avg (v : Inzageverzoek) (h : v.eigenPersoonsgegevens = true) (w : AVG.Art15_Verwerking) (hw : w.verwerkt = true)
    (a : AVG.Art15_Antwoord) (ha : AVG.art15_voldaan w a = true) : v.moetGeven = false ∧ a.kopie = true := by
  refine ⟨art194_eigenGegevens v h, ?_⟩
  simp only [AVG.art15_voldaan, hw, Bool.and_eq_true, Bool.not_true, Bool.false_or] at ha
  exact ha.1.2

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
