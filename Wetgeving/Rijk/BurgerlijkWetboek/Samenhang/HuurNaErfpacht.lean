import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Erfpacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEindeWoonruimte

/-!
# Samenhang: huur van woonruimte na het einde van erfpacht of vruchtgebruik (art. 3:217 lid 5, 5:94 lid 4, 7:269 en 7:271–7:277)

Art. 5:94 lid 4 beschermt de huurder van woonruimte waarop art. 7:271–7:277 van toepassing zijn en die er bij het einde van de erfpacht zijn hoofdverblijf heeft. De eigenaar moet de huur voortzetten; "artikel 269 lid 2 van Boek 7 is van overeenkomstige toepassing". Boek 3 en 5 nemen
"woonruimte met hoofdverblijf" als invoer; hier volgt zij uit de huurtitel.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-- Art. 5:94 lid 4 en 3:217 lid 5: gelden art. 7:271–7:277 op dag `d` voor deze huur, en woont de huurder er? In de proeftijd bij een hospita gelden zij niet allemaal (art. 7:232 lid 3); leeskeuze: dan is er geen bescherming. -/
@[artikel "5:94" 4, artikel "3:217" 5]
def Woonhuur.beschermdHoofdverblijf (h : Woonhuur) (hoofdverblijf : Bool) (d : Dag) : Bool := hoofdverblijf && h.geldt .overig d && h.geldt .opzeggingsgronden d && h.geldt .beslissingRechter d

/-- **De bewoner blijft zitten als de erfpacht eindigt, ook als de erfpachter niet mocht verhuren.** Voor een vakantiehuis, een kantoor of een huurder die er niet woont, geldt dat niet: dan bindt een verboden verhuur de eigenaar niet. -/
theorem art5_94_bewoner (m t o v : Bool) (s : Huursoort) (d : Dag) : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := d }
    art5_94_gestandDoen true t o v (h.beschermdHoofdverblijf true d) s = true ∧ art3_217_gestandDoen false m t o v (h.beschermdHoofdverblijf true d) s = true ∧ art5_94_gestandDoen true t o v (h.beschermdHoofdverblijf false d) s = false ∧
    art5_94_gestandDoen true t o v (Woonhuur.beschermdHoofdverblijf { h with naarAardKort := true } true d) s = false ∧ art5_94_gestandDoen true t o v (Woonhuur.beschermdHoofdverblijf { h with object := voorbeeldKantoor } true d) s = false := by
  have h1 : (Woonhuur.mk voorbeeldHuis d false false false).beschermdHoofdverblijf true d = true := by simp [Woonhuur.beschermdHoofdverblijf, Woonhuur.geldt, Woonhuur.afdeling5, Woonhuur.hospitaproeftijd]; decide
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · simp [art5_94_gestandDoen, art3_217_gestandDoen, h1]
  · simp [art3_217_gestandDoen, h1]
  · simp [art5_94_gestandDoen, art3_217_gestandDoen, Woonhuur.beschermdHoofdverblijf, Woonhuur.geldt, Woonhuur.afdeling5]
  · have : voorbeeldKantoor.woonruimte = false := by decide
    simp [art5_94_gestandDoen, art3_217_gestandDoen, Woonhuur.beschermdHoofdverblijf, Woonhuur.geldt, Woonhuur.afdeling5, this]

/-- Art. 5:94 lid 4 met art. 7:269 lid 2: kan de eigenaar de huur die hij moest voortzetten, laten eindigen? Op dezelfde gronden en binnen dezelfde zes maanden als een hoofdverhuurder bij onderhuur. -/
@[artikel "5:94" 4, artikel "3:217" 5, artikel "7:269" 2]
def art5_94_lid4_eindigen (g : Onderhuurgrond) (eindeErfpacht gevorderd : Dag) : Bool := g.eindigt eindeErfpacht gevorderd

/-- **De eigenaar heeft na de erfpacht een half jaar om van een huurder zonder inkomen af te komen**; daarna kan hij alleen nog opzeggen op de gronden van art. 7:274. "Ik wil het huis leeg" is nooit genoeg. -/
theorem art5_94_halfJaar (v : Verhuurobject) (a b : Dag) : let e := Datum.nr ⟨2026, 3, 1⟩; let half := Datum.nr ⟨2026, 9, 1⟩
    art5_94_lid4_eindigen .financieel e half = true ∧ art5_94_lid4_eindigen .financieel e (half + 1) = false ∧ art5_94_lid4_eindigen .anders e half = false ∧ Huurgrond.anders.toewijsbaar v e a b = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- **Een kamerhuurder die pas bij de erfpachter thuis introk, heeft nog geen bescherming.** Na negen maanden wel. -/
theorem art5_94_hospita : let h : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 1⟩, bijVerhuurderInHuis := true }
    h.beschermdHoofdverblijf true (Datum.nr ⟨2026, 9, 30⟩) = false ∧ h.beschermdHoofdverblijf true (Datum.nr ⟨2026, 10, 1⟩) = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
