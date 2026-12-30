import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.OnroerendeZaken
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.GezagEnOverig

/-!
# Samenhang: over een open erf lopen (art. 5:22 BW) en verboden toegang (art. 461 Wetboek van Strafrecht)

Het BW zegt wanneer iemand op andermans erf mag komen, het Wetboek van Strafrecht wanneer dat strafbaar is. De feiten zijn dezelfde: een
afsluiting, mogelijke schade en een duidelijk verbod.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetboekVanStrafrecht (Grond art461)

/-- Een gewoon stuk grond, zonder gewas, voor art. 458–461 Sr: alleen het kenbare verbod telt. -/
def Erftoegang.alsGrond (e : Erftoegang) : Grond := { verbodenToegang := e.verbodKenbaar }

/-- **Een bord maakt betreden onrechtmatig én strafbaar; een dicht hek zonder bord alleen onrechtmatig.** Art. 461 Sr vraagt een duidelijk toegangsverbod, terwijl art. 5:22 BW ook afsluiting en mogelijke hinder noemt. -/
theorem betreden_bordOfHek (e : Erftoegang) (m : Nat) (hw : e.openbareWeg = false) :
    (e.verbodKenbaar = true → e.magBetreden = false ∧ e.alsGrond.toepasselijk false (.persoon m) = some art461) ∧
    (e.verbodKenbaar = false → e.afgesloten = true → e.magBetreden = false ∧ e.alsGrond.toepasselijk false (.persoon m) = none) := by
  constructor
  · intro h
    refine ⟨by simp [Erftoegang.magBetreden, h, hw], ?_⟩
    simp only [Erftoegang.alsGrond, h]; rfl
  · intro h ha
    refine ⟨by simp [Erftoegang.magBetreden, ha, hw], ?_⟩
    simp only [Erftoegang.alsGrond, h]; rfl

/-- **Wie volgens het BW op het erf mag komen, is niet strafbaar volgens art. 461**, behalve op een openbare weg met een verbodsbord; daar gaan de regels over openbare wegen voor. -/
theorem betreden_magIsNietStrafbaar (e : Erftoegang) (m : Nat) (hw : e.openbareWeg = false) (h : e.magBetreden = true) : e.alsGrond.toepasselijk false (.persoon m) = none := by
  have hv : e.verbodKenbaar = false := by cases hk : e.verbodKenbaar <;> simp_all [Erftoegang.magBetreden]
  simp only [Erftoegang.alsGrond, hv]; rfl

end Wetgeving.BurgerlijkWetboek
