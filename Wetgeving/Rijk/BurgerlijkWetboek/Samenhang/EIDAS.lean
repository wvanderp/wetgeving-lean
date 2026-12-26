import Wetgeving.Europa.VerordeningEIDAS.H01.Handtekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.ElektronischVerkeer

/-!
# Samenhang: de elektronische handtekening (art. 3:15a van het Burgerlijk Wetboek en art. 3 en 25 van de eIDAS-verordening)
-/

namespace Wetgeving.BurgerlijkWetboek

open VerordeningEIDAS (Handtekening art25_lid2_alsHandgeschreven art25_lid1_magOntkennen)

/-- De soort van art. 3:15a waar een handtekening volgens art. 3 van de verordening op een dag onder valt. -/
def ElektronischeHandtekening.volgensEIDAS (h : Handtekening) (op : Datum) : Option ElektronischeHandtekening :=
  if h.gekwalificeerd op then some .gekwalificeerd
  else if h.geavanceerd then some .geavanceerd
  else if h.elektronisch then some .gewoon
  else none

/-- **Art. 3:15a geeft precies wat art. 25 lid 2 van de verordening eist, en niet meer.** Zonder oordeel over de betrouwbaarheid telt een
handtekening als handgeschreven als zij gekwalificeerd is, en anders niet. -/
theorem art3_15a_art25 (h : Handtekening) (op : Datum) (s : ElektronischeHandtekening)
    (hs : ElektronischeHandtekening.volgensEIDAS h op = some s) :
    art3_15a_alsHandgeschreven s false = art25_lid2_alsHandgeschreven h op := by
  unfold ElektronischeHandtekening.volgensEIDAS at hs
  unfold art25_lid2_alsHandgeschreven
  cases hg : h.gekwalificeerd op <;> simp only [hg, ite_true] at hs
  · cases ha : h.geavanceerd <;> cases he : h.elektronisch <;> simp [ha, he] at hs <;> subst hs <;> rfl
  · simp only [Option.some.injEq] at hs; subst hs; rfl

/-- Wie een gewone handtekening afwijst omdat de methode niet betrouwbaar genoeg is (art. 3:15a), mag dat ook van de verordening. -/
theorem art3_15a_afwijzing : art3_15a_alsHandgeschreven .gewoon false = false ∧
    art25_lid1_magOntkennen [.onvoldoendeBetrouwbaar] = true := by decide

end Wetgeving.BurgerlijkWetboek
