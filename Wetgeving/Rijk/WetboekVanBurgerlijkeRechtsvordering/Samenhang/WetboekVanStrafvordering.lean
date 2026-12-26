import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Getuigen

/-! # Getuigen in een civiele zaak en in een strafzaak -/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- **Wie bij de civiele rechter de eed aflegt, kan dat ook bij de rechter-commissaris, en andersom.** Art. 177 lid 3 en art. 216a Wetboek van
Strafvordering trekken dezelfde grens: zestien jaar, en begrijpen wat een eed is. In een strafzaak moet er wel eerst een reden voor beëdiging
zijn. -/
theorem art177_zoalsStrafzaak (g : WetboekVanStrafvordering.Gehoorde) (hd : g.deskundige = false) (hn : g.noodzakelijkGeacht = true) :
    g.vorm = .beedigd ↔ art177_beedigen g.leeftijd (!g.beseftEedOnvoldoende) = true := by
  cases hb : g.beseftEedOnvoldoende <;> by_cases h : g.leeftijd < 16 <;>
    simp [WetboekVanStrafvordering.Gehoorde.vorm, art177_beedigen, hd, hn, hb, h] <;> omega

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
