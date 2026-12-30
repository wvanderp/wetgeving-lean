import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import Wetgeving.Rijk.Gemeentewet.H15.Heffing

/-!
# De Gemeentewet en de Algemene wet inzake rijksbelastingen: de administratieplicht

Een onderneming moet voor het Rijk een administratie bijhouden en zeven jaar bewaren (art. 52 Algemene wet inzake rijksbelastingen). Art. 236 lid 1
zet dat artikel opzij voor gemeentelijke belastingen.
-/

namespace Wetgeving.Gemeentewet

open AlgemeneWetInzakeRijksbelastingen (Administratieplichtige art52_lid2_administratieplichtig)

/-- Moet deze belastingplichtige voor een gemeentelijke belasting een administratie voeren en bewaren? `bijAmvb`: de algemene maatregel van
bestuur van art. 246a verklaart art. 52 toch van toepassing. -/
@[artikel "236" 1, artikel "246a" 1]
def administratieVoorGemeente (w : Heffingswijze) (bijAmvb : Bool) (p : Administratieplichtige) : Bool :=
  (awrGeldt w "52" 2 || (bijAmvb && (art246a_terugTeHalen .algemeneWet).contains "52")) && art52_lid2_administratieplichtig p

/-- **De gemeente kan niet om de boeken vragen, tenzij een algemene maatregel van bestuur het regelt.** Dan geldt de plicht voor dezelfde
ondernemers als bij het Rijk; een gewone inwoner heeft haar nooit. -/
theorem administratie_alleenBijAmvb (w : Heffingswijze) (p : Administratieplichtige) (lid : Nat) :
    awrGeldt w "52" lid = false ∧ administratieVoorGemeente w false p = false ∧ administratieVoorGemeente w true p = art52_lid2_administratieplichtig p ∧
    administratieVoorGemeente w true .geen = false ∧ administratieVoorGemeente w true .ondernemer = true := by
  refine ⟨by simp [awrGeldt, art236_buitenToepassing], ?_⟩
  cases w <;> cases p <;> decide

end Wetgeving.Gemeentewet
