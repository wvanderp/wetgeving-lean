import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.Grondwet.H05.Bestuur
import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte
import Wetgeving.Rijk.WetOpenOverheid.H03.Actief

/-!
# De Wet open overheid en de Grondwet (art. 80 en 110)

Art. 110 Grondwet draagt de wetgever op openbaarheid te regelen, art. 80 lid 1 openbaarmaking van adviezen.
-/

namespace Wetgeving.WetOpenOverheid

/-- De Woo is een wet in formele zin. -/
def grondslag : Grondwet.Grondslag := .wet

/-- **De Woo voert art. 110 Grondwet uit, maar niet voor de hele overheid.** De Grondwet richt zich tot "de overheid"; rechters en de wetgever vallen
buiten de Woo. Voor wie eronder valt, is al het vastgelegde openbaar, tenzij de wet het beperkt. -/
theorem grondwet110 (s : Stukgegevens) (belang : Bool) :
    Grondwet.art110_openbaarheid.1 = .overheid ∧ Grondwet.art110_openbaarheid.2.nageleefd (some grondslag) = true ∧
      art1_1_recht s belang false = s.publiekeInformatie ∧
      art2_2_vanToepassing true true (.staatsorgaan .rechtspraak) = false ∧
      art2_2_vanToepassing true true (.staatsorgaan .wetgevendeMacht) = false := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  simp [art1_1_recht]

/-- **Art. 80 lid 1 Grondwet is nog maar half uitgevoerd.** De wetgever moet openbaarmaking van adviezen regelen. Het onderdeel van de Woo dat daarover gaat
(art. 3.3 lid 2 onder e, zie lid 6), is nog niet in werking. Alleen voor de Raad van State is er een vaste plicht (art. 10.2b); voor andere
adviescolleges geldt de inspanningsplicht van art. 3.1. -/
theorem grondwet80 : Grondwet.art80_lid1_openbaarmaking.nageleefd none = false ∧
    Grondwet.art80_lid1_openbaarmaking.nageleefd (some grondslag) = true ∧
      Onderdeel.inWerking ⟨2, 'e'⟩ = false ∧ art10_2b_raadMaaktOpenbaar = true ∧ art3_1_moet {} true true = true := by decide

end Wetgeving.WetOpenOverheid
