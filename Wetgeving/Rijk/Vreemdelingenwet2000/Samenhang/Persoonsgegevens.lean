import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Rijk.Vreemdelingenwet2000.H08.Biometrie

/-!
# Vreemdelingenwet 2000 en AVG: je gezicht bij de automatische grenspoort

Art. 9 AVG verbiedt het verwerken van biometrische gegevens. Art. 107b van de wet geeft de uitzondering voor een zwaarwegend algemeen belang (art. 9 lid 2 onder g AVG).
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- **Grenscontrole als publieke taak is niet genoeg voor een gezichtsscan**: zonder de uitzondering van art. 107b mag de poort haar niet maken, tenzij een Europese verordening het al toestaat. -/
theorem art107b_metAVG (g : Grenspoort) :
    AVG.rechtmatig (some (.publiekeTaak true true)) (bijzonder := true) (uitzonderingArt9 := g.uitzonderingGeldt || g.alToegestaan) = true ↔
      g.alToegestaan = true ∨ (g.noodzakelijk = true ∧ g.geautomatiseerdSysteem = true) := by
  obtain ⟨n, s, a, b⟩ := g
  cases n <;> cases s <;> cases a <;> simp [AVG.rechtmatig, AVG.Grondslag.geldt, Grenspoort.uitzonderingGeldt]

end Wetgeving.Vreemdelingenwet2000
