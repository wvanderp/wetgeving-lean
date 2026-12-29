import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.AdministratiefBeroep
import Wetgeving.Rijk.BesluitProceskostenBestuursrecht.H01.Tarief

/-!
# De Algemene wet bestuursrecht en het Besluit proceskosten bestuursrecht: wat een gewonnen bezwaar oplevert

Art. 7:15 en 7:28 zeggen óf de kosten worden vergoed, het besluit zegt hoeveel (onderdeel A5 en B2 van de bijlage). Hier gaat het om rechtsbijstand in een zaak van gemiddeld gewicht in 2026.
-/

namespace Wetgeving.Awb

open BesluitProceskostenBestuursrecht (art2_lid1_rechtsbijstand waarde2026)

/-- **Een bezwaarschrift en een hoorzitting zijn samen € 1.332 waard, of niets.** Vraagt iemand er te laat om, waren de kosten niet nodig, blijft het besluit in stand of kon het bestuursorgaan er niets aan doen,
dan krijgt hij niets, hoe duur zijn advocaat ook was. -/
theorem art7_15_allesOfNiets (verzoek nodig herroepen wijten : Bool) :
    (if art7_15_vergoeden verzoek nodig herroepen wijten then art2_lid1_rechtsbijstand waarde2026.bezwaarOverig .gemiddeld [.bezwaarschrift, .hoorzitting] else 0) =
      if verzoek && nodig && herroepen && wijten then 133200 else 0 := by cases verzoek <;> cases nodig <;> cases herroepen <;> cases wijten <;> decide

/-- **In administratief beroep geldt hetzelfde tarief, maar naar de letter van art. 7:28 krijgt niemand het ooit.** Een beroepsorgaan vernietigt en "herroept" niet. Leest men dat als herroepen, dan levert alleen een
vernietiging geld op. Bij de rechter is hetzelfde werk € 1.868 waard. -/
theorem art7_28_tarief (b : BeslissingOpBeroep) : let bedrag := art2_lid1_rechtsbijstand waarde2026.bezwaarOverig .gemiddeld [.bezwaarschrift, .hoorzitting]
    (if art7_28_vergoeden true true true b then bedrag else 0) = (if b.herroepen .ookVernietigd then 133200 else 0) ∧ (if art7_28_vergoeden true true true b .letterlijk then bedrag else 0) = 0 ∧
      art2_lid1_rechtsbijstand waarde2026.beroep .gemiddeld [.beroepschrift, .zitting] = 186800 := by
  refine ⟨?_, by rw [art7_28_letterlijkNooit]; rfl, by decide⟩
  have hb : art2_lid1_rechtsbijstand waarde2026.bezwaarOverig .gemiddeld [.bezwaarschrift, .hoorzitting] = 133200 := by decide
  rw [hb]; cases b <;> rfl

end Wetgeving.Awb
