import Wetgeving.Gemeente.Nissewaard.MarktverordeningNissewaard.H01.Weekmarkt
import Wetgeving.Rijk.Grondwet.H01.Proces

/-!
# Marktverordening Nissewaard 2015 en Grondwet: geen straf met terugwerkende kracht (art. 18 en 20)
-/

namespace Wetgeving.MarktverordeningNissewaard

/-- **Bevinding.** De verordening werkt terug tot 1 januari 2015 (art. 20) en maakt geen uitzondering voor de strafbepaling van
art. 18. Art. 16 Grondwet doet dat wel: wie haar overtrad vóór zij op 11 februari 2015 in werking trad, is op grond van deze
verordening niet strafbaar. -/
theorem art20_terugwerkendeKracht_geenStraf (feit : Datum) (h1 : (⟨2015, 1, 1⟩ : Datum).nr ≤ feit.nr)
    (h2 : feit.nr < (⟨2015, 2, 11⟩ : Datum).nr) :
    art20_looptijd.geldtOp feit = true ∧
      Grondwet.art16_strafbaar feit [⟨.krachtensWet, ⟨art20_inwerkingtreding, none⟩⟩] = false ∧
      Grondwet.art16_strafbaar art20_inwerkingtreding [⟨.krachtensWet, ⟨art20_inwerkingtreding, none⟩⟩] = true := by
  refine ⟨by simp [Looptijd.geldtOp, art20_looptijd, h1], ?_, by decide⟩
  simp [Grondwet.art16_strafbaar, Looptijd.geldtOp, art20_inwerkingtreding, Nat.not_le.2 h2]

end Wetgeving.MarktverordeningNissewaard
