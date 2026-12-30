import Basis.Kalender
import Basis.Verwijzing

/-!
# Overgangswet nieuw Burgerlijk Wetboek, art. 189aa: producten van vóór 9 december 2026

Bron: BWBR0002565, toestand 9 december 2026 (`BWBR0002565_2026-12-09_0.xml`).
<https://wetten.overheid.nl/BWBR0002565/2026-12-09>
-/

namespace Wetgeving.OvergangswetNieuwBurgerlijkWetboek

/-- De eerste dag van het nieuwe recht over productaansprakelijkheid, die art. 189aa zelf noemt. -/
@[artikel "189aa"]
def productrechtVanaf : Dag := Datum.nr ⟨2026, 12, 9⟩

/-- Art. 189aa: gelden de nieuwe regels (art. 6:173 lid 2 en 6:184a–6:193 BW)? Alleen voor een product dat op of na 9 december 2026 in de handel is gebracht of in gebruik is gesteld. Voor een ouder product blijven de regels gelden zoals zij toen luidden. -/
@[artikel "189aa"]
def art189aa_nieuwRecht (inHandelOfGebruikOp : Dag) : Bool := decide (productrechtVanaf ≤ inHandelOfGebruikOp)

/-- **Beslissend is de dag van het product, niet die van het ongeluk.** Een apparaat dat op 8 december 2026 in de winkel kwam, valt ook bij een ongeluk in 2030 onder het oude recht. -/
theorem art189aa_grens : art189aa_nieuwRecht (Datum.nr ⟨2026, 12, 8⟩) = false ∧ art189aa_nieuwRecht (Datum.nr ⟨2026, 12, 9⟩) = true := by decide +kernel

end Wetgeving.OvergangswetNieuwBurgerlijkWetboek
