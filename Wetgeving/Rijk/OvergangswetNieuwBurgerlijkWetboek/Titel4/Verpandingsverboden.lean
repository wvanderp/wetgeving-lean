import Basis.Kalender
import Basis.Verwijzing

/-!
# Overgangswet nieuw Burgerlijk Wetboek, art. 85a: bestaande verpandingsverboden

Bron: BWBR0002565, toestand 9 december 2026 (`BWBR0002565_2026-12-09_0.xml`).
<https://wetten.overheid.nl/BWBR0002565/2026-12-09>

De Wet opheffing verpandingsverboden (Stb. 2025, 72) trad op 1 juli 2025 in werking (Stb. 2025, 92). Art. 3:83 lid 3 van het Burgerlijk
Wetboek verklaart sindsdien een verbod op overdracht of verpanding van een handelsvordering nietig. Oude afspraken kregen drie maanden respijt.
-/

namespace Wetgeving.OvergangswetNieuwBurgerlijkWetboek

/-- De dag waarop de Wet opheffing verpandingsverboden in werking trad (Stb. 2025, 92). -/
def verpandingswetInWerking : Dag := Datum.nr ⟨2025, 7, 1⟩

/-- Art. 85a: vanaf welke dag een beding van `gemaaktOp` nietig is: "voor bestaande bedingen vanaf drie maanden na het tijdstip van
inwerkingtreding". Een nieuw beding is meteen nietig. -/
@[artikel "85a"]
def art85a_nietigVanaf (gemaaktOp : Dag) : Dag :=
  if gemaaktOp < verpandingswetInWerking then Kalender.maandenLater verpandingswetInWerking 3 else gemaaktOp

/-- **Een verbod van de laatste dag onder het oude recht hield nog drie maanden stand, een verbod van een dag later geen moment.** -/
theorem art85a_grens : art85a_nietigVanaf (Datum.nr ⟨2025, 6, 30⟩) = Datum.nr ⟨2025, 10, 1⟩ ∧
    art85a_nietigVanaf (Datum.nr ⟨2025, 7, 1⟩) = Datum.nr ⟨2025, 7, 1⟩ := by decide +kernel

/-- **Sinds 1 oktober 2025 helpt het niet meer dat een verbod oud is.** -/
theorem art85a_uitgewerkt (gemaaktOp op : Dag) (hg : gemaaktOp ≤ op) (ho : Datum.nr ⟨2025, 10, 1⟩ ≤ op) : art85a_nietigVanaf gemaaktOp ≤ op := by
  have h : Kalender.maandenLater verpandingswetInWerking 3 = Datum.nr ⟨2025, 10, 1⟩ := by decide +kernel
  unfold art85a_nietigVanaf
  split
  · rw [h]; exact ho
  · exact hg

end Wetgeving.OvergangswetNieuwBurgerlijkWetboek
