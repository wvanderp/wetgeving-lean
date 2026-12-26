import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.SpelEnWeddenschap
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel

/-!
# Wet op de kansspelen, art. 38 en 39: een prijs opeisen

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`).
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>
-/

namespace Wetgeving.WetOpDeKansspelen

/-- Art. 39: kan de winnaar zijn prijs bij de rechter opeisen? Art. 1825 van het Burgerlijk Wetboek (nu art. 7A:1825) "is niet van
toepassing op prijzen en premies, behaald in gelegenheden, gegeven met vergunning". -/
@[artikel "39"]
def art39_prijsOpeisbaar (vergunning : Bool) (s : BurgerlijkWetboek.Speelschuld) : Bool :=
  vergunning || BurgerlijkWetboek.art7A_1825_rechtsvordering s

/-- Art. 38: aanspraken op een prijs uit een spel met vergunning "vervallen na verloop van een jaar na de dag waarop zij zijn ontstaan".
Ontstaan op 10 juni, dan is 10 juni van het volgende jaar de laatste dag. -/
@[artikel "38"]
def art38_vervallen (vergunning : Bool) (ontstaan op : Datum) : Bool := vergunning && decide ((ontstaan.plusJaren 1).nr < op.nr)

/-- **Met vergunning is een prijs altijd op te eisen; zonder vergunning beslist het Burgerlijk Wetboek.** Of een loterij daar een spel of
weddenschap is, is omstreden (zie BEVINDINGEN.md) en dus invoer. -/
theorem art39_vergunningBeslist (s : BurgerlijkWetboek.Speelschuld) :
    art39_prijsOpeisbaar true s = true ∧
      (art39_prijsOpeisbaar false s = false ↔ s.uitSpelOfWeddenschap = true ∧ s.lichaamsoefening = false) := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- De vergunning helpt de winnaar aan een vordering, maar geeft die ook een einddatum. -/
theorem art38_eenJaar :
    art38_vervallen true ⟨2026, 6, 10⟩ ⟨2027, 6, 10⟩ = false ∧ art38_vervallen true ⟨2026, 6, 10⟩ ⟨2027, 6, 11⟩ = true ∧
      art38_vervallen false ⟨2026, 6, 10⟩ ⟨2027, 6, 11⟩ = false := by decide

end Wetgeving.WetOpDeKansspelen
