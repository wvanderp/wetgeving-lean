import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Besluit vaststelling wettelijke rente: art. 1

Bron: BWBR0047640, toestand 1 januari 2026, met de eerdere toestanden sinds 1 januari 2023. <https://wetten.overheid.nl/BWBR0047640/2026-01-01>

Een rentevoet telt in honderdsten van een procent, zoals in Boek 6 BW (400 is 4%).
-/

namespace Wetgeving.BesluitWettelijkeRente

open BurgerlijkWetboek (Rentebesluit art6_120_voet art6_119_rente)

/-- Art. 1: de rentevoeten die het besluit sinds 1 januari 2023 vaststelde, met hun ingangsdatum. Sinds 1 januari 2026 is dat "vier procent per jaar". -/
@[artikel "1"]
def art1_voeten : List Rentebesluit :=
  [⟨Datum.nr ⟨2023, 1, 1⟩, 400⟩, ⟨Datum.nr ⟨2023, 7, 1⟩, 600⟩, ⟨Datum.nr ⟨2024, 1, 1⟩, 700⟩, ⟨Datum.nr ⟨2025, 1, 1⟩, 600⟩, ⟨Datum.nr ⟨2026, 1, 1⟩, 400⟩]

/-- Art. 1: de wettelijke rente op een dag vanaf 1 januari 2023. Voor oudere dagen geldt het ingetrokken besluit; dan geeft deze regel 0. -/
@[artikel "1"]
def art1_wettelijkeRente (d : Dag) : Nat := art6_120_voet art1_voeten d

/-- **De rente over 2025 was zes procent, die over 2026 is vier.** Wie op 1 januari 2025 € 1.000 had moeten betalen, is na een jaar € 60 rente schuldig, en over het jaar daarna € 42,40: vier procent over € 1.060. -/
theorem art1_tweeJaar : art1_wettelijkeRente (Datum.nr ⟨2025, 12, 31⟩) = 600 ∧ art1_wettelijkeRente (Datum.nr ⟨2026, 1, 1⟩) = 400 ∧ art1_wettelijkeRente (Datum.nr ⟨2024, 7, 1⟩) = 700 ∧
    art6_119_rente art1_wettelijkeRente 100000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) = 6000 ∧ art6_119_rente art1_wettelijkeRente 100000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2027, 1, 1⟩) = 10240 := by decide +kernel

end Wetgeving.BesluitWettelijkeRente
