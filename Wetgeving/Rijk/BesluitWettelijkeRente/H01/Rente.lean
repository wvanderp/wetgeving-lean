import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Besluit vaststelling wettelijke rente: art. 1

Bron: BWBR0047640, toestand 1 januari 2027, met de eerdere toestanden sinds 1 januari 2023. <https://wetten.overheid.nl/BWBR0047640/2027-01-01>

Een rentevoet telt in honderdsten van een procent, zoals in Boek 6 BW (400 is 4%).
-/

namespace Wetgeving.BesluitWettelijkeRente

open BurgerlijkWetboek (Rentebesluit art6_120_voet art6_119_rente)

/-- Art. 1: de rentevoeten die het besluit sinds 1 januari 2023 vaststelde, met hun ingangsdatum. Sinds 1 januari 2027 is dat "vijf procent per jaar". -/
@[artikel "1"]
def art1_voeten : List Rentebesluit :=
  [⟨Datum.nr ⟨2023, 1, 1⟩, 400⟩,
   ⟨Datum.nr ⟨2023, 7, 1⟩, 600⟩,
   ⟨Datum.nr ⟨2024, 1, 1⟩, 700⟩,
   ⟨Datum.nr ⟨2025, 1, 1⟩, 600⟩,
   ⟨Datum.nr ⟨2026, 1, 1⟩, 400⟩,
   ⟨Datum.nr ⟨2027, 1, 1⟩, 500⟩]

/-- Art. 1: de wettelijke rente op een dag vanaf 1 januari 2023. Voor oudere dagen geldt het ingetrokken besluit; dan geeft deze regel 0. -/
@[artikel "1"]
def art1_wettelijkeRente (d : Dag) : Nat := art6_120_voet art1_voeten d

/-- **De rente over 2025 was zes procent, die over 2026 was vier.** Wie op 1 januari 2025 € 1.000 had moeten betalen, is na een jaar € 60 rente schuldig, en over het jaar daarna € 42,40: vier procent over € 1.060. -/
theorem art1_tweeJaar : art1_wettelijkeRente (Datum.nr ⟨2025, 12, 31⟩) = 600 ∧ art1_wettelijkeRente (Datum.nr ⟨2026, 1, 1⟩) = 400 ∧ art1_wettelijkeRente (Datum.nr ⟨2024, 7, 1⟩) = 700 ∧
    art6_119_rente art1_wettelijkeRente 100000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) = 6000 ∧ art6_119_rente art1_wettelijkeRente 100000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2027, 1, 1⟩) = 10240 := by decide +kernel

/-- Vanaf 1 januari 2027 geldt vijf procent. Bij doorlopend verzuim over € 1.000 sinds 1 januari 2025
bedraagt de rente over het derde jaar € 55,12 over de inmiddels opgebouwde grondslag van € 1.102,40. -/
theorem art1_verhoging2027 :
    art1_wettelijkeRente (Datum.nr ⟨2026, 12, 31⟩) = 400 ∧
    art1_wettelijkeRente (Datum.nr ⟨2027, 1, 1⟩) = 500 ∧
    art6_119_rente art1_wettelijkeRente 100000 (Datum.nr ⟨2025, 1, 1⟩)
        (Datum.nr ⟨2028, 1, 1⟩) = 15752 := by decide +kernel

/-- De oorspronkelijke rentevoet van vier procent gold pas vanaf 1 januari 2023
en bleef van kracht tot en met 30 juni 2023. -/
theorem art1_eersteRentevoet :
    art1_wettelijkeRente (Datum.nr ⟨2022, 12, 31⟩) = 0 ∧
    art1_wettelijkeRente (Datum.nr ⟨2023, 1, 1⟩) = 400 ∧
    art1_wettelijkeRente (Datum.nr ⟨2023, 6, 30⟩) = 400 ∧
    art1_wettelijkeRente (Datum.nr ⟨2023, 7, 1⟩) = 600 := by decide +kernel

/-- Stb. 2023, 484: per 1 januari 2024 gaat de rente van zes naar zeven procent. -/
theorem art1_verhoging2024 :
    art1_wettelijkeRente (Datum.nr ⟨2023, 12, 31⟩) = 600 ∧
    art1_wettelijkeRente (Datum.nr ⟨2024, 1, 1⟩) = 700 := by decide +kernel

end Wetgeving.BesluitWettelijkeRente
