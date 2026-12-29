import Wetgeving.Rijk.WetTijdelijkHuisverbod.H01.Huisverbod

/-!
# Wet tijdelijk huisverbod en Algemene termijnenwet

Art. 13 sluit de Algemene termijnenwet uit voor de duur van het verbod, niet voor de termijnen om te horen
(art. 6 lid 1) en om een afschrift te zenden (art. 8 lid 1).
-/

namespace Wetgeving.WetTijdelijkHuisverbod

/-- **De rechter kan op tijd horen terwijl het huisverbod al voorbij is.** Een verbod van 23 maart 2024
eindigt op 2 april. Wie op donderdag 28 maart om een voorziening vraagt, moet uiterlijk op 3 april worden
gehoord, omdat de Algemene termijnenwet de drie dagen over Pasen heen verlengt. Zonder die verlenging viel
het horen nog binnen het verbod. -/
theorem art6_horenNaEinde :
    einde (Datum.nr ⟨2024, 3, 23⟩) art2_lid1_dagen false <
      art6_lid1_uiterlijkHoren (Datum.nr ⟨2024, 3, 28⟩) ∧
    Datum.nr ⟨2024, 3, 28⟩ + art6_lid1_hoorDagen ≤
      einde (Datum.nr ⟨2024, 3, 23⟩) art2_lid1_dagen false := by decide +kernel

/-- Art. 8 lid 1 met de Algemene termijnenwet: twee weken na een uitspraak van de rechtbank van 25 april
2024 is het Hemelvaartsdag. Het afschrift mag dan nog tot en met maandag 13 mei worden verzonden. -/
theorem art8_afschriftNaHemelvaart :
    (art8_lid1_termijnDagen false).map
      (fun n => einddag .andere (Datum.nr ⟨2024, 4, 25⟩) (.dagen n) n) =
      some (Datum.nr ⟨2024, 5, 13⟩) := by decide +kernel

/-- Doet de rechtbank uitspraak op of na de dag van opleggen, dan loopt de termijn voor het afschrift altijd
door tot na het einde van een niet verlengd huisverbod. Bij de voorzieningenrechter is er geen termijn: dan
moet het onverwijld. -/
theorem art8_afschriftNaEinde (opgelegd uitspraak : Dag) (h : opgelegd ≤ uitspraak) :
    (∃ n, art8_lid1_termijnDagen false = some n ∧
      einde opgelegd art2_lid1_dagen false < uitspraak + n) ∧
    art8_lid1_termijnDagen true = none := by
  refine ⟨⟨14, rfl, ?_⟩, rfl⟩
  rw [einde_schuiftNiet]
  exact Nat.add_lt_add_of_le_of_lt h (by decide)

end Wetgeving.WetTijdelijkHuisverbod
