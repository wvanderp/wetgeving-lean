import Wetgeving.Rijk.WetOpDeKansspelbelasting.H02.Prijs

/-!
# Wet op de kansspelbelasting, art. 5: het tarief

Bron: zie `H01/Belastingplicht`. In de toestand van 2025 was het tarief 34,2%.

Bedragen zijn in eurocent. De wet zegt niet hoe je afrondt; hier gaat de belasting naar beneden op hele centen.
-/

namespace Wetgeving.WetOpDeKansspelbelasting

/-- Art. 5 lid 1: "De belasting bedraagt 37,8 percent." -/
@[artikel "5" 1]
def art5_lid1_belasting (grondslag : Nat) : Nat := grondslag * 378 / 1000

/-- Art. 5 lid 2: betaalt de organisator de belasting voor de winnaar, dan telt de prijs maal 100/62,2. -/
@[artikel "5" 2]
def art5_lid2_belasting (prijs : Nat) : Nat := prijs * 1000 * 378 / (622 * 1000)

/-- De belasting van de winnaar: art. 1, 3, 4 en 5 samen. -/
@[artikel "5" 1]
def belasting (o : Onderdeel) (w : Winst) : Nat :=
  if art4_lid1_vrijgesteld o w then 0 else art5_lid1_belasting (art3_lid1_grondslag o w)

/-- Wat de winnaar van zijn prijs overhoudt. -/
def netto (o : Onderdeel) (w : Winst) : Nat := w.prijs - belasting o w

/-- **De twee getallen van art. 5 passen bij elkaar.** Over de verhoogde prijs is 37,8% precies wat er bovenop de beloofde prijs kwam, zodat de
winnaar de beloofde prijs overhoudt. -/
theorem art5_lid2_nettoIsBeloofd (n : Nat) :
    art5_lid2_belasting (622 * n) = art5_lid1_belasting (1000 * n) ∧ 1000 * n - art5_lid1_belasting (1000 * n) = 622 * n := by
  simp only [art5_lid2_belasting, art5_lid1_belasting]
  omega

/-- **De grens van € 449 is geen belastingvrije voet.** Wie iets meer wint, betaalt over de hele prijs. Een prijs boven € 449 tot en met € 721,86
levert daardoor niet meer op dan een prijs van € 449. -/
theorem art4_drempel (p inleg : Nat) (h : 44900 < p) (hi : inleg < p) :
    netto .g ⟨44900, inleg⟩ = 44900 ∧ (netto .g ⟨p, inleg⟩ ≤ 44900 ↔ p ≤ 72186) := by
  have h1 : ¬ p ≤ 44900 := by omega
  have h2 : ¬ p ≤ inleg := by omega
  constructor
  · simp [netto, belasting, art4_lid1_vrijgesteld]
  · simp [netto, belasting, art4_lid1_vrijgesteld, art3_lid1_grondslag, art5_lid1_belasting, h1, h2]
    omega

/-- **Bij een buitenlands online spel telt alleen de winst van de maand, bij een loterij de hele prijs.** Voor € 2.000 aan prijzen en € 1.500 aan
inzetten is de belasting € 189 of € 756. -/
theorem art3_inzetTeltAlleenOnline : belasting .i ⟨200000, 150000⟩ = 18900 ∧ belasting .g ⟨200000, 150000⟩ = 75600 := by decide

/-- Wie bij een loterij niet meer terugkrijgt dan de inleg, betaalt niets, hoe hoog het bedrag ook is. -/
theorem art4_nietMeerDanInleg (prijs inleg : Nat) (h : prijs ≤ inleg) : belasting .g ⟨prijs, inleg⟩ = 0 := by
  simp [belasting, art4_lid1_vrijgesteld, h]

end Wetgeving.WetOpDeKansspelbelasting
