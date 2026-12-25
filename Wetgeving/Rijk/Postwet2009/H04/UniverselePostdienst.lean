import Wetgeving.Rijk.Postwet2009.H01.Begrippen

/-!
# Postwet 2009, art. 16: wat de universele postdienst omvat

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

/-- Art. 16 lid 1 en 2: het hoogste gewicht in gram, per soort stuk. Dagbladen en tijdschriften staan er niet bij. Een boek (lid 2 onder b)
is hier niet apart genomen. -/
@[artikel "16" 1, artikel "16" 2]
def art16_hoogsteGewicht : Inhoud → Traject → Option Nat
  | .mededelingen, _ => some 2000
  | .zaken _, .binnenNederland => some 10000
  | .zaken _, _ => some 20000
  | .braille, _ => some 7000
  | .dagbladOfTijdschrift, _ => none

/-- Art. 16 lid 1 en 2: valt het vervoer van dit stuk in elk geval onder de universele postdienst? Het moet ook een poststuk zijn (art. 2). -/
@[artikel "16" 1, artikel "16" 2]
def art16_universeel (s : Stuk) (t : Traject) : Bool :=
  art2_lid1_b_poststuk s t && (art16_hoogsteGewicht s.inhoud t).any (s.gram ≤ ·)

/-- Een geadresseerde brief of kaart valt tot en met twee kilo altijd onder de universele postdienst, waar hij ook heen gaat. -/
theorem brief_universeel (s : Stuk) (t : Traject) (h : art2_lid1_a_brief s = true) :
    art16_universeel s t = decide (s.gram ≤ 2000) := by
  have hi : s.inhoud = .mededelingen := by
    simp only [art2_lid1_a_brief, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
  simp [art16_universeel, art2_lid1_b_poststuk, h, hi, art16_hoogsteGewicht]

/-- **Een pakket van precies twintig kilo valt tussen wet en besluit.** De wet neemt pakketten naar het buitenland mee tot en met twintig
kilo, maar het besluit noemt een pakket alleen "tot 20 kilogram" een poststuk. -/
theorem pakket_precies20kg (s : Stuk) (h : s.gram = 20000) (hi : s.inhoud = .zaken true) (ha : s.geadresseerd = true) :
    (art16_hoogsteGewicht s.inhoud .naarBuitenland).any (s.gram ≤ ·) = true ∧ art16_universeel s .naarBuitenland = false ∧
    art16_universeel { s with gram := 19999 } .naarBuitenland = true := by
  obtain ⟨i, g, l, b, d, a, f⟩ := s
  simp only at h hi ha
  subst h; subst hi; subst ha
  cases f <;> exact ⟨rfl, rfl, rfl⟩

/-- **De gewichtsgrenzen.** Binnen Nederland gaat een pakket mee tot en met 10 kilo, naar het buitenland zwaarder, en tekst voor blinden tot
en met 7 kilo. Een pakket van 25 kilo uit het buitenland is wel een poststuk, maar valt buiten de universele postdienst. -/
theorem art16_grenzen :
    let pakket (g : Nat) : Stuk := { inhoud := .zaken true, gram := g, lengte := 300, breedte := 200, dikte := 100 }
    let braille (g : Nat) : Stuk := { pakket g with inhoud := .braille }
    art16_universeel (pakket 10000) .binnenNederland = true ∧ art16_universeel (pakket 10001) .binnenNederland = false ∧
    art16_universeel (pakket 10001) .naarBuitenland = true ∧
    art16_universeel (braille 7000) .binnenNederland = true ∧ art16_universeel (braille 7001) .binnenNederland = false ∧
    art2_lid1_b_poststuk (pakket 25000) .uitBuitenland = true ∧ art16_universeel (pakket 25000) .uitBuitenland = false ∧
    art2_lid1_b_poststuk (pakket 30000) .uitBuitenland = false := by decide

/-- Art. 16 lid 5: op hoeveel dagen per week de verlener ten minste ophaalt en bezorgt. -/
@[artikel "16" 5]
def art16_lid5_dagenPerWeek : Briefsoort → Nat
  | .gewoon => 5
  | .rouwOfMedisch => 6

end Wetgeving.Postwet2009
