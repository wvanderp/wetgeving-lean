import Basis.Verwijzing
import Basis.Looptijd

/-!
# Regeling tijdelijke bekostiging opvang en huisvesting gemeenten: de uitkering (art. 8) en de looptijd (art. 13)

Bron: BWBR0052748, toestand 2026-07-01. Bedragen in eurocent.
-/

namespace Wetgeving.RegelingTijdelijkeBekostigingOpvang

/-- Wat een gemeente voor een project uitgeeft. De eerste vier zijn werkelijk gemaakte kosten. -/
structure Project where
  /-- Art. 2 lid 1 onder a. -/
  transitiekosten : Nat := 0
  /-- Art. 2 lid 1 onder b. -/
  exploitatiekosten : Nat := 0
  /-- Art. 2 lid 3. -/
  bijzondereKosten : Nat := 0
  /-- Art. 2 lid 5: verstrekkingen aan ontheemden. -/
  verstrekkingen : Nat := 0
  /-- Bed maal dag, beschikbaar voor ontheemden of mensen die onder de Wet COA vallen. -/
  beschikbareBeddagen : Nat := 0
  /-- Persoon maal dag na plaatsing, voor vreemdelingen die niet onder de Wet COA vallen; per persoon ten hoogste twee jaar. -/
  geplaatsteDagen : Nat := 0
  /-- Art. 8 lid 7: eigen bijdragen, gebruiksvergoedingen en huur die bewoners aan de gemeente betalen. -/
  betaaldDoorBewoners : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 8 lid 2 en 3: € 11 per plek per dag (art. 1, "vergoeding") voor de uitvoeringskosten. Vanaf 1 januari 2027 wordt dit bedrag
geïndexeerd (lid 6). -/
@[artikel "8" 2, artikel "8" 3]
def art8_perPlek : Nat := 1100

/-- Art. 8 lid 1, 2, 3 en 7: de werkelijke kosten, en voor de uitvoering een vast bedrag per plek, min wat bewoners betalen. -/
@[artikel "8" 1, artikel "8" 7]
def art8_hoogte (p : Project) : Nat :=
  p.transitiekosten + p.exploitatiekosten + p.bijzondereKosten + p.verstrekkingen +
    art8_perPlek * (p.beschikbareBeddagen + p.geplaatsteDagen) - p.betaaldDoorBewoners

/-- Art. 13: in werking op 1 juli 2026, vervalt "met ingang van 4 maart 2030". -/
@[artikel "13"]
def art13_looptijd : Looptijd := ⟨⟨2026, 7, 1⟩, some ⟨2030, 3, 3⟩⟩

/-- **Honderd plekken voor ontheemden leveren in een jaar van 365 dagen € 401.500 op voor de uitvoering.** Lid 2 telt beschikbare bedden, dus of zij
bezet zijn, is geen invoer. -/
theorem art8_honderdPlekken : art8_hoogte { beschikbareBeddagen := 100 * 365 } = 40150000 := by decide

/-- Betalen bewoners niets, dan krijgt de gemeente al haar kosten van art. 8 lid 1 terug, en levert elke extra plekdag € 11 op. -/
theorem art8_dektKosten (p : Project) (h : p.betaaldDoorBewoners = 0) :
    p.transitiekosten + p.exploitatiekosten + p.bijzondereKosten + p.verstrekkingen ≤ art8_hoogte p ∧
    art8_hoogte { p with beschikbareBeddagen := p.beschikbareBeddagen + 1 } = art8_hoogte p + 1100 ∧
    art8_hoogte { p with geplaatsteDagen := p.geplaatsteDagen + 1 } = art8_hoogte p + 1100 := by
  simp only [art8_hoogte, art8_perPlek]; omega

/-- **Een eigen bijdrage levert de gemeente niets op**: wat bewoners betalen, gaat van de uitkering af, zolang die groot genoeg is. -/
theorem art8_lid7_bijdrageNaarRijk (p : Project) (b : Nat) (h0 : p.betaaldDoorBewoners = 0) (h : b ≤ art8_hoogte p) :
    art8_hoogte { p with betaaldDoorBewoners := b } + b = art8_hoogte p := by
  simp only [art8_hoogte, h0] at h ⊢; omega

end Wetgeving.RegelingTijdelijkeBekostigingOpvang
