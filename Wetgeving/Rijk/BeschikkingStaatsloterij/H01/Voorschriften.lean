import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid

/-!
# Beschikking Staatsloterij, art. 3: de voorschriften bij de vergunning

Bron: BWBR0005544, toestand 1 juli 2026 (`BWBR0005544_2026-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005544/2026-07-01>

Art. 2 geeft de vergunning aan Staatsloterij B.V. Art. 3 telt 28 genummerde voorschriften; het label noemt het nummer als lid.
Bedragen zijn in eurocent.
-/

namespace Wetgeving.BeschikkingStaatsloterij

open BurgerlijkWetboek (art1_233_minderjarig)

/-- Voorschrift 10 en 11: hooguit 69 trekkingen per jaar en hooguit € 40 voor een heel lot. -/
@[artikel "3" 10, artikel "3" 11]
def art3_10_11_aanbod (trekkingenPerJaar prijsHeelLot : Nat) : Bool :=
  decide (trekkingenPerJaar ≤ 69) && decide (prijsHeelLot ≤ 4000)

/-- Voorschrift 12: een deellot geeft recht op een evenredig deel van de prijs. -/
@[artikel "3" 12]
def art3_12_deellot (prijsHeelLot delen : Nat) : Nat := prijsHeelLot / delen

/-- Voorschrift 13: de vergunninghouder draagt minstens 15% van de opbrengst af. -/
@[artikel "3" 13]
def art3_13_genoegAfgedragen (opbrengst afdracht : Nat) : Bool := decide (15 * opbrengst ≤ 100 * afdracht)

/-- Voorschrift 15: minderjarigen mogen niet meedoen. -/
@[artikel "3" 15]
def art3_15_magMeedoen (geboren op : Datum) : Bool := !art1_233_minderjarig geboren op

/-- Voorschrift 19: "Het uitkeren van prijzen aan minderjarigen is niet toegestaan." -/
@[artikel "3" 19]
def art3_19_magUitkeren (geboren op : Datum) : Bool := !art1_233_minderjarig geboren op

/-- **Wie bij het kopen mocht meedoen, mag ook de prijs krijgen.** De leeftijd kan daarna alleen nog oplopen.
`h` en `hk` zeggen allebei dat de uitkering niet vóór de koop ligt, als dagnummer en als datum. -/
theorem meedoen_dusUitkeren (geboren koop uitkering : Datum) (h : koop.nr ≤ uitkering.nr)
    (hk : koop.jaar < uitkering.jaar ∨ koop.jaar = uitkering.jaar ∧
      (koop.maand < uitkering.maand ∨ koop.maand = uitkering.maand ∧ koop.dag ≤ uitkering.dag))
    (hm : art3_15_magMeedoen geboren koop = true) :
    art3_19_magUitkeren geboren uitkering = true := by
  simp only [art3_15_magMeedoen, art3_19_magUitkeren, art1_233_minderjarig, Datum.leeftijdBereikt, Bool.not_false, Bool.and_true,
    Bool.not_not, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
  refine ⟨Nat.le_trans hm.1 h, ?_⟩
  have h2 := hm.2
  simp only [Datum.volleJaren, Datum.verjaardagBereikt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
  split at h2 <;> split <;> omega

/-- De grenzen zelf zijn nog toegestaan: 69 trekkingen en € 40, maar niet 70 trekkingen of € 40,01. -/
theorem art3_10_11_grenzen :
    art3_10_11_aanbod 69 4000 = true ∧ art3_10_11_aanbod 70 4000 = false ∧ art3_10_11_aanbod 69 4001 = false := by decide

/-- De deelloten van één heel lot krijgen samen nooit meer dan de prijs. -/
theorem art3_12_samenHooguitPrijs (prijs delen : Nat) : delen * art3_12_deellot prijs delen ≤ prijs :=
  Nat.mul_div_le prijs delen

end Wetgeving.BeschikkingStaatsloterij
