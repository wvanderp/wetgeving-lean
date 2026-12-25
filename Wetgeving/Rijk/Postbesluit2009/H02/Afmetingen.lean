import Wetgeving.Rijk.Postregeling2009.H02.Afmetingen

/-!
# Postbesluit 2009, art. 4: afmetingen

Bron: BWBR0025577, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025577/2026-07-01>
-/

namespace Wetgeving.Postbesluit2009

open Postwet2009 (Stuk)
open Postregeling2009

/-- Art. 4, letterlijk: afmetingen "die kleiner zijn dan de bij ministeriële regeling vastgestelde maximumafmetingen en groter zijn dan de
(…) minimumafmetingen". De maten zelf komen uit art. 2 van de Postregeling; daar horen zij er juist nog bij. -/
@[artikel "4"]
def art4_letterlijk (s : Stuk) : Bool :=
  decide (s.lengte < art2_lid1_grootste) && decide (s.breedte < art2_lid1_grootste) && decide (s.dikte < art2_lid1_grootste) &&
    hoogstensEenBoven (art2_lid1_overige - 1) s &&
    decide (art2_lid2_minimum.1 < s.lengte) && decide (art2_lid2_minimum.2 < s.breedte)

/-- Een kaart van precies het minimum: 14 bij 9 centimeter. -/
def kleinsteKaart : Stuk := { inhoud := .mededelingen, gram := 5, lengte := 140, breedte := 90, dikte := 1 }

/-- **Besluit en regeling verschillen op de grens.** Een kaart van precies 14 bij 9 cm mag van de regeling ("ten minste"), maar niet van
het besluit ("groter dan"). Een millimeter meer lost het op. -/
theorem art4_grens : art2_maten kleinsteKaart = true ∧ art4_letterlijk kleinsteKaart = false ∧
    art4_letterlijk { kleinsteKaart with lengte := 141, breedte := 91 } = true := by decide

/-- Verder botsen zij niet: wat van het besluit mag, mag ook van de regeling. -/
theorem art4_binnenRegeling (s : Stuk) (label : Bool) (h : art4_letterlijk s = true) : art2_maten s label = true := by
  simp only [art4_letterlijk, art2_maten, art2_lid1_nietTeGroot, art2_lid2_lid3_nietTeKlein, hoogstensEenBoven, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  simp only [art2_lid1_grootste, art2_lid1_overige, art2_lid1_afwijking, art2_lid2_minimum] at h ⊢
  omega

end Wetgeving.Postbesluit2009
