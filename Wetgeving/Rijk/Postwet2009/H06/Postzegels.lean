import Wetgeving.Rijk.Postwet2009.H01.Begrippen

/-!
# Postwet 2009, art. 36: wie postzegels met "Nederland" mag maken

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

/-- Art. 36 lid 1: "andere postvervoerbedrijven dan verleners van de universele postdienst" mogen geen postzegels maken of verspreiden
"met daarop de vermelding «Nederland»". -/
@[artikel "36" 1]
def art36_lid1_verboden (b : Postvervoerbedrijf) (vermeldtNederland : Bool) (l : Lezing2g := .metOvergangsrecht) : Bool :=
  !art2_lid1_g_verlener b l && vermeldtNederland

/-- **Lees art. 2 letterlijk, en ook het aangewezen bedrijf mag geen postzegel met "Nederland" uitgeven.** Dat kan niet bedoeld zijn; het
steunt de ruimere lezing. -/
theorem art36_letterlijkOnhoudbaar (r : AanwijzingVerlenerUniverselePostdienst2009.Rechtspersoon)
    (h : AanwijzingVerlenerUniverselePostdienst2009.art1_aangewezen r = true) :
    art36_lid1_verboden (art84_bedrijf r) true .letterlijk = true ∧ art36_lid1_verboden (art84_bedrijf r) true = false := by
  have := art84_letterlijkGeenVerlener r
  simp [art36_lid1_verboden, this, h]

end Wetgeving.Postwet2009
