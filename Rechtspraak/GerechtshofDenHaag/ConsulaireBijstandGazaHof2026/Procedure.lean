import Basis.Kalender
import Wetgeving.Rijk.Vreemdelingenwet2000.H01a.Mvv
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bevoegdheid
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.KortGeding
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Uitspraak

/-!
# Hof Den Haag 23 december 2026: de procedure

Bron: [bericht van het gerechtshof](https://www.rechtspraak.nl/organisatie-en-contact/organisatie/gerechtshoven/gerechtshof-den-haag/nieuws/2026/12/de-staat-moet-consulaire-bijstand-verlenen-aan-6-jarige-jongetje-uit-gaza-voor-medische-behandeling-in-nederland)
van 23 december 2026.
-/

namespace Rechtspraak.ConsulaireBijstandGazaHof2026

open Wetgeving WetboekVanBurgerlijkeRechtsvordering

def vonnis : Datum := ⟨2026, 11, 27⟩
def uitspraakdag : Datum := ⟨2026, 12, 23⟩

/-- Wanneer het hoger beroep is ingesteld, staat niet in het bericht. Het is ingesteld vóór de zitting van
23 december en was dus hoe dan ook op tijd (art. 339 lid 2 Rv, vier weken). -/
theorem hogerBeroep_opTijd : ∀ d ≤ uitspraakdag.nr, art339_opTijd true vonnis.nr d = true := by
  have h : (AlgemeneTermijnenwet.einddag vonnis.nr (art339_termijn true)) = some (Datum.nr ⟨2026, 12, 28⟩) := by
    decide
  intro d hd
  have hn : uitspraakdag.nr ≤ Datum.nr ⟨2026, 12, 28⟩ := by decide
  simp only [art339_opTijd, h, Option.any_some, decide_eq_true_eq]
  exact Nat.le_trans hd hn

/-- Het hof is bevoegd: een gebod heeft onbepaalde waarde (art. 332 Rv) en de rechtbank Den Haag ligt in zijn
ressort (art. 60 Wet RO). -/
theorem hof_bevoegd :
    WetOpDeRechterlijkeOrganisatie.art60_lid1_gerechtshof (art332_lid1_appellabel (.onbepaald false)) true = true :=
  rfl

/-- Een mondelinge uitspraak mocht, want de zaak was spoedeisend (art. 29a lid 5 Rv). -/
theorem mondeling_mogelijk (allenVerschenen : Bool) : art29a_mondelingMogelijk allenVerschenen true = true := by
  cases allenVerschenen <;> rfl

/-- De schriftelijke uitwerking moet er uiterlijk op 6 januari 2027 zijn (art. 29a lid 6 Rv). -/
theorem uitwerking_uiterlijk : art29a_uitersteUitwerking uitspraakdag.nr = Datum.nr ⟨2027, 1, 6⟩ := by decide

/-- Cassatie kan tot en met 17 februari 2027 (art. 402 lid 2 Rv, acht weken). -/
theorem cassatie_uiterlijk :
    AlgemeneTermijnenwet.einddag uitspraakdag.nr (art402_termijn true) = some (Datum.nr ⟨2027, 2, 17⟩) := by
  decide

/-- Waarom de bijstand nodig is: wie de ambassade niet kan bereiken, krijgt de verleende mvv niet, en de
minister kan daarvan geen ontheffing geven (art. 2s lid 3 en 4 Vw 2000). -/
theorem mvv_nietZonderReis (binnenTermijn : Bool) (ontheffing : Option Vreemdelingenwet2000.Mvvplicht) :
    Vreemdelingenwet2000.art2s_lid3_kanAfgeven
      { verleend := true, binnenTermijn, inPersoonBijVertegenwoordiging := false, ontheffing } = false :=
  Vreemdelingenwet2000.art2s_lid3_nietZonderVerschijnen _ rfl

end Rechtspraak.ConsulaireBijstandGazaHof2026
