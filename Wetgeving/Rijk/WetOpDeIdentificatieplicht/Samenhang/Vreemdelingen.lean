import Wetgeving.Rijk.Vreemdelingenbesluit2000.H04.Identiteitsdocument
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# De identificatieplicht van een vreemdeling

Art. 1 lid 1 onder 2° van de Wet op de identificatieplicht noemt "de documenten waarover een vreemdeling ingevolge de Vreemdelingenwet 2000 moet beschikken". Welke dat zijn, staat in art. 4.21 van het
Vreemdelingenbesluit 2000.
-/

namespace Wetgeving.WetOpDeIdentificatieplicht

open Vreemdelingenbesluit2000 (Identiteitsdocument Documentfeiten art4_21_document art4_21_lid2_wordtVerstrekt)
open Vreemdelingenwet2000 (Grond)

/-- Het document dat een vreemdeling toont, in de woorden van art. 1: het telt als het de soort is die bij zijn verblijf hoort. -/
@[artikel "1" 1]
def vreemdelingendocument (grond : Option Grond) (f : Documentfeiten) (getoond : Identiteitsdocument) : Document :=
  .vreemdelingendocument (getoond == art4_21_document grond f)

/-- **Een asielzoeker legitimeert zich met zijn asielzoekersdocument, niet met een vervangend document.** Met de vergunning op zak geldt alleen nog het verblijfsdocument. -/
theorem asielzoeker_document (p : Bool) :
    art1_identiteitsbewijs (vreemdelingendocument (some .f) { asielaanvraag := true, geldigGrensdocument := p } .asielzoekersdocument) = true ∧
    art1_identiteitsbewijs (vreemdelingendocument (some .f) { asielaanvraag := true, geldigGrensdocument := p } .vervangendDocument) = false ∧
    art1_identiteitsbewijs (vreemdelingendocument (some .c) { geldigGrensdocument := p } .asielzoekersdocument) = false := by
  cases p <;> decide

/-- **Wie zich moet kunnen legitimeren, kan een document krijgen.** De toonplicht begint bij veertien jaar (art. 2); alleen onder de twaalf wordt een document soms niet verstrekt. -/
theorem toonplicht_metDocument (geboren op : Datum) (d : Identiteitsdocument) (v b : Bool) (h : art2_toonplicht geboren op v = true) :
    art4_21_lid2_wordtVerstrekt d geboren op b = true := by
  have h12 : geboren.leeftijdBereikt op 12 = true := by
    have h := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2
    exact Bool.and_eq_true_iff.2 ⟨h.1, decide_eq_true (Nat.le_trans (by decide) (of_decide_eq_true h.2))⟩
  simp [art4_21_lid2_wordtVerstrekt, h12]

end Wetgeving.WetOpDeIdentificatieplicht
