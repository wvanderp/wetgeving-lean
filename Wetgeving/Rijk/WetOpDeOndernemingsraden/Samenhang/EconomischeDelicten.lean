import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H06.Geschillen

/-!
# Samenhang: een uitspraak over de ondernemingsraad negeren (Wet op de economische delicten)

Art. 26 lid 6 en 36 lid 5 verbieden de ondernemer een opgelegde verplichting te negeren. Zij noemen zelf geen straf; die staat in art. 1 onder 4° van de Wet op de
economische delicten.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open WetEconomischeDelicten (Voorschrift Strafmaximum art6_maximum)

/-- Welke rechter de genegeerde verplichting oplegde. -/
inductive Uitspraakbron where
  /-- Art. 26 lid 6. -/
  | ondernemingskamer
  /-- Art. 36 lid 5. -/
  | kantonrechter
  deriving DecidableEq, Repr

/-- Het overtreden voorschrift. -/
def Uitspraakbron.voorschrift : Uitspraakbron → Voorschrift
  | .ondernemingskamer => { wet := .wetOpDeOndernemingsraden, artikel := nr!"26", lid := some 6 }
  | .kantonrechter => { wet := .wetOpDeOndernemingsraden, artikel := nr!"36", lid := some 5 }

/-- De hoogste straf voor wie een verplichting negeert; `none`: geen strafbaar feit. -/
def Nakoming.straf (n : Nakoming) (b : Uitspraakbron) (opzettelijk gewoonte : Bool) : Option Strafmaximum :=
  if n.verboden then art6_maximum b.voorschrift opzettelijk gewoonte false else none

/-- **Een directie die een uitspraak naast zich neerlegt, begaat een overtreding**: hoogstens zes maanden hechtenis of een boete van de vierde categorie, ook als zij
het met opzet en bij herhaling doet. Een ondernemingsraad die hetzelfde doet, is niet strafbaar; die kan worden ontbonden. -/
theorem uitspraakNegeren_straf (b : Uitspraakbron) (o g n : Bool) :
    (Nakoming.mk .ondernemer true n).straf b o g = some ⟨.hechtenis, 6, .vierde⟩ ∧ (Nakoming.mk .ondernemingsraad true n).straf b o g = none ∧
      (Nakoming.mk .ondernemingsraad true n).mogelijk .ontbinding = true := by
  cases b <;> cases o <;> cases g <;> cases n <;> decide +kernel

/-- **Geen instemming vragen is zelf niet strafbaar.** Pas wie daarna een rechterlijk bevel negeert, komt in aanraking met het strafrecht. -/
theorem zonderInstemming_nietStrafbaar (o : Bool) (l : Fin 8) :
    ({ wet := .wetOpDeOndernemingsraden, artikel := nr!"27", lid := some l.1 } : Voorschrift).feitsoort o = none := by
  revert l; cases o <;> decide +kernel

end Wetgeving.WetOpDeOndernemingsraden
