import Basis.Verwijzing

/-!
# Procedureverordening, art. 62 en 64: wie wijst een veilig land aan?

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227). Art. 62 lid 1 bis en bijlage II en
art. 64 lid 2 en 3 komen uit Verordening (EU) 2026/464.
-/

namespace Wetgeving.Procedureverordening

/-- Bijlage II: de landen die de Unie zelf als veilig land van herkomst aanwijst. -/
@[artikel "62" 1]
def bijlageII : List String := ["Bangladesh", "Colombia", "Egypte", "India", "Kosovo", "Marokko", "Tunesië"]

/-- Hoe een land er bij de Unie voor staat. -/
@[artikel "64"]
inductive Uniestatus where
  | nooitAangewezen
  | aangewezen
  /-- Geheel of gedeeltelijk geschorst (art. 63 lid 1). -/
  | geschorst
  /-- Verwijderd volgens de gewone wetgevingsprocedure (art. 63 lid 3 onder b). -/
  | verwijderd (hoogstensTweeJaarGeleden : Bool)
  deriving DecidableEq, Repr

/-- Art. 64 lid 1–3: een lidstaat mag dit land zelf aanwijzen. Wat de Unie heeft aangewezen, kan hij niet nog eens aanwijzen (lid 1), en wat
zij heeft geschorst evenmin (lid 2). Na verwijdering kan het twee jaar lang alleen als de Commissie geen bezwaar maakt (lid 3). -/
@[artikel "64" 1, artikel "64" 2, artikel "64" 3]
def art64_magNationaal (s : Uniestatus) (bezwaarCommissie : Bool) : Bool :=
  match s with
  | .nooitAangewezen => true
  | .aangewezen | .geschorst => false
  | .verwijderd recent => !(recent && bezwaarCommissie)

/-- Een schorsing door de Unie is niet te omzeilen met een eigen lijst, wat de Commissie er ook van vindt. -/
theorem art64_geschorst (b : Bool) : art64_magNationaal .geschorst b = false := rfl

/-- Na twee jaar kan de Commissie een nationale aanwijzing niet meer tegenhouden. -/
theorem art64_naTweeJaar (b : Bool) : art64_magNationaal (.verwijderd false) b = true := rfl

end Wetgeving.Procedureverordening
