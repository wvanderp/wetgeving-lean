import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Gemeentewet, art. 231 en 236: heffing en invordering van gemeentelijke belastingen

Bron: BWBR0005416, toestand 2024-01-31, geldend op 9 februari 2024. Art. 231 lid 1 en 2 onder b en c en art. 236 lid 2;
de rest van § 4 staat in `Heffing.lean`, `Invordering.lean` en `Parkeernaheffing.lean`.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 231 lid 1: de rijkswetten die gelden "als waren die belastingen rijksbelastingen". -/
@[artikel "231" 1]
inductive Rijksbelastingregeling where
  | algemeneWet | invorderingswet1990 | kostenwet
  deriving DecidableEq, Repr

/-- Art. 231 lid 2: functionarissen van de rijksbelastingen (een keuze). -/
@[artikel "231" 2]
inductive Rijksfunctionaris where
  | inspecteur | ontvanger
  deriving DecidableEq, Repr

/-- Art. 231 lid 2 onder b en c: de gemeenteambtenaar die in de plaats komt. -/
@[artikel "231" 2]
inductive Belastingambtenaar where
  /-- b: belast met de heffing (heffingsambtenaar). -/
  | heffing
  /-- c: belast met de invordering (invorderingsambtenaar). -/
  | invordering
  deriving DecidableEq, Repr

@[artikel "231" 2]
def art231_lid2_ambtenaar : Rijksfunctionaris → Belastingambtenaar
  | .inspecteur => .heffing
  | .ontvanger => .invordering

/-- Art. 236 lid 2: de langere beslistermijn, tot het einde van het kalenderjaar, geldt voor de ambtenaar van
art. 231 lid 2 onder b en voor een bezwaarschrift dat niet in de laatste zes weken van het jaar is ingediend. Voor de
invorderingsambtenaar geldt dus gewoon art. 7:10 Awb. -/
@[artikel "236" 2]
def art236_lid2_vanToepassing (a : Belastingambtenaar) (inLaatsteZesWeken : Bool) : Bool :=
  a = .heffing && !inLaatsteZesWeken

/-- Art. 236 lid 2: "uitspraak in het kalenderjaar waarin het bezwaarschrift is ontvangen". -/
@[artikel "236" 2]
def art236_lid2_uitersteBeslisdag (ontvangen : Datum) : Dag := Datum.nr ⟨ontvangen.jaar, 12, 31⟩

end Wetgeving.Gemeentewet
