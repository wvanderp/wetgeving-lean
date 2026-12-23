import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet op de identificatieplicht: documenten en toonplicht

Bron: BWBR0006297, toestand 2017-03-01_0, geldend op 9 februari 2024. De opsomming van
reisdocumenten komt uit art. 2 van de Paspoortwet (BWBR0005212, toestand 2024-01-01_0).
-/

namespace Wetgeving.WetOpDeIdentificatieplicht

/-- Paspoortwet art. 2 lid 1, onder a–g. -/
inductive Reisdocument where
  | nationaalPaspoort | diplomatiekPaspoort | dienstpaspoort
  | voorVluchtelingen | voorVreemdelingen
  | nooddocument              -- onder f
  | anderReisdocument         -- onder g
  deriving DecidableEq, Repr

/-- Een rijbewijs, met de feiten die art. 1 lid 1 onder 4° vraagt. -/
structure Rijbewijs where
  /-- Afgegeven op basis van de Wegenverkeerswet of bedoeld in art. 107 WVW 1994. -/
  nederlands : Bool
  /-- Afgegeven door het bevoegde gezag van een andere lidstaat of EER-staat. -/
  andereEerStaat : Bool := false
  houderWoontInNederland : Bool := true
  /-- De geldigheidstermijn (voor een buitenlands rijbewijs: die in Nederland) loopt nog. -/
  geldig : Bool
  /-- Een administratieve maatregel van WVW 1994 hoofdstuk VI, § 9 is opgelegd. -/
  administratieveMaatregel : Bool := false
  /-- De bijkomende straf van art. 179 WVW 1994 is opgelegd. -/
  rijontzegging : Bool := false
  pasfoto : Bool := true
  deriving DecidableEq, Repr

/-- De documenten die art. 1 onderscheidt. -/
inductive Document where
  | reisdocument (r : Reisdocument) (geldig : Bool)
  /-- Nederlandse of vervangende Nederlandse identiteitskaart (Paspoortwet art. 2 lid 2). -/
  | identiteitskaart (geldig : Bool)
  /-- Document voor vreemdelingen; `voorgeschreven`: de vreemdeling moet erover beschikken
  ingevolge de Vreemdelingenwet 2000. -/
  | vreemdelingendocument (voorgeschreven : Bool)
  /-- Paspoort van een andere EU- of EER-staat. -/
  | buitenlandsPaspoort (afgifteDoorEuOfEerStaat houderHeeftDieNationaliteit geldig : Bool)
  | rijbewijs (r : Rijbewijs)
  /-- Lid 2: aangewezen door de minister; `aangewezen`: de aanwijzing geldt op dat moment. -/
  | ministerieel (aangewezen : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder 4°. De voorwaarde van woonplaats, de maatregel en de ontzegging leest
het model bij alle rijbewijzen; de tekst laat open of zij alleen op buitenlandse rijbewijzen
slaat. -/
@[artikel "1" 1]
def art1_lid1_4_rijbewijs (r : Rijbewijs) : Bool :=
  (r.nederlands || (r.andereEerStaat && r.houderWoontInNederland)) && r.geldig &&
    !r.administratieveMaatregel && !r.rijontzegging && r.pasfoto

/-- Art. 1: is dit een document waarmee de identiteit kan worden vastgesteld ("identiteitsbewijs
als bedoeld in artikel 1")? Lid 1 onder 1° noemt alle reisdocumenten behalve onder f. -/
@[artikel "1"]
def art1_identiteitsbewijs : Document → Bool
  | .reisdocument r geldig => geldig && r != .nooddocument
  | .identiteitskaart geldig => geldig
  | .vreemdelingendocument voorgeschreven => voorgeschreven
  | .buitenlandsPaspoort eer nationaliteit geldig => eer && nationaliteit && geldig
  | .rijbewijs r => art1_lid1_4_rijbewijs r
  | .ministerieel aangewezen => aangewezen
  | .ander => false

/-- Art. 2: vanaf veertien jaar geldt de toonplicht, na een vordering van een bevoegde
politieambtenaar, een ambtenaar van een bijzondere opsporingsdienst of een toezichthouder. -/
@[artikel "2"]
def art2_toonplicht (geboren op : Datum) (vorderingDoorBevoegde : Bool) : Bool :=
  vorderingDoorBevoegde && geboren.leeftijdBereikt op 14

/-- Een noodpaspoort of laissez-passer is een reisdocument, maar geen identiteitsbewijs. -/
theorem art1_nooddocumentTeltNiet (g : Bool) :
    art1_identiteitsbewijs (.reisdocument .nooddocument g) = false := by cases g <;> rfl

/-- Een verlopen paspoort, identiteitskaart of rijbewijs is geen identiteitsbewijs. -/
theorem art1_verlopenTeltNiet (r : Reisdocument) (w : Rijbewijs) (h : w.geldig = false) :
    art1_identiteitsbewijs (.reisdocument r false) = false ∧
    art1_identiteitsbewijs (.identiteitskaart false) = false ∧
    art1_identiteitsbewijs (.rijbewijs w) = false := by
  simp [art1_identiteitsbewijs, art1_lid1_4_rijbewijs, h]

example : art2_toonplicht ⟨2010, 2, 10⟩ ⟨2024, 2, 9⟩ true = false := by decide

end Wetgeving.WetOpDeIdentificatieplicht
