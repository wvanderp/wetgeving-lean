import Basis.Verwijzing
import Basis.Kalender

/-!
# Wiv 2017, hoofdstuk 1: begrippen (art. 1 en 2)

Bron: BWBR0039896, toestand 1 januari 2026 (`BWBR0039896_2026-01-01_0.xml`), geldend op
25 december 2026. <https://wetten.overheid.nl/BWBR0039896/2026-12-25>
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 1 onder a: de twee diensten. -/
@[artikel "1"]
inductive Dienst where
  | aivd | mivd
  deriving DecidableEq, Repr

/-- De andere dienst. -/
def Dienst.andere : Dienst → Dienst
  | .aivd => .mivd
  | .mivd => .aivd

/-- De ministers die de wet een eigen rol geeft. "Veiligheid en Justitie" heet inmiddels Justitie en Veiligheid; de wet
gebruikt nog de oude naam. -/
inductive Minister where
  | binnenlandseZaken | defensie | algemeneZaken | buitenlandseZaken | veiligheidEnJustitie | ander
  deriving DecidableEq, Repr

/-- Wie onder een minister zijn taak verricht (art. 1 onder c en art. 2). -/
@[artikel "1", artikel "2"]
inductive Taakdrager where
  | dienst (d : Dienst)
  | coordinator
  deriving DecidableEq, Repr

/-- Art. 1 onder c: "Onze betrokken Minister". -/
@[artikel "1", artikel "2"]
def Taakdrager.minister : Taakdrager → Minister
  | .dienst .aivd => .binnenlandseZaken
  | .dienst .mivd => .defensie
  | .coordinator => .algemeneZaken

/-- Art. 1 onder c: Onze betrokken Minister van een dienst. -/
abbrev Dienst.minister (d : Dienst) : Minister := (Taakdrager.dienst d).minister

/-- Art. 1 onder c: "Onze betrokken Ministers" samen. -/
@[artikel "1"]
def betrokkenMinisters : List Minister := [.binnenlandseZaken, .defensie, .algemeneZaken]

/-- Er is precies één betrokken minister per taakdrager, en de lijst bevat geen andere. -/
theorem art1_betrokkenMinisters (m : Minister) : m ∈ betrokkenMinisters ↔ ∃ t : Taakdrager, t.minister = m := by
  constructor
  · intro h
    cases m <;> first
      | exact ⟨.dienst .aivd, rfl⟩
      | exact ⟨.dienst .mivd, rfl⟩
      | exact ⟨.coordinator, rfl⟩
      | simp [betrokkenMinisters] at h
  · rintro ⟨t, rfl⟩
    cases t with
    | coordinator => decide
    | dienst d => cases d <;> decide

/-- Art. 2: taken verrichten in gebondenheid aan de wet en ondergeschikt aan Onze betrokken Minister. -/
@[artikel "2"]
def art2_inOrde (t : Taakdrager) (volgensDeWet : Bool) (ondergeschiktAan : Minister) : Bool :=
  volgensDeWet && ondergeschiktAan == t.minister

/-- **Een dienst luistert niet naar de minister van de andere dienst.** -/
theorem art2_nietDeAndere (d : Dienst) (w : Bool) : art2_inOrde (.dienst d) w d.andere.minister = false := by
  cases d <;> cases w <;> decide

/-- Art. 1 onder d en e: soort gegevens. Persoonsgegevens gaan over een identificeerbare of geïdentificeerde natuurlijke
persoon. -/
@[artikel "1"]
inductive Gegevenssoort where
  | persoonsgegevens | andere
  deriving DecidableEq, Repr

/-- Art. 1 onder e. -/
@[artikel "1"]
def gegevenssoort (overNatuurlijkePersoon identificeerbaarOfGeidentificeerd : Bool) : Gegevenssoort :=
  if overNatuurlijkePersoon && identificeerbaarOfGeidentificeerd then .persoonsgegevens else .andere

/-- Art. 1 onder f: handelingen die in ieder geval verwerking zijn. -/
@[artikel "1"]
inductive Verwerkingshandeling where
  | verzamelen | vastleggen | ordenen | bewaren | bijwerken | wijzigen | opvragen | raadplegen | gebruiken
  | verstrekken | samenbrengen | verbinden | afschermen | uitwissen | vernietigen
  deriving DecidableEq, Repr

/-- Een periode die de wet noemt, met een vast aantal weken, maanden of jaren. -/
inductive Termijn where
  | weken (n : Nat)
  | maanden (n : Nat)
  | jaren (n : Nat)
  deriving DecidableEq, Repr

/-- De eerste dag na een periode die op `d` begint. -/
def Termijn.eind (t : Termijn) (d : Dag) : Dag :=
  match t with
  | .weken n => d + Wetgeving.weken n
  | .maanden n => Kalender.maandenLater d n
  | .jaren n => Kalender.jarenLater d n

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
