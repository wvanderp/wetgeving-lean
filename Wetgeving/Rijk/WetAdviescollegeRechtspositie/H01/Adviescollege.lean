import Basis.Kalender
import Basis.Verwijzing

/-!
# Wet adviescollege rechtspositie politieke ambtsdragers, art. 1 tot en met 3

Bron: BWBR0045946, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0045946/2026-02-20>
-/

namespace Wetgeving.WetAdviescollegeRechtspositie

/-- De functies van art. 2 lid 1. -/
@[artikel "2" 1]
inductive Functie where
  | kamerlid | bewindspersoon | lidRaadVanState | lidRekenkamer | ombudsmanOfSubstituut
  | statenlid | commissielidProvincie | commissarisVanDeKoning | gedeputeerde
  | raadslid | commissielidGemeente | burgemeester | wethouder
  | lidAlgemeenBestuurWaterschap | dagelijksBestuurWaterschap | commissielidWaterschap
  | eilandsraadslid | gezaghebber | eilandgedeputeerde | rijksvertegenwoordiger
  deriving DecidableEq, Repr

/-- Art. 3 lid 3: functies die een lid eerder wel mag hebben gehad. -/
@[artikel "3" 3]
def art3_lid3_uitgezonderd : Functie → Bool
  | .lidRaadVanState | .lidRekenkamer | .ombudsmanOfSubstituut | .rijksvertegenwoordiger => true
  | _ => false

/-- Een functie uit art. 2 die een kandidaat heeft of had. -/
@[artikel "3" 3]
structure Loopbaanstap where
  functie : Functie
  /-- `none`: bekleedt haar nog. -/
  laatsteDag : Option Dag
  deriving DecidableEq, Repr

/-- Art. 3 lid 3: deze stap verhindert de benoeming op dag `op`. "Bekleedt geen functie" geldt voor alle functies; de twee jaar vooraf kent
uitzonderingen. -/
@[artikel "3" 3]
def art3_lid3_verhindert (s : Loopbaanstap) (op : Dag) : Bool :=
  match s.laatsteDag with
  | none => true
  | some d => !art3_lid3_uitgezonderd s.functie && decide (op ≤ Kalender.jarenLater d 2)

/-- Art. 1 lid 2 en 3 lid 3: het college heeft ten minste vijf leden, en van geen van hen staat een functie in de weg. Elk lid is hier de lijst van
zijn functies. -/
@[artikel "1" 2, artikel "3" 3]
def samenstellingGeldig (leden : List (List Loopbaanstap)) (op : Dag) : Bool :=
  decide (5 ≤ leden.length) && leden.all fun l => l.all fun s => !art3_lid3_verhindert s op

/-- **Wie nu bij de Rekenkamer zit, kan geen lid zijn; wie er gisteren wegging, wel.** Een oud-minister moet twee jaar wachten. -/
theorem art3_lid3_uitzonderingAlleenAchteraf (d op : Dag) (h : op ≤ Kalender.jarenLater d 2) :
    art3_lid3_verhindert ⟨.lidRekenkamer, none⟩ op = true ∧ art3_lid3_verhindert ⟨.lidRekenkamer, some d⟩ op = false ∧
      art3_lid3_verhindert ⟨.bewindspersoon, some d⟩ op = true := by
  simp [art3_lid3_verhindert, art3_lid3_uitgezonderd, h]

/-- Met één zittend politicus is het college niet geldig samengesteld, hoeveel leden er ook zijn. -/
theorem samenstelling_geenPoliticus (leden : List (List Loopbaanstap)) (l : List Loopbaanstap) (f : Functie) (op : Dag)
    (hl : l ∈ leden) (hf : ⟨f, none⟩ ∈ l) : samenstellingGeldig leden op = false := by
  cases h : samenstellingGeldig leden op with
  | false => rfl
  | true =>
    simp only [samenstellingGeldig, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 l hl _ hf
    simp [art3_lid3_verhindert] at this

/-- Vier leden is te weinig, vijf genoeg. -/
theorem samenstelling_vijf (op : Dag) :
    samenstellingGeldig (List.replicate 4 []) op = false ∧ samenstellingGeldig (List.replicate 5 []) op = true := by
  constructor <;> rfl

/-- De naam waaronder art. 2 lid 2 onder a, b en c de wet over vervolgfuncties noemt. -/
@[artikel "2" 2]
def art2_lid2_genoemdeWet : String := "Wet regels vervolgfuncties bewindspersonen"

end Wetgeving.WetAdviescollegeRechtspositie
