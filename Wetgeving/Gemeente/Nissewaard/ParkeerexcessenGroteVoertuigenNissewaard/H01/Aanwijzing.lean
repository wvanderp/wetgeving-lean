import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit parkeerexcessen grote voertuigen Nissewaard 2016 (CVDR404478/1)

Besluit van het college van 19 april 2016 (Gemeenteblad 2016, 54634), op grond van art. 5:8
lid 2 APV Nissewaard 2015 I. Geldt op 9 februari 2024 (via APV 6:5 lid 8).
-/

namespace Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard

/-- Waar op het grondgebied van Nissewaard een weg of weggedeelte ligt. -/
inductive Weggedeelte where
  /-- Art. 2, gebied 2: het parkeerterrein aan de Mosterweg in Spijkenisse (kaart 1). -/
  | parkeerterreinMosterweg
  /-- Art. 3, gebied 3: de parkeerstrook aan de Meeuwenoordlaan in Zuidland (kaart 2). -/
  | parkeerstrookMeeuwenoordlaan
  /-- Elke andere weg in de gemeente (art. 1, gebied 1). -/
  | elders
  deriving DecidableEq, Repr

/-- Art. 6: één dag na bekendmaking (2 mei 2016), zonder einddatum. -/
@[artikel "6"]
def art6_looptijd : Looptijd := ⟨⟨2016, 5, 3⟩, none⟩

/-- Art. 4: aangewezen voor APV 5:8 lid 2 (voertuigen langer dan 6 meter): de hele gemeente,
behalve gebied 2 en 3. Koppelpunt voor `aangewezenWegLid2`. -/
@[artikel "4"]
def art4_aangewezen (w : Weggedeelte) (op : Datum) : Bool := art6_looptijd.geldtOp op && w == .elders

/-- Art. 5: aangewezen voor APV 5:8a (slapen in een vrachtauto): de hele gemeente, zonder
uitzondering. Koppelpunt voor de aangewezen plaats in APV 5:8a. -/
@[artikel "5"]
def art5_aangewezen (_w : Weggedeelte) (op : Datum) : Bool := art6_looptijd.geldtOp op

/-- APV 5:8 lid 1 (uiterlijk aanzien, ook hoger dan 2,4 meter): dit besluit wijst daarvoor niets
aan en een ander besluit is niet gevonden. -/
def lid1_aanwijzing : Vindstatus := .nietGevonden

/-- De twee uitgezonderde plekken zijn alleen parkeerplaatsen: een vrachtauto mag er staan, maar
de chauffeur mag er niet in slapen. -/
theorem art4_art5_parkerenMaarNietSlapen (w : Weggedeelte) (h : w ≠ .elders) :
    art4_aangewezen w peildatum = false ∧ art5_aangewezen w peildatum = true := by
  cases w <;> first | exact absurd rfl h | decide

/-- Overal elders gelden op de peildatum beide aanwijzingen. -/
example : art4_aangewezen .elders peildatum = true ∧ art5_aangewezen .elders peildatum = true := by
  decide

end Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard
