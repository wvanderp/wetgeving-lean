import Basis.Ministerie
import Basis.Verwijzing

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 1: begrippen

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

open Wetgeving.Ministeries

/-- Art. 1 onder a: "Onze Minister van Landbouw, Natuur en Voedselkwaliteit". Zie `Samenhang/Ministeries.lean` voor de naam van nu. -/
@[artikel "1"]
def art1_a_onzeMinister : Ministerie := .landbouwNatuurVoedselkwaliteit

/-- Art. 1 onder c: de vier stappen van een risicobeoordeling. -/
@[artikel "1"]
inductive Stap where
  | gevareninventarisatie | gevarenkarakterisatie | blootstellingschatting | risicokarakterisatie
  deriving DecidableEq, Repr

/-- Art. 1 onder c: een "wetenschappelijk gefundeerd proces, bestaande uit vier stappen". Of het wetenschappelijk gefundeerd is, is een oordeel. -/
@[artikel "1"]
def art1_c_risicobeoordeling (wetenschappelijkGefundeerd : Bool) (gezet : List Stap) : Bool :=
  wetenschappelijkGefundeerd &&
    [Stap.gevareninventarisatie, .gevarenkarakterisatie, .blootstellingschatting, .risicokarakterisatie].all gezet.contains

/-- **Een halve risicobeoordeling bestaat niet.** Wie bijvoorbeeld wel het gevaar beschrijft, maar niet schat hoeveel mensen ervan binnenkrijgen,
heeft geen risicobeoordeling in de zin van deze wet. -/
theorem art1_c_elkeStap (w : Bool) (gezet : List Stap) :
    art1_c_risicobeoordeling w gezet = true ↔ w = true ∧ ∀ s : Stap, s ∈ gezet := by
  constructor
  · intro h
    simp [art1_c_risicobeoordeling] at h
    exact ⟨h.1, fun s => by cases s <;> simp [h]⟩
  · rintro ⟨rfl, h⟩
    simp [art1_c_risicobeoordeling, h]

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
