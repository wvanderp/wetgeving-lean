import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 5: aanwijzingen van de minister aan de directeur

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- Een aanwijzing over de taken van de directeur (art. 5). -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3]
inductive Aanwijzing where
  /-- Lid 1. -/
  | algemeen (inBeleidsregels : Bool)
  /-- Lid 2 en 3: voor een individueel geval. `mededeling`: het blad waarin zij is meegedeeld. -/
  | individueel (schriftelijk bijDeStukken : Bool) (mededeling : Option Bekendmakingswet.Blad)
  deriving DecidableEq, Repr

/-- Art. 5: de aanwijzing is gegeven zoals de wet het voorschrijft. -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3]
def Aanwijzing.inOrde : Aanwijzing → Bool
  | .algemeen beleidsregels => beleidsregels
  | .individueel schriftelijk stukken mededeling => schriftelijk && stukken && mededeling == some .staatscourant

/-- **De minister mag zich ermee bemoeien, maar niet in stilte.** Een aanwijzing over één geval staat op papier, in het dossier en in de
Staatscourant. -/
theorem Aanwijzing.nooitInStilte (s d : Bool) (m : Option Bekendmakingswet.Blad) :
    (Aanwijzing.individueel s d m).inOrde = true ↔ s = true ∧ d = true ∧ m = some .staatscourant := by
  simp [Aanwijzing.inOrde, and_assoc]

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
