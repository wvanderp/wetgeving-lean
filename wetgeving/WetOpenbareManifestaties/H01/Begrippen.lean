/-!
# Wet openbare manifestaties, paragraaf I

Bron: <https://wetten.overheid.nl/BWBR0004318/2024-02-09>.
-/

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 1 leden 1 en 2. Openstelling moet berusten op bestemming of vast gebruik.
De kwalificatie onder art. 6 lid 2 Grondwet is een invoergegeven. -/
def art1_openbarePlaats (openKrachtensBestemmingOfVastGebruik gebouwOfBeslotenPlaatsGw : Bool) :
    Prop :=
  openKrachtensBestemmingOfVastGebruik = true ∧ gebouwOfBeslotenPlaatsGw = false

instance (openVoorPubliek uitgesloten : Bool) :
    Decidable (art1_openbarePlaats openVoorPubliek uitgesloten) := by
  unfold art1_openbarePlaats
  infer_instance

/-- De categorieën manifestaties gebruikt in Wom art. 3 lid 1 en art. 4 lid 1.
De kwalificatie van de feitelijke activiteit is een invoergegeven. -/
inductive Manifestatie where
  | godsdienstigeOfLevensbeschouwelijkeSamenkomst
  | vergadering
  | betoging
  deriving DecidableEq, Repr

end Wetgeving.WetOpenbareManifestaties
