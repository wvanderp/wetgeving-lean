import Basis.Verwijzing
import Wetgeving.Rijk.Grondwet.H01.Grondrechten

/-!
# Wet openbare manifestaties, paragraaf I

Bron: <https://wetten.overheid.nl/BWBR0004318/2024-02-09>.
-/

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 1 leden 1 en 2: "openbare plaats": een plaats die krachtens bestemming of vast
gebruik openstaat voor het publiek, "met uitzondering van gebouwen en besloten plaatsen als
bedoeld in artikel 6, tweede lid, van de Grondwet" (lid 2). De uitzondering gebruikt
`Grondwet.art6_lid2_gebouwOfBeslotenPlaats`. -/
@[artikel "1"]
def art1_openbarePlaats (openKrachtensBestemmingOfVastGebruik : Bool)
    (plaats : Grondwet.Art6_Plaats) : Prop :=
  openKrachtensBestemmingOfVastGebruik = true ∧
    Grondwet.art6_lid2_gebouwOfBeslotenPlaats plaats = false

instance (openVoorPubliek : Bool) (plaats : Grondwet.Art6_Plaats) :
    Decidable (art1_openbarePlaats openVoorPubliek plaats) := by
  unfold art1_openbarePlaats
  infer_instance

/-- Wom art. 1 lid 2 met Gw art. 6 lid 2: een openbare plaats ligt altijd "buiten gebouwen en
besloten plaatsen". De bevoegdheden van paragraaf II vallen dus binnen het gebied waar
art. 6 lid 2 Grondwet regels toelaat. -/
theorem art1_openbarePlaats_buiten (o : Bool) (p : Grondwet.Art6_Plaats)
    (h : art1_openbarePlaats o p) : Grondwet.art6_lid2_buiten p = true := by
  simp [Grondwet.art6_lid2_buiten, h.2]

/-- Wom art. 1 lid 2: een gebouw is nooit een openbare plaats, ook niet als het voor het publiek
openstaat (bijv. een stationshal). -/
theorem art1_gebouw_geenOpenbarePlaats (o : Bool) (p : Grondwet.Art6_Plaats)
    (h : p.gebouw = true) : ¬ art1_openbarePlaats o p := by
  simp [art1_openbarePlaats, Grondwet.art6_lid2_gebouwOfBeslotenPlaats, h]

/-- De categorieën manifestaties gebruikt in Wom art. 3 lid 1 en art. 4 lid 1.
De kwalificatie van de feitelijke activiteit is een invoergegeven. -/
inductive Manifestatie where
  | godsdienstigeOfLevensbeschouwelijkeSamenkomst
  | vergadering
  | betoging
  deriving DecidableEq, Repr

/-- Het grondrecht waarop een manifestatie berust: art. 6 Grondwet voor samenkomsten tot het
belijden van godsdienst of levensovertuiging, art. 9 voor vergadering en betoging. -/
inductive Grondrecht where
  | art6
  | art9 (recht : Grondwet.Art9_Recht)
  deriving DecidableEq, Repr

/-- Wom art. 3 en 4 volgen de indeling van de Grondwet. -/
def Manifestatie.grondrecht : Manifestatie → Grondrecht
  | .godsdienstigeOfLevensbeschouwelijkeSamenkomst => .art6
  | .vergadering => .art9 .vergadering
  | .betoging => .art9 .betoging

end Wetgeving.WetOpenbareManifestaties
