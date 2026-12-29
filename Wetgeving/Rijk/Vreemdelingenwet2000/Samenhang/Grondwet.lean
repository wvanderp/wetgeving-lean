import Wetgeving.Rijk.Grondwet.H01.Gelijkheid
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Bewaring

/-!
# De Vreemdelingenwet 2000 naast art. 2 en 15 Grondwet: toelating, en op tijd gehoord

Art. 15 lid 2 Grondwet geeft wie anders dan op rechterlijk bevel vastzit het recht om door de rechter te worden gehoord "binnen een bij de wet te bepalen termijn". Art. 94
is zo'n termijn. De vreemdeling hoeft er zelf niet om te vragen: de kennisgeving van de minister geldt als beroep (lid 1).
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- **Elke vreemdeling in bewaring moet binnen eenentwintig dagen na de kennisgeving zijn gehoord.** Dat geldt voor de oude termijn van veertien dagen en voor de nieuwe, waarin
de wet alleen nog een dag voor de uitspraak noemt. -/
theorem art94_volgensGrondwet (v : Grondwet.Vrijheidsontneming) (m : Vrijheidsmaatregel) (oplegging kennisgeving gehoor : Dag) (u : Bool)
    (hv : v.verzoek = some kennisgeving) (hg : v.gehoord = some gehoor) (hk : oplegging ≤ kennisgeving) (h1 : kennisgeving ≤ gehoor)
    (h2 : gehoor ≤ art94_zittingUiterlijk m oplegging kennisgeving u) : Grondwet.art15_lid2_tijdigGehoord v 21 = true := by
  have h3 : gehoor ≤ kennisgeving + 21 := by
    refine Nat.le_trans h2 ?_
    unfold art94_zittingUiterlijk art94_lid5_uitspraakUiterlijk
    unfold Dag at *
    split
    · omega
    · cases u <;> simp <;> omega
  simp [Grondwet.art15_lid2_tijdigGehoord, hv, hg, h1, h3]

/-- **De nieuwe tekst van art. 94 noemt geen dag voor het gehoor meer.** Voor uitzetting geldt nog de veertiende dag na de kennisgeving; voor een asielzoeker kan de zitting in
uitzonderlijke gevallen een week later zijn. -/
theorem art94_gehoorLater (d : Dag) :
    art94_zittingUiterlijk .uitzetting d d true = d + 14 ∧ art94_zittingUiterlijk .asielzoeker d d true = d + 20 := ⟨rfl, rfl⟩

/-- **De wet regelt de toelating met een gesloten lijst** (art. 2 lid 2 Grondwet en art. 8). Een vreemdeling zonder een van die gronden verblijft hier in strijd met de wet; een Nederlander kan dat niet, wat er
verder ook over zijn verblijf vaststaat. -/
theorem art8_geslotenLijst (v : Verblijf) (d : Dag) : Grondwet.art2_lid2_vreemdelingen.nageleefd none = false ∧
    (verblijftInStrijd v d = true ↔ art1_vreemdeling v.status = true ∧ art8_gronden v d = []) ∧ (v.status = .nederlander → verblijftInStrijd v d = false) := by
  refine ⟨rfl, ?_, fun h => by simp [verblijftInStrijd, h, art1_vreemdeling]⟩
  simp [verblijftInStrijd, art8_rechtmatigVerblijf]

end Wetgeving.Vreemdelingenwet2000
