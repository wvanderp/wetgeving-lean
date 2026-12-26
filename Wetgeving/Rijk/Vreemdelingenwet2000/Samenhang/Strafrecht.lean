import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.Vreemdelingenwet2000.H08.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag

/-!
# Vreemdelingenwet 2000 en Wetboek van Strafrecht: verblijf ondanks een inreisverbod of ongewenstverklaring

Hetzelfde feit kan een misdrijf zijn (art. 197 Sr) of een overtreding (art. 108 lid 6 van de wet). Welk van de twee, hangt af van het soort inreisverbod.
-/

namespace Wetgeving.Vreemdelingenwet2000

open WetboekVanStrafrecht (art197_vervuld)

/-- Art. 197 Sr voor deze persoon: hij verblijft hier en weet, of moet ernstig vermoeden, dat hij ongewenst is verklaard of een zwaar inreisverbod heeft. -/
def Verblijf.misdrijfArt197 (v : Verblijf) (weetHet : Bool) : Bool :=
  art197_vervuld (art1_vreemdeling v.status) true weetHet v.ongewenstVerklaard (v.inreisverbod == some .zwaar)

/-- **Wie hier alleen een misdrijf pleegt door te blijven, heeft ook geen rechtmatig verblijf**, tenzij hij op een asielaanvraag wacht. -/
theorem misdrijfArt197_geenVerblijf (v : Verblijf) (dag : Dag) (w : Bool) (h : v.misdrijfArt197 w = true)
    (hp : v.procedure.any (·.isAsielaanvraag) = false) : verblijftInStrijd v dag = true := by
  simp only [Verblijf.misdrijfArt197, art197_vervuld, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, -⟩, -⟩, ho | hi⟩ := h
  · simp [verblijftInStrijd, hs, art67_lid3_alleenAsielaanvraag v dag ho hp]
  · have he : v.procedure.any (·.isEersteAsielaanvraag) = false := by
      cases hq : v.procedure with
      | none => rfl
      | some q => rw [hq] at hp; cases q <;> simp_all [Procedure.isAsielaanvraag, Procedure.isEersteAsielaanvraag]
    simp [verblijftInStrijd, hs, art66a_lid7_alleenEersteAanvraag v dag hi he]

/-- Pleegt iemand het misdrijf alleen door zijn inreisverbod, dan is dat het verbod van art. 66a lid 7, en is zijn verblijf ook naar dat lid te beoordelen. -/
theorem art197_inreisverbodLid7 (v : Verblijf) (r : Grond) (w : Bool) (ho : v.ongewenstVerklaard = false)
    (h : art197_vervuld (art1_vreemdeling v.status) true w v.ongewenstVerklaard (v.inreisverbod == some .zwaar) = true) :
    v.blijftOver r = art66a_lid7_blijft v r := by
  simp [art197_vervuld, ho] at h
  simp [Verblijf.blijftOver, h.2, ho]

/-- **Een inreisverbod is of voor art. 197 Sr, of voor art. 108 lid 6, nooit voor beide.** Een zwaar verbod maakt van het verblijf een misdrijf, een gewoon
verbod een overtreding. -/
theorem inreisverbod_misdrijfOfOvertreding (i : Inreisverbod) :
    let v : Verblijf := { status := .andere, inreisverbod := some i }
    v.misdrijfArt197 true = !art108_strafbaar (.verblijfOndanksInreisverbod (i == .zwaar)) := by
  cases i <;> rfl

/-- **Tijdens een eerste asielaanvraag kan iemand rechtmatig verblijven en toch strafbaar zijn.** Art. 197 Sr kent geen uitzondering voor wie op grond van art. 8 mag
blijven. Of de rechter dan straf oplegt, staat hier niet. -/
theorem misdrijfArt197_ondanksVerblijf (dag : Dag) :
    let v : Verblijf := { status := .andere, procedure := some (.asielaanvraag {}), ongewenstVerklaard := true }
    v.misdrijfArt197 true = true ∧ art8_rechtmatigVerblijf v dag = true := ⟨rfl, rfl⟩

end Wetgeving.Vreemdelingenwet2000
