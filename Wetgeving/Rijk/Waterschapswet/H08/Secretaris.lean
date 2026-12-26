import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Gemeentewet.H07.SecretarisGriffier
import Wetgeving.Rijk.Waterschapswet.H01.Waterschap

/-!
# Waterschapswet, hoofdstuk VIII: de secretaris (art. 53–55a)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Een griffier kent het waterschap niet: één secretaris dient alle organen. Hoofdstuk VII is vervallen.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 53 lid 1 en 2: wie de secretaris aanwijst en over zijn arbeidsovereenkomst besluit. -/
@[artikel "53" 1, artikel "53" 2]
def art53_aanwijzer : Orgaan := .algemeenBestuur

/-- Art. 53 lid 1: de aanwijzing eindigt van rechtswege op de dag waarop de functie geen deel meer is van zijn werk. -/
@[artikel "53" 1]
def art53_aanwijzingGeldt (aangewezen : Dag) (functieGeenDeelVanWerkVanaf : Option Dag) (dag : Dag) : Bool := decide (aangewezen ≤ dag) && !functieGeenDeelVanWerkVanaf.any (· ≤ dag)

/-- Het op non-actief stellen van de secretaris (art. 54). -/
@[artikel "54"]
structure OpNonactief where
  /-- De dag van het besluit van het dagelijks bestuur. -/
  dag : Dag
  spoedeisend : Bool
  /-- Terstond aan het algemeen bestuur medegedeeld. -/
  medegedeeld : Bool
  /-- De dag van de vergadering waarin het algemeen bestuur instemde. -/
  instemming : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 54: is de secretaris op deze dag op non-actief? Zonder instemming in een vergadering binnen acht weken vervalt het. -/
@[artikel "54"]
def OpNonactief.geldt (o : OpNonactief) (op : Dag) : Bool :=
  let uiterlijk := AlgemeneTermijnenwet.einddag o.dag (.weken 8)
  o.spoedeisend && o.medegedeeld && decide (o.dag ≤ op) && uiterlijk.any fun u => decide (op ≤ u) || o.instemming.any (· ≤ u)

/-- **Het dagelijks bestuur kan de secretaris hooguit acht weken zelf wegsturen.** Het algemeen bestuur, dat hem aanwees, heeft het laatste woord. -/
theorem opNonactief_grenzen (s m : Bool) : let d := Datum.nr ⟨2026, 9, 7⟩
    (OpNonactief.mk d s m none).geldt (d + 56) = (s && m) ∧ (OpNonactief.mk d true true none).geldt (d + 57) = false ∧ (OpNonactief.mk d true true (some (d + 56))).geldt (d + 200) = true ∧ (OpNonactief.mk d true true (some (d + 57))).geldt (d + 200) = false ∧
    art53_aanwijzer = .algemeenBestuur ∧ (OpNonactief.mk d true true none).geldt (d - 1) = false ∧ art53_aanwijzingGeldt d (some (d + 5)) (d + 5) = false ∧ art53_aanwijzingGeldt d (some (d + 5)) (d + 4) = true ∧ art53_aanwijzingGeldt d none (d - 1) = false := by
  cases s <;> cases m <;> decide +kernel

/-- Art. 55, eerste zin: wie de secretaris bijstaat: alle drie de organen. -/
@[artikel "55"]
def art55_staatBij (o : Orgaan) : Bool := art10_organen.contains o

/-- Art. 55, tweede en derde zin: bij wiens vergadering hij aanwezig is en wiens stukken hij medeondertekent: die van de twee besturen. -/
@[artikel "55"]
def art55_aanwezigEnTekentMede : Orgaan → Bool
  | .algemeenBestuur | .dagelijksBestuur => true
  | .voorzitter => false

/-- Het gemeentelijke orgaan met dezelfde rol. -/
@[artikel "10" 1]
def Orgaan.alsGemeente : Orgaan → Gemeentewet.Orgaan
  | .algemeenBestuur => .raad
  | .dagelijksBestuur => .college
  | .voorzitter => .burgemeester

/-- **Eén secretaris dient het algemeen én het dagelijks bestuur.** Een gemeente moet daar twee mensen voor hebben: een secretaris en een griffier (art. 100 Gemeentewet). -/
theorem art55_geenGriffier (o : Orgaan) (p : Nat) : art55_staatBij o = true ∧ (art55_aanwezigEnTekentMede o = true ↔ o ≠ .voorzitter) ∧ art55_aanwezigEnTekentMede o = art10_lid2_zitVoor o ∧ Gemeentewet.art100_voldaan (some p) (some p) = false := by
  cases o <;> simp [art55_staatBij, art10_organen, art55_aanwezigEnTekentMede, art10_lid2_zitVoor, Gemeentewet.art100_voldaan]

/-- Art. 55a lid 1: het dagelijks bestuur regelt de vervanging van de secretaris. -/
@[artikel "55a" 1]
def art55a_vervangingDoor : Orgaan := .dagelijksBestuur

/-- Art. 55a lid 2: welke artikelen ook voor de vervanger gelden. -/
@[artikel "55a" 2]
def art55a_vervanger : List String := ["54", "55"]

/-- Aanwijzen doet het algemeen bestuur, vervangen regelt het dagelijks bestuur; art. 53 geldt voor de vervanger dus niet. -/
theorem art55a_verschil : art55a_vervangingDoor ≠ art53_aanwijzer ∧ "53" ∉ art55a_vervanger ∧ art55a_vervanger.length = 2 := by decide

end Wetgeving.Waterschapswet
