import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H22.Overgangsrecht
import Wetgeving.Rijk.WetRuimtelijkeOrdening.H03.Planfiguren

/-!
# Invoeringswet Omgevingswet, art. 4.6 en 4.103: oude plannen in het omgevingsplan

Toestand `BWBR0043660_2024-01-01_0`. APV 5:18 noemt in lid 3 nog de planfiguren van de Wro en in
lid 6 het omgevingsplan. Art. 4.6 maakt van de eerste een deel van het tweede.
-/

namespace Wetgeving.InvoeringswetOmgevingswet

open Wetgeving.Omgevingswet (Planregel Omgevingsplan art2_4_strijdMetOmgevingsplan)
open Wetgeving.WetRuimtelijkeOrdening
  (Planfiguur RuimtelijkBesluit strijdMetPlan art3_7_lid4_regel)

/-- 1 januari 2024, de inwerkingtreding van de Omgevingswet, als dagnummer. -/
def inwerkingtreding : Dag :=
  Datum.nr ⟨Omgevingswet.inwerkingtreding.1, Omgevingswet.inwerkingtreding.2.1,
    Omgevingswet.inwerkingtreding.2.2⟩

/-- Art. 4.6 lid 1 onder g–m: welke Wro-besluiten gelden als deel van het omgevingsplan? Een
exploitatieplan alleen als het bij een bestemmings- of wijzigingsplan hoort (onder m). -/
@[artikel "4.6" 1]
def art4_6_lid1_deelVanOmgevingsplan : Planfiguur → Bool
  | .exploitatieplan bijPlan => bijPlan
  | _ => true

/-- Art. 4.6 lid 2: ligt het ontwerp vóór 1 januari 2024 ter inzage, dan blijft het oude recht van
toepassing tot het besluit van kracht is. Voor een beheersverordening telt de vaststelling. -/
@[artikel "4.6" 2]
def art4_6_lid2_oudRecht (f : Planfiguur) (ontwerpTerInzage vastgesteld : Option Dag) : Bool :=
  match f with
  | .beheersverordening => vastgesteld.any (fun d => decide (d < inwerkingtreding))
  | _ => ontwerpTerInzage.any (fun d => decide (d < inwerkingtreding))

variable {L A : Type}

/-- Art. 4.6 lid 1: de planregels die op dag `nu` uit de oude besluiten in het tijdelijke deel van
het omgevingsplan staan (Omgevingswet art. 22.1 onder a). -/
@[artikel "4.6" 1]
def art4_6_oudeBesluiten (besluiten : List (RuimtelijkBesluit L A)) (nu : Dag) :
    List (Planregel L A) :=
  (besluiten.filter fun b =>
    art4_6_lid1_deelVanOmgevingsplan b.figuur && decide (b.inwerkingtreding ≤ nu)).flatMap (·.regels)

/-- Na 1 januari 2024 voegt APV 5:18 lid 3 voor de plannen niets toe aan lid 6: strijd met een oud
plan is strijd met het omgevingsplan, mits het plan er volgens art. 4.6 deel van is. -/
theorem art4_6_strijd_oud_plan_is_strijd_omgevingsplan (besluiten : List (RuimtelijkBesluit L A))
    (nu : Dag) (p : Omgevingsplan L A) (hp : p.oudeBesluiten = art4_6_oudeBesluiten besluiten nu)
    (hb : ∀ b ∈ besluiten, art4_6_lid1_deelVanOmgevingsplan b.figuur = true) (l : L) (a : A)
    (h : strijdMetPlan besluiten nu l a = true) : art2_4_strijdMetOmgevingsplan p l a = true := by
  simp only [strijdMetPlan, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨b, hbm, hbi, r, hr, hs⟩ := h
  refine Omgevingswet.art22_1_tijdelijkDeel_strijd p l a r ?_ hs
  unfold Omgevingswet.art22_1_tijdelijkDeel
  refine List.mem_append_left _ ?_
  rw [hp]
  simp only [art4_6_oudeBesluiten, List.mem_flatMap, List.mem_filter, Bool.and_eq_true]
  exact ⟨b, ⟨hbm, hb b hbm, hbi⟩, hr⟩

/-- Het verschil: een exploitatieplan bij een omgevingsvergunning gaat niet in het omgevingsplan
op. Voor zo'n plan heeft APV 5:18 lid 3 nog zelfstandige betekenis. -/
theorem art4_6_exploitatieplan_bij_vergunning_niet :
    art4_6_lid1_deelVanOmgevingsplan (.exploitatieplan false) = false := rfl

/-- Art. 4.103: wat er met een gemeentelijk voorbereidingsbesluit gebeurt. -/
@[artikel "4.103"]
inductive Art4_103_Gevolg where
  /-- Lid 1: het oude recht blijft gelden tot het plan van kracht is; het besluit is dan deel van
  het omgevingsplan (art. 4.6 lid 1 onder p). -/
  | oudRecht
  /-- Lid 2: het geldt als voorbereidingsbesluit van art. 4.14 Omgevingswet. -/
  | alsOmgevingswet
  deriving DecidableEq, Repr

/-- Art. 4.103 leden 1 en 2. Lid 2 spreekt van een voorbereidingsbesluit "op grond van artikel 3.1"
Wro; de bevoegdheid staat in art. 3.7. Gelezen als art. 3.7, zoals in lid 1. -/
@[artikel "4.103"]
def art4_103_gevolg (v : WetRuimtelijkeOrdening.Voorbereidingsbesluit L A) : Art4_103_Gevolg :=
  if v.ontwerpTerInzage.any (fun d => decide (d < inwerkingtreding)) then .oudRecht
  else .alsOmgevingswet

/-- Art. 4.103 lid 2, tweede volzin: de termijn van een jaar en zes maanden (art. 4.14 lid 4
Omgevingswet) loopt vanaf 1 januari 2024. -/
@[artikel "4.103" 2]
def art4_103_lid2_omgezet (v : WetRuimtelijkeOrdening.Voorbereidingsbesluit L A) :
    Omgevingswet.Voorbereidingsbesluit L A :=
  { regels := [art3_7_lid4_regel v]
    inwerkingtreding := inwerkingtreding
    eindeTermijn := Kalender.maandenLater inwerkingtreding 18
    planInWerkingOfVernietigd := v.planInWerking }

/-- Strijd met een voorbereidingsbesluit uit de tijd van de Wro op een dag na 1 januari 2024. Het
besluit moet bij de inwerkingtreding nog gelden. -/
@[artikel "4.103"]
def art4_103_strijd (v : WetRuimtelijkeOrdening.Voorbereidingsbesluit L A) (nu : Dag) (l : L)
    (a : A) : Bool :=
  WetRuimtelijkeOrdening.art3_7_geldt v (inwerkingtreding - 1) &&
  match art4_103_gevolg v with
  | .oudRecht => WetRuimtelijkeOrdening.strijdMetVoorbereidingsbesluit [v] nu l a
  | .alsOmgevingswet =>
      Omgevingswet.art4_14_lid4_geldt (art4_103_lid2_omgezet v) nu &&
        (art4_103_lid2_omgezet v).regels.any (·.strijdig l a)

/-- Een omgezet voorbereidingsbesluit geldt op de peildatum 9 februari 2024 en vervalt op
1 juli 2025. -/
theorem art4_103_lid2_termijn (v : WetRuimtelijkeOrdening.Voorbereidingsbesluit L A)
    (h : v.planInWerking = none) :
    Omgevingswet.art4_14_lid4_geldt (art4_103_lid2_omgezet v) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
    Omgevingswet.art4_14_lid4_geldt (art4_103_lid2_omgezet v) (Datum.nr ⟨2025, 6, 30⟩) = true ∧
    Omgevingswet.art4_14_lid4_geldt (art4_103_lid2_omgezet v) (Datum.nr ⟨2025, 7, 1⟩) = false := by
  simp only [Omgevingswet.art4_14_lid4_geldt, art4_103_lid2_omgezet, h, Option.getD_none]
  decide +kernel

end Wetgeving.InvoeringswetOmgevingswet
