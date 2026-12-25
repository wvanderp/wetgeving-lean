import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Verkiezing

/-!
# Wet algemene regels herindeling, art. 56a–56e: hoe lang de raad zit

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

Een herindeling loopt zelden gelijk met de vierjarige cyclus van de raadsverkiezingen (art. C 4 Kieswet). Art. 56a–56d gaan over een wetsvoorstel dat vlak
voor een verkiezingsjaar is ingediend, art. 56c en 56e over de raad die na de herindeling zit.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open Wetgeving.Kalender

/-! ## Vóór de herindeling (art. 56a, 56b en 56d) -/

/-- Art. 56a: het wetsvoorstel is ingediend van 1 oktober tot en met 31 december van het jaar vóór de gewone raadsverkiezingen van `verkiezingsjaar`. -/
@[artikel "56a"]
def art56a_vanToepassing (ingediend : Datum) (verkiezingsjaar : Nat) : Bool :=
  Kieswet.raadsjaar verkiezingsjaar && ingediend.jaar + 1 == verkiezingsjaar && decide (10 ≤ ingediend.maand)

/-- Art. 56b lid 1: gaan de gewone raadsverkiezingen in maart door? -/
@[artikel "56b" 1]
def art56b_gewoneVerkiezing (ingediend : Datum) (verkiezingsjaar : Nat) : Bool :=
  Kieswet.raadsjaar verkiezingsjaar && !art56a_vanToepassing ingediend verkiezingsjaar

/-- Art. 56b lid 2: tot welke dag de zittende raad blijft. -/
@[artikel "56b" 2]
def art56b_zittingTot (ingediend : Datum) (verkiezingsjaar : Nat) : Dag :=
  if art56a_vanToepassing ingediend verkiezingsjaar then Datum.nr ⟨verkiezingsjaar + 1, 1, 1⟩ else Kieswet.art_C1_lid2_aftreden verkiezingsjaar

/-- **Wie een herindelingswet te vroeg indient, bespaart geen verkiezing.** Een voorstel van 30 september valt buiten art. 56a: in maart kiest de gemeente
een raad, en bij een vlotte behandeling in november weer. Een dag later ingediend, en de verkiezing van maart vervalt. -/
theorem art56a_teVroeg :
    art56b_gewoneVerkiezing ⟨2029, 9, 30⟩ 2030 = true ∧ art56b_gewoneVerkiezing ⟨2029, 10, 1⟩ 2030 = false ∧
      art56b_gewoneVerkiezing ⟨2030, 1, 1⟩ 2030 = true := by decide

/-- **De verlengde zitting loopt precies door tot de herindeling**, als de wet nog in het verkiezingsjaar in werking treedt. De oude raad van een gemeente
die verdwijnt, hoeft dus niet voor negen maanden te worden vervangen. -/
theorem art56b_totHerindeling (ingediend inwerkingtreding : Datum) (h : art56a_vanToepassing ingediend inwerkingtreding.jaar = true) :
    art56b_zittingTot ingediend inwerkingtreding.jaar = (datumVanHerindeling inwerkingtreding).nr ∧
      art56b_gewoneVerkiezing ingediend inwerkingtreding.jaar = false := by
  simp [art56b_zittingTot, art56b_gewoneVerkiezing, h, datumVanHerindeling]

/-- Art. 56d lid 1: de donderdag van 17 tot en met 23 september waarop de wet uiterlijk in werking moet zijn. -/
@[artikel "56d" 1]
def art56d_beslisdag (jaar : Nat) : Dag := Kieswet.weekdagIn .donderdag (Datum.nr ⟨jaar, 9, 17⟩)

/-- Art. 56d lid 2: de termijnen voor de aanduidingen van politieke groeperingen, in dagen voor de kandidaatstelling. -/
@[artikel "56d" 2]
inductive Aanduidingstermijn where
  /-- a: de kennisgeving van de al geregistreerde aanduidingen. -/
  | kennisgeving
  /-- b: verzoeken die later komen, tellen niet mee. -/
  | verzoek
  /-- c: de beslissing op een verzoek. -/
  | beslissing
  /-- d: de beschikkingen van art. G 5 lid 1 onder b en c. -/
  | uitspraak
  deriving DecidableEq, Repr

@[inherit_doc Aanduidingstermijn, artikel "56d" 2]
def Aanduidingstermijn.dagenVooraf : Aanduidingstermijn → Nat
  | .kennisgeving | .verzoek => 14
  | .beslissing => 11
  | .uitspraak => 7

/-- Van de beslisdag tot de kandidaatstelling in oktober zijn het in elk jaar precies achttien dagen. -/
theorem art56d_achttienDagen (jaar : Nat) : art55_lid2_kandidaatstelling (jaar + 1) = art56d_beslisdag jaar + 18 := by
  unfold art55_lid2_kandidaatstelling art56d_beslisdag Kieswet.weekdagIn Datum.nr
  rw [Nat.add_sub_cancel]
  show @Eq Nat _ _
  generalize beginJaar jaar = b
  cases h : schrikkel jaar <;> simp only [dagenVoorMaand, Kieswet.weekdagnr, h, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- **Zonder eigen termijnen zou een politieke partij al te laat zijn op de dag dat de verkiezing zeker wordt.** De Kieswet vraagt een verzoek 42 dagen en een
mededeling 40 dagen vooraf; dat is vóór de beslisdag. Alle vier de termijnen van art. 56d vallen erna. -/
theorem art56d_eigenTermijnenNodig (jaar : Nat) (t : Aanduidingstermijn) :
    Kieswet.art_G1_registratieverzoek .gemeenteraad = .voorKandidaatstelling 42 ∧ Kieswet.art_G1_lid8_mededeling = .voorKandidaatstelling 40 ∧
      art55_lid2_kandidaatstelling (jaar + 1) - 40 < art56d_beslisdag jaar ∧
      art56d_beslisdag jaar < art55_lid2_kandidaatstelling (jaar + 1) - t.dagenVooraf := by
  refine ⟨rfl, rfl, ?_⟩
  rw [art56d_achttienDagen]
  have hv := (Kieswet.weekdagIn_juist .donderdag (Datum.nr ⟨jaar, 9, 17⟩)).2.1
  have hp : 1 ≤ Datum.nr ⟨jaar, 9, 17⟩ := by
    unfold Datum.nr
    have k : ∀ a b : Nat, 1 ≤ a + b + (17 - 1) := by omega
    exact k _ _
  have ht : t.dagenVooraf ≤ 14 := by cases t <;> decide
  unfold art56d_beslisdag
  generalize Kieswet.weekdagIn .donderdag (Datum.nr ⟨jaar, 9, 17⟩) = d at *
  have k : ∀ a d t : Nat, 1 ≤ a → a ≤ d → t ≤ 14 → d + 18 - 40 < d ∧ d < d + 18 - t := by omega
  exact k _ _ _ hp hv ht

/-! ## Na de herindeling (art. 56c en 56e) -/

/-- Het eerste jaar vanaf `j` met gewone raadsverkiezingen. -/
def volgendRaadsjaar (j : Nat) : Nat := j + (6 - j % 4) % 4

theorem volgendRaadsjaar_juist (j : Nat) :
    Kieswet.raadsjaar (volgendRaadsjaar j) = true ∧ j ≤ volgendRaadsjaar j ∧ volgendRaadsjaar j ≤ j + 3 := by
  simp only [Kieswet.raadsjaar, volgendRaadsjaar, beq_iff_eq]
  omega

/-- De dag van de gewone raadsverkiezingen in een jaar (art. F 1 en J 1 Kieswet), zonder verschuiving. -/
def gewoneStemming (jaar : Nat) : Dag := Kieswet.art_F1_lid1_kandidaatstelling jaar + 44

/-- Art. 56e lid 1: de herindeling op 1 januari van `j` valt binnen drie jaar voor de volgende gewone raadsverkiezingen. Dan slaat de gemeente die over. -/
@[artikel "56e" 1]
def art56e_slaatOver (j : Nat) : Bool := decide (gewoneStemming (volgendRaadsjaar j) ≤ Datum.nr ⟨j + 3, 1, 1⟩)

/-- Art. 56c en 56e lid 2: het jaar waarin de bij de herindeling gekozen raad aftreedt. -/
@[artikel "56c", artikel "56e" 2]
def aftreedjaar (j : Nat) : Nat := if art56e_slaatOver j then volgendRaadsjaar j + 4 else volgendRaadsjaar j

theorem gewoneStemming_grens (j : Nat) : beginJaar j + 73 ≤ gewoneStemming j ∧ gewoneStemming j ≤ beginJaar j + 80 := by
  have h := (Kieswet.weekdagIn_juist .maandag (Datum.nr ⟨j, 1, if schrikkel j then 31 else 30⟩)).2
  unfold gewoneStemming Kieswet.art_F1_lid1_kandidaatstelling
  generalize Kieswet.weekdagIn .maandag (Datum.nr ⟨j, 1, if schrikkel j then 31 else 30⟩) = k at *
  unfold Datum.nr at h
  simp only [dagenVoorMaand] at h
  generalize beginJaar j = b at *
  have k1 : ∀ b k : Nat, b + 0 + (31 - 1) ≤ k ∧ k ≤ b + 0 + (31 - 1) + 6 → b + 73 ≤ k + 44 ∧ k + 44 ≤ b + 80 := by omega
  have k2 : ∀ b k : Nat, b + 0 + (30 - 1) ≤ k ∧ k ≤ b + 0 + (30 - 1) + 6 → b + 73 ≤ k + 44 ∧ k + 44 ≤ b + 80 := by omega
  split at h
  · exact k1 _ _ h
  · exact k2 _ _ h

theorem beginJaar_stap (j : Nat) (h : 1 ≤ j) : beginJaar j + 365 ≤ beginJaar (j + 1) := by
  rw [beginJaar_succ j h]; unfold jaarLengte; split <;> omega

/-- **Art. 56c en 56e sluiten op elkaar aan.** De volgende verkiezing gaat alleen door als er in het jaar vóór de herindeling gewone verkiezingen waren, en
dat is precies het geval van art. 56c. Geen enkel jaar valt ertussen. -/
theorem art56c_56e_sluitAan (j : Nat) (hj : 2 ≤ j) : art56e_slaatOver j = !Kieswet.raadsjaar (j - 1) := by
  have g := gewoneStemming_grens (volgendRaadsjaar j)
  have s0 := beginJaar_stap j (by omega)
  have s1 : beginJaar (j + 1) + 365 ≤ beginJaar (j + 2) := beginJaar_stap (j + 1) (by omega)
  have s2 : beginJaar (j + 2) + 365 ≤ beginJaar (j + 3) := beginJaar_stap (j + 2) (by omega)
  have e : Datum.nr ⟨j + 3, 1, 1⟩ = beginJaar (j + 3) := rfl
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  unfold art56e_slaatOver Kieswet.raadsjaar
  rw [e]
  generalize gewoneStemming (volgendRaadsjaar j) = x at *
  rcases hr with h | h | h | h
  · have v : volgendRaadsjaar j = j + 2 := by unfold volgendRaadsjaar; omega
    have r : (j - 1) % 4 = 3 := by omega
    rw [v] at g; rw [r]
    exact decide_eq_true (Nat.le_trans g.2 (by omega))
  · have v : volgendRaadsjaar j = j + 1 := by unfold volgendRaadsjaar; omega
    have r : (j - 1) % 4 = 0 := by omega
    rw [v] at g; rw [r]
    exact decide_eq_true (Nat.le_trans g.2 (by omega))
  · have v : volgendRaadsjaar j = j := by unfold volgendRaadsjaar; omega
    have r : (j - 1) % 4 = 1 := by omega
    rw [v] at g; rw [r]
    exact decide_eq_true (Nat.le_trans g.2 (by omega))
  · have v : volgendRaadsjaar j = j + 3 := by unfold volgendRaadsjaar; omega
    have r : (j - 1) % 4 = 2 := by omega
    rw [v] at g; rw [r]
    exact decide_eq_false (Nat.not_le.2 (Nat.lt_of_lt_of_le (by omega) g.1))

/-- **De eerste raad na een herindeling zit drie tot ruim zes jaar.** Hoeveel precies, hangt alleen af van het jaar in de cyclus. -/
theorem aftreedjaar_uitkomst (j : Nat) (hj : 2 ≤ j) :
    aftreedjaar j = j + (match j % 4 with | 0 => 6 | 1 => 5 | 2 => 4 | _ => 3) := by
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  unfold aftreedjaar
  rw [art56c_56e_sluitAan j hj]
  unfold Kieswet.raadsjaar volgendRaadsjaar
  rcases hr with h | h | h | h
  · have r : (j - 1) % 4 = 3 := by omega
    simp [h, r]
  · have r : (j - 1) % 4 = 0 := by omega
    simp [h, r]
  · have r : (j - 1) % 4 = 1 := by omega
    simp [h, r]
  · have r : (j - 1) % 4 = 2 := by omega
    simp [h, r]

end Wetgeving.WetAlgemeneRegelsHerindeling
