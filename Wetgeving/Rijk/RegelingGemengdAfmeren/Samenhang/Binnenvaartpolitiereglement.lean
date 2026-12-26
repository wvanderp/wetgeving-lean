import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H07.Ligplaats
import Wetgeving.Rijk.RegelingGemengdAfmeren.H01.GemengdAfmeren

/-!
# Regeling gemengd afmeren en Binnenvaartpolitiereglement

Art. 6.28 lid 12 en 15 en art. 7.07 lid 4 BPR laten aan de minister over welke schepen gemengd mogen afmeren. Hier komt het antwoord uit art. 2 lid 1 van
de regeling.
-/

namespace Wetgeving.RegelingGemengdAfmeren

open Binnenvaartpolitiereglement

/-- Het schip bij een sluis, voor art. 6.28 BPR. -/
def Schip.inSluis (s : Schip) (certificaatLid7 : Bool := false) : Sluisschip :=
  { blauw := s.blauw, passagiersAanBoord := s.passagiers, certificaatLid7, aangewezenCategorie := art2_lid1_aangewezen s }

/-- Het schip op een ligplaats, voor art. 7.07 BPR. -/
def Schip.liggend (s : Schip) (certificaat : Bool := false) : Liggend :=
  { blauw := s.blauw, certificaat, aangewezenCategorie := art2_lid1_aangewezen s }

/-- Zonder ontplofbare stoffen voert een schip hoogstens twee blauwe tekens. -/
theorem blauw_le_twee (l : List GevaarlijkeStof) (h : l.contains .ontplofbaar = false) : art3_14_lid6_aantal l ≤ 2 := by
  have alg : ∀ (l : List GevaarlijkeStof) (m : Nat), m ≤ 2 → l.contains .ontplofbaar = false →
      l.foldl (fun m s => max m s.aantalBlauw) m ≤ 2 := by
    intro l
    induction l with
    | nil => intro m hm _; exact hm
    | cons a l ih =>
      intro m hm h
      simp only [List.contains_cons, Bool.or_eq_false_iff] at h
      refine ih _ ?_ h.2
      cases a with
      | brandbaar => simp only [GevaarlijkeStof.aantalBlauw]; omega
      | schadelijk => simp only [GevaarlijkeStof.aantalBlauw]; omega
      | ontplofbaar => exact absurd h.1 (by decide)
  exact alg l 0 (by decide) h

/-- Een schip van een aangewezen categorie heeft hoogstens twee blauwe tekens en geen passagiers. -/
theorem aangewezen_gevolg (s : Schip) (h : art2_lid1_aangewezen s = true) : s.blauw ≤ 2 ∧ s.passagiers = false := by
  simp only [art2_lid1_aangewezen, art2_lid1_uitgezonderd, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact ⟨blauw_le_twee _ (by simp_all), by simp_all⟩

/-- **Twee schepen die onder de regeling vallen, mogen in een aangewezen sluis altijd samen worden geschut.** De regeling sluit passagiers en
ontplofbare stoffen uit; precies die twee houdt art. 6.28 BPR ook in een aangewezen sluis apart. De regeling belooft dus niets wat het reglement
verbiedt. -/
theorem art2_art6_28_samenSchutten (a b : Schip) (ca cb : Bool) (ha : art2_lid1_aangewezen a = true) (hb : art2_lid1_aangewezen b = true) :
    art6_28_samenSchutten true (a.inSluis ca) (b.inSluis cb) = true := by
  obtain ⟨ha2, hap⟩ := aangewezen_gevolg a ha
  obtain ⟨hb2, hbp⟩ := aangewezen_gevolg b hb
  have kern : ∀ (x y : Schip) (cx cy : Bool), x.blauw ≤ 2 → y.passagiers = false → art2_lid1_aangewezen x = true → art2_lid1_aangewezen y = true →
      art6_28_magMet true (x.inSluis cx) (y.inSluis cy) = true := by
    intro x y cx cy hx hy h1 h2
    have : x.blauw = 0 ∨ x.blauw = 1 ∨ x.blauw = 2 := by omega
    rcases this with h | h | h <;> simp [art6_28_magMet, Schip.inSluis, h, hy, h1, h2]
  simp [art6_28_samenSchutten, kern a b ca cb ha2 hbp ha hb, kern b a cb ca hb2 hap hb ha]

/-- **Op een aangewezen ligplaats mogen twee schepen van de regeling tegen elkaar aan liggen**, met één of twee kegels of zonder. -/
theorem art2_art7_07_naastElkaar (a b : Schip) (ca cb : Bool) (ha : art2_lid1_aangewezen a = true) (hb : art2_lid1_aangewezen b = true) (m : Nat) :
    art7_07_overtreding true (a.liggend ca) (b.liggend cb) m none = false := by
  have h1 := (aangewezen_gevolg a ha).1
  have h2 := (aangewezen_gevolg b hb).1
  simp [art7_07_overtreding, art7_07_afstand, Schip.liggend, ha, h1, h2]

/-- **Een jacht mag nooit gemengd afmeren.** Naast een tanker met twee kegels moet het ook op een aangewezen ligplaats 50 meter afstand houden. -/
theorem art2_art7_07_jacht (jacht tanker : Schip) (cj ct : Bool) (hp : jacht.pleziervaartuig = true) (ht : tanker.blauw = 2) :
    50 ≤ art7_07_afstand true (jacht.liggend cj) (tanker.liggend ct) := by
  have : art2_lid1_aangewezen jacht = false := by simp [art2_lid1_aangewezen, art2_lid1_uitgezonderd, hp]
  simp only [art7_07_afstand, Schip.liggend, this, ht, art7_07_lid2_3_vrij]
  exact Nat.le_trans (by simp [art7_07_lid1_afstand]) (Nat.le_max_left ..)

end Wetgeving.RegelingGemengdAfmeren
