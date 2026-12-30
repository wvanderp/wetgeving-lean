import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.AlcoholEnKansspelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Dieren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Drugsoverlast
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareOrde
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden

/-!
# APV Nissewaard, hoofdstuk 2: grenzen van enkele verboden

Stellingen die in een breekproef ontbraken. Geen ander bestand hangt hiervan af.
-/

namespace Wetgeving.APVNissewaard2020.H2

/-- **Elk van de vier gedragingen is op straat al genoeg**; wie er alleen staat, doet niets verkeerd (APV 2:1 lid 1). -/
theorem art2_1_elkGedrag (p : H1.Plaats) (h : H1.art1_1_openbarePlaats p) : art2_1_lid1_verboden { plaats := p, samenscholing := true } ∧
    art2_1_lid1_verboden { plaats := p, opdringen := true } ∧ art2_1_lid1_verboden { plaats := p, uitdagend := true } ∧
    art2_1_lid1_verboden { plaats := p, vechten := true } ∧ ¬ art2_1_lid1_verboden { plaats := p } := by
  simp [art2_1_lid1_verboden, h]

/-- **De kantine tapt niet uren na de wedstrijd door.** Meer dan een uur ervoor of erna is te ver van de activiteit, hoe lang die ook duurt (APV 2:34b lid 4). -/
theorem art2_34b_lid4_teVer (a : Periode) (t : Moment) (h : t.tijdstip + 60 < a.van.tijdstip ∨ a.tot.tijdstip + 60 < t.tijdstip) :
    art2_34b_lid4_rondActiviteit a t = false := by
  rcases h with h | h
  · simp [art2_34b_lid4_rondActiviteit, Nat.not_le.mpr h]
  · simp [art2_34b_lid4_rondActiviteit, Nat.not_le.mpr h]

/-- **In een afgesloten gebouw geldt het verbod op drugsgebruik in het openbaar niet** (APV 2:74a). -/
theorem art2_74a_afgeslotenGebouw (s : Art2_74a_Situatie) (hw : ¬ H1.art1_1_weg s.plaats) (ho : ¬ H1.art1_1_openbarePlaats s.plaats)
    (hg : ∀ g ∈ s.gebouw, g.2 = false) : art2_74a_overtreding s = false := by
  have : (s.gebouw.any fun (b, toegankelijk) => decide (H1.art1_1_gebouw b) && toegankelijk) = false := by
    cases h : s.gebouw with
    | none => rfl
    | some g => simp [hg g (by simp [h])]
  simp [art2_74a_overtreding, hw, ho, this]

/-- **Eén belang is genoeg voor een tijdelijke sluiting, maar bij drugs gaat de Opiumwet voor**, hoeveel belangen er ook spelen (APV 2:30). -/
theorem art2_30_opiumwetGaatVoor (o v z g b : Prop) (d : Option Wetgeving.Opiumwet.Art13b_Feiten) :
    (art2_30_lid2_opiumwetVoorziet d = true → ¬ art2_30_kanBesluiten o v z g b d) ∧
    (art2_30_lid2_opiumwetVoorziet d = false → (art2_30_kanBesluiten False False True False False d ∧ art2_30_kanBesluiten False False False True False d ∧
      ¬ art2_30_kanBesluiten False False False False False d)) := by
  constructor <;> intro h <;> simp [art2_30_kanBesluiten, h]

/-- **Een bijenkast mag op dertig meter van de straat**, en dichterbij alleen als het geen openbare plaats is (APV 2:64 lid 1 onder b). -/
theorem art2_64_dertigMeter (s : Art2_64_Situatie) (h : ∀ x ∈ s.plaatsen, meter 30 ≤ x.1 ∨ ¬ H1.art1_1_openbarePlaats x.2) : art2_64_lid1b_verboden s = false := by
  have : (s.plaatsen.any fun (afstand, p) => decide (afstand < meter 30) && decide (H1.art1_1_openbarePlaats p)) = false := by
    rw [List.any_eq_false]
    intro x hx
    rcases h x hx with h | h
    · simp [Nat.not_lt.mpr h]
    · simp [h]
  simp [art2_64_lid1b_verboden, this]

end Wetgeving.APVNissewaard2020.H2
