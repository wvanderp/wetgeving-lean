import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H4.Milieu
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Collecteren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Crossterreinen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.VuurEnAs
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Water

/-!
# APV Nissewaard, hoofdstuk 5: verbanden tussen de artikelen

Stellingen over losse regels. Geen ander bestand hangt hiervan af.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving

/-- **Op land gaan nadere regels over aangewezen terrein, op het water juist over de rest.** Voor crossterreinen (5:32) en natuurgebieden (5:33)
moet het college de plek eerst aanwijzen. Voor ligplaatsen (5:25) kan het alleen regels stellen waar het níet heeft aangewezen: daar geldt al
een verbod. -/
theorem nadereRegels_landEnWater (bs : List Aanwijzingsbesluit) (s : Art5_25_Situatie) (l : Ligplaatsregel) (c : Crossbelang)
    (n : Natuurbelang) :
    (aangewezenOp bs s.locatie s.dag = true → art5_25_lid2_magRegelen .college bs s l = false ∧
      art5_32_lid2_magRegelen .college bs s.locatie s.dag c = true ∧ art5_33_lid2_magRegelen .college bs s.locatie s.dag n = true) ∧
    (aangewezenOp bs s.locatie s.dag = false → art5_32_lid2_magRegelen .college bs s.locatie s.dag c = false ∧
      art5_33_lid2_magRegelen .college bs s.locatie s.dag n = false ∧
      (s.ligplaats = true → H1.art1_1_openbaarWater s.water → art5_25_lid2_magRegelen .college bs s l = true)) := by
  simp +contextual [art5_25_lid2_magRegelen, art5_25_lid2_nadereRegelsMogelijk, art5_32_lid2_magRegelen, art5_33_lid2_magRegelen]

/-- **Wat bij elke vergunning mag, mag ook bij kamperen en stoken**: elke weigeringsgrond van 1:8 geldt ook voor de ontheffingen van 4:18
en 5:34. Die artikelen voegen er natuur, landschap en stadsgezicht, of flora en fauna aan toe. -/
theorem art1_8_geldtOokBij4_18En5_34 (a : Aanvraag) (o : H1.Art1_8_Oordeel) :
    (H1.Art1_8_Grond a o → H4.art4_18_lid4_magOntheffingWeigeren a o false false ∧ art5_34_lid4_magWeigeren a o false) ∧
    H4.art4_18_lid4_magOntheffingWeigeren a o true false ∧ H4.art4_18_lid4_magOntheffingWeigeren a o false true ∧
    art5_34_lid4_magWeigeren a o true ∧
    (¬ H1.Art1_8_Grond a o → ¬ H4.art4_18_lid4_magOntheffingWeigeren a o false false ∧ ¬ art5_34_lid4_magWeigeren a o false) := by
  simp +contextual [H4.art4_18_lid4_magOntheffingWeigeren, art5_34_lid4_magWeigeren]

/-- **Elke regel voor de collecte telt** (APV 5:13 lid 4): een collectant van dertien, de zondag, negen uur 's avonds, geen legitimatie, geen
collectebus, een zak die een dag te vroeg buiten staat, troep of een genegeerde aanwijzing is elk al genoeg. -/
theorem art5_13_lid4_elkeRegelTelt :
    let u : Art5_13_Uitvoering := ⟨.inPeilweek .zaterdag 10 0, [14, 40], true, some true, some true, some 5, 5, some true, true⟩
    art5_13_lid4_naleving u = true ∧
    art5_13_lid4_naleving { u with leeftijden := [13, 40] } = false ∧
    art5_13_lid4_naleving { u with moment := .inPeilweek .zondag 10 0 } = false ∧
    art5_13_lid4_naleving { u with moment := .inPeilweek .zaterdag 21 0 } = false ∧
    art5_13_lid4_naleving { u with moment := .inPeilweek .zaterdag 8 59 } = false ∧
    art5_13_lid4_naleving { u with legitimatie := false } = false ∧
    art5_13_lid4_naleving { u with geldCollectebus := some false } = false ∧
    art5_13_lid4_naleving { u with goederenInzamelmiddel := some false } = false ∧
    art5_13_lid4_naleving { u with buitenzetdag := some 4 } = false ∧
    art5_13_lid4_naleving { u with vervuilingOpgeruimd := some false } = false ∧
    art5_13_lid4_naleving { u with aanwijzingenOpgevolgd := false } = false := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H5
