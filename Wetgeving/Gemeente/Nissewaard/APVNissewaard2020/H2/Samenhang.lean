import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.AlcoholEnKansspelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Dieren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Drugsoverlast
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Evenementen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Nachtverblijf
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareInrichtingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareOrde
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden

/-!
# APV Nissewaard, hoofdstuk 2: grenzen van enkele verboden

Stellingen die in een breekproef ontbraken of een losse regel vastleggen. Geen ander bestand hangt hiervan af.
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

/-- **Stoppen zonder het schriftelijk te melden, kan de vergunning raken**: de exploitant die de burgemeester alleen belt, overtreedt 2:28i, en
dat is een grond van 2:28h onder a. Met een brief op tijd is die grond er niet. -/
theorem art2_28h_mondelingGestopt :
    let stopt (schriftelijk : Bool) := art2_28h_kanIngrijpen art2_27_voorbeeldCafe
      [({ voorRekeningEnRisico := true }, .beeindigen { voorPubliekOpenstaandGebouw := true } voorbeelddag.nr
        (some { dag := voorbeelddag.nr + 14, schriftelijk := schriftelijk }))] [] [] voorbeelddag False False False False
    stopt false ∧ ¬ stopt true := by
  simp only [art2_28h_kanIngrijpen, art2_28h_a, List.mem_singleton, exists_eq_left, Art2_28h_Feit.overtreedt, false_or]
  decide +kernel

/-- **De koper van een café mag alleen doordraaien als hij een vergunning heeft aangevraagd**, en ook dan alleen tot de dag van het besluit
(APV 2:28i lid 2). -/
theorem art2_28i_lid2_nietZonderAanvraag (ongewijzigd verzoek : Prop) (besluit t : Dag) :
    ¬ art2_28i_lid2_kanToestaan ongewijzigd verzoek False ∧
    (besluit ≤ t → art2_28i_lid2_toestemmingGeldt true (some besluit) t = false) :=
  ⟨fun h => h.2.2, fun h => by simp [art2_28i_lid2_toestemmingGeldt, Nat.not_lt.mpr h]⟩

/-- **Eén leidinggevende zonder VOG houdt de hele aanvraag tegen**, op welk formulier zij ook is gedaan (APV 2:28a). -/
theorem art2_28a_eenZonderVog (r : List (Wetgeving.Handelsregisterwet2007.Inschrijving String)) (a : Art2_28a_Aanvraag)
    (wie : Art2_27_Betrokkene) (f g h : Prop) (p : Art2_28a_Persoon) (hp : p ∈ a.personen) (hv : p.vog = none) :
    ¬ art2_28a_nageleefd r a wie f g h := by
  intro ⟨_, _, hvol, _⟩
  simp only [art2_28a_lid2_volledig, Bool.and_eq_true, List.all_eq_true] at hvol
  have ho := (hvol.1.1.1.1.1.2 p hp).2
  rw [Art2_28a_Persoon.h_zonderVog p _ hv] at ho
  exact Bool.noConfusion ho

/-- **Slecht levensgedrag is alleen bij aangewezen vechtsport een extra weigeringsgrond**: een braderie kan er niet op stuiten (APV 2:25 lid 8). -/
theorem art2_25_lid8_alleenVechtsport (op : Datum) (a : Art2_24_Activiteit) (h : ∀ v, a.mede ≠ some (.vechtsport v)) :
    art2_25_lid8_weigeringsgrond op a true = false := by
  unfold art2_25_lid8_weigeringsgrond art2_24_lid2f_aangewezen
  split
  · next v hv => exact absurd hv (h v)
  · rfl

/-- **Twee huisgenoten zonder gemeenschappelijke huishouding zijn geen huishouden**, wie alleen woont altijd (APV 2:37a onder b). -/
theorem art2_37a_losseHuisgenoten (n : Nat) (h : 2 ≤ n) (g : Prop) :
    art2_37a_huishouden 1 g ∧ (art2_37a_huishouden n g ↔ g) := by
  refine ⟨.inl rfl, fun x => ?_, fun x => .inr ⟨h, x⟩⟩
  rcases x with x | x
  · omega
  · exact x.2

/-- **Een kennisgeving van een betoging zonder route is alleen onvolledig als er een route is** (APV 2:3 lid 2). -/
theorem art2_3_lid2_routeAlleenBijOptocht (k : Art2_3_Kennisgeving) (h : art2_3_lid2_volledig k = true) :
    art2_3_lid2_volledig { k with route := false } = !k.routeVanToepassing := by
  simp only [art2_3_lid2_volledig, Bool.and_eq_true] at h ⊢
  simp [h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.2, h.2]

end Wetgeving.APVNissewaard2020.H2
