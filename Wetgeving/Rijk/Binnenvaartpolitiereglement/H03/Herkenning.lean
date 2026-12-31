import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder

/-!
# Binnenvaartpolitiereglement, hoofdstuk 3: wat een ander schip aan de tekens ziet

De tekens van hoofdstuk 3 zijn er voor wie ernaar kijkt. Hier staat welke schepen aan hun tekens uit elkaar te houden zijn, en welke niet.
Bron en keuzes: zie `Tekens`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Van achteren en van voren -/

/-- Wat een oploper 's nachts ziet: de heklichten en de lichten die rondom schijnen (art. 3.01a onder c en d). -/
def Tekens.vanAchteren (t : Tekens) : List Licht := t.nacht.filter fun l => l.boog == .hek || l.boog == .rondom

/-- **Van achteren is aan het aantal en de kleur van de lichten te zien wat er vaart**: één wit licht is een motorschip, drie witte naast elkaar
een duwstel, drie gele een geassisteerd duwstel en één geel licht een sleepboot. -/
theorem art3_vanAchteren (tweede meer : Bool) (voor : Nat) :
    (art3_08_lid1 tweede).vanAchteren = [heklicht] ∧
      (art3_10_lid1_2 voor 0 false).vanAchteren = List.replicate 3 heklicht ∧
      (art3_10_lid1_2 voor 0 true).vanAchteren.all (·.kleur == .geel) = true ∧
      (art3_09_lid1 meer).vanAchteren.map (·.kleur) = [.geel] := by
  have top (n : Nat) : (List.replicate n toplicht).filter (fun l => l.boog == .hek || l.boog == .rondom) = [] := by
    simp [toplicht]
  refine ⟨by cases tweede <;> decide, ?_, ?_, by cases meer <;> decide⟩
  · simp only [Tekens.vanAchteren, art3_10_lid1_2, List.filter_append, top]; decide
  · simp only [Tekens.vanAchteren, art3_10_lid1_2, List.filter_append, top]; decide

/-- Bevinding: een samenstel van drie gekoppelde schepen is van achteren niet van een duwstel te onderscheiden: beide tonen drie witte heklichten. -/
theorem art3_11_alsDuwstel : (art3_11 3 false).vanAchteren = (art3_10_lid1_2 0 0 false).vanAchteren := by decide

/-- Een gesleept zeegaand schip met boordlichten en heklicht ziet eruit als een motorschip zonder toplicht (art. 3.09 lid 5 naast 3.08 lid 1). -/
theorem art3_09_lid5_zonderToplicht (bol : Bool) :
    (art3_08_lid1 false).nacht = toplicht :: (art3_09_lid5_zeegaand bol).nacht := by cases bol <;> rfl

/-! ## De gele bol en andere dagtekens -/

/-- **Een gele bol betekent: er trekt of helpt een ander schip.** Geassisteerd motorschip, duwstel, gekoppeld samenstel en gesleept schip voeren
hetzelfde dagteken; wie niet wordt geholpen, voert het niet. -/
theorem art3_geleBol (t laatste : Bool) (l : Cm) (n : Nat) :
    let bol : List Dagteken := [⟨.bol, .geel⟩]
    (art3_08_lid3 t false).dag = bol ∧ (art3_10_lid1_2 n n true).dag = bol ∧ (art3_11 n true).dag = bol ∧
      (art3_09_lid3_4 l true laatste).dag = bol ∧
      (art3_08_lid1 t).dag = [] ∧ (art3_10_lid1_2 n n false).dag = [] ∧ (art3_11 n false).dag = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Zwarte en blauwe kegel hebben dezelfde vorm.** Alleen de kleur scheidt een zeiler op de motor (3.08 lid 5) van een schip met gevaarlijke
stoffen (3.14). Hoe goed de kleur te zien is, telt dus: een verbleekt teken voldoet nooit (3.03 en 3.04 lid 2). -/
theorem art3_kegels (s : GevaarlijkeStof) (vuil : Bool) :
    (art3_14 [s]).dag.all (fun d => d.vorm == art3_08_lid5_motorzeilen.vorm && d.kleur != art3_08_lid5_motorzeilen.kleur) = true ∧
      art3_03_lid2_staat vuil true = false := by cases s <;> cases vuil <;> decide

/-- Een klein schip mag kleinere tekens voeren, maar geen vuile: lid 4 wijkt alleen af van de maten van lid 3. -/
@[artikel "3.03", artikel "3.04"]
def art3_03_04_voldoet (v : Vorm) (m : Maten) (kleinEnZichtbaar vervuild verbleekt : Bool) : Bool :=
  art3_03_04_maten v m kleinEnZichtbaar && art3_03_lid2_staat vervuild verbleekt

theorem art3_03_04_kleinMaarSchoon (v : Vorm) (m : Maten) (a b : Bool) :
    art3_03_04_voldoet v m true a b = true ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp [art3_03_04_voldoet, art3_03_04_maten, art3_03_lid2_staat]

/-! ## Flikkerlichten -/

/-- **Geel of blauw is het hele verschil.** Een snel schip en een politieboot tonen allebei een licht dat snel flikkert en rondom schijnt. -/
theorem art3_08_3_27_kleur :
    art3_08_lid4.all (fun l => l.boog == (art3_27_teken true).boog && l.karakter == (art3_27_teken true).karakter) = true ∧
      art3_08_lid4.all (fun l => l.kleur != (art3_27_teken true).kleur) = true := by decide

/-- Alleen handhavers mogen zonder meer flikkeren: wie werkt in het vaarwater (3.28) of redt (3.27), heeft toestemming nodig. -/
theorem art3_27_28_toestemming (bezig : Bool) :
    art3_27_mag (some .handhaving) bezig false = true ∧ art3_27_mag (some .redding) bezig false = false ∧ art3_28_mag bezig false = false := by
  cases bezig <;> decide

/-! ## Kleine schepen, passagiersschepen en veerponten -/

/-- **Bevinding: één wit licht zegt niet of een schip vaart.** Een open motorboot, een roeiboot, een zeilboot onder 7 m en een stilliggend klein schip
voeren 's nachts precies hetzelfde. -/
theorem art3_eenWitLicht (oever : Bool) :
    art3_13_lid2 = art3_13_lid4_6 ∧ art3_13_lid5 .witRondom = art3_13_lid4_6 ∧
      (art3_20 (.klein oever) {} false).nacht = art3_13_lid4_6.nacht ∧ (art3_24 true true).nacht = art3_13_lid4_6.nacht := by
  cases oever <;> decide

/-- Een klein zeilschip met lichten aan boeg en achterschip mist alleen het toplicht van een klein motorschip. -/
theorem art3_13_zeilOfMotor : (art3_13_lid1 .b).nacht = { toplicht with sterkte := .helder } :: (art3_13_lid5 .boegEnHek).nacht := by decide

/-- **Wie met één wit licht mag volstaan, is nooit een snelle motorboot**: 13 km per uur ligt onder de 20 van art. 1.01 onder A.17. -/
theorem art3_13_lid2_nooitSnel (v : Vaartuig) (h : art3_13_lid2_vanToepassing v = true) : art1_01_A17_snelleMotorboot v = false := by
  simp only [art3_13_lid2_vanToepassing, Bool.and_eq_true, decide_eq_true_eq] at h
  have : ¬ kmPerUur 20 < v.maximumSnelheid := fun hc => absurd (Nat.lt_of_lt_of_le hc h.2) (by decide)
  simp [art1_01_A17_snelleMotorboot, this]

/-- **De gele ruit waarschuwt: kort, maar toch een groot schip.** Wie hem voert, mag meer dan 12 passagiers vervoeren en krijgt dus de voorrang
van een groot schip (art. 1.01 onder A.4 onder b). -/
theorem art3_15_groot (v : Vaartuig) (w : Bool) (hs : art1_01_A1_schip v = true) (h : (art3_15 v w).dag ≠ []) :
    art1_01_A3_grootSchip v = true := by
  by_cases hp : art1_01_A6_passagiersschip v = true
  · simp [art1_01_A3_grootSchip, art1_01_A4_kleinSchip, art1_01_A4_uitzondering, hs, hp]
  · simp [art3_15, hp] at h

/-- Voor een veerpont en een vissersschip geldt art. 3.08 niet. Een vrijvarende veerpont voert de boordlichten en het heklicht daarvan toch, via 3.16 lid 3. -/
theorem art3_08_lid6_veerpont (v : Vaartuig) (l : Bool) (h : art1_01_A14_veerpont v = true ∨ art1_01_A13_vissersschip v = true) :
    art3_08_lid6_vanToepassing v l = false ∧ (boordlichten ++ [heklicht]).all (art3_16 true).nacht.contains = true := by
  refine ⟨?_, by decide⟩
  rcases h with h | h <;> simp [art3_08_lid6_vanToepassing, h]

/-- **Een veerpont die niet vaart, dooft alles behalve het witte licht** (3.22 lid 2). Dan is hij niet te onderscheiden van een ankerschuit (3.16 lid 2);
in dienst voert ook een vrijvarende pont het groene licht. -/
theorem art3_22_buitenDienst (b : Bool) :
    art3_22 true false b = art3_16_lid2_ankerschuit ∧ (art3_22 true true b).aantalLichten .groen ≠ 0 ∧ art3_22 false false b = art3_16 false := by
  cases b <;> decide

/-! ## Stilliggen, werken en onmanoeuvreerbaar zijn -/

/-- Een drijvend voorwerp dat vaart, moet beter te zien zijn dan een dat stilligt: heldere lichten (3.19) tegen gewone (3.23). -/
theorem art3_19_23_sterkte (n : Nat) : (art3_19 n).nacht.all (fun l => (art3_23 n {}).nacht.all fun m => m.sterkte.rang < l.sterkte.rang) = true := by
  simp only [art3_19, art3_23, art3_20_lid5_vrijgesteld, List.all_eq_true]
  intro l hl m hm
  simp only [List.mem_replicate] at hl
  simp at hm
  rw [hl.2, hm.2]; decide

/-- Aan de twee lichten van een vrij stilliggend groot schip is te zien waar de boeg is: omgekeerd voldoen dezelfde hoogten niet (3.20 lid 2). -/
theorem art3_20_lid2_boeg (voor achter : Cm) (h : art3_20_lid2_hoogtenInOrde voor achter = true) :
    art3_20_lid2_hoogtenInOrde achter voor = false := by
  simp only [art3_20_lid2_hoogtenInOrde, Bool.and_eq_true, decide_eq_true_eq] at h
  have : ¬ voor + 200 ≤ achter := by unfold Cm at *; omega
  simp [art3_20_lid2_hoogtenInOrde, this]

/-- De laagste hoogten die mogen: 4 m voorop en 2 m achter. Een centimeter lager, voor of achter, en het voldoet niet (3.20 lid 2). -/
theorem art3_20_lid2_laagste :
    art3_20_lid2_hoogtenInOrde 400 200 = true ∧ art3_20_lid2_hoogtenInOrde 399 200 = false ∧ art3_20_lid2_hoogtenInOrde 400 199 = false ∧
      art3_20_lid2_hoogtenInOrde 400 201 = false := by decide

/-- **Elke uitzondering van 3.20 lid 5 is op zichzelf genoeg om de lichten en de bol weg te laten**, en voor een veerpont of een vastgevaren schip geldt het artikel nooit (lid 6). -/
theorem art3_20_lid5_elkGenoeg (s : Art3_20_Soort) (u : Art3_20_Lid5) :
    art3_20 s { aangewezenVaarweg := true } false = {} ∧ art3_20 s { varenOnmogelijkOfVerboden := true } false = {} ∧
      art3_20 s { gemeerdEnVerlicht := true } false = {} ∧ art3_20 s { veiligeLigplaats := true } false = {} ∧
      art3_20 s { toestemmingAangeduideLigplaats := true } false = {} ∧ art3_20 s u true = {} := by
  simp [art3_20, art3_20_lid5_vrijgesteld]

/-- **Het bord met de afstand vervalt zodra het schip blauwe tekens voert** (3.33 lid 3), ook als het stilligt (3.21). -/
theorem art3_33_lid3_blauw (s : GevaarlijkeStof) :
    art3_33_lid3_vanToepassing (decide (0 < (art3_21 [s]).aantalLichten .blauw)) = false ∧
      art3_33_lid3_vanToepassing (decide (0 < (art3_21 []).aantalLichten .blauw)) = true := by cases s <;> decide

/-- **Bevinding: twee rode lichten of twee zwarte bollen betekenen twee dingen.** Een schip dat onmanoeuvreerbaar is (3.18), en de zijde van een werkend
schip waar geen doorvaart is (3.34 lid 2). Het werkende schip toont daarnaast rood, wit, rood in de mast. -/
theorem art3_18_34_zelfdeTeken (klein : Bool) :
    art3_18 klein .vast = (art3_34_lid2_3 .gewoon).nietVrij ∧
      (art3_34_lid1 .gewoon).aantalLichten .wit = 1 ∧ (art3_18 klein .vast).aantalLichten .wit = 0 := by cases klein <;> decide

/-- Wie beschermd wil worden tegen golfslag (3.29), toont wat een werkend schip aan zijn vrije zijde toont (3.25 lid 1 onder c), en mag dat zonder toestemming als
het zwaar beschadigd is of werkt. -/
theorem art3_29_alsWerkend (s : Sterkte) (n t : Bool) : art3_29_lid1 s = (art3_25_lid1_cd s).vrij ∧ art3_29_lid2_mag true n t = true := ⟨rfl, rfl⟩

/-- Drie groene lichten zijn een mijnenopruimer, twee de vrije zijde van een werkend schip. -/
theorem art3_35_groen (s : Sterkte) :
    (art3_35 s).aantalLichten .groen = 3 ∧ (art3_34_lid2_3 s).vrij.aantalLichten .groen = 2 ∧ (art3_25_lid1_ab s).vrij.aantalLichten .groen = 2 := by
  cases s <;> decide

/-- Een drijvend werktuig verlicht elke ankerboei; een ander schip voert maar één extra licht, hoeveel ankers er ook uitstaan. Overdag zijn de boeien gelijk. -/
theorem art3_26_verlichteBoeien (n : Nat) :
    (art3_26_lid4 n).dag = (art3_26_lid1_3 n).dag ∧ (art3_26_lid4 n).nacht.length = n ∧ (art3_26_lid1_3 n).nacht.length = 1 := by
  simp [art3_26_lid4, art3_26_lid1_3]

/-! ## Wanneer tekens moeten en niet mogen -/

/-- Bij slecht zicht moeten de lichten altijd aan; alleen overdag bij goed zicht hoeft het niet (3.01 lid 4). -/
theorem art3_01_lid4_alleenOverdag (t : Tijdstip) (z : Bool) :
    art3_01_lid4_lichtenVereist t z = false ↔ art1_01_C2_overdag t = true ∧ z = false := by
  simp [art3_01_lid4_lichtenVereist, art1_01_C1_snachts]

/-- Wie voor de sluis is vastgevaren, wacht niet: 3.01 lid 6 geldt alleen voor een stilliggend schip. -/
theorem art3_01_lid6_vastgevaren (w : Bool) :
    art3_01_lid6_magVarendeTekensHouden w .vastgevaren = false ∧ art3_01_lid6_magVarendeTekensHouden w .tenAnker = w := by cases w <;> decide

/-- Een ongekeurde lantaarn mag alleen op een stilliggend schip zonder motor, hoe ver hij ook te zien is. -/
theorem art3_02_ongekeurd (u : Bool) (m : Meter) : art3_02_lantaarnToegestaan false u false m = false ∧ art3_02_lantaarnToegestaan false u true 999 = false := by
  cases u <;> simp [art3_02_lantaarnToegestaan]

/-- **Een noodteken zonder nood is een verboden teken.** Het reglement kent het teken wel, maar niet onder die omstandigheden (3.05 lid 1 naast 3.30 lid 1). -/
theorem art3_30_zonderNood (nood hulp : Bool) (t : Noodteken) :
    art3_05_07_overtreding false (!art3_30_lid1_mag nood hulp t) false false false = false ↔ nood = true ∧ hulp = true := by
  cases nood <;> cases hulp <;> simp [art3_05_07_overtreding, art3_30_lid1_mag]

end Wetgeving.Binnenvaartpolitiereglement
