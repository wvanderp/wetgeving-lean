import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H04.MarifoonRadarAis
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht

/-!
# Binnenvaartpolitiereglement, hoofdstuk 6: hoe de vaarregels op elkaar en op de tekens passen

Bron en keuzes: zie `Vaarregels`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Ontmoeten -/

/-- Wie loskomt nadat hij was vastgevaren, is ook een vertrekkend schip (6.01 lid 1 onder e) en heeft de plichten van art. 6.14. -/
theorem art6_01_vertrekkend_iff (voorheen nu : Toestand) : art6_01_vertrekkend voorheen nu = true ↔ voorheen ≠ .varend ∧ nu = .varend := by
  cases voorheen <;> cases nu <;> decide

/-- **Oplopen is precies: alleen het heklicht zien.** De grens van 22°30' achterlijker dan dwars (6.01 lid 1 onder b) is de rand van de boog van het
heklicht (3.01a onder c), dat naar elke zijde de helft van zijn boog bestrijkt. -/
theorem art6_01_oploperZietHeklicht (peiling koers marge : Nat) (twijfel : Bool) (h : peiling ≤ 10800) :
    art6_01_soort peiling koers marge twijfel = .oplopen ↔ 2 * (10800 - peiling) < Boog.hek.minuten := by
  unfold art6_01_soort Boog.minuten
  split
  · simp; omega
  · split <;> simp <;> omega

/-- De regel voor tegengestelde koersen hangt niet af van wie "eerste" heet, ook niet met een snel schip. -/
theorem art6_tegengesteld_symmetrisch (a b : Deelnemer) : art6_tegengesteld b a = (art6_tegengesteld a b).wissel := by
  simp only [art6_tegengesteld, art6_02]
  cases a.snel <;> cases b.snel <;> simp [art6_04_symmetrisch a b, Uitkomst.wissel]

/-- **Nooit moeten beide schepen koers en snelheid behouden** (6.03 lid 5). Dan zou niemand uitwijken. -/
theorem art6_03_lid5_nooitBeide (a b : Deelnemer) (x y : Bool) :
    (art6_03_lid5_moetBehouden (art6_tegengesteld a b == .tweedeVerleent) x &&
      art6_03_lid5_moetBehouden (art6_tegengesteld b a == .tweedeVerleent) y) = false := by
  rw [art6_tegengesteld_symmetrisch a b]
  cases art6_tegengesteld a b <;> cases x <;> cases y <;> rfl

/-- **Slecht zicht maakt de voorrangsregels van 6.04 overbodig.** Houden beide schepen de stuurboordszijde aan, zoals 6.30 lid 2 eist, dan hoeft geen
van beide voorrang te verlenen. -/
theorem art6_30_geenVoorrangNodig (a b : Deelnemer) (snelheid sb verder stil vrij : Bool) (h : art6_30_nageleefd snelheid sb verder stil vrij = true) :
    art6_04 { a with stuurboordzijde := sb } { b with stuurboordzijde := sb } = .geenRegel := by
  simp only [art6_30_nageleefd, Bool.and_eq_true] at h
  simp [art6_04, h.1.2]

/-- **Stuurboord op stuurboord vragen kan niet bij slecht zicht en niet op de Maas of de IJssel** (6.30 lid 2 en 6.04a lid 1). Op die rivieren kiest het
opvarende schip de zijde (6.05). -/
theorem art6_04a_nietOpRivier (groot bestemming vergewist bovenmaats slechtZicht : Bool) (w : Art6_05_Vaarweg)
    (h : (art6_04a_magVerlangen groot bestemming vergewist (art6_05_lid1_gebied w) bovenmaats && art6_30_lid2_6_04aToegestaan slechtZicht) = true) :
    art6_05_lid1_gebied w = false ∧ slechtZicht = false ∧ groot = true := by
  simp only [art6_04a_magVerlangen, art6_30_lid2_6_04aToegestaan, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.2, h.1.1.1.1.1⟩

/-- De grenzen van art. 6.05: kilometerraai 878,6 en 995,5 op de IJssel en 231 op de Maas horen erbij. -/
theorem art6_05_grenzen :
    art6_05_lid1_gebied (.geldersheIJssel 8786) = true ∧ art6_05_lid1_gebied (.geldersheIJssel 8785) = false ∧
      art6_05_lid1_gebied (.geldersheIJssel 9955) = true ∧ art6_05_lid1_gebied (.geldersheIJssel 9956) = false ∧
      art6_05_lid1_gebied (.maas 2310) = true ∧ art6_05_lid1_gebied (.maas 2311) = false := by decide

/-- **Het licht van 6.04a lijkt op dat van een gesleept schip.** Beide zijn wit, helder en rondom; alleen het flikkeren maakt er een vraag van. -/
theorem art6_04a_flikkert (l : Cm) :
    art6_04a_teken.nacht.map (fun x => { x with karakter := .vast }) = [rondom .wit .helder] ∧
      art6_04a_teken.nacht.all (·.karakter == .flikker) = true ∧ rondom .wit .helder ∈ (art3_09_lid3_4 l true false).nacht := by
  refine ⟨by decide, by decide, ?_⟩
  by_cases h : 11000 < l <;> simp [art3_09_lid3_4, h]

/-- Een klein schip heeft bij die vraag altijd een keuze meer: het mag ook gewoon voorrang verlenen (6.04a lid 4). Een groot schip voldoet of zegt dat het
niet kan. -/
theorem art6_04a_antwoorden (groot : Bool) : (∀ a, art6_04a_antwoordToegestaan groot a = true) ↔ groot = false := by
  constructor
  · intro h; simpa [art6_04a_antwoordToegestaan] using h .kleinVerleentVoorrang
  · intro h a; subst h; cases a <;> rfl

/-- **Drie kleine boten aan elkaar blijven een klein schip, en een amfibievoertuig ook, hoe lang zij ook zijn** (6.01 lid 2). Verder beslist art. 1.01 onder A.3. -/
theorem art6_01_lid2_klein (v : Vaartuig) (kleineSchepen amfibie : Bool) :
    (Deelnemer.van v kleineSchepen amfibie).groot = true ↔ art1_01_A3_grootSchip v = true ∧ kleineSchepen = false ∧ amfibie = false := by
  cases kleineSchepen <;> cases amfibie <;> simp [Deelnemer.van]

/-- **Op de Maas en de IJssel telt de richting, niet wie eerst wordt genoemd** (6.05 lid 2). Varen twee grote schepen dezelfde kant op, dan zegt het artikel niets. -/
theorem art6_05_richting :
    let schip (r : Vaarrichting) : RivierDeelnemer := ⟨{ groot := true, aandrijving := .motor }, r⟩
    art6_05 (schip .opvarend) (schip .afvarend) = .eersteVerleent ∧ art6_05 (schip .afvarend) (schip .opvarend) = .tweedeVerleent ∧
      art6_05 (schip .opvarend) (schip .opvarend) = .geenRegel ∧ art6_05 (schip .afvarend) (schip .afvarend) = .geenRegel := by decide

/-! ## Engten en voorbijlopen -/

/-- **Te weinig ruimte maakt een plaats tot engte, en verbiedt voorbijvaren** (6.07 lid 1 en 6.03 lid 1). Een open brug is ook een engte als er wel ruimte is. -/
theorem art6_07_engteEnRuimte (ruimte : Bool) :
    art6_07_lid1_engte (!ruimte) false false false = !art6_03_lid1_toegestaan ruimte ∧ art6_07_lid1_engte false false true false = true := by
  cases ruimte <;> decide

/-- **Bevinding: een klein duwstel mag volgens 6.11 voorbijlopen bij teken A.4, maar volgens 6.07 lid 3 niet.** Teken A.4 maakt de plaats tot een engte, en in een
engte is voorbijlopen zonder uitzondering verboden. -/
theorem art6_07_6_11_botsing (o u l : Bool) :
    art6_11_verboden "A.4" false true = false ∧ art6_07_lid1_engte false true false false = true ∧ art6_07_lid3_4_overtreding true o u l = true :=
  ⟨rfl, rfl, rfl⟩

/-- **Loopt er stroom, dan gaat in een engte de stroom voor de grootte**: een groot schip tegen stroom wacht op een klein schip dat met de stroom mee vaart (6.07 lid 5). Zonder stroom is het
andersom (lid 6). Varen beide voor stroom, dan is er geen tegenligger en geen regel. -/
theorem art6_07_lid5_stroom (a b : Deelnemer) :
    art6_07 true { d := a } { d := b, voorStroom := true } = .eersteVerleent ∧ art6_07 true { d := a, voorStroom := true } { d := b } = .tweedeVerleent ∧
      art6_07 true { d := a, voorStroom := true } { d := b, voorStroom := true } = .geenRegel ∧
      art6_07 false { d := { groot := true, aandrijving := .motor } } { d := { groot := false, aandrijving := .motor }, voorStroom := true } = .tweedeVerleent := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- **Een kano mag een vaarweg met teken A.1a op, een motorboot niet** (6.22 lid 2). Voor een gestremde vaarweg (A.1, lid 1) geldt die uitzondering niet. -/
theorem art6_22_lid2_kano :
    art6_22_overtreding false false true true true false = false ∧ art6_22_overtreding false false true true false false = true ∧
      art6_22_overtreding true true false true true false = true := by decide

/-- Wie volgens 6.08 door mag, overtreedt het stilhoudgebod van 6.22 lid 1 niet; staat er een teken A.1, dan helpt een E.1 ernaast niet. -/
theorem art6_08_6_22 (a1 e1 k : Bool) : (art6_08_mag a1 e1 = true → art6_22_overtreding a1 true false true k false = false) ∧ art6_08_mag true e1 = false := by
  cases a1 <;> cases e1 <;> cases k <;> decide

/-- **Een groot zeilschip hoeft een klein zeilschip niet aan loef voorbij te lopen**, omgekeerd wel (6.10 lid 2). -/
theorem art6_10_loef (oploper opgelopene : Deelnemer) (r : Bool) (h1 : oploper.aandrijving = .zeil) (h2 : opgelopene.aandrijving = .zeil) :
    art6_10_toegestaneZijden oploper opgelopene r true = [.loef] ↔ (opgelopene.groot = true ∨ oploper.groot = false) := by
  cases hg : oploper.groot <;> cases ho : opgelopene.groot <;> cases r <;> simp [art6_10_toegestaneZijden, h1, h2, hg, ho]

/-! ## Tekens van bijlage 7 en wat zij doen (5.01) -/

/-- Moet een schip gevolg geven aan het teken met deze code? -/
def moetVolgen (code : String) : Option Bool := (teken? code).map fun t => art5_01_moetGevolgGeven t.groep.strekking

/-- **Waar hoofdstuk 6 iets verbiedt of voorschrijft, is het teken van bijlage 7 ook een verbod of gebod.** De aanbevelingen D.2 en de inlichting E.8 zijn dat niet:
daar hoeft een schip alleen rekening mee te houden (5.01 lid 1). -/
theorem art6_tekensZijnBindend :
    (["B.1", "B.2", "B.3", "B.4"].all fun c => art6_12_overtreding c false && moetVolgen c == some true) = true ∧
      art6_13_lid6_kerenVerboden "A.8" = true ∧ moetVolgen "A.8" = some true ∧ moetVolgen "E.8" = some false ∧
      art6_24_lid2_overtreding true true = true ∧ moetVolgen "A.10" = some true ∧ moetVolgen "D.2" = some false ∧
      (teken? "D.2").map (fun t => art5_01_rekeningHouden t.groep.strekking) = some true ∧
      (teken? "A.1").map (fun t => !art5_01_moetGevolgGeven t.groep.strekking) = some (art6_16_lid9_10_mag true) := by decide

/-- **De tekens waarvoor de exploitant verantwoordelijk is (1.02 lid 5 onder a), zijn allemaal verboden om te liggen**: ligplaats nemen, ankeren of meren. Een verkeersaanwijzing
gaat boven die tekens (5.02). -/
theorem art1_02_lid5a_verbodstekens :
    art1_02_lid5a_tekens.all (fun c => moetVolgen c == some true) = true ∧ art5_02_voorrang .verkeersteken .verkeersaanwijzing = .verkeersaanwijzing := by decide

/-! ## Keren, vertrekken en kruisen -/

/-- **Medewerking verlangen of voorrang verlenen**: bij keren, vertrekken en havens is het zonder veerpont altijd precies een van de twee. Met een veerpont geldt
art. 6.23. -/
theorem art6_13_eenVanBeide (m : Manoeuvre) (g a : Bool) :
    art6_13_magMedewerkingVerlangen m g a false = !art6_13_moetVoorrangVerlenen m g a false ∧
      art6_13_magMedewerkingVerlangen m g a true = false ∧ art6_13_moetVoorrangVerlenen m g a true = false := by
  cases m <;> cases g <;> cases a <;> decide

/-- **Wie het niet zeker weet, rekent op het ergste.** Ligt het lijwaartse zeilschip over stuurboordsboeg, dan moet het wijken als de ander over bakboordsboeg
zeilt en niet als die dezelfde boeg heeft. Bij twijfel gaat 6.17 lid 5 onder c uit van het eerste. -/
theorem art6_17_lid5c_twijfel (groot v : Bool) :
    let lij : Deelnemer := { groot := groot, aandrijving := .zeil, stuurboordsboeg := true }
    let loef (sb : Bool) : Deelnemer := { groot := groot, aandrijving := .zeil, stuurboordsboeg := sb, loefwaarts := true }
    (art6_17 lij (loef false) v false == .eersteVerleent) = art6_17_lid5c true ∧ (art6_17 lij (loef true) v false == .eersteVerleent) = art6_17_lid5c false := by
  cases groot <;> cases v <;> decide

/-! ## Afstand houden en slepen (6.18–6.22) -/

/-- **Eén blauwe kegel vraagt geen afstand bij het varen, twee of drie wel**: 50 m (6.18 lid 2 naast 3.14). -/
theorem art6_18_lid2_kegels (s : GevaarlijkeStof) :
    art6_18_lid2_overtreding ((art3_14 [s]).aantalLichten .blauw) 49 false = (s != .brandbaar) ∧
      art6_18_lid2_overtreding ((art3_14 [s]).aantalLichten .blauw) 50 false = false := by cases s <;> decide

/-- Art. 6.18 lid 3: te dicht bij een schip met de tekens van art. 3.35, terwijl meer afstand mogelijk was. -/
@[artikel "6.18" 3]
def art6_18_lid3_overtreding (afstand : Meter) (meerAfstandMogelijk : Bool) : Bool := decide (afstand < art6_18_lid3_minimaleAfstand) && meerAfstandMogelijk

/-- Bij een mijnenopruimer gaat het om veel meer afstand dan bij gevaarlijke stoffen, en voorbijlopen is geen uitzondering, maar het geldt alleen "zo mogelijk". -/
theorem art6_18_lid2_lid3 (n : Nat) (a : Meter) (v : Bool) (h : art6_18_lid2_overtreding n a v = true) :
    art6_18_lid3_overtreding a true = true ∧ art6_18_lid3_overtreding a false = false := by
  simp only [art6_18_lid2_overtreding, Bool.and_eq_true, decide_eq_true_eq] at h
  have : a < 1000 := Nat.lt_trans h.1.2 (by decide)
  simp [art6_18_lid3_overtreding, art6_18_lid3_minimaleAfstand, this]

/-- **Zonder eigen voortstuwing mag een schip niet drijven, maar wel met toestemming meeliften** (6.18 lid 6 en 4). -/
theorem art6_18_lid4_lid6 : art6_18_lid6_overtreding true false = true ∧ art6_18_lid4_overtreding true true false = false ∧
    art6_18_lid4_overtreding true false false = true := by decide

/-- Bij het manoeuvreren mag een anker slepen, maar niet binnen 100 m van een kunstwerk of bij teken A.6. -/
theorem art6_18_lid5_manoeuvre (a : Meter) (t : Bool) : art6_18_lid5_overtreding true true a t = false ↔ 100 ≤ a ∧ t = false := by
  simp [art6_18_lid5_overtreding, Nat.not_lt]

/-- Bij het blijf-weg-sein sluit elk schip zijn openingen en licht het de autoriteit in; alleen een stilliggend schip wordt verlaten (6.19 lid 3). -/
theorem art6_19_altijd (g s l v : Bool) :
    Art6_19_Maatregel.openingenSluiten ∈ art6_19_maatregelen g s l v ∧ Art6_19_Maatregel.autoriteitInlichten ∈ art6_19_maatregelen g s l v ∧
      (Art6_19_Maatregel.schipVerlaten ∈ art6_19_maatregelen g s l v ↔ s = true ∧ v = true) := by
  cases g <;> cases s <;> cases l <;> cases v <;> decide

/-- Elke plaats van 6.20 is op zichzelf genoeg om snelheid te minderen; elders alleen als de golfslag schade kan doen. -/
theorem art6_20_elkePlaats (p : Art6_20_Plaats) (h : Bool) : art6_20_snelheidVerminderen [p] false = true ∧ art6_20_snelheidVerminderen [] h = h := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- **Een duwstel dat als één motorschip telt (3.10 lid 4), heeft geen spreekverbinding met de kop nodig.** Beide grenzen liggen op 110 m. -/
theorem art6_21_kleinDuwstel (l b : Cm) (stil : Bool) (h : art3_10_11_lid4_categorie .duwstel l b = .motorschip) : art6_21_nageleefd l true stil false = true := by
  have hl : ¬ 11000 < l := by
    intro hc; have : ¬ l ≤ 11000 := Nat.not_le.2 hc
    simp [art3_10_11_lid4_categorie, this] at h
  simp [art6_21_nageleefd, hl]

/-- De ontheffing van 6.21a lid 4 is er alleen voor de zeeschipbak voorop, niet voor een sleepdienst (lid 2) of andere schepen (lid 3). -/
theorem art6_21a_ontheffing (sleep andere zee : Bool) : art6_21a_overtreding sleep andere zee true = (sleep || andere) := by
  cases sleep <;> cases andere <;> cases zee <;> decide

/-- Een sleep van grote schepen heeft altijd een verbinding nodig; die mag ook over de marifoon lopen, op een kanaal voor verkeer aan boord (6.21c). -/
theorem art6_21c_verbinding (t m : Bool) : art6_21c_nageleefd true t m = (t || m) ∧ art6_21c_nageleefd false t m = true := by cases t <;> cases m <;> decide

/-- **Bevinding: ook aan de vrije zijde van een vastgevaren schip hangt 's nachts een rood licht.** Art. 6.22 lid 3 verbiedt te varen aan de zijde "waar dat des nachts het
rode licht voert". Bij de tekens van 3.25 lid 1 onder c hangt aan de vrije zijde rood boven wit; het verbod kan alleen de zijde met uitsluitend rood bedoelen.
Bij de tekens onder a en b speelt dat niet: daar is de vrije zijde groen. -/
theorem art6_22_lid3_roodAanVrijeZijde (s : Sterkte) :
    (art3_25_lid1_cd s).vrij.aantalLichten .rood = 1 ∧ (art3_25_lid1_cd s).vrij.aantalLichten .wit = 1 ∧
      (art3_25_lid1_cd s).nietVrij.aantalLichten .wit = 0 ∧ (art3_25_lid1_ab s).vrij.aantalLichten .rood = 0 ∧
      art6_22_overtreding false false false true false true = true := by cases s <;> decide

/-! ## Bruggen, stuwen en sluizen -/

/-- **Een brug boven een stuw werkt als een vaste brug**: zonder E.1 mag een schip door de opening als daar D.1a of D.1b hangt en 6.25 het niet verbiedt. -/
theorem art6_27_alsBrug (t : BrugTeken) (z : Bool) :
    art6_27_doorvaartToegestaan false false t z = ((t == .D1a || t == .D1b) && !art6_25_doorvaartVerboden t z) ∧ art6_27_doorvaartToegestaan true true t z = false := by
  cases t <;> cases z <;> decide

/-- Gele lichten helpen alleen waar de lichten ernaast doorvaren verbieden, en alleen een laag schip (6.26 lid 4 onder g en h). -/
theorem art6_26_geelBijRood (s : Seinbeeld) (n : Nat) (laag andere : Bool) (h : art6_26_lid4_gh s n laag andere = true) :
    (art6_26_lid4 s false).doorvaren = false ∧ laag = true ∧ (n = 2 → andere = false) := by
  cases s <;> cases laag <;> cases andere <;> simp_all [art6_26_lid4_gh, art6_26_lid4]

/-- **Bij een brug mag voorbijlopen op aanwijzing, bij een sluis nooit** (6.26 lid 3 onder c naast 6.28 lid 6). -/
theorem art6_26_28_voorbijlopen (m s : Bool) (g : KunstwerkGedrag) (h : g.voorbijgelopen = true) :
    art6_26_28_nageleefd m s false g = false ∧ (art6_26_28_nageleefd m s true g = true → g.aanwijzingVoorbijlopen = true) := by
  simp only [art6_26_28_nageleefd, h]
  cases g.aanwijzingVoorbijlopen <;> simp

/-- Blijven toeteren nadat de brugwachter het heeft gehoord, is misbruik van de hoorn (6.26 lid 6 naast 4.03 lid 1). -/
theorem art6_26_lid6_misbruik (gehoord : Bool) : art4_03_gebruikToegestaan true (art6_26_lid6_herhalenToegestaan gehoord) false false = !gehoord := by
  cases gehoord <;> decide

/-- **De volgorde voor de sluis is altijd beslist, nooit tegenstrijdig**: gaat a voor b, dan gaat b niet voor a. Met voorschutting gaat zelfs een klein schip dat
het laatst kwam voor. -/
theorem art6_28_lid5_volgorde (a b : Wachtend) (h : art6_28_lid5_eerder a b = true) :
    art6_28_lid5_eerder b a = false ∧ art6_28_lid5_eerder ⟨9, false, true⟩ ⟨1, true, false⟩ = true := by
  obtain ⟨t, g, v⟩ := a; obtain ⟨t', g', v'⟩ := b
  refine ⟨?_, by decide⟩
  cases g <;> cases v <;> cases g' <;> cases v' <;> simp_all [art6_28_lid5_eerder] <;> omega

/-- **Met het certificaat van goedkeuring mag een schip bij een sluis de blauwe kegel tonen en dan naast een schip met één kegel liggen** (3.14 lid 7 en 6.28 lid 12 onder b). Zonder dat
certificaat blijft het 10 m. -/
theorem art3_14_lid7_schutten (certificaat eisen : Bool) :
    art6_28_minAfstand .inSluis false { blauw := 0, certificaatLid7 := art3_14_lid7_mag certificaat eisen true } { blauw := 1 } =
      if certificaat && eisen then 0 else 10 := by cases certificaat <;> cases eisen <;> decide

/-- **In een sluis moet elk anker omhoog, ook een anker dat in gebruik is** (6.28 lid 7). Elders geldt dat alleen voor een ongebruikt anker (1.12 lid 2). -/
theorem art6_28_lid7_anker (klip stok : Bool) (s : Art6_28_InSluis) (h : s.ankersVoorgehaald = false) :
    art1_12_lid2_nageleefd true false klip stok = true ∧ art6_28_lid7_9_nageleefd s = false := by
  simp [art1_12_lid2_nageleefd, art6_28_lid7_9_nageleefd, h]

/-- Eén rood en één groen licht betekenen bij het uitvaren van een sluis hetzelfde als bij het invaren (6.28a lid 1 en 2). -/
theorem art6_28a_inEnUit :
    (art6_28a_lid1 .eenGroen).map (·.doorvaren) = some (art6_28a_lid2_uitvarenToegestaan true) ∧
      (art6_28a_lid1 .eenRood).map (·.doorvaren) = some (art6_28a_lid2_uitvarenToegestaan false) := by decide

/-! ## Slecht zicht -/

/-- **Zonder radarkwalificatie houdt het in de mist op de grote vaarwegen op.** Daar moet een schip op radar varen (6.29 lid 3), en dat mag niet zonder iemand met een
patent of vergunning (6.32 lid 1). Het moet dus gaan stilliggen. -/
theorem art6_29_zonderPatent (bewijs t1 t2 e : Bool) :
    art6_29_lid3_moetOpRadar true true false = true ∧ art6_32_lid1_bemanning none bewijs t1 t2 e false = false := by
  simp [art6_29_lid3_moetOpRadar, art6_32_lid1_bemanning]

/-- **Aan het geluid is niet te horen of een schip radar heeft.** Zonder marifooncontact geeft het hetzelfde sein als een schip zonder radar, met of zonder
veerpont. Een stilliggend schip klinkt wel anders. -/
theorem art6_mistseinen (zeegaand : Bool) :
    (art6_32_lid5_sein false).patroon = Geluidssein.zonderRadarVarend.patroon ∧ (art6_32_lid5_sein true).patroon = Geluidssein.zonderRadarVeerpont.patroon ∧
      (art6_31_toegestaneSeinen zeegaand).all (fun s => s.patroon != Geluidssein.zonderRadarVarend.patroon) = true := by cases zeegaand <;> decide

/-- Een veerpont geeft in de mist wel het sein, maar heeft geen uitkijk nodig; een klein schip hoeft geen van beide, al mag het het mistsein geven (6.33 lid 1 en 3,
en 4.02 lid 2). -/
theorem art6_33_veerpontEnKlein (v : Bool) :
    art6_33_lid1_mistseinVerplicht false = true ∧ art6_33_lid1_uitkijkVereist false true v = false ∧
      art6_33_lid1_mistseinVerplicht true = false ∧ art6_33_lid1_uitkijkVereist true false v = false ∧ art4_02_kleinMag .zonderRadarVarend = true := by
  cases v <;> decide

/-- Een klein of snel schip zegt over de marifoon ook naar welke zijde het uitwijkt; een groot schip laat dat open (6.32 lid 3 en 4). -/
theorem art6_32_uitwijkzijde (k : Bool) : Positiemelding.uitwijkzijde ∈ art6_32_melding k ↔ k = true := by cases k <;> decide

/-- Een schip op een gevaarlijke plaats meldt zich alleen als er een ander nadert, en in een haven nooit (6.31 lid 1). -/
theorem art6_31_wanneer (g h n v : Bool) (hp : art6_31_plicht g h n v = true) : h = false ∧ n = true ∧ g = true := by
  cases g <;> cases h <;> cases n <;> cases v <;> simp_all [art6_31_plicht]

/-! ## Marifoon en AIS -/

/-- **Uitluisteren is meer dan luisteren.** Wie oproepen niet beantwoordt, luistert volgens 1.01 onder D.12 niet uit, en een varend groot schip overtreedt dan 4.05 lid 4. -/
theorem art4_05_uitluisteren (f : Art4_05_Feiten) (u : Uitluisteren) (h : u.oproepenBeantwoorden = false) (hv : f.varend = true) (hg : f.groot = true)
    (hs : f.ookSchipperVanSamenstel = true) (ho : f.ontheffingLid7 = false) :
    art4_05_lid4_nageleefd { f with uitluisterenSchipSchip := art1_01_D12_uitluisteren u } = false := by
  simp [art4_05_lid4_nageleefd, art1_01_D12_uitluisteren, h, hv, hg, hs, ho]

/-- **Een klein schip hoeft geen marifoon, tenzij het AIS aanzet** (4.05 lid 3 naast 4.07 lid 7). -/
theorem art4_07_lid7_marifoon (f : Art4_05_Feiten) (h : f.groot = false) :
    art4_05_lid3_nageleefd f = true ∧ art4_07_lid7_nageleefd true false = false ∧ art4_07_lid7_nageleefd false false = true := by
  simp [art4_05_lid3_nageleefd, h, art4_07_lid7_nageleefd]

/-- Roepen in plaats van een hoorn kan alleen op een klein schip zonder motor (4.01 lid 1); een sein mag in een samenstel alleen komen van het schip met de schipper (lid 3). -/
theorem art4_01_roepen (v : Vaartuig) :
    (art4_01_lid1_middelToegestaan v .mond = true ↔ art1_01_A3_grootSchip v = false ∧ art1_01_A2_motorschip v = false) ∧ art4_01_lid3_magSeinen true false = false := by
  unfold art4_01_lid1_middelToegestaan
  cases art1_01_A3_grootSchip v <;> cases art1_01_A2_motorschip v <;> decide

/-- Wat een klein schip moet laten horen, mag het ook (4.02 lid 2 naast lid 3), en klokslagen gaan nooit met een geel licht samen (4.01 lid 2). -/
theorem art4_02_moetDusMag (s : Geluidssein) (v : Vaartuig) (h : art4_02_lid2_kleinMoet s = true) :
    art4_02_kleinMag s = true ∧ art4_01_lid2_geelLichtVereist v Geluidssein.stilliggendGevaarlijk.patroon = false := by
  refine ⟨?_, by simp [art4_01_lid2_geelLichtVereist, Geluidssein.patroon]⟩
  revert h; cases s <;> decide

end Wetgeving.Binnenvaartpolitiereglement
