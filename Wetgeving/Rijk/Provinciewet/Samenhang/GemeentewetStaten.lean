import Wetgeving.Rijk.Gemeentewet.H03.College
import Wetgeving.Rijk.Gemeentewet.Samenhang.Rechtsvordering
import Wetgeving.Rijk.Provinciewet.H02.DigitaalVergaderen
import Wetgeving.Rijk.Provinciewet.H03.Vergadering

/-!
# Provinciale staten en de gemeenteraad: waar de twee wetten gelijk zijn (hoofdstuk II en III)

Titel II van de Provinciewet volgt de Gemeentewet bijna woord voor woord. Hier staat per regel het bewijs dat beide wetten hetzelfde zeggen, of precies waar zij verschillen. Wie in een van beide een
termijn, breuk of voorwaarde verkeerd overneemt, laat zo'n bewijs mislukken.
-/

namespace Wetgeving.Provinciewet

/-! ## De organen naast elkaar -/

/-- Welk orgaan van de gemeente met dit orgaan van de provincie overeenkomt. -/
def Orgaan.alsGemeente : Orgaan → Gemeentewet.Orgaan
  | .staten => .raad
  | .gedeputeerdeStaten => .college
  | .commissaris => .burgemeester

/-- Elk orgaan heeft precies één tegenhanger, in dezelfde volgorde. -/
theorem art6_alsGemeentewet : art6_organen.map (·.alsGemeente) = Gemeentewet.art6_organen ∧ ∀ a b : Orgaan, a.alsGemeente = b.alsGemeente → a = b := by
  refine ⟨rfl, fun a b => by cases a <;> cases b <;> decide⟩

/-! ## Begrippen en leden (art. 1–15) -/

/-- Art. 1: dezelfde cijfers, dezelfde peildag en dezelfde kans op een later cijfer. -/
theorem art1_alsGemeentewet (i : Gemeentewet.Inwonertal) (d : Datum) (n : Nat) (v g : Bool) (l : Option Nat) : art1_lid1_telt i = Gemeentewet.art1_lid1_telt i ∧
    art1_lid2_peildatum d = Gemeentewet.art1_lid2_peildatum d ∧ art1_lid2_latere d = Gemeentewet.art1_lid2_latere d ∧
    art1_lid2_inwonertal n v g l = Gemeentewet.art1_lid2_inwonertal n v g l := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 2 en 3: de provincie van iemand is die van de gemeente waar hij volgens de Gemeentewet wordt geacht te wonen. -/
theorem art3_alsGemeentewet {G P : Type} [DecidableEq G] [DecidableEq P] (provincieVan : G → P) (i : Option (WetBasisregistratiePersonen.Persoonslijststatus × G)) (g : G)
    (h : Gemeentewet.art2_ingezetene (Gemeentewet.art3_woonplaats i none) g = true) : art2_ingezetene (art3_woonplaats provincieVan i none) (provincieVan g) = true := by
  cases i with
  | none => simp [Gemeentewet.art2_ingezetene, Gemeentewet.art3_woonplaats] at h
  | some x =>
    obtain ⟨s, k⟩ := x
    simp only [Gemeentewet.art2_ingezetene, Gemeentewet.art3_woonplaats, Option.bind_some, beq_iff_eq] at h
    simp only [art2_ingezetene, art3_woonplaats, Option.bind_some, beq_iff_eq]
    split at h <;> simp_all

/-- **De kleinste provincie heeft evenveel volksvertegenwoordigers als een stad met 200.000 inwoners**, en de grootste tien meer dan de grootste gemeenteraad. De staten krimpen nooit onder de 39. -/
theorem art8_naastGemeentewet (n : Nat) : art8_lid1_statenleden 1 = Gemeentewet.art8_lid1_raadsleden 200000 ∧ 39 ≤ art8_lid1_statenleden n ∧ art8_lid1_statenleden n ≤ 55 ∧
    Gemeentewet.art8_lid1_raadsleden n ≤ 45 := by
  have h1 := art8_lid1_uitkomst n
  have h2 := Gemeentewet.art8_lid1_uitkomst n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  exact ⟨by decide, by omega, by omega, by omega⟩

/-- **Wie statenlid kan zijn, kan ook raadslid zijn in zijn gemeente; omgekeerd niet.** Alleen de Gemeentewet laat niet-Nederlanders toe. -/
theorem art10_strengerDanRaad {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (provincie : G → Bool) (d : Datum) (h : art10_vereisten p provincie d = true) :
    (∃ g, provincie g = true ∧ Gemeentewet.art10_vereisten p g d = true) ∧ ∀ q : Kieswet.Persoon G, q.nederlander = false → art10_vereisten q provincie d = false := by
  refine ⟨?_, fun q hq => by simp [art10_vereisten, hq]⟩
  simp only [art10_vereisten, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold Kieswet.Persoon.woontIn at h2
  split at h2
  · rename_i g hw
    exact ⟨g, h2, by simp [Gemeentewet.art10_vereisten, Gemeentewet.art10_lid2_voldaan, Gemeentewet.art10_lid3_uitgezonderd, Kieswet.Persoon.woontIn, hw, h1, h3, h4]⟩
  · exact absurd h2 (by decide)

/-- Art. 11 en 12 doen wat art. 12 en 11 Gemeentewet doen: de nummers zijn omgewisseld. -/
theorem art11_12_alsGemeentewet (a b c : Bool) : functiesOpenbaar a b c = Gemeentewet.art12_voldaan a b c ∧
    art12_benoembaar a b = Gemeentewet.art11_benoembaar a b := ⟨rfl, rfl⟩

/-- **Zelf vrijgesteld worden van het verbod op zaken doen gaat voor een statenlid via de minister, voor een raadslid via gedeputeerde staten.** De verboden zelf zijn gelijk. -/
theorem art15_alsGemeentewet (h : Gemeentewet.Art15_Handeling) (o : Bool) (p : Art15_Persoon) : art15_verboden h o = Gemeentewet.art15_verboden h o ∧ p.ontheffer = .onzeMinister ∧
    (Gemeentewet.Art15_Persoon.ambt .raadslid).ontheffer = .gedeputeerdeStaten := by
  refine ⟨?_, rfl, rfl⟩
  have hg : ∀ x : Gemeentewet.Art15_Overeenkomst, art15_genoemd x = x.genoemd := fun x => by cases x <;> rfl
  cases h <;> simp [art15_verboden, Gemeentewet.art15_verboden, hg]

/-- Dit provinciale ambt naast dat van de gemeente. -/
def Ambt.alsGemeente : Ambt → Gemeentewet.Ambt
  | .statenlid => .raadslid
  | .gedeputeerde => .wethouder
  | .commissaris => .burgemeester
  | .rekenkamerlid => .rekenkamerlid

/-- Gedragscodes en de eed: voor dezelfde ambten een code, en alleen commissaris en burgemeester leggen de eed niet bij de voorzitter af. -/
theorem ambten_alsGemeentewet (a : Ambt) (r : Bool) (e : Option Gemeentewet.Eed) : a.gedragscodeDoorStaten = a.alsGemeente.gedragscodeDoorRaad ∧
    ((Eedplichtige.ambt a).magBij r .voorzitterVanDeStaten = (a.alsGemeente.eedAfnemer == .voorzitterVanDeRaad)) ∧
    (Eedplichtige.ambt a).magUitoefenen (e.any (·.geldig)) = a.alsGemeente.magUitoefenen e := by cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- **Politie, provincie en rekenkamer: waar de lijsten van onverenigbare betrekkingen verschillen.** Een gedeputeerde of commissaris mag geen raadslid, wethouder of burgemeester zijn; een wethouder of burgemeester mag
volgens zijn eigen lijst wel statenlid zijn. En de Provinciewet noemt de secretaris en griffier van de provincie niet apart: zij zijn ambtenaar. -/
theorem onverenigbaar_naastGemeentewet : onverenigbaar .gedeputeerde .raadslid = true ∧ onverenigbaar .commissaris (.burgemeester false) = true ∧
    Gemeentewet.onverenigbaar .wethouder .lidProvincialeStaten = false ∧ Gemeentewet.onverenigbaar .burgemeester .lidProvincialeStaten = false ∧ Gemeentewet.onverenigbaar .wethouder .gedeputeerde = true ∧
    onverenigbaar .statenlid .ambtenaarToezicht = false ∧ Gemeentewet.onverenigbaar .raadslid .ambtenaarToezichtGemeente = false ∧
    onverenigbaar .gedeputeerde .ambtenaarToezicht = true ∧ Gemeentewet.onverenigbaar .wethouder .ambtenaarToezichtGemeente = true := by decide

/-- **De Gemeentewet en de Provinciewet spreken elkaar niet tegen over gedeputeerden**: wie gedeputeerde is, kan volgens beide wetten geen raadslid, wethouder of burgemeester zijn. -/
theorem gedeputeerde_beideWetten : [Betrekking.raadslid, .wethouder true, .burgemeester true].all (onverenigbaar .gedeputeerde ·) = true ∧
    [Gemeentewet.Ambt.raadslid, .wethouder, .burgemeester].all (Gemeentewet.onverenigbaar · .gedeputeerde) = true := by decide

/-- Art. 13 lid 2 en 35c lid 2: dezelfde twee tijdvakken als voor raadslid en wethouder. -/
theorem magBeide_alsGemeentewet (z : Bool) (s : Gemeentewet.Samenloop) : magBeide z s = Gemeentewet.art13_lid2_magBeide z s := by cases s <;> rfl

/-- Art. X 6 Kieswet: tijdvak b duurt precies zolang het ontslagen statenlid, of raadslid, volgens de Kieswet nog lid is. -/
theorem magBeide_kieswet (g n : Bool) : magBeide true (.benoemdTotWethouder g n) = Kieswet.art_X6_blijftNogLid .provincialeStaten false g n ∧
    Gemeentewet.art13_lid2_magBeide true (.benoemdTotWethouder g n) = Kieswet.art_X6_blijftNogLid .gemeenteraad false g n := by
  simp [magBeide, Gemeentewet.art13_lid2_magBeide, Kieswet.art_X6_blijftNogLid]

vereist Kieswet art "X 6" voor magBeide omdat "wie ontslag neemt, blijft lid tot zijn opvolger is goedgekeurd"

/-! ## De vergadering (art. 17–33) -/

/-- Art. 17–21: bijeenroepen, openen en het quorum gaan precies als in de raad. -/
theorem art17_20_alsGemeentewet (n z a b : Nat) (x : Gemeentewet.Art17_Aanleiding) (o : Gemeentewet.Oproeping) (t e v : Bool) (d : Dag) : art17_vergadert n x = Gemeentewet.art17_vergadert n x ∧
    art18_eersteVergadering d = Gemeentewet.art18_eersteVergadering d ∧ art19_inOrde o = o.inOrde ∧ art20_quorum z a = Gemeentewet.art20_quorum z a ∧
    art20_lid2_nieuweVergadering a b v = Gemeentewet.art20_lid2_nieuweVergadering a b v ∧ art20_magBehandelen t e z a = Gemeentewet.art20_magBehandelen t e z a := by
  refine ⟨by cases x <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 9, 16 en 21: voorzitter, reglement en spreekrecht liggen bij dezelfde organen. -/
theorem art9_16_21_alsGemeentewet (o : Orgaan) : art9_voorzitter.alsGemeente = Gemeentewet.art9_voorzitter ∧ art16_vaststeller.alsGemeente = Gemeentewet.art16_vaststeller ∧
    art21_magBeraadslagen o = Gemeentewet.art21_magBeraadslagen o.alsGemeente := by cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- Art. 7 en 27: een opdracht van de partij bindt een statenlid zo min als een raadslid. -/
theorem art27_alsGemeentewet {S : Type} (eigen opdracht : S) : art27_stem eigen (some opdracht) = eigen ∧ art27_stem eigen (some opdracht) = Gemeentewet.art27_stem eigen (some opdracht) := ⟨rfl, rfl⟩

/-- Art. 22 en 57: dezelfde bescherming, met hetzelfde gat voor het getuigenis over het beraad van het college. -/
theorem onschendbaar_alsGemeentewet (n : Bool) (p : Gemeentewet.Uitlatingsplaats) (a : Gemeentewet.Aanspraak) : onschendbaar n p a = Gemeentewet.onschendbaar n p a := by
  cases n <;> cases p <;> cases a <;> rfl

/-- **Een gedeputeerde moet voor de burgerlijke rechter getuigen over wat hij in gedeputeerde staten zei, niet over wat hij in provinciale staten zei** (art. 165 Rv). -/
theorem art22_getuigen (g : WetboekVanBurgerlijkeRechtsvordering.Getuige) : (g.moetVerklaren && !onschendbaar true .raad .getuigenis) = false ∧
    (g.moetVerklaren && !onschendbaar true .college .getuigenis) = g.moetVerklaren ∧ onschendbaar true .college .strafvervolging = true := by simp [onschendbaar]

/-- **In provinciale staten gaan de deuren twee keer zo makkelijk dicht als in de raad**: elk verzoek dat in de raad genoeg is, is dat hier ook, en wie hier precies een tiende heeft, heeft in de raad te weinig. De rest van
art. 23 is gelijk. -/
theorem art23_makkelijkerDanRaad (n v : Nat) (z d b o : Bool) : (Gemeentewet.art23_lid2_deurenDicht n v z = true → art23_lid2_deurenDicht n v z = true) ∧
    (n = 10 * v → 0 < v → art23_lid2_deurenDicht n v false = true ∧ Gemeentewet.art23_lid2_deurenDicht n v false = false) ∧ art23_besloten d b = Gemeentewet.art23_besloten d b ∧
    art23_lid4_geheimhouding b o = Gemeentewet.art23_lid4_geheimhouding b o ∧ art23_lid5_verslagOpenbaar b o = Gemeentewet.art23_lid5_verslagOpenbaar b o ∧
    besluitenlijstOpenbaar b o = Gemeentewet.besluitenlijstOpenbaar b o := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [Gemeentewet.art23_lid2_deurenDicht, art23_lid2_deurenDicht, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro (⟨h1, h2⟩ | h)
    · exact .inl ⟨by omega, h2⟩
    · exact .inr h
  · intro h hv
    simp only [Gemeentewet.art23_lid2_deurenDicht, art23_lid2_deurenDicht, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- Art. 24 en 26: dezelfde onderwerpen blijven openbaar, en dezelfde maximale uitsluiting. -/
theorem art24_26_alsGemeentewet (x : Gemeentewet.Art24_Onderwerp) (a b c d e : Bool) (v : Dag) (m : Nat) : art24_magBesloten x = Gemeentewet.art24_magBesloten x ∧
    art26_toehoorderGeweerdTot a b v m = Gemeentewet.art26_toehoorderGeweerdTot a b v m ∧ art26_lid3_lidGeweerd a b c d e m = Gemeentewet.art26_lid3_lidGeweerd a b c d e m := by
  refine ⟨by cases x <;> rfl, rfl, rfl⟩

/-- Art. 28: dezelfde redenen om niet mee te stemmen. -/
theorem art28_alsGemeentewet (b : Gemeentewet.Art28_Band) (m : Awb.Art2_4_Medewerker) : art28_moetOnthouden b = b.moetOnthouden ∧ art28_lid2_magMeestemmen b m = Gemeentewet.art28_lid2_magMeestemmen b m := by
  obtain ⟨a, c, d, e, f⟩ := b
  cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> exact ⟨rfl, rfl⟩

/-- Art. 29–32: elke stemming heeft in provinciale staten dezelfde uitkomst als in een raad met evenveel leden. -/
theorem art29_32_alsGemeentewet (s : Gemeentewet.Stemming) (o : Bool) (u : Option Gemeentewet.Art29_Uitzondering) (a b c : Bool) : art29_geldig s u = Gemeentewet.art29_geldig s u ∧
    art30_meerderheid s = Gemeentewet.art30_meerderheid s ∧ art32_lid6_voltallig s = Gemeentewet.art32_lid6_voltallig s ∧ art32_uitkomst s o u = Gemeentewet.art32_uitkomst s o u ∧
    art32_lid3_uitkomst none = Gemeentewet.art32_lid3_uitkomst none ∧ art32_lid3_uitkomst (some s) = Gemeentewet.art32_lid3_uitkomst (some s) ∧
    art32_moetStemmen a b c = Gemeentewet.art32_moetStemmen a b c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 31: geheim, dan herstemming, dan het lot. -/
theorem art31_alsGemeentewet (a b : Bool) : art31_lid1_geheim a = Gemeentewet.art31_lid1_geheim a ∧ art31_vervolg a b = Gemeentewet.art31_vervolg a b := by cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- Art. 32a en 33: ondertekening en ondersteuning. -/
theorem art32a_33_alsGemeentewet (r : Gemeentewet.Raadsondertekening) (v : Gemeentewet.Hulpvrager) (h : Gemeentewet.Hulp) (a b c d : Bool) : art32a_geldig r = r.geldig ∧
    art33_recht v h = Gemeentewet.art33_recht v h ∧ art33_lid3_verordeningVolledig a b c d = Gemeentewet.art33_lid3_verordeningVolledig a b c d := by
  refine ⟨by cases r <;> rfl, by cases v <;> cases h <;> rfl, rfl⟩

/-- Een digitale vergadering van provinciale staten, als die van een raad. -/
def DigitaleVergadering.alsRaad (v : DigitaleVergadering) : Gemeentewet.ElektronischeVergadering :=
  ⟨v.fysiekVerhinderd, v.nietUitTeStellen, v.aangekondigd, v.aanvang, v.teVolgen, v.onderwerpen.map fun
    | .commissarisbenoeming => .burgemeestersbenoeming
    | .eedOfBelofte => .eedOfBelofte
    | .eersteVergadering => .eersteVergadering
    | .ander => .ander⟩

/-- **Provinciale staten en de raad kunnen vanaf dezelfde dag, onder dezelfde eisen, digitaal vergaderen**: 1 januari 2027. -/
theorem art19a_alsGemeentewet (v : DigitaleVergadering) : some art19a_inwerking = Gemeentewet.art19a_inwerking ∧ v.voldoet = v.alsRaad.voldoet ∧
    v.toegestaan ⟨2026, 12, 31⟩ = v.alsRaad.toegestaan ⟨2026, 12, 31⟩ ∧ v.toegestaan ⟨2027, 1, 1⟩ = v.alsRaad.toegestaan ⟨2027, 1, 1⟩ := by
  have h : v.voldoet = v.alsRaad.voldoet := by
    simp only [DigitaleVergadering.voldoet, Gemeentewet.ElektronischeVergadering.voldoet, DigitaleVergadering.alsRaad, List.all_map]
    congr 2
    funext o; cases o <;> rfl
  refine ⟨rfl, h, ?_, ?_⟩
  · rw [(art19a_vanaf2027 v).1, (Gemeentewet.art19a_vanaf2027 _).2]
  · rw [(art19a_vanaf2027 v).2, (Gemeentewet.art19a_vanaf2027 _).1, h]

/-! ## Gedeputeerden en wethouders (art. 34–50) -/

/-- Art. 34: het college van de provincie heeft dezelfde bouw: de voorzitter hoort erbij. -/
theorem art34_alsGemeentewet {P : Type} (c : P) (l : List P) : (College.mk c l).leden = (Gemeentewet.Art34_College.mk c l).leden ∧ (College.mk c l).voorzitter = (Gemeentewet.Art34_College.mk c l).voorzitter := ⟨rfl, rfl⟩

/-- **Een kleine gemeente kan met twee wethouders toe, een provincie heeft minstens drie gedeputeerden nodig**, en hoogstens zeven, ook als er 55 statenleden zijn; een raad van 45 leden kan negen wethouders benoemen. -/
theorem art35a_naastGemeentewet (inwoners : Nat) : art35a_aantalToegestaan 2 false = false ∧ Gemeentewet.art36_aantalToegestaan 9 2 false = true ∧ art35a_aantalToegestaan 8 false = false ∧
    Gemeentewet.art36_aantalToegestaan 45 9 false = true ∧ 7 ≤ Gemeentewet.art36_maximum (art8_lid1_statenleden inwoners) false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h := (art8_naastGemeentewet inwoners).2.1
  simp only [Gemeentewet.art36_maximum, Gemeentewet.art36_lid5_afgerond, Bool.false_eq_true, ite_false]
  omega

/-- Zeven of negen gedeputeerden: precies wat de regel van art. 36 Gemeentewet bij 37 raadsleden geeft. Ook de grens op de gezamenlijke tijd is dan gelijk. -/
theorem art35a_alsRaadVan37 (n : Nat) : Gemeentewet.art36_maximum 37 false = 7 ∧ Gemeentewet.art36_maximum 37 true = 9 ∧
    art35a_normToegestaan (List.replicate 9 n) = (decide (n ≠ 100) && Gemeentewet.art36_lid3_normToegestaan 37 (List.replicate 9 n)) := by
  refine ⟨by decide, by decide, ?_⟩
  by_cases h : n = 100
  · subst h; decide
  · have hs : (List.replicate 9 n).sum = 9 * n := by simp [List.replicate, List.sum_cons]; omega
    have hb : (n != 100) = true := by simp [h]
    simp only [art35a_normToegestaan, Gemeentewet.art36_lid3_normToegestaan, hs, List.length_replicate]
    have h1 : Gemeentewet.art36_aantalToegestaan 37 9 true = true := by decide
    have h2 : art35a_aantalToegestaan 9 true = true := by decide
    have h3 : Gemeentewet.art36_maximum 37 false = 7 := by decide
    simp [hb, h1, h2, h3, h]

/-- Art. 35, 36 en 52: benoeming door de volksvertegenwoordiging, in nieuwe samenstelling, en een eigen reglement. -/
theorem art35_36_alsGemeentewet (o : Orgaan) (a b c : Bool) : (art35_lid1_geldig o true = true ↔ o.alsGemeente = Gemeentewet.art35_lid1_benoemer) ∧ art35_lid2_voldaan a b c = Gemeentewet.art35_lid2_voldaan a b c ∧
    art36_magBenoemen a b = Gemeentewet.art37_magBenoemen a b ∧ art52_reglementGeldt o = Gemeentewet.art52_reglementGeldt o.alsGemeente := by cases o <;> exact ⟨by decide, rfl, rfl, rfl⟩

/-- Art. 35b: dezelfde ontheffing van de woonplaatseis. Een Nederlander moet verder aan hetzelfde voldoen als een wethouder. -/
theorem art35b_alsGemeentewet {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (d : Datum) (v : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (o : Option Gemeentewet.Woonontheffing) (e : Bool)
    (h : p.nederlander = true) : (∀ x n, art35b_lid3_ontheffingGeldt x n = Gemeentewet.Woonontheffing.geldt x n) ∧ art35b_vereisten p (· == g) d v o e = Gemeentewet.art36a_vereisten p g d v o e := by
  refine ⟨fun _ _ => rfl, ?_⟩
  simp only [art35b_vereisten, Gemeentewet.art36a_vereisten, Gemeentewet.art10_lid2_voldaan, Gemeentewet.art10_lid3_uitgezonderd, h, Bool.true_or, Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_and, Bool.not_false]
  rfl

/-- Art. 37–42: van verkiezing tot nieuw college, en ontslag, met dezelfde termijnen. -/
theorem art37_42_alsGemeentewet (n i : Nat) (l : List Dag) (d e : Dag) (a b c : Bool) (x : Option (Dag × Bool)) (o : Option Dag) : helftBereikt n i = Gemeentewet.helftBereikt n i ∧
    art41_lid1_wisseldag n l = Gemeentewet.art42_lid1_wisseldag n l ∧ art37_ingang d e = Gemeentewet.art38_ingang d e ∧ nieuweBenoemingNodig a b c = Gemeentewet.nieuweBenoemingNodig a b c ∧
    art39_uiterlijk d = Gemeentewet.art40_uiterlijk d ∧ art39_aangenomen d x = Gemeentewet.art40_aangenomen d x ∧ art41_lid2_commissarisVervangt n i = Gemeentewet.art42_lid2_burgemeesterVervangt n i ∧
    art42_ingang d a o = Gemeentewet.art43_ingang d a o := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases a <;> cases o <;> simp [art42_ingang, Gemeentewet.art43_ingang]

/-- Art. 40b en 43–43j: nevenfuncties en bezoldiging. -/
theorem art40b_43_alsGemeentewet (n : Gemeentewet.Nevenfunctie) (t : Bool) (i : Gemeentewet.Inkomst) (b : Gemeentewet.Bezoldiging) (k : Gemeentewet.Korting) (s h j : Nat) (l : List Nat) (x y z : Bool) :
    art40b_inOrde n t = n.wethouderInOrde t ∧ inkomstenUiterlijk j = Gemeentewet.inkomstenUiterlijk j ∧ inkomstenUitNevenfunctie s h = Gemeentewet.inkomstenUitNevenfunctie s h ∧ bestemming t i = i.bestemming t ∧
    voorBeslag b = b.voorBeslag ∧ verrekenbaar b s h = b.verrekenbaar s h ∧ korting b k s = b.korting k s ∧ art43f_deel s l j = Gemeentewet.art44f_deel s l j ∧ overdraagbaar b s = b.overdraagbaar s ∧
    betalingAanGemachtigdeBevrijdt x y z = Gemeentewet.betalingAanGemachtigdeBevrijdt x y z ∧ rechtspositieregels = Gemeentewet.rechtspositieregels := by
  refine ⟨rfl, rfl, rfl, by cases i <;> rfl, rfl, rfl, ?_, rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl, rfl⟩
  obtain ⟨a, c, d, e⟩ := k
  cases a <;> cases c <;> cases d <;> cases e <;> rfl

/-- Art. 44–44b: verlof met dezelfde grenzen; de zwangerschapsgrens is ook die van art. X 10 Kieswet voor statenleden. -/
theorem art44_alsGemeentewet (v : Gemeentewet.Verlofverzoek) (b : Bool) (n i e : Nat) (x y : Bool) : art44_toewijzen v b n = v.toewijzen b n ∧ art44_lid4_einde i = Gemeentewet.art45_lid4_einde i ∧
    art44a_uiterlijk i = Gemeentewet.art45a_uiterlijk i ∧ art44a_lid2_inOrde x y = Gemeentewet.art45a_lid2_beslissingInOrde x y ∧
    art44_toewijzen (.zwangerschap i e) true n = (Kieswet.art_X10_lid4_magNog n && Kieswet.art_X10_lid1_ingang i e) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · cases v <;> simp only [art44_toewijzen, Gemeentewet.Verlofverzoek.toewijzen, Bool.and_comm, Bool.and_left_comm]
  · simp only [art44_toewijzen, Kieswet.art_X10_lid4_magNog, Kieswet.art_X10_lid1_ingang, Bool.and_true, Bool.and_comm (decide (e ≤ i + weken 6))]

/-- Art. 45–50: dezelfde gronden voor ontslag, zonder hoorplicht en zonder toetsing van de redenen. -/
theorem art45_50_alsGemeentewet (g : Gemeentewet.Ontslaggrond) (b : Awb.Art4_8_Belanghebbende) (x : Gemeentewet.Ontslagbezwaar) : statenMoetenOntslaan g = g.raadMoet ∧
    terstondNaBekendmaking g = g.terstondNaBekendmaking ∧ moetHoren g b = g.moetHoren b ∧ art50_rechterToetst x = Gemeentewet.art50_rechterToetst x := by
  refine ⟨by cases g <;> rfl, by cases g <;> rfl, rfl, by cases x <;> rfl⟩

/-- Art. 53–60: de vergadering van gedeputeerde staten gaat als die van het college. -/
theorem art53_60_alsGemeentewet (a b c d : Bool) (m : Gemeentewet.Art53a_Middel) (z n : Nat) (k : Gemeentewet.Art28_Band) (e t : Gemeentewet.Collegestemming) (o : Gemeentewet.Collegeondertekenaar)
    (w : Gemeentewet.Mededelingswijze) : art53_inOrde a b c d = Gemeentewet.art53_inOrde a b c d ∧ art53a_toegestaan m = m.toegestaan ∧ art54_besloten a = Gemeentewet.art54_besloten a ∧
    art56_quorum z n = Gemeentewet.art56_quorum z n ∧ art56_magBehandelen a b z n = Gemeentewet.art56_magBehandelen a b z n ∧ art58_moetOnthouden k = Gemeentewet.art58_moetOnthouden k ∧
    art59_aangenomen e t a = Gemeentewet.art59_aangenomen e t a ∧ art59a_geldig o a b = Gemeentewet.art59a_geldig o a b ∧ moetMeedelen w a = Gemeentewet.moetMeedelen w a := by
  refine ⟨rfl, by cases m <;> rfl, rfl, rfl, rfl, ?_, ?_, by cases o <;> rfl, by cases w <;> cases a <;> rfl⟩
  · simp only [art58_moetOnthouden, Gemeentewet.art58_moetOnthouden, (art28_alsGemeentewet _ ⟨false, false⟩).1]
  · unfold art59_aangenomen Gemeentewet.art59_aangenomen
    by_cases h1 : e.voor = e.tegen <;> by_cases h2 : t.voor = t.tegen <;> simp [h1, h2] <;> rfl

end Wetgeving.Provinciewet
