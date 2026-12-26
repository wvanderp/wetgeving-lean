import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetStaten
import Wetgeving.Rijk.Waterschapswet.H04.DigitaalVergaderen
import Wetgeving.Rijk.Waterschapswet.H04.Vergoeding
import Wetgeving.Rijk.Waterschapswet.H06.Voorzitter
import Wetgeving.Rijk.Waterschapswet.H06a.Ombudsman
import Wetgeving.Rijk.Waterschapswet.H08.Secretaris
import Wetgeving.Rijk.Waterschapswet.H08a.Geheimhouding

/-!
# Het bestuur van waterschap, provincie en gemeente naast elkaar (titel II)

Per regel staat hier het bewijs dat de drie wetten hetzelfde zeggen, of waar zij verschillen. Wie in een van de drie een termijn, breuk of voorwaarde verkeerd overneemt, laat zo'n bewijs mislukken.
-/

namespace Wetgeving.Waterschapswet

/-- Elk orgaan heeft precies één tegenhanger bij de gemeente, in dezelfde volgorde, en is volgens beide wetten voorzitter van dezelfde vergaderingen. -/
theorem organen_alsGemeentewet (a b : Orgaan) : art10_organen.map (·.alsGemeente) = Gemeentewet.art6_organen ∧ (a.alsGemeente = b.alsGemeente → a = b) ∧ Orgaan.voorzitter.alsGemeente = Gemeentewet.art9_voorzitter := by
  cases a <;> cases b <;> exact ⟨rfl, by decide, rfl⟩

/-- **Een waterschap telt minder bestuurders dan de kleinste provincie, hoeveel mensen er ook wonen**: ten hoogste 30 tegen ten minste 39. En het hoeft geen oneven aantal te zijn. -/
theorem art13_naastProvinciewet (n inwoners : Nat) (h : art13_aantalMag n = true) : n < Provinciewet.art8_lid1_statenleden inwoners ∧ Provinciewet.art8_lid1_statenleden inwoners % 2 = 1 ∧ art13_aantalMag 20 = true := by
  have h2 := (Provinciewet.art8_naastGemeentewet inwoners).2.1
  simp only [art13_aantalMag, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by omega, Provinciewet.art8_oneven inwoners, by decide⟩

/-- **Wie raadslid kan zijn, kan ook waterschapsbestuurder zijn** in hetzelfde gebied; wie statenlid kan zijn ook. Omgekeerd niet: art. 31 kijkt niet naar nationaliteit. -/
theorem art31_lichterDanRaad {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (w : G → Bool) (d : Datum) (c : Categorie) (hw : w g = true) :
    (Gemeentewet.art10_vereisten p g d = true → art31_vereisten c p w d = true) ∧ (Provinciewet.art10_vereisten p w d = true → art31_vereisten c p w d = true) := by
  constructor
  · intro h
    simp only [Gemeentewet.art10_vereisten, Bool.and_eq_true] at h
    have hg : p.woontIn w = true := by
      have h1 : p.woontIn (· == g) = true := by simp_all
      unfold Kieswet.Persoon.woontIn at h1 ⊢
      split at h1 <;> simp_all
    simp_all [art31_vereisten]
  · intro h
    simp only [Provinciewet.art10_vereisten, Bool.and_eq_true] at h
    simp_all [art31_vereisten]

/-- **De Provinciewet verbiedt een statenlid niet om in een waterschapsbestuur te zitten, de Waterschapswet wel.** Wie beide wordt, verliest dus zijn waterschapszetel en niet zijn statenzetel. Bij een gedeputeerde sluiten beide wetten het uit. -/
theorem statenlid_eenWet (i : Bool) : Provinciewet.onverenigbaar .statenlid (.waterschap i) = false ∧ onverenigbaar .bestuurslid .lidProvincialeStaten = true ∧ onverenigbaar .voorzitter .lidProvincialeStaten = true ∧
    Provinciewet.onverenigbaar .gedeputeerde (.waterschap true) = true ∧ onverenigbaar .bestuurslid (.gedeputeerde true) = true := by cases i <;> decide

/-- **Een burgemeester of wethouder kan nergens waterschapsbestuurder zijn, ook niet ver van zijn gemeente**; een raadslid wel, ook in zijn eigen gebied. -/
theorem burgemeester_waterschap : onverenigbaar .voorzitter .burgemeester = true ∧ onverenigbaar .bestuurslid .wethouder = true ∧ onverenigbaar .bestuurslid .raadslid = false ∧ onverenigbaar .voorzitter .raadslid = false := by decide

/-- Art. 32a–34: openbaarheid van functies, herbenoembaarheid en de verboden handelingen zijn dezelfde als in de Gemeentewet; ook de ontheffing komt van gedeputeerde staten. -/
theorem lidmaatschap_alsGemeentewet (a b c o : Bool) (h : Gemeentewet.Art15_Handeling) : functiesOpenbaar a b c = Gemeentewet.art12_voldaan a b c ∧ art31b_benoembaar a b = Gemeentewet.art11_benoembaar a b ∧ art33_verboden h o = Gemeentewet.art15_verboden h o ∧
    Ambt.bestuurslid.ontheffer = .gedeputeerdeStaten ∧ (Gemeentewet.Art15_Persoon.ambt .raadslid).ontheffer = .gedeputeerdeStaten := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  have hg : ∀ x : Gemeentewet.Art15_Overeenkomst, art33_genoemd x = x.genoemd := fun x => by cases x <;> rfl
  cases h <;> simp [art33_verboden, Gemeentewet.art15_verboden, hg]

/-- **De deuren gaan in een waterschap net zo moeilijk dicht als in de raad, en moeilijker dan in provinciale staten**: een vijfde, geen tiende. Verder is art. 35 gelijk. -/
theorem art35_alsGemeentewet (n v : Nat) (z d b o : Bool) : art35_lid2_deurenDicht n v z = Gemeentewet.art23_lid2_deurenDicht n v z ∧ (art35_lid2_deurenDicht n v z = true → Provinciewet.art23_lid2_deurenDicht n v z = true) ∧
    Provinciewet.art23_lid2_deurenDicht 30 3 false = true ∧ art35_lid2_deurenDicht 30 3 false = false ∧ art35_besloten d b = Gemeentewet.art23_besloten d b ∧ art35_lid4_geheimhouding b o = Gemeentewet.art23_lid4_geheimhouding b o ∧
    art35_lid5_verslagOpenbaar b o = Gemeentewet.art23_lid5_verslagOpenbaar b o :=
  ⟨rfl, (Provinciewet.art23_makkelijkerDanRaad n v z d b o).1, by decide, by decide, rfl, rfl, rfl⟩

/-- Art. 36, 38 en 38a: dezelfde onderwerpen blijven openbaar, stemmen zonder last, en dezelfde redenen om niet mee te stemmen. -/
theorem art36_38_alsGemeentewet {S : Type} (x : Gemeentewet.Art24_Onderwerp) (b : Gemeentewet.Art28_Band) (m : Awb.Art2_4_Medewerker) (e p : S) : art36_magBesloten x = Gemeentewet.art24_magBesloten x ∧ art38_stem e (some p) = Gemeentewet.art27_stem e (some p) ∧
    art38a_moetOnthouden b = b.moetOnthouden ∧ art38a_lid2_magMeestemmen b m = Gemeentewet.art28_lid2_magMeestemmen b m := by
  refine ⟨by cases x <;> rfl, rfl, ?_, ?_⟩ <;> obtain ⟨a, c, d, e, f⟩ := b <;> cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- **Alleen als de stemmen niet staken, gaat een stemming als in de raad.** Bij staking stelt een raad uit; in een waterschap is er gewoon geen besluit. -/
theorem art38b_alsGemeentewet (s : Gemeentewet.Stemming) (u : Option Gemeentewet.Art29_Uitzondering) : art38b_geldig s u = Gemeentewet.art29_geldig s u ∧ art38c_meerderheid s = Gemeentewet.art30_meerderheid s ∧
    (beslissingGenomen s u = true ↔ Gemeentewet.art32_uitkomst s false u = .aangenomen) ∧ Gemeentewet.art32_uitkomst ⟨30, 28, 0, 14, 14, 0⟩ = .uitgesteld ∧ beslissingGenomen ⟨30, 28, 0, 14, 14, 0⟩ = false := by
  refine ⟨rfl, rfl, ?_, by decide, by decide⟩
  have h1 : art38b_geldig s u = Gemeentewet.art29_geldig s u := rfl
  have h2 : art38c_meerderheid s = Gemeentewet.art30_meerderheid s := rfl
  simp only [beslissingGenomen, h1, h2, Gemeentewet.art32_uitkomst]
  cases Gemeentewet.art29_geldig s u <;> cases Gemeentewet.art30_meerderheid s <;> simp <;> split <;> simp

/-- Art. 41–44k: de overgang na verkiezingen verschilt, maar verlof, nevenfuncties en bezoldiging zijn die van een wethouder. -/
theorem dagelijksBestuur_alsGemeentewet (v : Gemeentewet.Verlofverzoek) (n : Gemeentewet.Nevenfunctie) (i : Gemeentewet.Inkomst) (b : Gemeentewet.Bezoldiging) (k : Gemeentewet.Korting) (t x y z : Bool) (s h j : Nat) (l : List Nat) :
    art41a_toewijzen v t s = v.toewijzen t s ∧ art41a_lid4_einde j = Gemeentewet.art45_lid4_einde j ∧ art41b_uiterlijk j = Gemeentewet.art45a_uiterlijk j ∧ art41b_lid2_inOrde x y = Gemeentewet.art45a_lid2_beslissingInOrde x y ∧
    art41_lid6_voorzitterVervangt s h = Gemeentewet.art42_lid2_burgemeesterVervangt s h ∧ art44k_inOrde n t = n.wethouderInOrde t ∧ bestemming t i = i.bestemming t ∧ voorBeslag b = b.voorBeslag ∧ verrekenbaar b s h = b.verrekenbaar s h ∧
    korting b k s = b.korting k s ∧ art44f_deel s l j = Gemeentewet.art44f_deel s l j ∧ overdraagbaar b s = b.overdraagbaar s ∧ betalingAanGemachtigdeBevrijdt x y z = Gemeentewet.betalingAanGemachtigdeBevrijdt x y z ∧ art42_besloten x = Gemeentewet.art54_besloten x ∧
    rechtspositieregels = Gemeentewet.rechtspositieregels ∧ inkomstenUiterlijk j = Gemeentewet.inkomstenUiterlijk j ∧ inkomstenUitNevenfunctie s h = Gemeentewet.inkomstenUitNevenfunctie s h := by
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl, by cases i <;> rfl, rfl, rfl, ?_, rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl, rfl, rfl, rfl, rfl⟩
  · cases v <;> simp only [art41a_toewijzen, Gemeentewet.Verlofverzoek.toewijzen, Bool.and_comm, Bool.and_left_comm]
  · simp only [art41_lid6_voorzitterVervangt, Gemeentewet.art42_lid2_burgemeesterVervangt, Gemeentewet.helftBereikt]
    by_cases hh : 2 * h < s
    · have : ¬ s ≤ 2 * h := by omega
      simp [hh, this]
    · have : s ≤ 2 * h := by omega
      simp [hh, this]
  · obtain ⟨a, c, d, e⟩ := k
    cases a <;> cases c <;> cases d <;> cases e <;> rfl

/-- **Monisme en dualisme**: een wethouder kan geen raadslid blijven, een dagelijks bestuurder moet juist lid van het algemeen bestuur zijn. -/
theorem dagelijksBestuur_monisme : Gemeentewet.onverenigbaar .raadslid (.wethouder true) = true ∧ onverenigbaar .bestuurslid (.lidDagelijksBestuur true) = false ∧
    ∀ (b : BenoemingDB) (d : Dag), b.geldig d = true → b.lidAlgemeenBestuur = true ∨ b.ontheffing = true := by
  refine ⟨by decide, by decide, fun b d h => ?_⟩
  simp only [BenoemingDB.geldig, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.2.imp id fun h => h.1.2

/-- Rekenkamer en ombudsman: dezelfde inrichting, gronden voor ontslag en termijnen als bij de gemeente. -/
theorem controleurs_alsGemeentewet (r : Gemeentewet.Rekenkamer) (o : Gemeentewet.Ontslagreden) (n : Gemeentewet.Nonactiviteitsreden) (m : Gemeentewet.Nonactiviteit) (d : Dag) (b : Gemeentewet.Ombudsmanbesluit) : rekenkamerInOrde r = r.inOrde ∧ ontslagRekenkamer o = o.rekenkamer ∧
    ontslagOmbudsman o = o.ombudsman ∧ nonactiviteitRekenkamer n = n.rekenkamer ∧ nonactiviteitGeldt m d = m.geldt d ∧ art51b_besluitGeldig b = b.geldig := by
  have hn : ∀ n, nonactiviteitRekenkamer n = Gemeentewet.Nonactiviteitsreden.rekenkamer n := fun n => by
    cases n with
    | ernstigVermoeden v => cases v <;> decide
    | _ => rfl
  refine ⟨?_, by cases o <;> rfl, by cases o <;> rfl, hn n, ?_, ?_⟩
  · obtain ⟨l, p, v, w, g⟩ := r
    rcases l with _ | _ | l <;> simp [rekenkamerInOrde, Gemeentewet.Rekenkamer.inOrde, Bool.and_comm, Bool.and_left_comm]
  · simp only [nonactiviteitGeldt, Gemeentewet.Nonactiviteit.geldt, hn]
    cases m.reden.rekenkamer <;> rfl
  · simp only [art51b_besluitGeldig, Gemeentewet.Ombudsmanbesluit.geldig, Bool.and_comm]

/-- **Een gemeente en een provincie mogen hun rekenkamer in een geheim inwijden, een waterschap niet.** -/
theorem rekenkamer_geheim_alleenHierNiet : (Provinciewet.Geheim.mk (.orgaan .staten) false).magVerstrekken (.orgaan .staten) .rekenkamer = true ∧ (Provinciewet.Geheim.mk (.orgaan .gedeputeerdeStaten) false).magVerstrekken (.orgaan .gedeputeerdeStaten) .rekenkamer = true ∧
    (Geheim.mk (.orgaan .algemeenBestuur) false).magVerstrekken (.orgaan .algemeenBestuur) .rekenkamer = false ∧ (Geheim.mk (.orgaan .dagelijksBestuur) false).magVerstrekken (.orgaan .dagelijksBestuur) .rekenkamer = false := by decide

end Wetgeving.Waterschapswet
