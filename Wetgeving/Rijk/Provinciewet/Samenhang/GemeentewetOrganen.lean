import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking
import Wetgeving.Rijk.Provinciewet.H04.Commissaris
import Wetgeving.Rijk.Provinciewet.H04c.Ombudsman
import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.H06.Vergoedingen
import Wetgeving.Rijk.Provinciewet.H07.SecretarisGriffier
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetStaten

/-!
# Commissaris, rekenkamer, ombudsman, commissies en griffie naast de Gemeentewet (hoofdstuk IV–VII)
-/

namespace Wetgeving.Provinciewet

/-! ## De commissaris en de burgemeester (art. 61–79) -/

/-- Art. 61–61c: dezelfde termijnen en vormen. **Alleen de tussenschakel valt weg**: waar de raad met de commissaris overlegt, overleggen provinciale staten met de minister. -/
theorem art61_alsGemeentewet (d : Dag) (a : Gemeentewet.Aanbeveling) (i : Datum) (x y z : Bool) (o : Gemeentewet.Ontslagaanbeveling) (s : Gemeentewet.Art61c_Stuk) : ambtstermijn d = Gemeentewet.ambtstermijnBurgemeester d ∧
    Benoemingsstap.volgorde.length = Gemeentewet.Benoemingsstap.volgorde.length ∧ art61_lid3_magBeoordelen x y z = Gemeentewet.art61_lid3_magBeoordelen x y z ∧ art61_lid5_uiterlijk d = Gemeentewet.art61_lid5_uiterlijk d ∧
    art61_aanbevelingTelt a = a.telt ∧ art61_lid8_verstrekken x y z = Gemeentewet.art61_lid8_verstrekken x y z ∧ art61a_lid2_uiterlijk i = Gemeentewet.art61a_lid2_uiterlijk i ∧
    art61a_voorbereid x y = Gemeentewet.art61a_voorbereid x y ∧ art61b_aanbevelingInOrde o = o.inOrde ∧ art61c_openbaar s = s.openbaar ∧
    art61b_lid1_kanOntslaan x y = Gemeentewet.art61b_lid1_kanOntslaan (if x then some o else none) y := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, by cases s <;> rfl, rfl⟩
  · obtain ⟨n, b, c⟩ := a
    match n with
    | 0 => rfl
    | 1 => cases b <;> cases c <;> rfl
    | 2 => rfl
    | k + 3 => simp [art61_aanbevelingTelt, Gemeentewet.Aanbeveling.telt]
  · unfold art61a_lid2_uiterlijk Gemeentewet.art61a_lid2_uiterlijk
    by_cases h : i.maand ≤ 4
    · simp [h, Nat.not_lt.2 h]
    · simp [h, Nat.lt_of_not_le h]
  · simp only [art61b_aanbevelingInOrde, Gemeentewet.Ontslagaanbeveling.inOrde]
    cases o.overlegVooraf <;> cases o.vermeldVoorstel <;> simp

/-- Bij de eerste benoeming kan de minister in beide wetten alleen gemotiveerd en op zwaarwegende gronden afwijken. -/
theorem art61_lid7_alsGemeentewet (z a g : Bool) : ministerMagAfwijken true z g = Gemeentewet.ministerMagAfwijken true z a g ∧ (ministerMagAfwijken false z g = true → Gemeentewet.ministerMagAfwijken false z a g = true) := by
  cases z <;> cases a <;> cases g <;> decide

/-- **Belastingfraude die bij de officier van justitie ligt, hoort de minister langs deze weg niet.** Art. 61 lid 8 noemt strafbeschikkingen als bedoeld in art. 76 Algemene wet inzake rijksbelastingen; die legt de
belastingdienst alleen op als het proces-verbaal niet naar de officier ging. Voor een burgemeester geldt hetzelfde. -/
theorem art61_lid8_officier (naarOfficier o v : Bool) : art61_lid8_verstrekken (AlgemeneWetInzakeRijksbelastingen.art76_lid1_bestuurBevoegd true naarOfficier) o v = (!naarOfficier && (o || v)) ∧
    Gemeentewet.art61_lid8_verstrekken (AlgemeneWetInzakeRijksbelastingen.art76_lid1_bestuurBevoegd true naarOfficier) o v = (!naarOfficier && (o || v)) := ⟨rfl, rfl⟩

/-- Art. 62–73: schorsing, nevenfuncties, afwezigheid en post. **Een burgemeester kan meer gemeenten hebben en elders wonen, de commissaris niet**; daarover zegt de Provinciewet niets (art. 64) of iets anders (art. 70). -/
theorem art62_73_alsGemeentewet (b : Gemeentewet.Buitenfunctiestelling) (d e : Dag) (n : Gemeentewet.Nevenfunctie) (x y : Bool) (o : Orgaan) : art62_buitenFunctie b d = b.geldt d ∧ art63_benoembaar x = Gemeentewet.art63_benoembaar x ∧
    art66_inOrde n = n.burgemeesterInOrde ∧ art69_moetDienstVerrichten x y = Gemeentewet.art70_moetDienstVerrichten x y ∧ art71_magWeg d e x y = Gemeentewet.art72_magWeg d e x y ∧
    art73_moetMelden o x = Gemeentewet.art74_moetMelden o.alsGemeente x := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by cases o <;> rfl⟩

/-- De waarneming van een commissaris als die van een burgemeester. -/
def Waarneming.alsGemeente {P : Type} (w : Waarneming P) : Gemeentewet.Waarneming P := ⟨w.regering, w.aangewezenGedeputeerde, w.aangewezenDoorStaten, w.staten⟩

/-- Art. 75–78: dezelfde volgorde van waarnemers. In plaats van de commissaris voorziet bij de provincie de regering, en legt haar waarnemer de eed af bij de minister. -/
theorem art75_76_alsGemeentewet {P : Type} (w : Waarneming P) (x y z : Bool) : w.voorzitterStaten = w.alsGemeente.voorzitterRaad ∧
    (w.ambt.map fun | .gedeputeerde p => Gemeentewet.Waarnemer.wethouder p | .statenlid p => .raadslid p | .doorRegering p => .doorCommissaris p) = w.alsGemeente.ambt ∧
    art76_magVoorzien x y z = Gemeentewet.art78_magVoorzien x y z ∧ art77_grondslag = Gemeentewet.art79_grondslag := by
  have hl : ∀ l : List (Gemeentewet.Art77_Raadslid P), art75_langstzittende l = Gemeentewet.art77_aangewezenLid l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [art75_langstzittende, Gemeentewet.art77_aangewezenLid, ih]; rfl
  have hlid : w.lid = w.alsGemeente.lid := by simp only [Waarneming.lid, Gemeentewet.Waarneming.lid, Waarneming.alsGemeente, hl]
  refine ⟨by simp only [Waarneming.voorzitterStaten, Gemeentewet.Waarneming.voorzitterRaad, hlid]; rfl, ?_, rfl, rfl⟩
  obtain ⟨r, g, s, l⟩ := w
  cases r <;> cases g <;> simp only [Waarneming.ambt, Gemeentewet.Waarneming.ambt, Waarneming.alsGemeente] at hlid ⊢ <;> try rfl
  rw [hlid]; cases (Gemeentewet.Waarneming.lid _) <;> rfl

/-! ## Rekenkamer en ombudsman (art. 79a–79aa) -/

/-- Art. 79a–79k: dezelfde inrichting, dezelfde redenen voor ontslag en non-activiteit, dezelfde werkwijze. -/
theorem rekenkamer_alsGemeentewet (r : Gemeentewet.Rekenkamer) (d : Dag) (o : Gemeentewet.Ontslagreden) (n : Gemeentewet.Nonactiviteitsreden) (w : Gemeentewet.AnderWerk) (x y : Bool) (g : Orgaan) :
    rekenkamerInOrde r = r.inOrde ∧ benoemingEindigt d = Gemeentewet.benoemingEindigt d ∧ art79c_lid5_magBenoemen x = Gemeentewet.art81c_lid5_magBenoemen x ∧ ontslagRekenkamer o = o.rekenkamer ∧
    nonactiviteitRekenkamer n = n.rekenkamer ∧ art79i_lid2_geldt x y = Gemeentewet.art81i_lid2_geldt x y ∧ art79j_lid1_voldaan x y = Gemeentewet.art81j_lid1_voldaan x y ∧
    (art79j_lid2_besluit x).alsGemeente = Gemeentewet.art81j_lid2_besluit x ∧ art79j_lid3_toegestaan w = w.toegestaan ∧ verantwoordingOverWerk x = Gemeentewet.verantwoordingOverWerk x ∧
    vergoedingInVerordening g x = Gemeentewet.vergoedingInVerordening g.alsGemeente x := by
  refine ⟨?_, rfl, rfl, by cases o <;> rfl, ?_, rfl, rfl, by cases x <;> rfl, by cases w <;> rfl, rfl, by cases g <;> cases x <;> rfl⟩
  · obtain ⟨l, p, v, rw_, rv⟩ := r
    match l with
    | 0 => simp [rekenkamerInOrde, Gemeentewet.Rekenkamer.inOrde]
    | 1 => simp [rekenkamerInOrde, Gemeentewet.Rekenkamer.inOrde]
    | k + 2 => simp [rekenkamerInOrde, Gemeentewet.Rekenkamer.inOrde]
  · cases n with
    | ernstigVermoeden v => cases v <;> decide
    | _ => rfl

/-- Art. 79d lid 3: ook de duur van de non-activiteit is gelijk: zes maanden, met verlengingen van drie. -/
theorem nonactiviteit_alsGemeentewet (n : Gemeentewet.Nonactiviteit) (d : Dag) : nonactiviteitGeldt n d = n.geldt d := by
  unfold nonactiviteitGeldt Gemeentewet.Nonactiviteit.geldt
  rw [(rekenkamer_alsGemeentewet ⟨0, 0, false, false, false⟩ 0 .misdrijf n.reden .geen false false .staten).2.2.2.2.1]
  cases n.reden.rekenkamer <;> rfl

/-- Dezelfde deelnemers, vanuit de provincie en vanuit een gemeente gezien, vormen dezelfde regeling: een gezamenlijke rekenkamer van één provincie en één gemeente kan op beide wetten steunen. -/
theorem rekenkamer_samen : (Rekenkamerdeelnemers.mk 0 1 0).alsRegeling = (Gemeentewet.Rekenkamerdeelnemers.mk 0 1 0).alsRegeling ∧ (Rekenkamerdeelnemers.mk 0 1 0).mogelijk = true ∧
    (Rekenkamerdeelnemers.mk 0 1 1).alsRegeling = (Gemeentewet.Rekenkamerdeelnemers.mk 0 1 1).alsRegeling := by decide

/-- Een voorziening voor klachten over de provincie als die over een gemeente. -/
def Klachtinstantie.alsGemeente : Klachtinstantie → Gemeentewet.Klachtinstantie
  | .provincialeOmbudsman => .gemeentelijkeOmbudsman
  | .provincialeCommissie => .gemeentelijkeCommissie
  | .gezamenlijkeOmbudsman => .gezamenlijkeOmbudsman
  | .gezamenlijkeCommissie => .gezamenlijkeCommissie
  | .nationaleOmbudsman => .nationaleOmbudsman

/-- Art. 79q–79aa: de ombudsman van de provincie is die van de gemeente, met dezelfde datums, ontslagredenen en waarborgen. -/
theorem ombudsman_alsGemeentewet (k : Klachtinstantie) (b : Gemeentewet.Ombudsmanbesluit) (o : Gemeentewet.Ontslagreden) (n : Gemeentewet.Nonactiviteitsreden) (w x y z : Bool) : k.volgensAwb = k.alsGemeente.volgensAwb ∧
    k.verslagAan = k.alsGemeente.verslagAan ∧ art79q_besluitGeldig b = b.geldig ∧ ontslagOmbudsman o = o.ombudsman ∧ nonactiviteitOmbudsman n = n.ombudsman ∧
    ombudsmanBezet w x y z = Gemeentewet.ombudsmanBezet w x y z ∧ art79s_toegestaan x y = Gemeentewet.art81r_toegestaan x y ∧ art79u_lid2_instructieMogelijk x = Gemeentewet.art81t_lid2_instructieMogelijk x ∧
    art79u_lid3_toegestaan x = Gemeentewet.art81t_lid3_toegestaan x ∧ art79aa_wgrGeldt x = Gemeentewet.art81z_wgrGeldt x := by
  refine ⟨by cases k <;> rfl, by cases k <;> rfl, ?_, by cases o <;> rfl, by cases n <;> rfl, by cases w <;> cases x <;> cases y <;> cases z <;> rfl, by cases x <;> cases y <;> rfl, rfl, rfl, rfl⟩
  simp only [art79q_besluitGeldig, Gemeentewet.Ombudsmanbesluit.geldig]
  cases (b.per.dag == 1) <;> cases (b.per.maand == 1) <;> rfl

/-! ## Commissies en geheimhouding (art. 80–86) -/

/-- De insteller van een commissie als orgaan van de gemeente. -/
def Commissie.alsGemeente : Commissie → Gemeentewet.Commissie
  | .statencommissie => .raadscommissie
  | .bestuurscommissie i => .bestuurscommissie i.orgaan.alsGemeente
  | .andere i => .andere i.orgaan.alsGemeente

/-- Wie iemand is, in de woorden van de Gemeentewet. -/
def Commissielid.alsGemeente : Commissielid → Gemeentewet.Commissielid
  | .commissaris => .burgemeester
  | .gedeputeerde => .wethouder
  | .statenlid => .raadslid
  | .burger => .burger

/-- Art. 80–83: voor commissies van provinciale en gedeputeerde staten gelden dezelfde regels als voor die van raad en college. Alleen een commissie van de burgemeester heeft geen tegenhanger. -/
theorem commissies_alsGemeentewet (c : Commissie) (l : Commissielid) (r : Gemeentewet.Vergaderregel) (b : Bekendmakingswet.Beschikbaarstelling) (i j : Insteller) (d x y z : Bool) (t : Gemeentewet.Commissietoezicht)
    (v : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) : c.magLidZijn l = c.alsGemeente.magLidZijn l.alsGemeente ∧ c.regels.contains r = c.alsGemeente.regelGeldt r ∧
    c.instellingRaadpleegbaar b = c.alsGemeente.instellingRaadpleegbaar b ∧ art83_lid2_bevoegd i j d t = Gemeentewet.art85_lid2_bevoegd i.orgaan.alsGemeente j.orgaan.alsGemeente d t ∧
    commissieInzageGeweigerd x = Gemeentewet.commissieInzageGeweigerd x ∧ art83_lid2_vernietigbaar x v g dag = Gemeentewet.art85_lid2_vernietigbaar x v g dag ∧
    art83_lid3_onthouding x y = Gemeentewet.art85_lid3_onthouding x y ∧ art83_volledigGeregeld x y z = Gemeentewet.art85_volledigGeregeld x y z := by
  refine ⟨?_, ?_, ?_, by cases i <;> cases j <;> cases d <;> cases t <;> rfl, rfl, rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl⟩
  · rcases c with _ | i | i <;> try cases i
    all_goals cases l <;> rfl
  · rcases c with _ | i | i <;> try cases i
    all_goals cases r <;> rfl
  · rcases c with _ | i | i <;> simp [Commissie.instellingRaadpleegbaar, Commissie.alsGemeente, Gemeentewet.Commissie.instellingRaadpleegbaar, Gemeentewet.Commissie.bekendmakingInstelling]

/-- Wie geheime informatie heeft, in de woorden van de Gemeentewet. -/
def Informatiehouder.alsGemeente : Informatiehouder → Gemeentewet.Informatiehouder
  | .orgaan o => .orgaan o.alsGemeente
  | .commissie c => .commissie c.alsGemeente
  | .rekenkamer => .rekenkamer
  | .ander => .ander

/-- Twee houders zijn dezelfde als hun tegenhangers dat zijn. -/
theorem Informatiehouder.alsGemeente_gelijk (a b : Informatiehouder) : (a.alsGemeente == b.alsGemeente) = (a == b) := by
  rcases a with a | a | _ | _ <;> rcases b with b | b | _ | _ <;> try rfl
  · cases a <;> cases b <;> rfl
  · rcases a with _ | i | i <;> rcases b with _ | j | j <;> (try cases i) <;> (try cases j) <;> rfl

/-- Een geheim van de provincie als een van de gemeente. -/
def Geheim.alsGemeente (g : Geheim) : Gemeentewet.Geheim := ⟨g.oplegger.alsGemeente, g.bijStaten⟩

/-- **Geheimhouding werkt in de provincie precies als in de gemeente**: wie haar oplegt en waarom, wie wat aan wie mag geven, en wie haar opheft. -/
theorem geheim_alsGemeentewet (g : Geheim) (a b : Informatiehouder) (x y z : Bool) (u : WetOpenOverheid.Uitzonderingsgrond) (n : Nat) : art84_mag a x u = Gemeentewet.art87_mag a.alsGemeente x u ∧
    g.magVerstrekken a b = g.alsGemeente.magVerstrekken a.alsGemeente b.alsGemeente ∧ g.kanOpheffen a = g.alsGemeente.kanOpheffen a.alsGemeente ∧
    art86_lid1_kenbaar x y z = Gemeentewet.art89_lid1_kenbaar x y z ∧ art86_lid2_gebonden x y = Gemeentewet.art89_lid2_gebonden x y ∧
    art86_lid5_uitgesloten x none y n = Gemeentewet.art89_lid5_uitgesloten x none y n := by
  refine ⟨by cases a <;> rfl, ?_, ?_, by cases x <;> cases y <;> cases z <;> rfl, rfl, ?_⟩
  · simp only [Geheim.magVerstrekken, Gemeentewet.Geheim.magVerstrekken, Geheim.alsGemeente, Informatiehouder.alsGemeente_gelijk]
    have hs : (a.alsGemeente == Gemeentewet.Informatiehouder.orgaan .raad) = (a == .orgaan .staten) := Informatiehouder.alsGemeente_gelijk a (.orgaan .staten)
    rw [hs]
    split
    · rcases a with a | a | _ | _ <;> rcases b with b | b | _ | _ <;> (try cases a) <;> (try cases b) <;> first | rfl | (simp [Informatiehouder.ontvangersEigenGeheim, Informatiehouder.magAanCommissie, Informatiehouder.alsGemeente])
    · rfl
  · have hs : (a.alsGemeente == Gemeentewet.Informatiehouder.orgaan .raad) = (a == .orgaan .staten) := Informatiehouder.alsGemeente_gelijk a (.orgaan .staten)
    obtain ⟨op, bij⟩ := g
    cases bij
    · simp only [Geheim.kanOpheffen, Gemeentewet.Geheim.kanOpheffen, Geheim.alsGemeente, Informatiehouder.alsGemeente_gelijk, Bool.false_eq_true, ite_false]
      congr 1
      cases op with
      | commissie c =>
        have hc : Gemeentewet.Informatiehouder.orgaan c.alsGemeente.insteller = (Informatiehouder.orgaan c.insteller.orgaan).alsGemeente := by rcases c with _ | i | i <;> rfl
        change (a == .orgaan c.insteller.orgaan) = (a.alsGemeente == Gemeentewet.Informatiehouder.orgaan c.alsGemeente.insteller)
        rw [hc, Informatiehouder.alsGemeente_gelijk]
      | _ => rfl
    · simp only [Geheim.kanOpheffen, Gemeentewet.Geheim.kanOpheffen, Geheim.alsGemeente, ite_true, hs]
  · cases x <;> cases y <;> simp [art86_lid5_uitgesloten, Gemeentewet.art89_lid5_uitgesloten]

/-- Art. 85 lid 5 en 86 lid 5: ook als er een commissie bij komt, valt het gelijk uit. -/
theorem geheim_commissie_alsGemeentewet (o : Orgaan) (c : Commissie) (s g : Bool) (n : Nat) : art85_lid5_ookAanStaten o c s = Gemeentewet.art88_lid5_ookAanRaad o.alsGemeente c.alsGemeente s ∧
    art86_lid5_uitgesloten s (some c) g n = Gemeentewet.art89_lid5_uitgesloten s (some c.alsGemeente) g n := by
  have h1 : c.magLidZijn .statenlid = c.alsGemeente.magLidZijn .raadslid := (commissies_alsGemeentewet c .statenlid .nooitBesloten ⟨false, false, false, false, false⟩ .staten .staten false false false false .schorsen {} .algemeenBelang 0).1
  have h2 : (c.insteller == .staten) = (c.alsGemeente.insteller == .raad) := by rcases c with _ | i | i <;> first | rfl | (cases i <;> rfl)
  refine ⟨by simp only [art85_lid5_ookAanStaten, Gemeentewet.art88_lid5_ookAanRaad, h1]; cases o <;> rfl, ?_⟩
  simp only [art86_lid5_uitgesloten, Gemeentewet.art89_lid5_uitgesloten, Option.any_some, h2]
  cases s <;> cases g <;> cases (c.alsGemeente.insteller == Gemeentewet.Orgaan.raad) <;> simp

/-! ## Vergoedingen, secretaris en griffier (art. 93–104e) -/

/-- Art. 93 lid 2 en 4 en 96: dezelfde grenzen; alleen keurt de minister goed in plaats van gedeputeerde staten. -/
theorem vergoedingen_alsGemeentewet (x y : Bool) (v : Gemeentewet.Art99_Voordeel) : art93_verordeningGeldig x y = Gemeentewet.art95_verordeningGeldig x y ∧ art96_toegestaan v = v.toegestaan ∧
    (Gemeentewet.art98_naarGedeputeerdeStaten "95" = true ∧ vergoedingsverordeningNaar "93" = some .onzeMinister) := by
  refine ⟨rfl, by cases v <;> rfl, by decide, by decide⟩

/-- **Verlof kost een statenlid of raadslid geen geld**: tijdens de zestien weken en daarna is de vergoeding gelijk, terwijl ook de vervanger haar krijgt. -/
theorem vergoeding_verlof (i d : Dag) : recht false (if i ≤ d ∧ d < Kieswet.art_X10_lid3_terug i then .raadslidMetVerlof else .raadslid) = [.werk, .kosten] ∧
    Gemeentewet.Vergoedingsgerechtigde.recht false (if i ≤ d ∧ d < Kieswet.art_X10_lid3_terug i then .raadslidMetVerlof else .raadslid) = [.werkEnKosten] := by
  split <;> exact ⟨rfl, rfl⟩

/-- Art. 97–104e: secretaris en griffier staan in dezelfde verhouding tot de drie organen. -/
theorem ondersteuners_alsGemeentewet {P : Type} [DecidableEq P] (s g : Option P) (f : Gemeentewet.Ondersteuner) (o : Orgaan) (c : Commissie) (p : Gemeentewet.Personeel) (a d : Dag) (e : Option Dag) :
    art97_voldaan s g = Gemeentewet.art100_voldaan s g ∧ (aanwijzer f).alsGemeente = f.aanwijzer ∧ aanwijzingGeldt a e d = Gemeentewet.aanwijzingGeldt a e d ∧ staatBij f o = f.staatBij o.alsGemeente ∧
    staatCommissieBij f c = f.staatCommissieBij c.alsGemeente ∧ (instructieDoor f).alsGemeente = f.instructieDoor ∧ (aanwezigBij f).alsGemeente = f.aanwezigBij ∧ (werkgeversbesluit p).alsGemeente = p.werkgeversbesluit := by
  refine ⟨?_, by cases f <;> rfl, ?_, by cases f <;> cases o <;> rfl, ?_, by cases f <;> rfl, by cases f <;> rfl, by cases p <;> rfl⟩
  · cases s <;> cases g <;> simp [art97_voldaan, Gemeentewet.art100_voldaan]; rfl
  · cases e with
    | none => rfl
    | some x => simp only [aanwijzingGeldt, Gemeentewet.aanwijzingGeldt, Option.any_some, Option.all_some]; by_cases h : x ≤ d <;> simp [h, Nat.not_lt.2, Nat.lt_of_not_le]
  · rcases c with _ | i | i <;> first | (cases f <;> rfl) | (cases i <;> cases f <;> rfl)

end Wetgeving.Provinciewet
