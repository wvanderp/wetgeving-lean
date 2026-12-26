import Wetgeving.Rijk.Provinciewet.H12.Informatie
import Wetgeving.Rijk.Provinciewet.H14.Controle
import Wetgeving.Rijk.Provinciewet.H15.Invordering
import Wetgeving.Rijk.Provinciewet.H17.Goedkeuring
import Wetgeving.Rijk.Provinciewet.H18.Vernietiging
import Wetgeving.Rijk.Provinciewet.Overgang.Overgangsrecht
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetOrganen

/-!
# Financiën, belastingen en toezicht naast de Gemeentewet (titel IV, V en VII)

De regels over begroting, invordering en vernietiging zijn die van de Gemeentewet, met de minister op de plaats van gedeputeerde staten. Wat verschilt, staat bij de regels zelf.
-/

namespace Wetgeving.Provinciewet

/-! ## Hoofdstuk XII en XIII: begroting en jaarrekening -/

/-- De twee manieren om "structureel en reëel in evenwicht" te toetsen zijn dezelfde. -/
theorem inEvenwicht_gelijk (b : Gemeentewet.Begrotingsjaar) : inEvenwicht b = b.inEvenwicht := by simp [inEvenwicht, Gemeentewet.Begrotingsjaar.inEvenwicht, Bool.and_comm]

/-- Art. 193–196: evenwicht, ontwerp, bindende bedragen en termijnen zijn gelijk. -/
theorem begroting_alsGemeentewet (b : Gemeentewet.Begroting) (p : Gemeentewet.Begrotingsprocedure) (t : Bool) (x y z : Nat) (d : Datum) : evenwichtVoldoet b = b.evenwichtVoldoet ∧ herstelAannemelijk b = b.herstelAannemelijk ∧
    ontwerpCompleet b t = b.ontwerpCompleet t ∧ art193_lid3_magLasten x y z t = Gemeentewet.art189_lid3_magLasten x y z t ∧ beraadslagingToegestaan x y t = Gemeentewet.beraadslagingToegestaan x y t ∧
    tijdigVastgesteld p = p.tijdigVastgesteld ∧ inzendenUiterlijk p = p.inzendenUiterlijk ∧ tijdigIngezonden p = p.tijdigIngezonden ∧ art196_magWijzigen x d = Gemeentewet.art192_magWijzigen x d := by
  have hf : inEvenwicht = Gemeentewet.Begrotingsjaar.inEvenwicht := funext inEvenwicht_gelijk
  have hh : herstelAannemelijk b = b.herstelAannemelijk := by unfold herstelAannemelijk Gemeentewet.Begroting.herstelAannemelijk; rw [hf]
  have hi : inzendenUiterlijk p = p.inzendenUiterlijk := Nat.min_comm _ _
  refine ⟨?_, hh, rfl, Bool.or_comm _ _, Bool.or_comm _ _, Bool.beq_comm, hi, ?_, rfl⟩
  · unfold evenwichtVoldoet Gemeentewet.Begroting.evenwichtVoldoet; rw [hh, hf]
  · unfold tijdigIngezonden Gemeentewet.Begrotingsprocedure.tijdigIngezonden; rw [hi]

/-- Art. 198 en 199: een geweigerde verplichte uitgave wordt op dezelfde manier gedekt en betaald. -/
theorem verplicht_alsGemeentewet (r : Gemeentewet.Dekkingsruimte) (t : Nat) (a b c : Bool) : art198_dek r t = r.dek t ∧ art199_magOpdragen a b c = Gemeentewet.art195_magOpdragen a b c := by
  refine ⟨?_, by cases a <;> cases b <;> cases c <;> rfl⟩
  unfold art198_dek Gemeentewet.Dekkingsruimte.dek
  split
  · rename_i h; simp [Nat.sub_eq_zero_of_le h]
  · rename_i h; simp only [Gemeentewet.Dekkingsruimte.mk.injEq, and_true]; omega

/-- Art. 207–215: preventief toezicht, toestemming, spoed en aansprakelijkheid. **De minister krijgt tegenover een provincie precies de middelen die gedeputeerde staten tegenover een gemeente hebben.** -/
theorem toezicht_alsGemeentewet (o : Gemeentewet.Toezichtoordeel) (j : Nat) (d : Datum) (a b c : Bool) (x y : Dag) (g : Option Dag) (t : Gemeentewet.Toestemmingsaanvraag) (s : Gemeentewet.Spoedbesluit) (n : Nat) (h : Option (Option Dag)) (e : Dag) :
    goedkeuringNodig o j d = o.goedkeuringNodig j d ∧ financieleOnthouding a b = Gemeentewet.financieleOnthouding a b ∧ art211_lid1_uiterlijk x y = Gemeentewet.art207_lid1_uiterlijk x y ∧ art211_lid2_uiterlijk x g = Gemeentewet.art207_lid2_uiterlijk x g ∧
    art211_lid3_goedkeuringNodig [n] j = Gemeentewet.art207_lid3_goedkeuringNodig [n] j ∧ art212_magAangaan t x = t.magAangaan x ∧ art212_lid4_voorschriften a = Gemeentewet.voorschriftenMogelijk a ∧ art213_geldig s = s.geldig ∧
    art214_deelPerLid s.stemming.voor n = s.deelPerLid n ∧ art214_werktVanaf x y e h = Gemeentewet.art210_werktVanaf x y e h ∧ art215_uiterlijk a b c x = Gemeentewet.art211_uiterlijk a b c x ∧
    art207_lid2_b_begrotingsjaar j = Gemeentewet.art203_lid2_b_begrotingsjaar j := by
  refine ⟨?_, rfl, rfl, by cases g <;> rfl, rfl, ?_, by cases a <;> rfl, ?_, rfl, ?_, by cases a <;> cases b <;> cases c <;> rfl, rfl⟩
  · obtain ⟨e, r, m, bt, jt, bs, i⟩ := o
    simp only [goedkeuringNodig, Gemeentewet.Toezichtoordeel.goedkeuringNodig, Gemeentewet.voorAanvang]
    cases e <;> cases r <;> cases bt <;> cases jt <;> cases (m.any fun d => decide (d.jaar < j)) <;> cases (bs.any fun d => decide (d.jaar < j)) <;> cases (i.any fun e => decide (e.nr ≤ d.nr)) <;> rfl
  · unfold art212_magAangaan Gemeentewet.Toestemmingsaanvraag.magAangaan Gemeentewet.Toestemmingsaanvraag.uiterlijk
    congr 1
    cases AlgemeneTermijnenwet.einddag t.verzonden (.maanden 2) with
    | none => rfl
    | some u => cases t.besluit with
      | none => rfl
      | some v => rfl
  · simp only [art213_geldig, Gemeentewet.Spoedbesluit.geldig]
    have : art32_uitkomst s.stemming = Gemeentewet.art32_uitkomst s.stemming := rfl
    rw [this]
    cases s.dringendeSpoed <;> cases s.hoofdelijk <;> cases s.toegezonden <;> simp
  · unfold art214_werktVanaf Gemeentewet.art210_werktVanaf
    cases h <;> rfl

/-- Art. 201–205: de jaarrekening. -/
theorem jaarrekening_alsGemeentewet (s : Gemeentewet.Verantwoordingsstuk) (j : Gemeentewet.Jaarrekeningbehandeling) (d : Datum) (x y : Dag) (n : Nat) (a b c : Bool) : vanGedeputeerdeStaten s = s.vanCollege ∧ indemniteitsvoorstelUiterlijk j = j.voorstelUiterlijk ∧
    magVaststellen j d = j.magVaststellen d ∧ art203_ontlast a b c = Gemeentewet.art199_ontlast a b c ∧ art205_doorMinister a b = Gemeentewet.art201_doorGedeputeerdeStaten a b ∧
    (Datum.nr ⟨n + 1, 7, 14⟩ + 1 = Datum.nr ⟨n + 1, 7, 15⟩ → art204_tijdig n x y = Gemeentewet.art200_tijdig n x y) := by
  refine ⟨by cases s <;> rfl, rfl, ?_, rfl, by cases a <;> cases b <;> rfl, fun h => ?_⟩
  · obtain ⟨k, z, v, w⟩ := j; cases v <;> simp [magVaststellen, Gemeentewet.Jaarrekeningbehandeling.magVaststellen]
  · simp only [art204_tijdig, Gemeentewet.art200_tijdig, Gemeentewet.art200_uiterlijk, ← h, Nat.le_min, Nat.lt_succ_iff, Bool.decide_and, Bool.and_assoc]

/-- De dag na 14 juli is 15 juli, dus de grens van art. 204 is die van art. 200 Gemeentewet. -/
theorem juli (n : Nat) : Datum.nr ⟨n + 1, 7, 14⟩ + 1 = Datum.nr ⟨n + 1, 7, 15⟩ := rfl

/-- Art. 190 en 191: uitstel moet bij de provincie een datum noemen; verder dezelfde termijnen en gevolgen. -/
theorem informatie_alsGemeentewet (i : Gemeentewet.InformatieVoorDerden) (d : Dag) (a b : Bool) (n : Nat) (g : Option Grondwet.Grondslag) : uitstelverzoekTijdig i true = i.verzoekTijdig ∧ informatieTekort i true d = i.tekort d ∧
    art190_lid7_uiterlijk d = Gemeentewet.art186_lid7_uiterlijk d ∧ art190_lid8_opschorting a b n = Gemeentewet.art186_lid8_opschorting a b n ∧ art191_magOpleggen g = Gemeentewet.art187_magOpleggen g := by
  have h : uitstelverzoekTijdig i true = i.verzoekTijdig := by simp [uitstelverzoekTijdig, Gemeentewet.InformatieVoorDerden.verzoekTijdig]
  refine ⟨h, ?_, rfl, ?_, rfl⟩
  · unfold informatieTekort Gemeentewet.InformatieVoorDerden.tekort
    rw [h]; cases i.ontvangen <;> simp [Bool.or_comm]
  · cases a <;> cases b <;> simp [art190_lid8_opschorting, Gemeentewet.art186_lid8_opschorting]

/-- Art. 216–219: controle. Alleen de afvalstoffenheffing speelt bij de provincie niet. -/
theorem controle_alsGemeentewet (a b c d e : Bool) (v : Gemeentewet.Accountantsverklaring) (k : Gemeentewet.Accountantscontrole) (w : Gemeentewet.Wta_Adressaat) (x : Dag) : financieleVerordeningVolledig a b c d = (Gemeentewet.FinancieleVerordening.mk a b c e d).volledig false ∧
    verklaringGoedkeurend v = v.goedkeurend ∧ controleInOrde k a = k.inOrde ∧ art217_lid6_nadereRegels a b = Gemeentewet.art213_lid6_nadereRegels a b ∧ art217_wta a b w = Gemeentewet.art213_wta a b w ∧
    art217a_voldaan a b c d e = Gemeentewet.art213a_voldaan a b c d e ∧ art218_uiterlijk "216" x = Gemeentewet.art214_uiterlijk x ∧ art219_magOnderzoeken a = Gemeentewet.art215_magOnderzoeken a := by
  refine ⟨by cases a <;> cases b <;> cases c <;> cases d <;> rfl, ?_, rfl, rfl, by cases a <;> cases b <;> cases w <;> rfl, rfl, rfl, rfl⟩
  obtain ⟨p, q, r, s⟩ := v; cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-! ## Hoofdstuk XV: belastingen -/

/-- Een belasting van de provincie in de Gemeentewet; opcenten kent de gemeente niet. -/
@[artikel "221" 1]
def ProvincialeBelasting.alsGemeente : ProvincialeBelasting → Option Gemeentewet.GemeentelijkeBelasting
  | .opcenten => none
  | .precario => some .precario
  | .rechten => some .rechten

/-- **Een provincie kan geen onroerendezaak-, toeristen- of hondenbelasting heffen, een gemeente geen opcenten.** Zelf een belasting bedenken kan geen van beide. -/
theorem belastingen_naastGemeentewet (b : ProvincialeBelasting) (w : Bool) : (ProvincialeBelasting.alle.filterMap (·.alsGemeente)) = [.precario, .rechten] ∧ b.alsGemeente ≠ some .onroerendezaak ∧ b.alsGemeente ≠ some .toeristen ∧
    art221_lid1_magHeffen none w = Gemeentewet.art219_lid1_magHeffen none w ∧ art221_lid1_magHeffen none false = false ∧ art221_lid1_magHeffen (some b) false = true := by cases b <;> cases w <;> decide

/-- Art. 220–225, 229a en 229b: belastingverordening, maatstaf, precario, kostendekking en vrijstelling. -/
theorem belastingverordening_alsGemeentewet (o : Orgaan) (a b c : Bool) (n v : List Gemeentewet.Verordeningselement) (m : Gemeentewet.Heffingsmaatstaf) (x : Option Gemeentewet.VrijgesteldNet) (r : Recht) (p : List Rechtenraming) (t : Gemeentewet.Tegemoetkoming) :
    art220_geldig o a = Gemeentewet.art216_geldig o.alsGemeente a ∧ art220a_ontbreekt n v = Gemeentewet.art217_ontbreekt n v ∧ art221_lid2_toegestaan a b m = Gemeentewet.art219_lid2_toegestaan a b m ∧ art222c_belastbaar a x = Gemeentewet.art228_belastbaar a x ∧
    art225_toegestaan p = Gemeentewet.art229b_toegestaan (p.map fun q => ⟨r.alsGemeente, q.geraamdeBaten, q.geraamdeLasten, q.vervanging, q.btw⟩) ∧ art229a_vrijstelling a b c = Gemeentewet.art243_vrijstelling a b c ∧
    art229b_ambtshalve true a t = Gemeentewet.art244_ambtshalve .heffing (fun _ => a) t := by
  refine ⟨by cases o <;> cases a <;> rfl, rfl, by cases a <;> cases b <;> cases m <;> rfl, ?_, ?_, by cases a <;> cases b <;> cases c <;> rfl, rfl⟩
  · rcases x with _ | x
    · cases a <;> rfl
    · cases x <;> cases a <;> rfl
  · have hf : ∀ q : List Rechtenraming, (q.map fun y => (⟨r.alsGemeente, y.geraamdeBaten, y.geraamdeLasten, y.vervanging, y.btw⟩ : Gemeentewet.Rechtenpost)).filter (·.recht != .vermakelijkheden) = q.map fun y => ⟨r.alsGemeente, y.geraamdeBaten, y.geraamdeLasten, y.vervanging, y.btw⟩ := by
      intro q; rw [List.filter_eq_self]; intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; cases r <;> rfl
    simp only [art225_toegestaan, Gemeentewet.art229b_toegestaan, hf, List.map_map]
    rfl

/-- Art. 227–229: heffen gaat bij precario en rechten als bij gemeentelijke belastingen. -/
theorem heffing_alsGemeentewet (w : Gemeentewet.Heffingswijze) (a b c d : Bool) (k : Option Dag) (x : Dag) (g : Gemeentewet.Aangifte) (o : Option Bool) (n : Nat) (v m : Option Nat) (p q : Gemeentewet.Aanslag Nat) (y : Option (Dag × Dag)) : heffingswijzeToegestaan w = w.toegestaan ∧
    art227_algemeneWet = Gemeentewet.art230_algemeneWet ∧ art227a_lid5_terugvordering a b = Gemeentewet.art231_lid5_terugvordering a b ∧ art227d_lid1_inOrde w a b c d = Gemeentewet.art233a_lid1_inOrde w a b c d ∧
    art227d_dagtekening k x = Gemeentewet.art233a_dagtekening k x ∧ art230_lid2_inOrde a b c = Gemeentewet.art246a_lid2_inOrde a b c ∧ aangifteGedaan g o = g.gedaan o ∧ aangiftetermijn n v m a = Gemeentewet.aangiftetermijn n v m a ∧
    art228c_verenigbaar p q = Gemeentewet.art239_verenigbaar p q ∧ art229_uiterlijk x y = Gemeentewet.art242_uiterlijk x y ∧ art229_lid3_beslisser = Gemeentewet.art242_lid3_beslisser := by
  refine ⟨by cases w <;> rfl, rfl, rfl, ?_, by cases k <;> rfl, rfl, ?_, ?_, Bool.and_comm _ _, by cases y <;> rfl, rfl⟩
  · cases w <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · cases g with
    | biljet _ => rfl
    | mondeling e f h i => cases e <;> cases f <;> cases h <;> cases i <;> rfl
  · cases v <;> cases m <;> cases a <;> simp [aangiftetermijn, Gemeentewet.aangiftetermijn]

/-- **Van de Algemene wet inzake rijksbelastingen geldt bij de provincie alles wat bij de gemeente geldt, plus art. 3a.** -/
theorem awrGeldt_alsGemeentewet (l : Nat) (hl : l < 6) : ∀ w ∈ ([.aanslag, .voldoeningOpAangifte, .andere] : List Gemeentewet.Heffingswijze), ∀ a ∈ ["2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "47a", "48", "52", "80", "95"], awrGeldt w a l = Gemeentewet.awrGeldt w a l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases this with h | h | h | h | h | h <;> subst h <;> decide

/-- Art. 227a en 227b: wie de rijksfunctionarissen vervangt, en welke ambtenaar van buiten mag. -/
theorem functionaris_alsGemeentewet (r : Gemeentewet.Rijksorgaan) (v : WetGemeenschappelijkeRegelingen.Vorm) (b : Bool) : (match provincialeFunctionaris r with
      | .orgaan o => Gemeentewet.GemeentelijkeFunctionaris.orgaan o.alsGemeente
      | .belastingambtenaar a => .belastingambtenaar a
      | .ambtenaren => .ambtenaren
      | .deurwaarder => .deurwaarder) = r.gemeentelijk ∧ (Ambtenaarherkomst.samenwerkingsverband v b).toegestaan = (Gemeentewet.Ambtenaarherkomst.samenwerkingsverband v b).toegestaan ∧
    (Ambtenaarherkomst.samenwerkingsverband v b).wijstVerzenderAan = (Gemeentewet.Ambtenaarherkomst.samenwerkingsverband v b).wijstVerzenderAan ∧ (Ambtenaarherkomst.andereProvincie b).toegestaan = (Gemeentewet.Ambtenaarherkomst.andereGemeente b).toegestaan := by
  refine ⟨?_, by cases v <;> cases b <;> rfl, by cases v <;> rfl, rfl⟩
  rcases r with _ | (_ | _) | _ | _ | _ <;> rfl

/-- Art. 232a–232e: betalen, verrekenen, verhalen en kwijtschelden. -/
theorem invordering_alsGemeentewet (x : Dag) (o : Option Dag) (a b c : Bool) (n m p : Nat) (l : List Nat) (u : Option (List Nat)) (k : Gemeentewet.Kwijtscheldingsbeleid) (g : Option Orgaan) : art232a_betaaldag x o = Gemeentewet.art250_betaaldag x o ∧
    art232a_lid2_samenBetalen a b = Gemeentewet.art250_lid2_samenBetalen a b ∧ art232b_verrekend n m a = Gemeentewet.art252_verrekend n m a ∧ art232c_verhaalbaar a n m = Gemeentewet.art253_verhaalbaar a n m ∧ art232c_verhaal n p l u = Gemeentewet.art253_verhaal n p l u ∧
    art232c_lid4_beroep a b c = Gemeentewet.art253_lid4_beroep a b c ∧ kwijtschelding n m k = k.bedrag n m ∧ art232e_lid1_verlener = Gemeentewet.art255_lid1_verlener ∧ art232e_lid5_moetInvorderen g = Gemeentewet.art255_lid5_moetInvorderen (g.map (·.alsGemeente)) := by
  refine ⟨by cases o <;> rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · cases k with
    | ruimer v ok => cases ok <;> rfl
    | _ => rfl
  · rcases g with _ | g
    · rfl
    · cases g <;> rfl

/-! ## Titel V en VII: goedkeuring, vernietiging en overgangsrecht -/

/-- Elke goedkeuringseis die voor een provincie kan gelden, kan ook voor een gemeente gelden; omgekeerd niet (`art253_strenger`). -/
theorem goedkeuring_alsGemeentewet (g : Gemeentewet.GoedTeKeuren) (v k : Bool) (o : Gemeentewet.Goedkeuringsonthouding) : (art253_grondslagGeldig .wet = Gemeentewet.Goedkeuringsgrondslag.wet.geldig) ∧ art253_lid2_kanWerken g v k = g.kanWerken v k ∧
    art259_lid1_toezendenAan = Gemeentewet.art266_lid1_toezendenAan ∧ (o.inOrde = true → art259_onthoudingInOrde o = true) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  simp only [Gemeentewet.Goedkeuringsonthouding.inOrde, Bool.and_eq_true] at h
  simp [art259_onthoudingInOrde, h.1.1.1.1, h.1.1.1.2, h.2]

/-- Art. 261–271: vernietigen, melden en schorsen als bij de gemeente, met de commissaris op de plaats van de burgemeester. -/
theorem vernietiging_alsGemeentewet (s : Gemeentewet.Beslissingssoort) (k : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag) (m : Gemeentewet.Vernietigingsmededeling) (v : Gemeentewet.Voordracht) (c : Option Awb.Schorsing) (x y : Option Dag)
    (h : Awb.Schorsing) (p q r : Bool) : art261_kanVernietigen s k b g d = Gemeentewet.art268_kanVernietigen s k b g d ∧ art266_uiterlijk d = Gemeentewet.Voordrager.burgemeester.uiterlijk d ∧ art266_meldtAan true = Gemeentewet.Voordrager.burgemeester.meldtAan ∧
    art266_vierWeken d = Gemeentewet.vierWeken d ∧ art266_uitvoering m d = m.uitvoering d ∧ art267_schorsingInOrde v k = v.schorsingInOrde k ∧ art271_vernietigingInOrde v = v.vernietigingInOrde ∧ art271_lid2_geldtArt17Lid3 = Gemeentewet.art278_lid2_geldtArt17Lid3 ∧
    voorzieningGeldt c x y d = Gemeentewet.voorzieningGeldt c x y d ∧ art270_kennisgevingNodig p h q d = Gemeentewet.art277_kennisgevingNodig p h q d ∧ art271a_lid5_meevernietigd p q r = Gemeentewet.art278a_lid5_meevernietigd p q r := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, Bool.or_comm _ _, ?_, by cases p <;> cases q <;> rfl⟩
  · simp only [art261_kanVernietigen, Gemeentewet.art268_kanVernietigen, Awb.art10_34_bevoegd, Bool.not_false, Bool.and_true]
    cases s with
    | nietSchriftelijk r => cases r <;> cases k <;> simp [Gemeentewet.Beslissingssoort.vernietigbaar]
    | _ => cases k <;> simp [Gemeentewet.Beslissingssoort.vernietigbaar]
  · simp only [art266_uitvoering, Gemeentewet.Vernietigingsmededeling.uitvoering, Bool.and_comm, Bool.or_comm]
  · simp only [art267_schorsingInOrde, Gemeentewet.Voordracht.schorsingInOrde]
    cases v.onverwijld <;> cases v.uitblijvenGemotiveerd <;> cases v.overleg <;> cases k <;> rfl
  · simp only [art270_kennisgevingNodig, Gemeentewet.art277_kennisgevingNodig]; cases p <;> cases q <;> rfl

/-- Art. 271a en 274: dezelfde gevolgen van een vernietiging, en dezelfde stok achter de deur. -/
theorem gevolg_alsGemeentewet (g : Gemeentewet.Vernietigingsgevolg) (i : Gemeentewet.Indeplaatsstelling) (d : Dag) : gevolgGeldig g = g.geldig ∧ moetOpnieuwBesluiten g = g.moetOpnieuwBesluiten ∧ ingrijpenMogelijk g d = g.indeplaatsstellingMogelijk d ∧
    naVernietigingIngrijpen g i d = Gemeentewet.naVernietigingIngrijpen g i d := by
  obtain ⟨a, b, c, t, n, w⟩ := g
  have h : ingrijpenMogelijk ⟨a, b, c, t, n, w⟩ d = Gemeentewet.Vernietigingsgevolg.indeplaatsstellingMogelijk ⟨a, b, c, t, n, w⟩ d := by
    simp only [ingrijpenMogelijk, Gemeentewet.Vernietigingsgevolg.indeplaatsstellingMogelijk, moetOpnieuwBesluiten, Gemeentewet.Vernietigingsgevolg.moetOpnieuwBesluiten]
    cases t with
    | none => simp
    | some t =>
      cases n with
      | none => simp
      | some n =>
        simp only [Option.any_some, Bool.not_or]
        cases a <;> cases c <;> cases (decide (t < d)) <;> cases (decide (n ≤ t)) <;> cases (decide (n ≤ d)) <;> rfl
  have h2 : art121_magUitvoeren i d = i.magUitvoeren d := by
    obtain ⟨⟨b, g⟩, sp, t, a, ing, m⟩ := i
    simp only [art121_magUitvoeren, Gemeentewet.Indeplaatsstelling.magUitvoeren]
    cases g <;> cases sp <;> cases (b == Gemeentewet.Art108_Bevoegdheid.medebewind) <;> cases (a.any (· ≤ d)) <;> cases (ing.any (· ≤ d)) <;> cases (decide (t < d)) <;> rfl
  exact ⟨by cases a <;> cases b <;> rfl, by cases a <;> cases c <;> rfl, h, by unfold naVernietigingIngrijpen Gemeentewet.naVernietigingIngrijpen; rw [h, h2]⟩

/-- Art. 274a en 281–283: beroep en overgangsrecht. Voor jaarwedden heeft de Provinciewet geen aparte regel. -/
theorem overgang_alsGemeentewet (w : Bool) (b : Awb.BeroepenBesluit) (o : Gemeentewet.OudBesluit) (i d : Dag) (h : o.jaarwedde = false) (z : Gemeentewet.Zittende) (n : Nat) : Toezichtsbesluit.vernietiging261.beroepMogelijk w b = Gemeentewet.Toezichtsbesluit.vernietiging268.beroepMogelijk w b ∧
    Toezichtsbesluit.vernietiging83.beroepMogelijk w b = Gemeentewet.Toezichtsbesluit.vernietiging85.beroepMogelijk w b ∧ Toezichtsbesluit.schorsing.beroepMogelijk w b = Gemeentewet.Toezichtsbesluit.schorsing.beroepMogelijk w b ∧ art281_geldt o i d = o.geldt i d ∧
    art282_uitgezonderd z = z.uitgezonderd ∧ ((art282_bestemming z false .andereNevenfunctie = .behouden) = (Gemeentewet.art291_verrekenen z (n + 1) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Toezichtsbesluit.beroepMogelijk, Gemeentewet.Toezichtsbesluit.beroepMogelijk, bne]
  · simp [Toezichtsbesluit.beroepMogelijk, Gemeentewet.Toezichtsbesluit.beroepMogelijk, bne]
  · simp [Toezichtsbesluit.beroepMogelijk, Gemeentewet.Toezichtsbesluit.beroepMogelijk]
  · obtain ⟨a, s, c, j⟩ := o
    simp only at h; subst h
    simp only [art281_geldt, Gemeentewet.OudBesluit.geldt, Bool.false_eq_true, ite_false]
    cases a <;> cases s <;> simp [Bool.or_comm]
  · obtain ⟨a, b, c, e⟩ := z; cases a <;> cases b <;> cases c <;> cases e <;> rfl
  · obtain ⟨a, b, c, e⟩ := z; cases a <;> cases b <;> cases c <;> cases e <;> simp [art282_bestemming, art282_uitgezonderd, bestemming, Gemeentewet.art291_verrekenen, Gemeentewet.Zittende.uitgezonderd]

end Wetgeving.Provinciewet
