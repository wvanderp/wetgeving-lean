import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H09.Onderzoek
import Wetgeving.Rijk.Provinciewet.H09.Staten
import Wetgeving.Rijk.Provinciewet.H10.GedeputeerdeStaten
import Wetgeving.Rijk.Provinciewet.H11.Commissaris
import Wetgeving.Rijk.Provinciewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetOrganen

/-!
# De bevoegdheden van het provinciebestuur naast die van het gemeentebestuur (titel III)
-/

namespace Wetgeving.Provinciewet

/-! ## Hoofdstuk VIII: autonomie, Rijk en taakverwaarlozing -/

/-- Art. 105, 106 en 141: autonomie en medebewind zijn hetzelfde. **Alleen de provincie zelf ontbreekt als hogere macht**: bij een gemeente kan ook een provinciale verordening krachtens de wet een aanwijzing mogelijk maken, bij een provincie
alleen de wet. -/
theorem art105_alsGemeentewet (b : Gemeentewet.Art108_Bevoegdheid) (w n a : Bool) (k g : Nat) (e : Option Nat) (o : Option Grondwet.Grondslag) (d : AlgemeneTermijnenwet.Termijnduur) (t : AlgemeneTermijnenwet.Onderwerp) :
    art105_lid2_aanwijzingMogelijk b w = Gemeentewet.art108_lid2_aanwijzingMogelijk b w ∧ art105_lid3_vergoeding b k g e = Gemeentewet.art108_lid3_vergoeding b k g e ∧ art106_onderscheidMag o n = Gemeentewet.art109_onderscheidMag o n ∧
    art141_atwVanToepassing a d t = Gemeentewet.art145_atwVanToepassing a d t := by
  refine ⟨rfl, by cases b <;> rfl, rfl, ?_⟩
  simp only [art141_atwVanToepassing, Gemeentewet.art145_atwVanToepassing, Bool.and_comm]

/-- Art. 108–114: de regels over plannen, overleg en afwijken zijn gelijk; over wetten die alleen geld kosten zie `voorstel_financien`. -/
theorem art108_114_alsGemeentewet (s : Gemeentewet.Art110_Stuk) (v : Gemeentewet.Art110_Vraag) (j : Nat) (x y z : Bool) (a : Gemeentewet.Art111_Afweging) : art108_toegestaan s v j x y = Gemeentewet.art110_toegestaan s v j x y ∧
    art109_magVorderen a = a.magVorderen ∧ afwijkingGemotiveerd x y = Gemeentewet.afwijkingGemotiveerd x y ∧ informatieEnOverleg x y z = Gemeentewet.informatieEnOverleg x y z ∧
    art112_lid2_toelichtingInOrde x y = Gemeentewet.art114_lid2_toelichtingInOrde x y ∧ art113_lid1_magAfwijken x = Gemeentewet.art115_lid1_magAfwijken x ∧
    (Voorstel.mk true x y false z).moment = (Gemeentewet.Art114_Oordeel.mk .wet x y z).moment := by
  refine ⟨?_, ?_, by cases x <;> cases y <;> rfl, rfl, rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl⟩
  · cases s <;> cases v <;> first | rfl | (cases y <;> simp [art108_toegestaan, Gemeentewet.art110_toegestaan, Bool.or_comm]) | simp [art108_toegestaan, Gemeentewet.art110_toegestaan]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> rfl

/-- Art. 114–122: dezelfde taken voor de minister van BZK, dezelfde grens aan centralisatie, en dezelfde verdeling van bestuursdwang. Een bedenking van de minister is ook hier geen veto. -/
theorem art114_122_alsGemeentewet (t : Gemeentewet.Art116_Taak) (x y : Bool) (o : Orgaan) : art114_taak t = true ∧ Gemeentewet.art116_lid3_houdtTegen x = false ∧ art115_lid2_magNaarRijk x y = Gemeentewet.art117_lid2_magCentraliseren x y ∧
    (art116_wie x).alsGemeente = Gemeentewet.art118_wie x ∧ (art122_bestuursdwangOrgaan o).alsGemeente = Gemeentewet.art125_bestuursdwangOrgaan o.alsGemeente ∧
    art122_lid4_bestuurscommissieBevoegd true x = Gemeentewet.art125_lid4_bestuurscommissieBevoegd x := by
  refine ⟨by cases t <;> rfl, rfl, by cases x <;> cases y <;> rfl, by cases x <;> rfl, by cases o <;> rfl, rfl⟩

/-- Art. 117: minister en CBS hebben dezelfde grondslagen nodig als bij gemeenten. Wat art. 120 Gemeentewet aan de provincie geeft, heeft de provincie tegenover zichzelf niet. -/
theorem art117_alsGemeentewet (g : Gemeentewet.Informatiegrondslag) : art117_kanBerustenOp .minister g = Gemeentewet.Informatievrager.minister.kanBerustenOp g ∧ art117_kanBerustenOp .cbs g = Gemeentewet.Informatievrager.cbs.kanBerustenOp g ∧
    art117_regelingInOrde true true = Gemeentewet.informatieregelingInOrde .amvb true false := by cases g <;> decide

/-- Art. 118 en 119: een verordening naast hogere regels leeft en sterft volgens dezelfde regel. -/
theorem art118_119_alsGemeentewet (b : Gemeentewet.Verordeningsbepaling) (x y : Bool) : art118_verordeningToegestaan x y = Gemeentewet.art121_verordeningToegestaan x y ∧ art119_vervallen b = b.vervallen ∧
    verordeningsbepalingGeldt b = b.geldt := by
  obtain ⟨a, c, d⟩ := b
  refine ⟨rfl, by cases a <;> cases c <;> rfl, by cases a <;> cases c <;> cases d <;> rfl⟩

/-- Art. 120–121f: ingrijpen kan bij een provincie onder dezelfde voorwaarden als bij een gemeente. **Wie ingrijpt verschilt**: bij de provincie altijd de minister, bij een gemeente meestal gedeputeerde staten. -/
theorem art121_alsGemeentewet (i : Gemeentewet.Indeplaatsstelling) (d : Dag) (l : List (Dag × Option Dag)) (x y : Bool) (n : Nat) (t : Awb.Toezichtbevoegdheid) (s : Insteller) (b : Gemeentewet.Art108_Bevoegdheid) :
    art121_magUitvoeren i d = i.magUitvoeren d ∧ art121_lid3_overgenomen l d = Gemeentewet.art124_lid3_overgenomen l d ∧ (art120_voorziet s b x).map (·.orgaan.alsGemeente) = Gemeentewet.art123_voorziet s.orgaan.alsGemeente b x ∧
    art121a_lastenProvincie n d = Gemeentewet.art124c_lastenGemeente n d ∧ art121b_magIntrekken x y = Gemeentewet.art124d_magIntrekken x y ∧ toezichtambtenaarBevoegd x y t = Gemeentewet.toezichtambtenaarBevoegd x y t ∧
    art121d_lid3_beroepProvinciebestuur x = Gemeentewet.art124f_lid3_beroepGemeentebestuur x ∧ Gemeentewet.toezichthouder false .college = .gedeputeerdeStaten := by
  refine ⟨?_, ?_, by cases b <;> cases x <;> rfl, rfl, by cases x <;> cases y <;> rfl, by cases t <;> cases x <;> cases y <;> rfl, rfl, rfl⟩
  · obtain ⟨⟨b, g⟩, sp, t, a, ing, m⟩ := i
    simp only [art121_magUitvoeren, Gemeentewet.Indeplaatsstelling.magUitvoeren]
    cases g <;> cases sp <;> cases (b == Gemeentewet.Art108_Bevoegdheid.medebewind) <;> cases (a.any (· ≤ d)) <;> cases (ing.any (· ≤ d)) <;> cases (decide (t < d)) <;> rfl
  · simp only [art121_lid3_overgenomen, Gemeentewet.art124_lid3_overgenomen]
    congr 1
    funext k
    cases l[k]? <;> rfl

/-- Bezwaar en beroep: net als bij een gemeente is de ingrijper de wederpartij, hier dus altijd de minister. -/
theorem art121d_alsGemeentewet : (art121d_wederpartij true = .minister) ∧ Gemeentewet.Toezichthouder.minister.rechtsgang = ⟨.minister, .minister⟩ := ⟨rfl, rfl⟩

/-! ## Hoofdstuk IX: provinciale staten -/

/-- Art. 143–145: dezelfde verdeling van verordenende en andere bevoegdheid. -/
theorem art143_alsGemeentewet (o : Option Orgaan) (b : Gemeentewet.Art108_Bevoegdheid) (x y : Bool) : (art143_lid1_vaststeller o).alsGemeente = Gemeentewet.art147_lid1_vaststeller (o.map (·.alsGemeente)) ∧
    (art143_overigeBevoegdheid b o).alsGemeente = Gemeentewet.art147_overigeBevoegdheid b (o.map (·.alsGemeente)) ∧ art145_magVerordenen x y = Gemeentewet.art149_raadMagVerordenen x y := by
  refine ⟨by cases o <;> rfl, by cases b <;> cases o <;> rfl, rfl⟩

/-- Art. 143a, 143b, 147 en 151: initiatief, participatie en vragen. -/
theorem art143a_147_alsGemeentewet (v : Gemeentewet.Raadsvoorstel) (n : Nat) (p : Gemeentewet.Participatieregeling) (b : Gemeentewet.Art108_Bevoegdheid) (x y : Bool) (q : Gemeentewet.Raadsvraag) : magIndienen v n = v.magIndienen n ∧
    voorwaardenMogelijk v = v.voorwaardenMogelijk ∧ magBesluitenOver v x = v.magBesluiten x ∧ art147_volledig p = p.volledig ∧ art147_afdeling3_4 p = p.afdeling3_4 ∧
    art147_lid3_overneembaar b x y = Gemeentewet.art150_lid3_overneembaar b x y ∧ art151_toegestaan q = q.toegestaan := by
  refine ⟨?_, by cases v <;> rfl, by cases v <;> rfl, rfl, rfl, by cases b <;> rfl, ?_⟩
  · cases v <;> simp [magIndienen, Gemeentewet.Raadsvoorstel.magIndienen, Nat.succ_le_iff, Bool.and_comm]
  · cases q with
    | vraag => rfl
    | interpellatie a c => cases a <;> cases c <;> rfl

/-- Art. 147 met afdeling 3.4 Awb: inspraak over provinciaal beleid duurt zonder eigen regeling zes weken, als bij gemeentelijk beleid. -/
theorem art147_zesWeken : ∃ p : Gemeentewet.Participatieregeling, art147_volledig p = true ∧ art147_afdeling3_4 p = true ∧ Awb.art3_16_lid1_weken none = 6 := ⟨⟨true, true, false, true⟩, by decide⟩

/-- Art. 150: dezelfde straffen als in een gemeentelijke verordening. Een regel over de eigenaar van een fout geparkeerde auto (art. 154 lid 2 Gemeentewet) heeft de provincie niet. -/
theorem art150_alsGemeentewet (s : WetboekVanStrafrecht.Strafbedreiging) (l : List WetboekVanStrafrecht.BijkomendeStraf) : art150_maximum = Gemeentewet.art154_lid1_maximum ∧ art150_toegestaan s l = Gemeentewet.art154_lid1_toegestaan s l ∧
    art150_lid2_feitsoort = Gemeentewet.art154_lid3_feitsoort := by
  refine ⟨rfl, ?_, rfl⟩
  obtain ⟨h, g, v⟩ := s
  simp only [art150_toegestaan, Gemeentewet.art154_lid1_toegestaan]
  cases v <;> cases h <;> cases g <;> cases (l.all (· == .openbaarmakingUitspraak)) <;> simp

/-- Een bevoegdheid van provinciale staten, als de overeenkomstige van de raad. -/
def Statenbevoegdheid.alsGemeente : Statenbevoegdheid → Gemeentewet.Art156_Bevoegdheid
  | .genoemd "150" => .strafstelling
  | .genoemd "220" => .belastingheffing false
  | .genoemd _ => .financieelOfControle
  | .rechten => .belastingheffing true
  | .gehandhaafdeVerordening n => .gehandhaafdeVerordening n
  | .overig => .overig

/-- Art. 152: wat op de lijst staat, kan ook een raad niet overdragen; de rest valt gelijk uit. -/
theorem art152_alsGemeentewet (n : Bool) (a : Bool) : (art152_lid2_onderdelen.flatMap (·.2)).all (fun x => (Statenbevoegdheid.genoemd x).overdraagbaar a == Gemeentewet.art156_overdraagbaar (Statenbevoegdheid.genoemd x).alsGemeente a) = true ∧
    ([.rechten, .gehandhaafdeVerordening n, .overig] : List Statenbevoegdheid).all (fun b => b.overdraagbaar a == Gemeentewet.art156_overdraagbaar b.alsGemeente a) = true := by cases a <;> cases n <;> decide

/-- Art. 107 lid 5 en 6, 152 lid 4 en 153: wat met een overdracht meegaat, en hoe men haar vindt. -/
theorem overdracht_alsGemeentewet (v : Gemeentewet.Voorschriftsoort) (b : Bekendmakingswet.Beschikbaarstelling) : voorschriftGaatMee v = v.gaatMee ∧ overdrachtRaadpleegbaar b = Gemeentewet.overdrachtBekendgemaakt b := by
  refine ⟨by cases v <;> rfl, rfl⟩

/-- Art. 156: ook een gemeente kan haar naam veranderen, met een jaar ertussen. De provincie hoeft alleen de minister in te lichten, de gemeente ook de provincie. -/
theorem art156_alsGemeentewet (b i : Datum) (g : Bool) : art156_geldig .staten b i g = Gemeentewet.art158_geldig b i g := by simp [art156_geldig, Gemeentewet.art158_geldig]

/-- Wie bij het onderzoek is betrokken, in de woorden van de Gemeentewet. -/
def Onderzochte.alsGemeente : Onderzochte → Gemeentewet.Onderzochte
  | .statenlid => .raadslid
  | .commissaris => .burgemeester
  | .gedeputeerde => .wethouder
  | .rekenkamerlid => .rekenkamerlid
  | .commissielid i => .commissielid i.orgaan.alsGemeente
  | .ambtenaar => .ambtenaar
  | .burger => .burger

/-- Art. 151a–151f: het onderzoeksrecht van provinciale staten is dat van de raad. -/
theorem onderzoek_alsGemeentewet (o : Gemeentewet.Raadsonderzoek) (n m : Nat) (g x : Bool) (r : Gemeentewet.Onderzoeksregel) (l : List Bekendmakingswet.Beschikbaarstelling) (p : Onderzochte) (w : Gemeentewet.Weigering) (v : Gemeentewet.Verhoor)
    (s : Option WetboekVanStrafrecht.Strafbepaling) (q : Gemeentewet.Oproep) (d : Dag) : art151a_goedIngesteld o = o.goedIngesteld ∧ onderzoekscommissieBevoegd n = Gemeentewet.onderzoekscommissieBevoegd n ∧
    onderzoekLooptDoor x = Gemeentewet.onderzoekLooptDoor x ∧ onderzoeksregelGeldt g r = r.geldt g ∧ onderzoeksbesluitenRaadpleegbaar l = Gemeentewet.onderzoeksbesluitenRaadpleegbaar l ∧ p.verplicht = p.alsGemeente.verplicht ∧
    p.alleMedewerking x = p.alsGemeente.alleMedewerking x ∧ p.kanOpenbaarBelangInroepen = p.alsGemeente.kanOpenbaarBelangInroepen ∧ weigeringGerechtvaardigd w p = w.gerechtvaardigd p.alsGemeente ∧
    (art151e_lid4_bevestiger x).alsGemeente = Gemeentewet.art155e_lid4_bevestiger x ∧ art151c_verhoorInOrde v = v.inOrde ∧ art151c_lid4_deskundigeVoldoet x g = Gemeentewet.art155c_lid4_deskundigeVoldoet x g ∧
    art151c_lid9_bewijs s = Gemeentewet.art155c_lid9_bewijs s ∧ art151d_magWordenGebracht q x d = q.magWordenGebracht x d ∧ art151f_inOntwerpbegroting n m = Gemeentewet.art155f_inOntwerpbegroting n m := by
  have h1 : p.verplicht = p.alsGemeente.verplicht := by rcases p with _ | _ | _ | _ | i | _ | _ <;> first | rfl | (cases i <;> rfl)
  have h3 : p.kanOpenbaarBelangInroepen = p.alsGemeente.kanOpenbaarBelangInroepen := by rcases p with _ | _ | _ | _ | i | _ | _ <;> first | rfl | (cases i <;> rfl)
  refine ⟨?_, rfl, rfl, by cases r <;> cases g <;> rfl, rfl, h1, ?_, h3, ?_, by cases x <;> rfl, ?_, rfl, by cases s <;> rfl, ?_, ?_⟩
  · simp only [art151a_goedIngesteld, Gemeentewet.Raadsonderzoek.goedIngesteld, Nat.lt_iff_add_one_le, Nat.zero_add, Bool.and_assoc]
  · rcases p with _ | _ | _ | _ | i | _ | _ <;> cases x <;> first | rfl | (cases i <;> rfl)
  · simp only [weigeringGerechtvaardigd, Gemeentewet.Weigering.gerechtvaardigd, h1, h3]
    cases p.alsGemeente.verplicht <;> cases w.onevenredigeSchadeBeroepOfOnderneming <;> cases w.beroepsgeheim <;> cases (w.schadeEuOfStaat == some false) <;> cases w.openbaarBelang <;>
      cases p.alsGemeente.kanOpenbaarBelangInroepen <;> cases (w.bevestiging != some false) <;> rfl
  · obtain ⟨a, b, c, e, f, h, i, k⟩ := v
    simp only [art151c_verhoorInOrde, Gemeentewet.Verhoor.inOrde, onderzoekscommissieBevoegd, Gemeentewet.onderzoekscommissieBevoegd]
    cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> cases h <;> cases i <;> rfl
  · obtain ⟨a, b, c, e⟩ := q
    simp only [art151d_magWordenGebracht, Gemeentewet.Oproep.magWordenGebracht]
    cases x <;> cases a <;> cases b <;> cases c <;> rfl
  · simp only [art151f_inOntwerpbegroting, Gemeentewet.art155f_inOntwerpbegroting]; exact Bool.beq_comm

/-- **Elk gezamenlijk onderzoek van gemeenten met provincies kan op beide wetten steunen**; een onderzoek van alleen provincies alleen op de Provinciewet, en van alleen gemeenten alleen op de Gemeentewet. -/
theorem gezamenlijkOnderzoek_naastGemeentewet (o : Gemeentewet.GemeenschappelijkOnderzoek) (h : o.deelnemers.hoofdstuk = some .gemeentenProvincies) : art151g_goedIngesteld o = o.goedIngesteld ∧
    art151g_nietVanToepassing.filter (!art79l_nietVanToepassing.contains ·) = [("30", [])] ∧ art79l_nietVanToepassing.filter (!art151g_nietVanToepassing.contains ·) = [("11a", [])] := by
  refine ⟨?_, by decide, by decide⟩
  simp only [art151g_goedIngesteld, art151g_onderzoekbaar, Gemeentewet.GemeenschappelijkOnderzoek.goedIngesteld, Gemeentewet.GemeenschappelijkOnderzoek.onderzoekbaar, h]
  cases o.vorm.eigenBestuur <;> cases o.regelingDoorRaadOfStaten <;> cases o.alleRadenDoenMee <;> cases o.voorgesteld <;> cases o.onderwerpEnToelichting <;> cases (decide (3 ≤ o.leden.length)) <;> cases (o.leden.all id) <;>
    cases o.evenwichtigNaarDeelnemer <;> cases o.regelingVolledig <;> rfl

/-! ## Hoofdstuk X, XI en XIA: gedeputeerde staten, commissaris en rekenkamer -/

/-- De onderdelen van art. 158 lid 1 die ook in art. 160 lid 1 Gemeentewet staan. Waterstaatswerken (f) staan daar niet, en jaarmarkten staan alleen daar. -/
@[artikel "158" 1]
def Art158_Onderdeel.alsGemeente : Art158_Onderdeel → Option Gemeentewet.Art160_Onderdeel
  | .dagelijksBestuur => some .a
  | .voorbereidenEnUitvoeren => some .b
  | .organisatie => some .c
  | .privaatrecht => some .d
  | .procederen => some .e
  | .waterstaatswerken => none
  | .civieleVerdediging => some .f

/-- **Onder dezelfde letter staat niet altijd hetzelfde**: f is bij de provincie waterstaat en bij de gemeente civiele verdediging, g is hier civiele verdediging en daar de markt. -/
theorem art158_letters : Art158_Onderdeel.civieleVerdediging.letter = 'g' ∧ Art158_Onderdeel.civieleVerdediging.alsGemeente.map (·.letter) = some 'f' ∧ Art158_Onderdeel.waterstaatswerken.alsGemeente = none ∧
    ([.dagelijksBestuur, .voorbereidenEnUitvoeren, .organisatie, .privaatrecht, .procederen] : List Art158_Onderdeel).all (fun o => o.alsGemeente.map (·.letter) == some o.letter) = true ∧
    (Gemeentewet.art160_lid1_onderdelen.filter fun x => !([.dagelijksBestuur, .voorbereidenEnUitvoeren, .organisatie, .privaatrecht, .procederen, .waterstaatswerken, .civieleVerdediging] : List Art158_Onderdeel).any (·.alsGemeente == some x)) = [.g] := by decide

/-- Art. 167 lid 4 en 5: waar een onderdeel in beide wetten staat, geldt dezelfde plicht om vooraf in te lichten. -/
theorem voorgenomen_alsGemeentewet (o : Art158_Onderdeel) (x : Gemeentewet.Art160_Onderdeel) (h : o.alsGemeente = some x) (v i u n w : Bool) : (Voorgenomen.mk o v i u).vooraf = (Gemeentewet.Voorgenomen.mk x v i u).vooraf ∧
    (Voorgenomen.mk o v i u).magBesluiten n w = (Gemeentewet.Voorgenomen.mk x v i u).magBesluiten n w := by
  cases o <;> simp only [Art158_Onderdeel.alsGemeente, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> cases v <;> cases i <;> cases u <;> cases n <;> cases w <;> decide

/-- Art. 158–167 en 175–179: deelnemen, bewaren, overdragen, inlichten, verantwoorden en vertegenwoordigen. -/
theorem art158_179_alsGemeentewet {P : Type} [DecidableEq P] (x y z : Bool) (b : Gemeentewet.Bewaring) (o : Gemeentewet.Overdracht) (q : Gemeentewet.Inlichtingenvraag) (c p : P) (l : List P) (a : Option P) (t : Gemeentewet.Zorgplicht) :
    art158_lid2_magDeelnemen x y z = Gemeentewet.art160_lid2_magDeelnemen x y z ∧ statenVoorgehangen x y = Gemeentewet.raadVoorgehangen x y ∧ art158_lid3_zonderProcesbesluit b = b.zonderProcesbesluit ∧
    art158_lid1_e_magProcederen x y = Gemeentewet.art160_lid1_e_magProcederen x y ∧ art163_magOverdragen o = o.doorCollege ∧ moetVerstrekken x q = q.moetVerstrekken x ∧
    verantwoordingSchuldig (College.mk c l) x p = Gemeentewet.verantwoordingSchuldig (Gemeentewet.Art34_College.mk c l) x p ∧ art176_vertegenwoordiger c a = Gemeentewet.art171_vertegenwoordiger c a ∧
    art175_zietToe t = t.zietToe ∧ (art166_verantwoordelijk x).alsGemeente = Gemeentewet.art168_lid2_toegerekendAan := by
  refine ⟨by cases x <;> cases y <;> cases z <;> rfl, rfl, by cases b <;> rfl, by cases x <;> cases y <;> rfl, ?_, by cases q <;> cases x <;> rfl, by cases x <;> rfl, rfl, by cases t <;> rfl, rfl⟩
  obtain ⟨a, b, c⟩ := o; cases a <;> cases b <;> cases c <;> rfl

/-- Art. 166: wie in een gemeente kan worden gemachtigd, kan het in een provincie met dezelfde personen ook. -/
theorem art166_alsGemeentewet {P : Type} [DecidableEq P] (c : P) (l g : List P) (v : Bool) : art166_lid1_magMachtigen (College.mk c l) g v = true ↔ Gemeentewet.art168_lid1_machtigingMogelijk (Gemeentewet.Art34_College.mk c l) g v := by
  simp only [art166_lid1_magMachtigen, Gemeentewet.art168_lid1_machtigingMogelijk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem, College.leden, Gemeentewet.Art34_College.leden, and_assoc]
  simp

/-- **De commissaris houdt volgens zijn ambtsinstructie ook de hand aan burgemeestersbenoemingen**: art. 81bis Gemeentewet noemt daarvoor de artikelen; een verstoorde verhouding (art. 61b) hoort daarbij en is ook onderdeel c van art. 182. -/
theorem art182_naastGemeentewet81bis : ["61", "61a", "61b", "78"].all Gemeentewet.art81bis_ambtsinstructie.contains = true ∧ Rijkstaak.bemiddeling.mag = true ∧ verantwoordingAan (some .bemiddeling) = .minister := by decide

/-- Het aandelenbezit wordt gelijk beoordeeld, zolang de vennootschap aandelen heeft uitgegeven of de provincie er een bezit. -/
theorem aandelen_alsGemeentewet (a : Gemeentewet.Aandelen) : aandelenOnderdeel a = a.onderdeel := by
  obtain ⟨g, e, o⟩ := a
  unfold aandelenOnderdeel Gemeentewet.Aandelen.onderdeel
  by_cases h0 : e = 0
  · subst h0; simp
  · have h1 : 0 < e := Nat.pos_of_ne_zero h0
    by_cases h2 : g < 2 * e
    · simp [h0, h2]
    · by_cases h3 : 0 < o
      · simp [h0, h1, h2, h3, Nat.succ_le_of_lt h3]
      · have : o = 0 := by omega
        simp [h0, h2, this]

/-- Art. 183–186a: de rekenkamer van de provincie onderzoekt en rapporteert als die van een gemeente. -/
theorem rekenkameronderzoek_alsGemeentewet (v : Gemeentewet.Onderzoeksvraag) (x y z : Bool) (i : Gemeentewet.Instelling) (s : Gemeentewet.Instellingsstap) (r : Gemeentewet.Rekenkamerrapport) (o : Gemeentewet.Rapportontvanger) (j : Nat) (d : Datum)
    (l : List (Bool × Bool)) : art183_voorRekenkamer v = v.voorRekenkamer ∧ art183_stelIn x y z = Gemeentewet.art182_stelIn x y z ∧ art184_magOnderzoeken x y z = Gemeentewet.art183_magOnderzoeken x y z ∧
    art184_lid2_moetInlichten x y = Gemeentewet.art183_lid2_moetInlichten x y ∧ instellingOnderzoekbaar i x y = i.onderzoekbaar x y ∧ stapToegestaan i s = s.toegestaan i ∧ rapportInOrde r = r.inOrde ∧ kanKrijgen x y o = o.kanKrijgen x y ∧
    art186_lid4_tijdig j d = Gemeentewet.art185_lid4_tijdig j d ∧ art186a_volledig l = Gemeentewet.art185a_volledig l := by
  refine ⟨by cases v <;> rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl, rfl, ?_, ?_, ?_, by cases o <;> cases x <;> cases y <;> rfl, rfl, rfl⟩
  · cases i <;> simp only [instellingOnderzoekbaar, Gemeentewet.Instelling.onderzoekbaar, aandelen_alsGemeentewet] <;> cases x <;> cases y <;> simp [Bool.and_comm]
  · cases s with
    | inlichtingen => rfl
    | documentenVorderen _ => rfl
    | onderzoekTerPlaatse a b c => cases i <;> simp only [stapToegestaan, Gemeentewet.Instellingsstap.toegestaan, aandelen_alsGemeentewet, Bool.or_comm]
    | beleidsonderzoek a b c => cases i <;> cases a <;> cases b <;> cases c <;> rfl
  · obtain ⟨a, b, c, d⟩ := r; cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Wetgeving.Provinciewet
