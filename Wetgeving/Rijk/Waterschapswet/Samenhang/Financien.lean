import Wetgeving.Rijk.Provinciewet.H13.Jaarrekening
import Wetgeving.Rijk.Provinciewet.H14.Controle
import Wetgeving.Rijk.Provinciewet.H15.Invordering
import Wetgeving.Rijk.Waterschapswet.H13.Kosten
import Wetgeving.Rijk.Waterschapswet.H15.Controle
import Wetgeving.Rijk.Waterschapswet.H18.Invordering

/-!
# Het geld en de belastingen van waterschap, provincie en gemeente naast elkaar (titel IV)

Per regel staat hier het bewijs dat de drie wetten hetzelfde zeggen, of waar zij verschillen.
-/

namespace Wetgeving.Waterschapswet

/-! ## Begroting en jaarrekening -/

/-- Een waterschapsbegroting waarin alles structureel en reëel is, als die van een gemeente. -/
def Begroting.alsGemeente (b : Begroting) : Gemeentewet.Begroting := ⟨b.jaar, ⟨b.dit.baten, b.dit.lasten, true⟩, b.volgende.map fun j => ⟨j.baten, j.lasten, true⟩⟩

/-- **Een waterschap mag een gat dichten met eenmalig geld, een gemeente niet.** Is alles structureel en reëel, dan is de eis dezelfde. Verkoopt een waterschap voor tien miljoen grond om een structureel tekort te dekken, dan is zijn begroting toch in evenwicht. -/
theorem evenwicht_naastGemeentewet (b : Begroting) : b.evenwichtVoldoet = b.alsGemeente.evenwichtVoldoet ∧ (Begroting.mk 2027 ⟨100, 100⟩ [] none).evenwichtVoldoet = true ∧ (Gemeentewet.Begroting.mk 2027 ⟨90, 100, true⟩ []).evenwichtVoldoet = false := by
  refine ⟨?_, by decide, by decide⟩
  have hj : ∀ j : Begrotingsjaar, (Gemeentewet.Begrotingsjaar.mk j.baten j.lasten true).inEvenwicht = j.inEvenwicht := fun j => by simp [Gemeentewet.Begrotingsjaar.inEvenwicht, Begrotingsjaar.inEvenwicht]
  simp only [Begroting.evenwichtVoldoet, Gemeentewet.Begroting.evenwichtVoldoet, Begroting.herstelAannemelijk, Gemeentewet.Begroting.herstelAannemelijk, Begroting.alsGemeente, hj, List.getLast?_map]
  cases b.volgende.getLast? <;> simp [hj]

/-- **Een begroting die een provincie onder toezicht van de minister zou brengen, kan een waterschap gewoon uitvoeren.** Wie zijn begroting niet sluitend krijgt, heeft bij een gemeente of provincie goedkeuring nodig; bij een waterschap bestaat die goedkeuring niet. Wel
moet zij twee weken later binnen zijn dan bij een provincie: 30 november in plaats van 14 november. -/
theorem begroting_zonderGoedkeuring (v : Dag) : Provinciewet.goedkeuringNodig { inEvenwicht := false, herstelAannemelijk := false, mededeling := some ⟨2026, 12, 1⟩ } 2027 ⟨2027, 1, 2⟩ = true ∧ (Begroting.mk 2027 ⟨90, 100⟩ [⟨90, 100⟩] none).evenwichtVoldoet = false ∧
    art101_inzendenUiterlijk 2027 v = min (v + weken 2) (Datum.nr ⟨2026, 11, 30⟩) ∧ Datum.nr ⟨2026, 11, 30⟩ = Datum.nr ⟨2026, 11, 14⟩ + 16 := ⟨rfl, by decide, rfl, by decide +kernel⟩

/-- Beraadslagen, vaststellen, wijzigen en de jaarrekening gaan als bij de provincie, met dezelfde termijnen. -/
theorem jaarrekening_alsProvinciewet (k b : Dag) (s x y z : Bool) (j : Gemeentewet.Jaarrekeningbehandeling) (n : Nat) (d : Datum) (u : Gemeentewet.Verantwoordingsstuk) : beraadslagingToegestaan k b s = Provinciewet.beraadslagingToegestaan k b s ∧ magVaststellen j d = Provinciewet.magVaststellen j d ∧
    indemniteitsvoorstelUiterlijk j = Provinciewet.indemniteitsvoorstelUiterlijk j ∧ art107_tijdig n k b = Provinciewet.art204_tijdig n k b ∧ art106_ontlast x y z = Provinciewet.art203_ontlast x y z ∧ art107a_doorGedeputeerdeStaten x y = Provinciewet.art205_doorMinister x y ∧
    vanDagelijksBestuur u = Provinciewet.vanGedeputeerdeStaten u ∧ art102_magWijzigen n d = Provinciewet.art196_magWijzigen n d := by
  refine ⟨Bool.or_comm .., ?_, rfl, rfl, rfl, by cases x <;> cases y <;> rfl, by cases u <;> rfl, rfl⟩
  obtain ⟨a, b, c, e⟩ := j
  cases c <;> simp [magVaststellen, Provinciewet.magVaststellen]

/-- **Bij spoed kan een gemeente of provincie buiten de begroting om uitgeven, een waterschap niet.** Zonder spoed is de grens gelijk. -/
theorem lasten_naastProvinciewet (b a n : Nat) : Provinciewet.art193_lid3_magLasten b a n true = true ∧ Provinciewet.art193_lid3_magLasten b a n false = art99_lid4_magLasten b a n ∧ art99_lid4_magLasten 100 100 1 = false := by
  refine ⟨by simp [Provinciewet.art193_lid3_magLasten], by simp [Provinciewet.art193_lid3_magLasten, art99_lid4_magLasten], by decide⟩

/-- Wat een waterschap goed genoeg controleert, kan bij een provincie tekortschieten: daar telt ook de tabel van fouten bij specifieke uitkeringen, en het geld van het Rijk. Omgekeerd voldoet een provinciale controle altijd. -/
theorem controle_naastProvinciewet (v : Gemeentewet.Accountantsverklaring) (c : Gemeentewet.Accountantscontrole) (a b x y : Bool) (i : Bool) : (Provinciewet.verklaringGoedkeurend v = true → verklaringGoedkeurend v = true) ∧ (Provinciewet.controleInOrde c i = true → controleInOrde c = true) ∧
    financieleVerordeningVolledig a b x y = Provinciewet.financieleVerordeningVolledig a b x y ∧ controleInOrde ⟨true, true, .registeraccountant, true, false, true⟩ = true ∧ Provinciewet.controleInOrde ⟨true, true, .registeraccountant, true, false, true⟩ i = false := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, rfl, rfl⟩
  · simp only [Provinciewet.verklaringGoedkeurend, verklaringGoedkeurend, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.2, h.1.1.2⟩, h.1.1.1⟩
  · simp only [Provinciewet.controleInOrde, controleInOrde, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩

/-! ## Heffing en invordering -/

/-- **De Waterschapswet heft als de Gemeentewet, niet als de Provinciewet.** Alleen bij de provincie kan een belastingplichtige kiezen tussen digitaal en papier (art. 3a Algemene wet inzake rijksbelastingen); bij het waterschap en de gemeente is dat artikel uitgezet. -/
theorem art126_alsGemeentewet : art126_buitenToepassing = Gemeentewet.art236_buitenToepassing ∧ art126_ledenBuitenToepassing = Gemeentewet.art236_ledenBuitenToepassing ∧ art126_buitenToepassing.filter (!Provinciewet.art228_buitenToepassing.contains ·) = ["3a"] ∧
    art126_bovendienAndereWijze = Provinciewet.art228_bovendienAndereWijze ∧ awrGeldt .aanslag "3a" 1 = false ∧ Provinciewet.awrGeldt .aanslag "3a" 1 = true := by decide

/-- **Van de drie zet alleen de Provinciewet de kwijtschelding voor gedupeerden van de toeslagenaffaire uit.** -/
theorem art138_naastProvinciewet : Provinciewet.art232_buitenToepassing.filter (!art138_buitenToepassing.contains ·) = ["26a"] ∧ art138_buitenToepassing.filter (!Provinciewet.art232_buitenToepassing.contains ·) = ["7c"] := by decide

/-- De regels over heffing zijn verder die van de Provinciewet, artikel voor artikel. -/
theorem heffing_alsProvinciewet (w : Gemeentewet.Heffingswijze) (a : Gemeentewet.Aangifte) (x y z u : Bool) (o : Option Bool) (n : Nat) (p q : Option Nat) (d : Dag) (e : Option (Dag × Dag)) (g h : Gemeentewet.Aanslag Nat) : heffingswijzeToegestaan w = Provinciewet.heffingswijzeToegestaan w ∧
    art125a_lid1_inOrde w x y z u = Provinciewet.art227d_lid1_inOrde w x y z u ∧ art125a_dagtekening p d = Provinciewet.art227d_dagtekening p d ∧ aangifteGedaan a o = Provinciewet.aangifteGedaan a o ∧ aangiftetermijn n p q x = Provinciewet.aangiftetermijn n p q x ∧
    art132_uiterlijk d e = Provinciewet.art229_uiterlijk d e ∧ art129_verenigbaar g h = Provinciewet.art228c_verenigbaar g h ∧ art133_vrijstelling x y z = Provinciewet.art229a_vrijstelling x y z ∧ art126a_terugTeHalen .algemeneWet = Provinciewet.art230_terugTeHalen .algemeneWet := by
  refine ⟨by cases w <;> rfl, ?_, by cases p <;> rfl, by cases a <;> rfl, rfl, rfl, Bool.and_comm .., ?_, rfl⟩
  · cases w <;> cases x <;> cases y <;> cases z <;> cases u <;> rfl
  · cases x <;> cases y <;> cases z <;> rfl

/-- Invorderen gaat ook gelijk. **Alleen in Caribisch Nederland heeft een waterschap geen deurwaarder tot zijn dienst**, en nadere regels kunnen niet in een ministeriële regeling staan. -/
theorem invordering_alsProvinciewet (s r t : Nat) (b : Gemeentewet.Kwijtscheldingsbeleid) (l : List Nat) (o : Option (List Nat)) (x y z : Bool) (d : Dag) (v : Option Dag) : kwijtschelding s r b = Provinciewet.kwijtschelding s r b ∧ art142_verhaal s r l o = Provinciewet.art232c_verhaal s r l o ∧
    art142_lid4_beroep x y z = Provinciewet.art232c_lid4_beroep x y z ∧ art142_verhaalbaar x s r = Provinciewet.art232c_verhaalbaar x s r ∧ art141_verrekend s t x = Provinciewet.art232b_verrekend s t x ∧ art139_betaaldag d v = Provinciewet.art232a_betaaldag d v ∧
    art143_buitenToepassing = Provinciewet.art232d_buitenToepassing ∧ (Provinciewet.deurwaarders .bes).length = 2 ∧ art147_aanvulling false true true = false ∧ Provinciewet.NadereRegel.aanvullingHeffing.toegestaan true true = true := by
  refine ⟨by cases b <;> rfl, rfl, rfl, rfl, rfl, by cases v <;> rfl, rfl, by decide, rfl, rfl⟩

/-- Elke rijksfunctionaris heeft bij het waterschap dezelfde plaatsvervanger als bij de gemeente; alleen kan de deurwaarder ook een gerechtsdeurwaarder zijn. -/
theorem functionaris_alsGemeentewet (r : Gemeentewet.Rijksorgaan) (o : Orgaan) (a : Gemeentewet.Belastingambtenaar) : (waterschapsfunctionaris r = .orgaan o → r.gemeentelijk = .orgaan o.alsGemeente) ∧ (waterschapsfunctionaris r = .belastingambtenaar a → r.gemeentelijk = .belastingambtenaar a) := by
  rcases r with _ | (_ | _) | _ | _ | _ <;> cases o <;> cases a <;> decide

/-- **Een gemeente kent twaalf belastingen, een provincie drie, een waterschap vijf.** Rechten en precario hebben zij alle drie; op leges mag geen van hen winst maken, maar alleen bij gemeente en provincie telt de btw als last. -/
theorem rechten_naastProvinciewet : art115_lid3_toegestaan [⟨121, 100⟩] = false ∧ Provinciewet.art225_toegestaan [⟨121, 100, 0, 21⟩] = true ∧ Provinciewet.ProvincialeBelasting.alle.length = 3 ∧
    ([.precario, .rechten, .watersysteemheffing, .wegenheffing, .zuiveringsheffing] : List Waterschapsbelasting).all (fun b => art113_magHeffen (some b) false) = true := by decide

end Wetgeving.Waterschapswet
