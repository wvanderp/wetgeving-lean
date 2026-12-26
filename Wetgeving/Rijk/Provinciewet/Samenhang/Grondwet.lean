import Wetgeving.Rijk.Gemeentewet.Samenhang.Grondwet
import Wetgeving.Rijk.Provinciewet.H04.Commissaris
import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H09.Staten
import Wetgeving.Rijk.Provinciewet.H11.Commissaris
import Wetgeving.Rijk.Provinciewet.H15.Verordening
import Wetgeving.Rijk.Provinciewet.H17.Goedkeuring
import Wetgeving.Rijk.Provinciewet.H18.Vernietiging
import Wetgeving.Rijk.Provinciewet.Samenhang.Kieswet

/-!
# De Provinciewet binnen hoofdstuk 7 van de Grondwet

Elke stelling rekent met het artikel uit de Provinciewet én met dat uit de Grondwet. De Provinciewet is een formele wet; wat zij zelf regelt, heeft voor de Grondwet de grondslag `.wet`
(`Gemeentewet.zelfGeregeld`).
-/

namespace Wetgeving.Provinciewet

open Gemeentewet (zelfGeregeld)

/-! ## Art. 125 Grondwet: organen en openbaarheid -/

/-- Welk orgaan van art. 125 Grondwet dit provinciale orgaan is. -/
def Orgaan.grondwettelijk : Orgaan → Grondwet.Bestuursorgaan
  | .staten => .vertegenwoordiging
  | .gedeputeerdeStaten => .college
  | .commissaris => .eenhoofdig

/-- Art. 6 noemt precies de bestuursorganen van art. 125 Grondwet, met provinciale staten, die aan het hoofd staan, voorop. -/
theorem art6_grondwet125 : (∀ b, Grondwet.art125_bestuur b = art6_organen.any (·.grondwettelijk == b)) ∧ art6_organen.head?.map (·.grondwettelijk) = some Grondwet.art125_lid1_hoofd := by
  refine ⟨fun b => ?_, rfl⟩
  cases b <;> decide

/-- **Een besloten statenvergadering is er alleen op een grond die de wet zelf noemt**: een tiende van de aanwezigen of de voorzitter vraagt erom, en provinciale staten beslissen ertoe. Zonder wettelijke grond laat
art. 125 lid 1 Grondwet beslotenheid niet toe. -/
theorem art23_grondwet125 (getekend verzoekers : Nat) (voorzitter staten : Bool) (h : art23_besloten (art23_lid2_deurenDicht getekend verzoekers voorzitter) staten = true) :
    (staten = true ∧ (0 < verzoekers ∧ getekend ≤ 10 * verzoekers ∨ voorzitter = true)) ∧ Grondwet.art125_lid1_beslotenToegestaan .wet = true ∧ Grondwet.art125_lid1_beslotenToegestaan .geen = false := by
  refine ⟨?_, by decide, by decide⟩
  simp only [art23_besloten, art23_lid2_deurenDicht, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, h.1.imp And.symm id⟩

/-! ## Art. 124, 126 en 127 Grondwet: autonomie, ambtsinstructie en verordeningen -/

/-- **Alleen voor de eigen huishouding is de provincie bevoegd zonder dat een wet iets vordert**, en juist daar kan het Rijk geen aanwijzing geven. Art. 105 en art. 124 Grondwet verdelen hetzelfde. -/
theorem art105_grondwet124 (b : Gemeentewet.Art108_Bevoegdheid) : (Grondwet.art124_bevoegd (b.grondwettelijk .geen) = true ↔ b = .autonomie) ∧
    (Grondwet.art124_bevoegd (b.grondwettelijk .geen) = !art105_lid2_aanwijzingMogelijk b true) := by cases b <;> decide

/-- **De ambtsinstructie van de commissaris rust op art. 126 Grondwet**, dat vraagt dat de wet zelf hem ermee belast. Art. 182 doet dat; de inhoud mag dan in een algemene maatregel van bestuur. Andere taken kan alleen de wet toevoegen. -/
theorem art182_grondwet126 (t : Rijkstaak) (b : Bool) : Grondwet.art126_ambtsinstructie.nageleefd (zelfGeregeld t.mag) = true ∧ Grondwet.art126_ambtsinstructie.nageleefd (some .krachtensWet) = false ∧
    (Rijkstaak.andere b).mag = b := by
  refine ⟨?_, by decide, rfl⟩
  cases h : t.mag <;> rfl

/-- Zonder toekenning wijst art. 143 lid 1 het enige orgaan aan dat volgens art. 127 Grondwet dan verordeningen mag vaststellen: provinciale staten. -/
theorem art143_grondwet127 (o : Orgaan) : Grondwet.art127_magVaststellen o.grondwettelijk false false = true ↔ o = art143_lid1_vaststeller none := by cases o <;> decide

/-- Kent de wet, of kennen provinciale staten krachtens de wet, de bevoegdheid aan een ander orgaan toe, dan laat art. 127 Grondwet ook dat toe. -/
theorem art143_grondwet127_toekenning (toegekendAan : Option Orgaan) (bijWet doorStaten : Bool) (h : toegekendAan.isSome = true → (bijWet || doorStaten) = true) :
    Grondwet.art127_magVaststellen (art143_lid1_vaststeller toegekendAan).grondwettelijk bijWet doorStaten = true := by
  cases toegekendAan with
  | none => rfl
  | some o =>
    have h := h rfl
    cases bijWet <;> cases doorStaten <;> simp_all [Grondwet.art127_magVaststellen]

/-! ## Art. 129 Grondwet: het lidmaatschap van provinciale staten -/

/-- **Art. 10 is precies wat art. 129 lid 1 Grondwet eist**, niet meer en niet minder: Nederlander, ingezetene van de provincie en verder de vereisten voor de Tweede Kamer. -/
theorem art10_grondwet129 {G : Type} (p : Kieswet.Persoon G) (provincie : G → Bool) (d : Datum) (hv : p.ontzettingenMogelijk) :
    art10_vereisten p provincie d = Grondwet.art129_lid1_kiesgerechtigd (p.alsKiezer d) (p.woontIn provincie) d := by
  rw [art10_kieswetB2, Kieswet.art_B2_grondwet129 provincie p ⟨d, d⟩ hv]

/-- **Een niet-Nederlander kan geen statenlid worden, en de wet mag dat ook niet veranderen**: art. 130 Grondwet noemt alleen de gemeenteraad. -/
theorem art10_grondwet130 {G : Type} (p : Kieswet.Persoon G) (provincie : G → Bool) (d : Datum) (h : p.nederlander = false) (g : Grondwet.Grondslag) (k : Grondwet.Kiezer) (i : Bool) :
    art10_vereisten p provincie d = false ∧ Grondwet.art130_toekenningToegestaan .provincialeStaten g k i d = false := by
  simp [art10_vereisten, h, Grondwet.art130_toekenningToegestaan, Grondwet.art130_nietNederlanderMogelijk]

/-- Art. 129 lid 5 Grondwet verplicht de wet zelf onverenigbare betrekkingen aan te wijzen. Art. 13 doet dat; een lagere regeling zou niet genoeg zijn. -/
theorem art13_grondwet129 (b : Betrekking) (h : onverenigbaar .statenlid b = true) : Grondwet.art129_lid5_onverenigbaar.nageleefd (zelfGeregeld (onverenigbaar .statenlid b)) = true ∧
    Grondwet.art129_lid5_onverenigbaar.nageleefd none = false ∧ Grondwet.art129_lid5_onverenigbaar.nageleefd (some .krachtensWet) = false := by rw [h]; decide

/-- Alleen handelingen die de wet zelf verbiedt, kunnen een statenlid zijn plaats kosten. De gedragscode van provinciale staten berust slechts op de wet, dus overtreding daarvan niet. -/
theorem art15_grondwet129 : Grondwet.art129_lid5_verwantschapEnHandelingen.nageleefd (zelfGeregeld (art15_verboden .advocaatOfAdviseurInGeschil false)) = true ∧ Ambt.statenlid.gedragscodeDoorStaten = true ∧
    Grondwet.art129_lid5_verwantschapEnHandelingen.nageleefd (some .krachtensWet) = false := by decide

/-! ## Art. 131 Grondwet: de commissaris -/

/-- Bepaalt de Provinciewet zelf de wijze? Aanstelling: de stappen van art. 61; schorsing: art. 62; ontslag: art. 61b. -/
@[artikel "61", artikel "61b" 1, artikel "62" 1]
def wijzeBepaald (dag : Dag) : Gemeentewet.Ambtshandeling → Bool
  | .aanstellen => Benoemingsstap.volgorde.contains .aanbeveling
  | .schorsen => art62_buitenFunctie { omtrentSchorsing := some (dag, true) } dag
  | .ontslaan => art61b_lid1_kanOntslaan false true

/-- **Aanstelling, schorsing en ontslag van de commissaris regelt de wet zelf, zoals art. 131 Grondwet eist.** Alleen nadere regels over de procedure kunnen in een AMvB (art. 61d); de wijze zelf niet. -/
theorem art61_grondwet131 (a : Gemeentewet.Ambtshandeling) (dag : Dag) : Grondwet.art131_wijze.nageleefd (zelfGeregeld (wijzeBepaald dag a)) = true ∧
    Grondwet.art131_procedureregels.nageleefd (art61d_grondslag true) = true ∧ Grondwet.art131_procedureregels.nageleefd (art61d_grondslag false) = true ∧
    Grondwet.art131_wijze.nageleefd (art61d_grondslag true) = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  cases a
  · rfl
  · simp [wijzeBepaald, art62_buitenFunctie, Option.filter, zelfGeregeld, Grondwet.Opdracht.nageleefd, Grondwet.art131_wijze, Grondwet.Wetsterm.toegestaan, Grondwet.Wetsterm.delegatie, Grondwet.bijDeWet]
  · rfl

/-! ## Art. 132 Grondwet: toezicht en belastingen -/

/-- Elke goedkeuringseis die art. 253 toelaat, mag ook volgens art. 132 lid 3 Grondwet. Omgekeerd niet: de Grondwet laat ook een eis krachtens de wet toe. -/
theorem art253_grondwet132 (g : Grondwet.Grondslag) : (art253_grondslagGeldig g = true → Grondwet.art132_lid3_goedkeuringVereist g = true) ∧ (Grondwet.art132_lid3_goedkeuringVereist g = true ∧ art253_grondslagGeldig g = false ↔ g = .krachtensWet) := by
  cases g <;> decide

/-- **Elke vernietiging die art. 261 toelaat, mag van art. 132 lid 4 Grondwet**: bij koninklijk besluit, en alleen wegens strijd met het recht of het algemeen belang. De minister kan een provinciaal besluit niet zelf vernietigen. -/
theorem art261_grondwet132 (s : Gemeentewet.Beslissingssoort) (bijKoninklijkBesluit : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) (h : art261_kanVernietigen s bijKoninklijkBesluit b g dag = true) :
    Grondwet.vernietigingToegestaan .provincie bijKoninklijkBesluit (Gemeentewet.vernietigingsgrondGrondwet g) = true ∧ art261_kanVernietigen s false b g dag = false := by
  simp only [art261_kanVernietigen, Bool.and_eq_true] at h
  refine ⟨?_, by simp [art261_kanVernietigen]⟩
  cases g <;> simp_all [Grondwet.vernietigingToegestaan, Gemeentewet.vernietigingsgrondGrondwet]

/-- **Welke belastingen een provincie heft, bepaalt de wet zelf** (art. 132 lid 6 Grondwet): alleen die van art. 221. Een belasting die alleen op een lagere regeling rust, kan niet. -/
theorem art221_grondwet132 (b : ProvincialeBelasting) : Grondwet.art132_lid6_belastingen.nageleefd (zelfGeregeld (art221_lid1_magHeffen (some b) false)) = true ∧ art221_lid1_magHeffen none false = false ∧
    Grondwet.art132_lid6_belastingen.nageleefd (some .krachtensWet) = false := by cases b <;> decide

/-- **De minister mag voorzien als de provincie een taak van het Rijk laat liggen, maar haar bestuur niet opzijzetten.** Zo blijft art. 121 binnen de eerste zin van art. 132 lid 5 Grondwet. -/
theorem art121_grondwet132 (i : Gemeentewet.Indeplaatsstelling) (dag : Dag) (h : art121_magUitvoeren i dag = true) : Grondwet.art132_lid5_voorziening i.verwaarlozing.grondwettelijk = (true, false) := by
  simp only [art121_magUitvoeren, Bool.and_eq_true] at h
  simp [Gemeentewet.Taakverwaarlozing.grondwettelijk, h.1.1.1, h.1.1.2, Grondwet.art132_lid5_voorziening]

end Wetgeving.Provinciewet
