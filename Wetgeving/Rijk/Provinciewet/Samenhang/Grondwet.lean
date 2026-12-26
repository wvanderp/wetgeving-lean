import Wetgeving.Rijk.Gemeentewet.Samenhang.Grondwet
import Wetgeving.Rijk.Provinciewet.H04.Commissaris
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

end Wetgeving.Provinciewet
