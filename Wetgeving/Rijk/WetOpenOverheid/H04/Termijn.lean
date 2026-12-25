import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Beslistermijn
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.NietTijdig
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraak

/-!
# Wet open overheid, art. 4.2a, 4.4, 8.2 en 8.4: op tijd beslissen

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

De berekening van de termijn en van de opschorting komt uit de Awb. De laatste dag schuift door volgens de Algemene termijnenwet.
-/

namespace Wetgeving.WetOpenOverheid

open Wetgeving.AlgemeneTermijnenwet (verschuif einddag_nietVroeger)

/-! ## De beslistermijn (art. 4.4 lid 1–4) -/

/-- Art. 4.4 lid 1 en 2: vier weken, en met verdaging ten hoogste twee weken meer. -/
@[artikel "4.4" 1, artikel "4.4" 2]
def art4_4_dagen (verdaagdeWeken : Nat) : Nat := weken (4 + min verdaagdeWeken 2)

/-- Art. 4.4 lid 2: de verdaging is geldig. De omvang of ingewikkeldheid rechtvaardigt haar, en de verzoeker hoort het schriftelijk en
gemotiveerd voor het einde van de eerste termijn. -/
@[artikel "4.4" 2]
def art4_4_lid2_geldig (gerechtvaardigd schriftelijkGemotiveerd : Bool) (eindeEersteTermijn meegedeeld : Dag) : Bool :=
  gerechtvaardigd && schriftelijkGemotiveerd && decide (meegedeeld ≤ eindeEersteTermijn)

/-- Art. 4.4 lid 3: de opschorting terwijl belanghebbenden hun zienswijze geven (art. 4:8 Awb). Zij loopt van de dag na de mededeling aan de
verzoeker tot en met de dag van de zienswijze of het einde van de termijn daarvoor. De Awb telt bij een aanvulling (art. 4:15 lid 1) net zo,
maar daar telt de laatste dag weer mee; daarom hier een dag later. -/
@[artikel "4.4" 3]
def art4_4_lid3_opschorting (meegedeeld : Dag) (zienswijzeOfEinde : Option Dag) : Awb.Opschorting :=
  .aanvulling meegedeeld (zienswijzeOfEinde.map (· + 1))

/-- De eerste en de laatste dag van de opschorting tellen allebei niet mee voor de beslistermijn. -/
theorem art4_4_lid3_grenzen (m z d : Dag) :
    (art4_4_lid3_opschorting m (some z)).geldtOp d = true ↔ m < d ∧ d ≤ z := by
  have k : ∀ m z d : Nat, (m + 1 ≤ d ∧ d < z + 1) ↔ (m < d ∧ d ≤ z) := by omega
  rw [← k]
  show (decide (m + 1 ≤ d) && decide (d < z + 1)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- Art. 4.4 lid 1 tot en met 3: de laatste dag om te beslissen, gezocht tot en met dag `tot`. Andere opschortingen komen uit art. 4:15 Awb. -/
@[artikel "4.4" 1, artikel "4.4" 2, artikel "4.4" 3]
def art4_4_uitersteDag (ontvangen : Dag) (verdaagdeWeken : Nat) (opschortingen : List Awb.Opschorting) (tot : Dag) : Option Dag :=
  (Awb.art4_15_einddag ontvangen (art4_4_dagen verdaagdeWeken) opschortingen tot).map verschuif

/-- Zonder opschorting telt elke dag. -/
theorem einddag_zonderOpschorting (o n tot : Nat) (hn : n ≠ 0) (h : o + n ≤ tot) : Awb.art4_15_einddag o n [] tot = some (o + n) := by
  have h1 : n - 1 < tot - o := by omega
  have h2 : (List.range' (o + 1) (tot - o)).filter (fun _ => true) = List.range' (o + 1) (tot - o) :=
    List.filter_eq_self.2 fun _ _ => rfl
  simp only [Awb.art4_15_einddag, hn, ite_false, List.any_nil, Bool.not_false, h2]
  rw [List.getElem?_range' h1]
  congr 1; omega

/-- **Zonder opschorting valt het besluit uiterlijk vier weken na ontvangst, en met verdaging zes**, afgezien van een weekend of feestdag. Een
langere verdaging helpt het bestuursorgaan niet. -/
theorem art4_4_vierOfZesWeken (o v tot : Nat) (h : o + 42 ≤ tot) :
    art4_4_uitersteDag o 0 [] tot = some (verschuif (o + 28)) ∧
      (2 ≤ v → art4_4_uitersteDag o v [] tot = some (verschuif (o + 42))) := by
  refine ⟨?_, fun hv => ?_⟩
  · simp only [art4_4_uitersteDag, art4_4_dagen, weken]
    rw [einddag_zonderOpschorting] <;> first | rfl | omega
  · have : min v 2 = 2 := by omega
    simp only [art4_4_uitersteDag, art4_4_dagen, weken, this]
    rw [einddag_zonderOpschorting] <;> first | rfl | omega

/-- Art. 4.4 lid 4: na de zienswijze hoort de verzoeker zo spoedig mogelijk welke termijn nog rest. -/
@[artikel "4.4" 4]
def art4_4_lid4_mededelingNodig (zienswijzeOfEinde : Option Dag) : Bool := zienswijzeOfEinde.isSome

/-- **Hier vraagt de Woo meer dan de Awb.** Na een aanvulling hoeft een bestuursorgaan niet te zeggen hoeveel tijd er nog is (art. 4:15 lid 4 Awb); na een
zienswijze over een Woo-verzoek wel. -/
theorem art4_4_lid4_meerDanAwb (m z : Dag) :
    (art4_4_lid3_opschorting m (some z)).eindmededelingVereist = false ∧ art4_4_lid4_mededelingNodig (some z) = true := ⟨rfl, rfl⟩

/-- Art. 4.2a: bij een te omvangrijk verzoek overlegt het bestuursorgaan voor het einde van de termijn van art. 4.4 lid 1 over de
volgorde. Het artikel geeft geen extra tijd. -/
@[artikel "4.2a"]
def art4_2a_voldaan (teOmvangrijk : Bool) (overleg : Option Dag) (eindeTermijn : Dag) : Bool :=
  !teOmvangrijk || overleg.any fun d => decide (d ≤ eindeTermijn)

/-- **Voor overleg en verdaging geldt dezelfde uiterste dag:** het einde van de eerste vier weken. Wie dan nog niets liet horen, is voor allebei te laat. -/
theorem art4_2a_zelfdeDag (einde d : Dag) : art4_2a_voldaan true (some d) einde = art4_4_lid2_geldig true true einde d := by
  simp [art4_2a_voldaan, art4_4_lid2_geldig]

/-! ## Wanneer de informatie komt (art. 4.4 lid 5 en 6) -/

/-- Een besluit om informatie te verstrekken (art. 4.4 lid 5). -/
@[artikel "4.4" 5]
structure Verstrekkingsbesluit where
  bekendgemaakt : Dag
  /-- Naar verwachting heeft een belanghebbende bezwaar. -/
  bezwaarVerwacht : Bool
  /-- Er is om een voorlopige voorziening verzocht (art. 8:81 Awb). Binnenin de dag van de uitspraak of intrekking, als die er al is. -/
  voorziening : Option (Option Dag) := none
  deriving DecidableEq, Repr

/-- Art. 4.4 lid 5: de dag van verstrekking als de voorzieningenrechter niets verbiedt; `none` zolang op hem wordt gewacht. -/
@[artikel "4.4" 5]
def Verstrekkingsbesluit.verstrekkingOp (b : Verstrekkingsbesluit) : Option Dag :=
  let gewoon := if b.bezwaarVerwacht then b.bekendgemaakt + weken 2 else b.bekendgemaakt
  match b.voorziening with
  | none => some gewoon
  | some klaar => klaar.map (max gewoon)

/-- **Wie openbaarmaking wil tegenhouden, heeft aan bezwaar niet genoeg.** De informatie komt vrij na twee weken, terwijl de bezwaartermijn van
art. 6:7 Awb dan nog loopt. Alleen een verzoek aan de voorzieningenrechter houdt haar tegen. -/
theorem art4_4_lid5_bezwaarTeLaat (b : Verstrekkingsbesluit) (l d : Dag) (hv : b.voorziening = none)
    (hl : Awb.art6_8_laatsteDag b.bekendgemaakt = some l) (hd : b.verstrekkingOp = some d) :
    d < l ∧ ({ b with voorziening := some none } : Verstrekkingsbesluit).verstrekkingOp = none := by
  have := einddag_nietVroeger _ _ _ hl
  refine ⟨?_, rfl⟩
  simp only [Verstrekkingsbesluit.verstrekkingOp, hv, Option.some.injEq] at hd
  have k : ∀ b l : Nat, b + 7 * 6 ≤ l → b + 7 * 2 < l ∧ b < l := by omega
  subst hd
  split
  · exact (k _ _ this).1
  · exact (k _ _ this).2

/-! ## Te laat (art. 8.2 en 8.4) -/

/-- Art. 8.2: de dwangsom voor te laat beslissen (§ 4.1.3.2 Awb), in euro. Zij geldt niet voor besluiten op grond van deze wet en niet voor
beslissingen op bezwaar daartegen. -/
@[artikel "8.2"]
def art8_2_dwangsom (opGrondVanWoo : Bool) (eerste beslist : Dag) : Nat :=
  if opGrondVanWoo then 0 else Awb.art4_17_dwangsom eerste beslist

/-- Art. 8.4 lid 1 en 2: de termijn die de rechter geeft bij een gegrond beroep. In plaats van de twee weken van art. 8:55d lid 1 Awb kan hij een
andere bepalen wegens de omvang, of een langere als het verzoek zelf de vertraging veroorzaakte. -/
@[artikel "8.4" 1, artikel "8.4" 2]
def art8_4_uitersteDag (o : Awb.Beslisopdracht) (omvangOfWijzeVanIndiening : Bool) (doorRechterBepaald : Dag) : Option Dag :=
  if omvangOfWijzeVanIndiening then some doorRechterBepaald else o.uitersteDag

/-- **Een te late overheid betaalt bij een Woo-verzoek pas als de rechter haar daartoe dwingt.** De automatische dwangsom van de Awb blijft nul;
de dwangsom bij de uitspraak (art. 8:55d lid 2 Awb) sluit art. 8.2 niet uit. -/
theorem art8_2_alleenViaRechter (eerste beslist : Dag) (o : Awb.Beslisopdracht) (u b : Dag) (hu : o.uitersteDag = some u) (hb : u < b)
    (hd : 0 < o.dwangsomPerDag) : art8_2_dwangsom true eerste beslist = 0 ∧ 0 < o.verbeurd b := by
  refine ⟨rfl, ?_⟩
  simp only [Awb.Beslisopdracht.verbeurd, hu]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hb) hd

/-- Een langere termijn van de rechter kost de verzoeker geld: de dwangsom begint later en wordt nooit hoger. -/
theorem art8_4_langerIsGoedkoper (o : Awb.Beslisopdracht) (u r b : Dag) (hu : o.uitersteDag = some u) (h : u ≤ r) :
    ({ o with andereTermijn := art8_4_uitersteDag o true r } : Awb.Beslisopdracht).verbeurd b ≤ o.verbeurd b := by
  have h1 : ({ o with andereTermijn := art8_4_uitersteDag o true r } : Awb.Beslisopdracht).uitersteDag = some r := rfl
  simp only [Awb.Beslisopdracht.verbeurd, h1, hu]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h b)

/-- Bij een andere aanvraag loopt dezelfde vertraging op tot € 1.442. -/
theorem art8_2_verschil : art8_2_dwangsom true 100 142 = 0 ∧ art8_2_dwangsom false 100 142 = 1442 := by decide

/-- Waarom de rechter de overheid de proceskosten kan besparen (art. 8.4 lid 3 en 4). -/
@[artikel "8.4" 3, artikel "8.4" 4]
structure Medewerking where
  /-- Lid 3: gelet op de omvang werkte de indiener onvoldoende mee aan opschorting of uitstel. -/
  onvoldoendeMeegewerkt : Bool
  /-- Lid 4: de vertraging is kennelijk het gevolg van de wijze van indienen. -/
  doorWijzeVanIndiening : Bool
  deriving DecidableEq, Repr

/-- Art. 8.4 lid 3 en 4 met art. 8:74 lid 1 Awb: moet het griffierecht worden vergoed? `rechterZietAf`: de rechter gebruikt zijn bevoegdheid. -/
@[artikel "8.4" 3, artikel "8.4" 4]
def art8_4_griffierechtTerug (u : Awb.Uitspraaksoort) (m : Medewerking) (rechterZietAf : Bool) : Bool :=
  Awb.art8_74_lid1_moetVergoeden u && !(rechterZietAf && (m.onvoldoendeMeegewerkt || m.doorWijzeVanIndiening))

/-- **Gelijk krijgen en toch zelf betalen kan alleen in een Woo-zaak waarin de verzoeker iets te verwijten valt.** -/
theorem art8_4_gegrondZonderVergoeding (m : Medewerking) (h : art8_4_griffierechtTerug .gegrond m true = false) :
    m.onvoldoendeMeegewerkt = true ∨ m.doorWijzeVanIndiening = true := by
  obtain ⟨a, b⟩ := m; revert h; cases a <;> cases b <;> decide

end Wetgeving.WetOpenOverheid
