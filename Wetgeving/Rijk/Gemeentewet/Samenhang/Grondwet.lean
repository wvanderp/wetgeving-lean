import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H04.Burgemeester
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H16.Goedkeuring
import Wetgeving.Rijk.Gemeentewet.H17.Vernietiging

/-!
# De Gemeentewet binnen hoofdstuk 7 van de Grondwet

Hoofdstuk 7 van de Grondwet zegt wat de wet over gemeenten moet, mag en niet mag regelen. Elke stelling hieronder
rekent met het artikel uit de Gemeentewet én met het artikel uit de Grondwet. Wijzigt een van de twee, dan kan het
bewijs breken.

De twee wetten gebruiken eigen begrippen. De vertalingen (`Orgaan.grondwettelijk` en dergelijke) staan steeds bij de stelling.
-/

namespace Wetgeving.Gemeentewet

/-- De Gemeentewet is een formele wet. Regelt zij iets zelf, dan is de grondslag voor de Grondwet "de wet"; anders is er
geen regeling. -/
def zelfGeregeld (geregeld : Bool) : Option Grondwet.Grondslag := if geregeld then some .wet else none

/-! ## Art. 125 Grondwet: organen en openbaarheid -/

/-- Welk orgaan van art. 125 Grondwet dit gemeentelijke orgaan is. -/
def Orgaan.grondwettelijk : Orgaan → Grondwet.Bestuursorgaan
  | .raad => .vertegenwoordiging
  | .college => .college
  | .burgemeester => .eenhoofdig

/-- Art. 6 noemt precies de bestuursorganen van art. 125 Grondwet: niet meer en niet minder. De raad, die volgens de Grondwet
aan het hoofd staat, komt eerst. -/
theorem art6_grondwet125 :
    (∀ b, Grondwet.art125_bestuur b = art6_organen.any (·.grondwettelijk == b)) ∧
      art6_organen.head?.map (·.grondwettelijk) = some Grondwet.art125_lid1_hoofd := by
  refine ⟨fun b => ?_, rfl⟩
  cases b <;> decide

/-- Een besloten raadsvergadering is er alleen op een grond die de wet zelf noemt: een vijfde van de aanwezigen of de
voorzitter vraagt erom, en de raad beslist ertoe. Zonder wettelijke grondslag laat art. 125 lid 1 Grondwet beslotenheid niet toe. -/
theorem art23_grondwet125 (getekend verzoekers : Nat) (voorzitter raad : Bool)
    (h : art23_besloten (art23_lid2_deurenDicht getekend verzoekers voorzitter) raad = true) :
    (raad = true ∧ (0 < verzoekers ∧ getekend ≤ 5 * verzoekers ∨ voorzitter = true)) ∧
      Grondwet.art125_lid1_beslotenToegestaan .wet = true ∧ Grondwet.art125_lid1_beslotenToegestaan .geen = false := by
  refine ⟨?_, by decide, by decide⟩
  simp only [art23_besloten, art23_lid2_deurenDicht, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, h.1.imp And.symm id⟩

/-! ## Art. 124 en 127 Grondwet: autonomie, medebewind en verordeningen -/

/-- De bevoegdheid in de woorden van art. 124 Grondwet. `vordering` is de grondslag waarop medebewind wordt gevorderd. -/
def Art108_Bevoegdheid.grondwettelijk (vordering : Grondwet.Grondslag) : Art108_Bevoegdheid → Grondwet.Bevoegdheidssoort
  | .autonomie => .autonomie
  | .medebewind => .medebewind vordering

/-- Art. 108 en art. 124 Grondwet verdelen hetzelfde. Alleen voor de eigen huishouding is de gemeente bevoegd zonder dat een
wet iets vordert, en juist daar kan een hoger bestuur geen aanwijzing geven. -/
theorem art108_grondwet124 (b : Art108_Bevoegdheid) :
    (Grondwet.art124_bevoegd (b.grondwettelijk .geen) = true ↔ b = .autonomie) ∧
      (Grondwet.art124_bevoegd (b.grondwettelijk .geen) = !art108_lid2_aanwijzingMogelijk b true) := by
  cases b <;> decide

/-- Zonder toekenning wijst art. 147 lid 1 het enige orgaan aan dat volgens art. 127 Grondwet dan verordeningen mag vaststellen. -/
theorem art147_grondwet127 (o : Orgaan) :
    Grondwet.art127_magVaststellen o.grondwettelijk false false = true ↔ o = art147_lid1_vaststeller none := by
  cases o <;> decide

/-- Kent de wet, of de raad krachtens de wet, de bevoegdheid aan een ander orgaan toe, dan laat art. 127 Grondwet ook dat toe. -/
theorem art147_grondwet127_toekenning (toegekendAan : Option Orgaan) (bijWet doorRaad : Bool)
    (h : toegekendAan.isSome = true → (bijWet || doorRaad) = true) :
    Grondwet.art127_magVaststellen (art147_lid1_vaststeller toegekendAan).grondwettelijk bijWet doorRaad = true := by
  cases toegekendAan with
  | none => rfl
  | some o =>
    have h := h rfl
    cases bijWet <;> cases doorRaad <;> simp_all [Grondwet.art127_magVaststellen]

/-! ## Art. 129 en 130 Grondwet: het raadslidmaatschap -/

/-- De Grondwet verplicht de wetgever om zelf te bepalen welke betrekkingen niet samengaan met het raadslidmaatschap. Art. 13 doet
dat, ook voor het burgemeesterschap en het ministerschap. Een lijst in een lagere regeling zou niet genoeg zijn. -/
theorem art13_grondwet129 (b : Betrekking) (h : onverenigbaar .raadslid b = true) :
    Grondwet.art129_lid5_onverenigbaar.nageleefd (zelfGeregeld (onverenigbaar .raadslid b)) = true ∧
      Grondwet.art129_lid5_onverenigbaar.nageleefd none = false ∧
      Grondwet.art129_lid5_onverenigbaar.nageleefd (some .krachtensWet) = false ∧
      onverenigbaar .raadslid (.burgemeester true) = true ∧ onverenigbaar .raadslid .minister = true := by
  rw [h]; decide

/-- Alleen handelingen die de wet zelf aanwijst, kunnen een raadslid zijn plaats kosten. Art. 15 lid 1 doet dat. De gedragscode die de
raad vaststelt (lid 3) berust slechts op de wet: overtreding daarvan kan volgens art. 129 lid 5 Grondwet niet tot verlies leiden. Art. X 8
Kieswet past daarbij: het noemt alleen lid 1. -/
theorem art15_grondwet129 :
    Grondwet.art129_lid5_verwantschapEnHandelingen.nageleefd
        (zelfGeregeld (art15_verboden .advocaatOfAdviseurInGeschil false)) = true ∧
      Ambt.raadslid.gedragscodeDoorRaad = true ∧
      Grondwet.art129_lid5_verwantschapEnHandelingen.nageleefd (some .krachtensWet) = false := by decide

/-- Een persoon uit de Kieswet als kiezer in de zin van art. 54 Grondwet. `vs` zijn de veroordelingen achter `ontzet`. -/
def alsKiezer {G : Type} (p : Kieswet.Persoon G) (vs : List Grondwet.Veroordeling) : Grondwet.Kiezer :=
  { nederlander := p.nederlander, geboren := p.geboren, ingezetene := p.woonplaats.inNederland, veroordelingen := vs }

/-- Wie raadslid kan zijn volgens art. 10, voldoet ook aan art. 130 Grondwet: een niet-Nederlander onder dezelfde eisen als een
Nederlander. Dat geldt als `ontzet` klopt met art. 54 lid 2 Grondwet (`hv`); de Kieswet neemt dat als feit aan. -/
theorem art10_grondwet130 {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (d : Datum)
    (vs : List Grondwet.Veroordeling) (hv : vs.any Grondwet.art54_lid2_uitgesloten = true → p.ontzet = true)
    (h : art10_vereisten p g d = true) :
    Grondwet.art130_toekenningToegestaan .gemeenteraad .wet (alsKiezer p vs) (p.woontIn (· == g)) d = true := by
  obtain ⟨h1, h2, h3⟩ := art10_ondergrens p g d h
  have hu : vs.any Grondwet.art54_lid2_uitgesloten = false := by
    cases hc : vs.any Grondwet.art54_lid2_uitgesloten with
    | false => rfl
    | true => exact absurd (hv hc) (by simp [h3])
  simp only [Grondwet.art130_toekenningToegestaan, Grondwet.art130_nietNederlanderMogelijk, Grondwet.bijDeWet,
    Grondwet.art129_lid1_kiesgerechtigd, Grondwet.art54_kiesgerechtigd, alsKiezer, Grondwet.Kiezer.uitgesloten, hu, h1, h2]
  simp

/-! ## Art. 131 Grondwet: de burgemeester -/

/-- Wat art. 131 Grondwet over de burgemeester laat regelen. -/
inductive Ambtshandeling where
  | aanstellen | schorsen | ontslaan
  deriving DecidableEq, Repr

/-- Bepaalt de Gemeentewet zelf de wijze? Aanstelling: de stappen van art. 61; schorsing: art. 62; ontslag: art. 61b. -/
@[artikel "61", artikel "61b" 1, artikel "62" 1]
def Ambtshandeling.wijzeBepaald (dag : Dag) : Ambtshandeling → Bool
  | .aanstellen => Benoemingsstap.volgorde.contains .aanbeveling
  | .schorsen => ({ omtrentSchorsing := some (dag, true) } : Buitenfunctiestelling).geldt dag
  | .ontslaan => art61b_lid1_kanOntslaan none true

/-- Voor aanstelling, schorsing en ontslag bepaalt de wet zelf de wijze, zoals art. 131 Grondwet eist. -/
theorem art61_grondwet131 (a : Ambtshandeling) (dag : Dag) :
    Grondwet.art131_wijze.nageleefd (zelfGeregeld (a.wijzeBepaald dag)) = true := by
  cases a
  · rfl
  · simp [Ambtshandeling.wijzeBepaald, Buitenfunctiestelling.geldt, Option.filter, zelfGeregeld,
      Grondwet.Opdracht.nageleefd, Grondwet.art131_wijze, Grondwet.Wetsterm.toegestaan, Grondwet.Wetsterm.delegatie,
      Grondwet.bijDeWet]
  · rfl

/-! ## Art. 132 Grondwet: toezicht -/

/-- De grondslag van een goedkeuringseis, in de woorden van de Grondwet. -/
def Goedkeuringsgrondslag.grondwettelijk : Goedkeuringsgrondslag → Grondwet.Grondslag
  | .wet => .wet
  | .provincialeVerordening krachtensWet => if krachtensWet then .krachtensWet else .geen
  | .andereRegel => .krachtensWet

/-- Elke goedkeuringseis die art. 259 toelaat, mag ook volgens art. 132 lid 3 Grondwet. Omgekeerd niet: `art259_strenger`. -/
theorem art259_grondwet132 (g : Goedkeuringsgrondslag) (h : g.geldig = true) :
    Grondwet.art132_lid3_goedkeuringVereist g.grondwettelijk = true := by
  cases g with
  | wet => rfl
  | provincialeVerordening k => cases k <;> simp_all [Goedkeuringsgrondslag.geldig, Goedkeuringsgrondslag.grondwettelijk,
      Grondwet.art132_lid3_goedkeuringVereist, Grondwet.bijOfKrachtensDeWet]
  | andereRegel => simp [Goedkeuringsgrondslag.geldig] at h

/-- De vernietigingsgronden van de Awb in de woorden van art. 132 lid 4 Grondwet. -/
def vernietigingsgrondGrondwet : Awb.Vernietigingsgrond → Grondwet.Vernietigingsgrond
  | .recht _ => .strijdMetRecht
  | .algemeenBelang => .strijdMetAlgemeenBelang

/-- Elke vernietiging die art. 268 toelaat, mag ook volgens art. 132 lid 4 Grondwet: bij koninklijk besluit en alleen wegens strijd met
het recht of het algemeen belang. -/
theorem art268_grondwet132 (s : Beslissingssoort) (bijKoninklijkBesluit : Bool) (b : Awb.TeVernietigen)
    (g : Awb.Vernietigingsgrond) (dag : Dag) (h : art268_kanVernietigen s bijKoninklijkBesluit b g dag = true) :
    Grondwet.vernietigingToegestaan .gemeente bijKoninklijkBesluit (vernietigingsgrondGrondwet g) = true := by
  simp only [art268_kanVernietigen, Bool.and_eq_true] at h
  cases g <;> simp_all [Grondwet.vernietigingToegestaan, vernietigingsgrondGrondwet]

/-- Wat het gemeentebestuur naliet, in de woorden van art. 132 lid 5 Grondwet. -/
def Taakverwaarlozing.grondwettelijk (t : Taakverwaarlozing) : Grondwet.Tekortkoming :=
  if t.bevoegdheid == .medebewind && t.inGebreke then .inGebrekeBijMedebewind else .andere

/-- Indeplaatsstelling volgens art. 124 blijft binnen de eerste zin van art. 132 lid 5 Grondwet: er mag een voorziening komen, maar de
organen van de gemeente opzijzetten mag niet. -/
theorem art124_grondwet132 (i : Indeplaatsstelling) (dag : Dag) (h : i.magUitvoeren dag = true) :
    Grondwet.art132_lid5_voorziening i.verwaarlozing.grondwettelijk = (true, false) := by
  simp only [Indeplaatsstelling.magUitvoeren, Bool.and_eq_true] at h
  simp [Taakverwaarlozing.grondwettelijk, h.1.1.1.1, h.1.1.1.2, Grondwet.art132_lid5_voorziening]

end Wetgeving.Gemeentewet
