import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtspersonen
import Bronnen.CollecteroosterCBF.Bron

/-!
# Hoofdstuk 5, afdeling 2 — Collecteren (art. 5:13)

Brontekst: `bron/tekst/H5.md`, artikel 5:13.

Lid 1 en 2 bepalen wanneer een inzameling vergunningplichtig is, lid 3 noemt drie
vrijstellingen, lid 4 geeft "algemene regels" (tijden, leeftijd, middelen). Lid 4 is niet als
verbod geformuleerd en zegt niet voor welke inzamelingen het geldt. **Interpretatie:** lid 4
geldt voor **elke** inzameling in de zin van lid 1–2, ook de vrijgestelde (lid 3) en de
vergunde.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-- Feiten over een inzameling of werving. -/
@[artikel "5:13"]
structure Art5_13_Inzameling where
  /-- Lid 1/2: een openbare inzameling, een intekenlijst daarvoor, openbare leden- of
  donateurswerving, of het openbaar aanvaarden van geld of goederen bij het aanbieden van
  goederen of diensten, waaronder gedrukte en geschreven stukken. -/
  inzamelingOfWerving : Bool
  /-- Lid 1/2: er wordt te kennen gegeven of de indruk gewekt dat de opbrengst (deels) voor
  een liefdadig of ideëel doel is. -/
  liefdadigDoel : Bool
  /-- Vergunning van het college. -/
  vergunning : Bool
  /-- Lid 3 onder a: in besloten kring. -/
  beslotenKring : Bool
  /-- Lid 3 onder b en c: het gaat om geld of goederen (niet om leden- of donateurswerving). -/
  geldOfGoederen : Bool := true
  /-- Lid 3 onder b: de naam van de instelling, zoals op het rooster van het CBF. -/
  instelling : String := ""
  /-- Lid 3 onder c: de vereniging of stichting. -/
  organisatie : Option Wetgeving.BurgerlijkWetboek.Organisatie := none
  /-- Lid 3 onder c: het statutaire doel is van algemeen belang (open norm). -/
  doelAlgemeenBelang : Bool := false
  /-- Lid 3 onder c: ook de activiteiten streven dat doel na ("krachtens statuten en
  activiteiten"; feit). -/
  activiteitenVolgenDoel : Bool := false
  /-- Lid 3 onder c: dag van de melding bij de gemeente, als er gemeld is. -/
  meldingsdag : Option Dag := none
  /-- De dag van de inzameling. -/
  inzameldag : Dag
  deriving Repr

/-- APV 5:13 lid 1 en 2: valt de activiteit onder de vergunningplicht? -/
@[artikel "5:13" 1]
def art5_13_lid1_vergunningplichtig (i : Art5_13_Inzameling) : Bool :=
  i.inzamelingOfWerving && i.liefdadigDoel

/-- APV 5:13 lid 3 onder c: "minimaal 10 dagen vooraf gemeld". **Interpretatie:** tussen de
meldingsdag en de inzameldag zitten ten minste 10 dagen (`meldingsdag + 10 ≤ inzameldag`). -/
@[artikel "5:13" 3]
def art5_13_lid3c_tijdigGemeld (i : Art5_13_Inzameling) : Bool :=
  match i.meldingsdag with
  | some d => decide (d + 10 ≤ i.inzameldag)
  | none => false

/-- APV 5:13 lid 3 onder b: de instelling zamelt in tijdens de periode die het CBF haar op het
landelijke collecterooster heeft toegewezen. -/
@[artikel "5:13" 3]
def art5_13_lid3b_cbf (i : Art5_13_Inzameling) : Bool :=
  i.geldOfGoederen &&
    Bronnen.CollecteroosterCBF.toegewezen i.instelling (Wetgeving.Kalender.datumVan i.inzameldag)

/-- APV 5:13 lid 3 onder c: een collectevrije periode, dus zonder landelijke collecte op het
CBF-rooster. De roosters van 2024 tot en met 2027 zijn uitgewerkt; daarbuiten is de vrijstelling hier niet
vast te stellen en geldt zij niet. -/
@[artikel "5:13" 3]
def art5_13_lid3c_collectevrij (i : Art5_13_Inzameling) : Bool :=
  Bronnen.CollecteroosterCBF.collectevrij (Wetgeving.Kalender.datumVan i.inzameldag) == some true

/-- APV 5:13 lid 3 onder c, zonder de melding: een vereniging of stichting (BW Boek 2) met
statutaire
zetel in Nissewaard en een doel van algemeen belang, in een collectevrije periode. -/
@[artikel "5:13" 3]
def art5_13_lid3c_lokaal (i : Art5_13_Inzameling) : Bool :=
  i.geldOfGoederen && i.activiteitenVolgenDoel && art5_13_lid3c_collectevrij i &&
    i.organisatie.any (Wetgeving.BurgerlijkWetboek.statutairAlgemeenBelangIn "Nissewaard"
      fun _ => i.doelAlgemeenBelang)

/-- APV 5:13 lid 3: vrijgestelde inzamelingen. -/
@[artikel "5:13" 3]
def art5_13_lid3_vrijgesteld (i : Art5_13_Inzameling) : Bool :=
  i.beslotenKring || art5_13_lid3b_cbf i || (art5_13_lid3c_lokaal i && art5_13_lid3c_tijdigGemeld i)

/-- APV 5:13 lid 1–3: overtreding van de vergunningplicht. -/
@[artikel "5:13"]
def art5_13_overtreding (i : Art5_13_Inzameling) : Bool :=
  art5_13_lid1_vergunningplichtig i && !art5_13_lid3_vrijgesteld i && !i.vergunning

/-- APV 5:13 lid 1. -/
@[artikel "5:13" 1]
def art5_13_lid1_vergunningorgaan : Bestuursorgaan := .college

/-- APV 5:13 lid 4 onder a: inzameling "van maandag tot en met zaterdag van 9:00 uur tot 21:00
uur" (halfopen `[09.00, 21.00)`). -/
@[artikel "5:13" 4]
def art5_13_lid4a_toegestaneTijd (t : Moment) : Bool :=
  decide (t.weekdag ≠ .zondag) && decide (tussen (hm 9 0) (hm 21 0) t.minuut)

/-- APV 5:13 lid 4 onder c: "collectanten hebben de minimale leeftijd van 14 jaar". -/
@[artikel "5:13" 4]
def art5_13_lid4c_leeftijdOk (leeftijd : Nat) : Bool :=
  decide (14 ≤ leeftijd)

/-- APV 5:13 lid 4 onder f: "het inzamelmiddel mag niet eerder buitengezet worden dan op de dag
van inzameling". -/
@[artikel "5:13" 4]
def art5_13_lid4f_buitenzettenOk (buitenzetdag inzameldag : Dag) : Bool :=
  decide (inzameldag ≤ buitenzetdag)

/-- De feitelijke uitvoering van een inzameling, voor de toetsing aan lid 4. -/
@[artikel "5:13"]
structure Art5_13_Uitvoering where
  moment : Moment
  /-- Leeftijden van de collectanten. -/
  leeftijden : List Nat
  /-- Lid 4 onder b: alle collectanten kunnen zich legitimeren. -/
  legitimatie : Bool
  /-- Lid 4 onder d: bij geldinzameling is een collectebus gebruikt. -/
  geldCollectebus : Option Bool
  /-- Lid 4 onder e: bij goedereninzameling is een inzamelmiddel gebruikt. -/
  goederenInzamelmiddel : Option Bool
  buitenzetdag : Option Dag
  inzameldag : Dag
  /-- Lid 4 onder g: door de inzameling ontstane vervuiling is opgeruimd. -/
  vervuilingOpgeruimd : Option Bool
  /-- Lid 4 onder h: alle aanwijzingen van politie of bevoegde gemeentelijke ambtenaar
  zijn stipt en onmiddellijk opgevolgd. -/
  aanwijzingenOpgevolgd : Bool

/-- APV 5:13 lid 4 onder g. Werkelijk gemaakte schoonmaakkosten voor vervuiling
door de inzameling (in centen) worden verhaald. -/
@[artikel "5:13" 4]
def art5_13_lid4g_teVerhalenKosten (vervuilingDoorInzameling : Bool) (kostenCent : Nat) : Nat :=
  if vervuilingDoorInzameling then kostenCent else 0

/-- APV 5:13 lid 4: voldoet de uitvoering aan de algemene regels? -/
@[artikel "5:13" 4]
def art5_13_lid4_naleving (u : Art5_13_Uitvoering) : Bool :=
  art5_13_lid4a_toegestaneTijd u.moment && u.legitimatie &&
    u.leeftijden.all art5_13_lid4c_leeftijdOk &&
    u.geldCollectebus.getD true && u.goederenInzamelmiddel.getD true &&
    (u.buitenzetdag.map (fun d => art5_13_lid4f_buitenzettenOk d u.inzameldag)).getD true &&
    u.vervuilingOpgeruimd.getD true &&
    u.aanwijzingenOpgevolgd

/-- APV 5:13 lid 5: § 4.1.3.3 Awb **niet** van toepassing op de vergunning. -/
@[artikel "5:13" 5]
def art5_13_lid5_fictie : H1.LexSilentio := { artikel := .nietVanToepassing }

/-! ## Stellingen -/

/-- Op zondag mag nooit ingezameld worden (lid 4 onder a). -/
theorem art5_13_lid4a_nooit_zondag (t : Moment) (h : t.weekdag = .zondag) :
    art5_13_lid4a_toegestaneTijd t = false := by
  simp [art5_13_lid4a_toegestaneTijd, h]

/-- Lid 4 onder a als vergelijking: op maandag t/m zaterdag mag het van 540 tot 1260 minuten na
middernacht (twaalf uur per dag). -/
theorem art5_13_lid4a_venster (t : Moment) (h : t.weekdag ≠ .zondag) :
    art5_13_lid4a_toegestaneTijd t = true ↔ 540 ≤ t.minuut ∧ t.minuut < 1260 := by
  simp only [art5_13_lid4a_toegestaneTijd, h, tussen, hm, ne_eq, not_false_eq_true,
    decide_true, Bool.true_and]
  exact decide_eq_true_iff

/-- Een vrijgestelde inzameling is nooit een overtreding van de vergunningplicht. -/
theorem art5_13_vrijgesteld_geen_overtreding (i : Art5_13_Inzameling)
    (h : art5_13_lid3_vrijgesteld i = true) : art5_13_overtreding i = false := by
  simp [art5_13_overtreding, h]

/-- Onder b en onder c gelden nooit op dezelfde dag: een week is toegewezen of collectevrij. -/
theorem art5_13_lid3_b_c_disjunct (i : Art5_13_Inzameling) (h : art5_13_lid3c_lokaal i = true) :
    art5_13_lid3b_cbf i = false := by
  simp only [art5_13_lid3c_lokaal, art5_13_lid3c_collectevrij, Bool.and_eq_true, beq_iff_eq] at h
  simp [art5_13_lid3b_cbf,
    Bronnen.CollecteroosterCBF.collectevrij_nietToegewezen _ i.instelling h.1.2]

/-- Een landelijke instelling op vrijdag 9 februari 2024. -/
@[artikel "5:13"]
def art5_13_voorbeeldLandelijk (instelling : String) : Art5_13_Inzameling :=
  { inzamelingOfWerving := true, liefdadigDoel := true, vergunning := false, beslotenKring := false
    instelling := instelling, inzameldag := voorbeelddag.nr }

/-- Hartekind heeft deze week op het rooster; de Hartstichting (april) heeft nu een vergunning
nodig. Ook Hartekind heeft die nodig voor het werven van donateurs. -/
theorem art5_13_lid3b_eigenWeek : art5_13_overtreding (art5_13_voorbeeldLandelijk "Hartekind") = false ∧
    art5_13_overtreding (art5_13_voorbeeldLandelijk "Hartstichting") = true ∧
    art5_13_overtreding
      { art5_13_voorbeeldLandelijk "Hartekind" with geldOfGoederen := false } = true := by
  decide +kernel

/-- Een Nissewaardse stichting die op maandag 12 februari 2024 (een vrije week) collecteert. -/
@[artikel "5:13"]
def art5_13_voorbeeldLokaal (gemeld : Datum) : Art5_13_Inzameling :=
  { inzamelingOfWerving := true, liefdadigDoel := true, vergunning := false, beslotenKring := false
    organisatie := some Wetgeving.BurgerlijkWetboek.voorbeeldStichting
    doelAlgemeenBelang := true, activiteitenVolgenDoel := true
    meldingsdag := some gemeld.nr, inzameldag := (⟨2024, 2, 12⟩ : Datum).nr }

/-- Een melding 10 dagen vooraf is op tijd, 9 dagen vooraf niet. In de week van Hartekind helpt een
tijdige melding niet. -/
theorem art5_13_lid3c_tienDagenVooraf : art5_13_overtreding (art5_13_voorbeeldLokaal ⟨2024, 2, 2⟩) = false ∧
    art5_13_overtreding (art5_13_voorbeeldLokaal ⟨2024, 2, 3⟩) = true ∧
    art5_13_overtreding { art5_13_voorbeeldLokaal ⟨2024, 1, 2⟩ with
      inzameldag := voorbeelddag.nr } = true := by decide +kernel

/-- **In 2026 beslist het rooster van 2026**: KWF Kankerbestrijding mag op dinsdag 1 september zonder vergunning collecteren en een week later
niet meer. De Nissewaardse stichting mag dat in de vrije week van 17 augustus, niet in de week van KWF. -/
theorem art5_13_lid3_rooster2026 :
    let kwf (d : Datum) := art5_13_overtreding { art5_13_voorbeeldLandelijk "KWF Kankerbestrijding" with inzameldag := d.nr }
    let stichting (d : Datum) := art5_13_overtreding { art5_13_voorbeeldLokaal ⟨2026, 8, 1⟩ with inzameldag := d.nr }
    kwf ⟨2026, 9, 1⟩ = false ∧ kwf ⟨2026, 9, 8⟩ = true ∧ stichting ⟨2026, 8, 17⟩ = false ∧ stichting ⟨2026, 9, 1⟩ = true := by
  decide +kernel

/-- Een collectant van 13 jaar maakt de uitvoering in strijd met lid 4. -/
example : art5_13_lid4_naleving
    ⟨.inPeilweek .zaterdag 10 0, [13, 40], true, some true, none, none, 5, none, true⟩ = false := by
  decide
example : art5_13_lid4_naleving
    ⟨.inPeilweek .zaterdag 10 0, [14, 40], true, some true, none, none, 5, none, true⟩ = true := by
  decide

end Wetgeving.APVNissewaard2020.H5
