import ApvNissewaard.H5.Gemeenschappelijk

/-!
# Hoofdstuk 5, afdeling 2 — Collecteren (art. 5:13)

Brontekst: `bron/tekst/H5.md`, artikel 5:13.

Lid 1 en 2 bepalen wanneer een inzameling vergunningplichtig is, lid 3 noemt drie
vrijstellingen, lid 4 geeft "algemene regels" (tijden, leeftijd, middelen). Lid 4 is niet als
verbod geformuleerd en zegt niet voor welke inzamelingen het geldt. **Interpretatie:** lid 4
geldt voor **elke** inzameling in de zin van lid 1–2, ook de vrijgestelde (lid 3) en de
vergunde.
-/

namespace Apv.H5

open Apv

/-- Feiten over een inzameling of werving. -/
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
  /-- Lid 3 onder b: collectieplaninstelling op het rooster die geld of goederen verzamelt
  in de haar toegewezen periode. -/
  cbfRoosterEnPeriode : Bool
  /-- Lid 3 onder c: een in Nissewaard gevestigde vereniging/stichting met een doel van
  algemeen belang blijkend uit statuten en activiteiten, die geld of goederen verzamelt
  in een collectevrije periode. -/
  lokaalAlgemeenNutCollectevrij : Bool
  /-- Lid 3 onder c: dag van de melding bij de gemeente, als er gemeld is. -/
  meldingsdag : Option Dag
  /-- De dag van de inzameling. -/
  inzameldag : Dag
  deriving Repr

/-- APV 5:13 lid 1 en 2: valt de activiteit onder de vergunningplicht? -/
def art5_13_lid1_vergunningplichtig (i : Art5_13_Inzameling) : Bool :=
  i.inzamelingOfWerving && i.liefdadigDoel

/-- APV 5:13 lid 3 onder c: "minimaal 10 dagen vooraf gemeld". **Interpretatie:** tussen de
meldingsdag en de inzameldag zitten ten minste 10 dagen (`meldingsdag + 10 ≤ inzameldag`). -/
def art5_13_lid3c_tijdigGemeld (i : Art5_13_Inzameling) : Bool :=
  match i.meldingsdag with
  | some d => decide (d + 10 ≤ i.inzameldag)
  | none => false

/-- APV 5:13 lid 3: vrijgestelde inzamelingen. -/
def art5_13_lid3_vrijgesteld (i : Art5_13_Inzameling) : Bool :=
  i.beslotenKring || i.cbfRoosterEnPeriode ||
    (i.lokaalAlgemeenNutCollectevrij && art5_13_lid3c_tijdigGemeld i)

/-- APV 5:13 lid 1–3: overtreding van de vergunningplicht. -/
def art5_13_overtreding (i : Art5_13_Inzameling) : Bool :=
  art5_13_lid1_vergunningplichtig i && !art5_13_lid3_vrijgesteld i && !i.vergunning

/-- APV 5:13 lid 1. -/
def art5_13_lid1_vergunningorgaan : Bestuursorgaan := .college

/-- APV 5:13 lid 4 onder a: inzameling "van maandag tot en met zaterdag van 9:00 uur tot 21:00
uur" (halfopen `[09.00, 21.00)`). -/
def art5_13_lid4a_toegestaneTijd (t : Moment) : Bool :=
  decide (t.weekdag ≠ .zondag) && decide (tussen (hm 9 0) (hm 21 0) t.minuut)

/-- APV 5:13 lid 4 onder c: "collectanten hebben de minimale leeftijd van 14 jaar". -/
def art5_13_lid4c_leeftijdOk (leeftijd : Nat) : Bool :=
  decide (14 ≤ leeftijd)

/-- APV 5:13 lid 4 onder f: "het inzamelmiddel mag niet eerder buitengezet worden dan op de dag
van inzameling". -/
def art5_13_lid4f_buitenzettenOk (buitenzetdag inzameldag : Dag) : Bool :=
  decide (inzameldag ≤ buitenzetdag)

/-- De feitelijke uitvoering van een inzameling, voor de toetsing aan lid 4. -/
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
def art5_13_lid4g_teVerhalenKosten (vervuilingDoorInzameling : Bool) (kostenCent : Nat) : Nat :=
  if vervuilingDoorInzameling then kostenCent else 0

/-- APV 5:13 lid 4: voldoet de uitvoering aan de algemene regels? -/
def art5_13_lid4_naleving (u : Art5_13_Uitvoering) : Bool :=
  art5_13_lid4a_toegestaneTijd u.moment && u.legitimatie &&
    u.leeftijden.all art5_13_lid4c_leeftijdOk &&
    u.geldCollectebus.getD true && u.goederenInzamelmiddel.getD true &&
    (u.buitenzetdag.map (fun d => art5_13_lid4f_buitenzettenOk d u.inzameldag)).getD true &&
    u.vervuilingOpgeruimd.getD true &&
    u.aanwijzingenOpgevolgd

/-- APV 5:13 lid 5: § 4.1.3.3 Awb **niet** van toepassing op de vergunning. -/
def art5_13_lid5_fictie : FictieveBeschikking := .nietVanToepassing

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

/-- Een melding 9 dagen vooraf is te laat, 10 dagen vooraf is op tijd. -/
example : art5_13_lid3c_tijdigGemeld
    ⟨true, true, false, false, false, true, some 1, 10⟩ = false := by decide
example : art5_13_lid3c_tijdigGemeld
    ⟨true, true, false, false, false, true, some 0, 10⟩ = true := by decide

/-- Een collectant van 13 jaar maakt de uitvoering in strijd met lid 4. -/
example : art5_13_lid4_naleving
    ⟨(.inPeilweek .zaterdag 10 0), [13, 40], true, some true, none, none, 5, none, true⟩ = false := by
  decide
example : art5_13_lid4_naleving
    ⟨(.inPeilweek .zaterdag 10 0), [14, 40], true, some true, none, none, 5, none, true⟩ = true := by
  decide

end Apv.H5
