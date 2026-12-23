import ApvNissewaard.Basis.Besluit
import wetgeving.WinkeltijdenNissewaard.H01.Sluitingstijd
import wetgeving.BeleidSluitingstijdenNissewaard.H01.Sluitingstijden
import wetgeving.AfwijkendeSluitingstijdenNissewaard2020.H01.Aanwijzing
import wetgeving.BesluitVaststellingZomertijd.H01.Zomertijd
import wetgeving.WetMilieubeheer.H10.Afvalstoffen
import wetgeving.Opiumwet.H01.Sluiting
import wetgeving.Dienstenwet.H05.Fictie

/-!
# Hoofdstuk 2, afdeling 4 — APV 2:29 en 2:30: sluitingstijden

Brontekst: `bron/tekst/H2.md`, artikel 2:29 en 2:30.

Gekoppeld: lid 4 aan het Beleid sluitingstijden, lid 7 aan de Winkeltijdenwet en de Verordening
winkeltijden, lid 8 aan het Besluit vaststelling zomertijd, lid 9 aan de Wet milieubeheer; 2:30 aan
de aanwijzingsbesluiten voor Nieuwjaars- en Koningsnacht en aan art. 13b Opiumwet.

Het artikel noemt de sluitingstijden twee keer: als vaststelling (lid 1 en 2) en als verbod
(lid 5 en 6). De bewoording verschilt per lid ("op zaterdag en zondag" tegenover
"van zaterdag tot en met zondag", "01.00" tegenover "01:00"). Hieronder formaliseren we de leden
apart en **bewijzen** we dat ze hetzelfde zeggen.
-/

namespace Apv.H2

open Apv

/-- APV 2:29 lid 1: wanneer een openbare inrichting gesloten is. -/
def art2_29_lid1_inrichtingGesloten (t : Moment) : Prop :=
  if t.weekdag.isWeekend then tussen (hm 5 30) (hm 7 0) t.minuut
  else tussen (hm 1 0) (hm 6 0) t.minuut

/-- APV 2:29 lid 2: wanneer een terras gesloten is. -/
def art2_29_lid2_terrasGesloten (t : Moment) : Prop :=
  if t.weekdag.isWeekend then tussen (hm 2 0) (hm 7 0) t.minuut
  else tussen (hm 1 0) (hm 6 0) t.minuut

/-- APV 2:29 lid 5: verbod om een openbare inrichting geopend te hebben (tenzij er een
ontheffing geldt, lid 3). Zo opgeschreven als het opsommingsteken in de brontekst. -/
def art2_29_lid5_verbodenGeopend (t : Moment) : Prop :=
  match t.weekdag with
  | .maandag | .dinsdag | .woensdag | .donderdag | .vrijdag => tussen (hm 1 0) (hm 6 0) t.minuut
  | .zaterdag | .zondag => tussen (hm 5 30) (hm 7 0) t.minuut

/-- APV 2:29 lid 6: verbod om een terras geopend te hebben. -/
def art2_29_lid6_terrasVerboden (t : Moment) : Prop :=
  match t.weekdag with
  | .maandag | .dinsdag | .woensdag | .donderdag | .vrijdag => tussen (hm 1 0) (hm 6 0) t.minuut
  | .zaterdag | .zondag => tussen (hm 2 0) (hm 7 0) t.minuut

instance : DecidablePred art2_29_lid1_inrichtingGesloten := fun t => by
  unfold art2_29_lid1_inrichtingGesloten; infer_instance
instance : DecidablePred art2_29_lid2_terrasGesloten := fun t => by
  unfold art2_29_lid2_terrasGesloten; infer_instance
instance : DecidablePred art2_29_lid5_verbodenGeopend := fun t => by
  unfold art2_29_lid5_verbodenGeopend; split <;> infer_instance
instance : DecidablePred art2_29_lid6_terrasVerboden := fun t => by
  unfold art2_29_lid6_terrasVerboden; split <;> infer_instance

/-- Een aaneengesloten periode: van `van` tot (niet met) `tot`. -/
structure Periode where
  van : Moment
  tot : Moment

def Periode.bevat (p : Periode) (t : Moment) : Bool :=
  decide (p.van.tijdstip ≤ t.tijdstip) && decide (t.tijdstip < p.tot.tijdstip)

/-- APV 2:29 lid 3: een ontheffing van de sluitingstijd, voor één periode ("incidenteel"). Het
besluit van de burgemeester is invoer. -/
abbrev Ontheffing := Periode

/-- Een winkel volgens de Verordening winkeltijden; waren worden met een naam aangeduid. -/
abbrev Winkel := Wetgeving.WinkeltijdenNissewaard.Winkel String

/-- APV 2:29 leden 5 en 7: wanneer de inrichting niet geopend mag zijn. Een inrichting in een winkel
(`winkel`, zie `Art2_28_Locatie.winkelVan`) volgt de winkel. -/
def art2_29_lid5_7_verbodenGeopend (winkel : Option Winkel) (t : Moment) : Prop :=
  match winkel with
  | some w => Wetgeving.WinkeltijdenNissewaard.winkelGesloten w t.dag t.minuut = true
  | none => art2_29_lid5_verbodenGeopend t

/-- Er geldt op `t` een ontheffing (lid 3). -/
def art2_29_lid3_ontheven (o : Option Ontheffing) (t : Moment) : Bool := o.any (·.bevat t)

/-- Overtreding van lid 5 (met lid 7): geopend in de verboden tijd zonder geldende ontheffing. -/
def art2_29_overtredingInrichting (winkel : Option Winkel) (o : Option Ontheffing) (t : Moment) :
    Prop :=
  art2_29_lid5_7_verbodenGeopend winkel t ∧ ¬ art2_29_lid3_ontheven o t = true

instance (w : Option Winkel) (t : Moment) : Decidable (art2_29_lid5_7_verbodenGeopend w t) := by
  unfold art2_29_lid5_7_verbodenGeopend; split <;> infer_instance
instance (w : Option Winkel) (o : Option Ontheffing) (t : Moment) :
    Decidable (art2_29_overtredingInrichting w o t) := by
  unfold art2_29_overtredingInrichting; infer_instance

/-! ## Stellingen -/

/-- Lid 1 en lid 5 noemen dezelfde tijden. -/
theorem art2_29_lid1_iff_lid5 (t : Moment) :
    art2_29_lid1_inrichtingGesloten t ↔ art2_29_lid5_verbodenGeopend t := by
  unfold art2_29_lid1_inrichtingGesloten art2_29_lid5_verbodenGeopend
  cases t.weekdag <;> simp [Wetgeving.Weekdag.isWeekend]

/-- Lid 2 en lid 6 noemen dezelfde tijden. -/
theorem art2_29_lid2_iff_lid6 (t : Moment) :
    art2_29_lid2_terrasGesloten t ↔ art2_29_lid6_terrasVerboden t := by
  unfold art2_29_lid2_terrasGesloten art2_29_lid6_terrasVerboden
  cases t.weekdag <;> simp [Wetgeving.Weekdag.isWeekend]

/-- Is de inrichting dicht, dan is het terras ook dicht. Anders gezegd: een terras is nooit
open terwijl de inrichting zelf dicht moet zijn. -/
theorem art2_29_inrichting_dicht_dan_terras_dicht (t : Moment) :
    art2_29_lid1_inrichtingGesloten t → art2_29_lid2_terrasGesloten t := by
  unfold art2_29_lid1_inrichtingGesloten art2_29_lid2_terrasGesloten
  cases t.weekdag <;> simp [Wetgeving.Weekdag.isWeekend, tussen, hm] <;> omega

/-- Omgekeerd geldt het niet: op zaterdag om 03.00 uur moet het terras dicht zijn, terwijl
de inrichting open mag zijn. -/
theorem art2_29_terras_dicht_inrichting_open :
    ∃ t, art2_29_lid2_terrasGesloten t ∧ ¬ art2_29_lid1_inrichtingGesloten t :=
  ⟨(.inPeilweek .zaterdag 3 0), by decide, by decide⟩

/-- Op een doordeweekse dag zijn inrichting en terras precies even lang dicht. -/
theorem art2_29_doordeweeks_gelijk (t : Moment) (h : t.weekdag.isWeekend = false) :
    art2_29_lid1_inrichtingGesloten t ↔ art2_29_lid2_terrasGesloten t := by
  simp [art2_29_lid1_inrichtingGesloten, art2_29_lid2_terrasGesloten, h]

/-- Voorbeeld: in de nacht van vrijdag op zaterdag mag een café om 04.00 uur open zijn
(het is dan zaterdag). In de nacht van donderdag op vrijdag mag dat niet. -/
example : ¬ art2_29_lid1_inrichtingGesloten (.inPeilweek .zaterdag 4 0) := by decide
example : art2_29_lid1_inrichtingGesloten (.inPeilweek .vrijdag 4 0) := by decide

/-
Bevindingen bij dit artikel (zie ook BEVINDINGEN.md en H2/BEVINDINGEN_H2.md):
* Lid 9 zegt "Het eerste en zesde lid zijn niet van toepassing…". Letterlijk gelezen heeft lid 9
  voor de inrichting **geen effect**, omdat lid 5 (niet uitgezonderd) hetzelfde verbiedt als lid 1
  zegt (`art2_29_lid9_letterlijk_zonder_effect`). De Wet milieubeheer regelt bovendien alleen nog
  situaties met afvalstoffen (`art2_29_lid9_geenAfvalstof`).
* Lid 7 verwijst naar "artikel 2:28, vierde lid onder a". 2:28 lid 4 gaat over de Awb
  (positieve fictieve beschikking) en heeft geen onderdeel a. Bedoeld is 2:28 lid 2 onder a
  (openbare inrichting in een winkel). Zo geformaliseerd in `art2_29_lid7_gesloten`.
-/

/-! ## 2:29 leden 3 en 4: ontheffing en beleidsregels -/

open Wetgeving.BeleidSluitingstijdenNissewaard in
/-- APV 2:29 leden 3 en 4: valt de ontheffing binnen de beleidsregels (art. 4 en 6)? Duur, eindtijd
en weekdag volgen uit de ontheffing zelf: zij begint op het sluitingsuur (lid 1). Het regime van de
inrichting en het aantal eerdere ontheffingen dit jaar zijn feiten. -/
def art2_29_lid4_binnenBeleid (inrichting : Inrichting) (eerderDitJaar : Nat)
    (afkoelhalfuurVolgt : Bool) (o : Ontheffing) : Bool :=
  art4_art6_binnenBeleid
    { inrichting, eerderDitJaar, afkoelhalfuurVolgt, dag := o.van.weekdag
      minuten := o.tot.tijdstip - o.van.tijdstip, eindtijd := o.tot.minuut }

/-- APV 2:29 lid 4: op de datum zijn er beleidsregels over de ontheffing. -/
def art2_29_lid4_nageleefd (op : Datum) : Bool :=
  Wetgeving.BeleidSluitingstijdenNissewaard.art10_looptijd.geldtOp op

/-- Op de peildatum is lid 4 nageleefd; vóór het beleid van 2016 niet met dit besluit. -/
theorem art2_29_lid4_peildatum :
    art2_29_lid4_nageleefd peildatum = true ∧ art2_29_lid4_nageleefd ⟨2016, 12, 2⟩ = false := by
  decide

/-- Het beleid beslist: een café in Zuidland dat vrijdag om 01.00 uur dicht moet, krijgt een uur
extra, geen twee; een snackbar daar krijgt nooit ontheffing. -/
example :
    let o (uur : Nat) (h : hm uur 0 < 1440) : Ontheffing :=
      ⟨.inPeilweek .vrijdag 1 0, .inPeilweek .vrijdag uur 0 h⟩
    art2_29_lid4_binnenBeleid (.dorp .zuidland .drie) 0 true (o 2 (by decide)) = true ∧
    art2_29_lid4_binnenBeleid (.dorp .zuidland .drie) 0 true (o 3 (by decide)) = false ∧
    art2_29_lid4_binnenBeleid (.dorp .zuidland .een) 0 true (o 2 (by decide)) = false := by
  decide +kernel

/-! ## 2:29 lid 7: inrichting in een winkel -/

/-- APV 2:29 lid 7 (met de herstelde verwijzing naar 2:28 lid 2 onder a): een openbare inrichting in
een winkel heeft de sluitingstijden van de winkel, zoals die volgen uit de Winkeltijdenwet, het
Vrijstellingenbesluit en de Verordening winkeltijden Nissewaard. `none`: niet in een winkel. -/
def art2_29_lid7_gesloten (winkel : Option Winkel) (t : Moment) : Prop :=
  match winkel with
  | some w => Wetgeving.WinkeltijdenNissewaard.winkelGesloten w t.dag t.minuut = true
  | none => art2_29_lid1_inrichtingGesloten t

instance (w : Option Winkel) (t : Moment) : Decidable (art2_29_lid7_gesloten w t) := by
  unfold art2_29_lid7_gesloten; split <;> infer_instance

/-- Lid 7 werkt gelijk door in de vaststelling (lid 1) en het verbod (lid 5). -/
theorem art2_29_lid7_iff_lid5 (w : Option Winkel) (t : Moment) :
    art2_29_lid7_gesloten w t ↔ art2_29_lid5_7_verbodenGeopend w t := by
  cases w
  · exact art2_29_lid1_iff_lid5 t
  · exact Iff.rfl

/-- Een broodjeshoek in een gewone winkel moet vrijdag om 23.00 uur dicht zijn, een los café niet;
om 05.00 uur moeten beide dicht zijn. -/
example :
    art2_29_lid7_gesloten (some {}) (.inPeilweek .vrijdag 23 0) ∧
    ¬ art2_29_lid7_gesloten none (.inPeilweek .vrijdag 23 0) ∧
    art2_29_lid7_gesloten (some {}) (.inPeilweek .vrijdag 5 0) ∧
    art2_29_lid7_gesloten none (.inPeilweek .vrijdag 5 0) := by decide +kernel

/-- **Bevinding.** In een winkel die het Vrijstellingenbesluit geheel vrijstelt, zoals een
benzinestation, heeft de inrichting door lid 7 geen enkele sluitingstijd, ook niet om 03.00 uur. -/
theorem art2_29_lid7_vrijgesteldeWinkel (w : Winkel) (o : Option Ontheffing) (t : Moment)
    (h : Wetgeving.VrijstellingenbesluitWinkeltijdenwet.art2_9_winkelVrijgesteld w.feiten = true)
    (hr : w.rustdagontheffing = none) : ¬ art2_29_overtredingInrichting (some w) o t := by
  simp [art2_29_overtredingInrichting, art2_29_lid5_7_verbodenGeopend,
    Wetgeving.WinkeltijdenNissewaard.vrijgesteldeWinkel_nooitGesloten w h hr]

/-! ## 2:29 lid 9: Wet milieubeheer -/

/-- APV 2:29 lid 9: de Wet milieubeheer (tekst van de peildatum) voorziet in de situatie. -/
def art2_29_lid9_wmVoorziet (s : Wetgeving.WetMilieubeheer.Situatie) : Bool :=
  Wetgeving.WetMilieubeheer.voorziet .februari2024 s

/-- APV 2:29 lid 9, letterlijk: in een situatie die de Wet milieubeheer regelt, gelden lid 1
en lid 6 niet, maar lid 2 en lid 5 wel. Overtreding van de sluitingstijd van de inrichting
loopt via het verbod van lid 5, dus de situatie `_s` speelt geen rol. -/
def art2_29_lid9_overtredingInrichting_letterlijk (_s : Wetgeving.WetMilieubeheer.Situatie)
    (w : Option Winkel) (o : Option Ontheffing) (t : Moment) : Prop :=
  art2_29_overtredingInrichting w o t

/-- APV 2:29 lid 9, vermoedelijk bedoeld: in een Wm-situatie gelden lid 1 en 5 (de
inrichting) niet. -/
def art2_29_lid9_overtredingInrichting_bedoeld (s : Wetgeving.WetMilieubeheer.Situatie)
    (w : Option Winkel) (o : Option Ontheffing) (t : Moment) : Prop :=
  art2_29_lid9_wmVoorziet s = false ∧ art2_29_overtredingInrichting w o t

/-- APV 2:29 leden 3, 6 en 9: het bezoekersverbod voor het terras met de letterlijke uitzondering. -/
def art2_29_lid9_overtredingTerras (s : Wetgeving.WetMilieubeheer.Situatie) (o : Option Ontheffing)
    (t : Moment) (geopendOfBezoekersToegelaten : Prop) : Prop :=
  geopendOfBezoekersToegelaten ∧ art2_29_lid6_terrasVerboden t ∧
    art2_29_lid9_wmVoorziet s = false ∧ ¬ art2_29_lid3_ontheven o t = true

/-- **Letterlijk heeft lid 9 voor de inrichting geen effect**: ook in een Wm-situatie is
geopend zijn op de tijden van lid 1 (en 7) een overtreding, via lid 5, dat hetzelfde zegt als
lid 1. -/
theorem art2_29_lid9_letterlijk_zonder_effect (s : Wetgeving.WetMilieubeheer.Situatie)
    (w : Option Winkel) (o : Option Ontheffing) (t : Moment) :
    art2_29_lid9_overtredingInrichting_letterlijk s w o t ↔
      (art2_29_lid7_gesloten w t ∧ ¬ art2_29_lid3_ontheven o t = true) := by
  simp only [art2_29_lid9_overtredingInrichting_letterlijk, art2_29_overtredingInrichting,
    art2_29_lid7_iff_lid5]

/-- **Bevinding.** Zonder afvalstoffen voorziet de Wet milieubeheer op de peildatum niet. Het
openhouden van een inrichting of terras is geen handeling met afval, dus in beide lezingen van
lid 9 verandert er niets. -/
theorem art2_29_lid9_geenAfvalstof (s : Wetgeving.WetMilieubeheer.Situatie)
    (h : Wetgeving.WetMilieubeheer.art1_1_afvalstof s.voorwerp = false) (w : Option Winkel)
    (o : Option Ontheffing) (t : Moment) :
    art2_29_lid9_overtredingInrichting_bedoeld s w o t ↔
      art2_29_lid9_overtredingInrichting_letterlijk s w o t := by
  simp [art2_29_lid9_overtredingInrichting_bedoeld, art2_29_lid9_overtredingInrichting_letterlijk,
    art2_29_lid9_wmVoorziet, Wetgeving.WetMilieubeheer.geenAfvalstof_voorzietNiet _ s h]

/-- Een café dat 's nachts huishoudelijk afval stort. -/
def art2_29_voorbeeldAfval : Wetgeving.WetMilieubeheer.Situatie :=
  { voorwerp := { ontdoet := true, uitHuishouden := true }, handeling := .storten }

/-- De twee lezingen verschillen alleen als de Wet milieubeheer voorziet: op vrijdag om 03.00 uur
bij het storten van afval wel, zonder afval niet. -/
theorem art2_29_lid9_lezingen_verschillen :
    let t : Moment := .inPeilweek .vrijdag 3 0
    let geenAfval : Wetgeving.WetMilieubeheer.Situatie := { voorwerp := {}, handeling := .nalaten }
    art2_29_lid9_overtredingInrichting_letterlijk art2_29_voorbeeldAfval none none t ∧
    ¬ art2_29_lid9_overtredingInrichting_bedoeld art2_29_voorbeeldAfval none none t ∧
    art2_29_lid9_overtredingInrichting_bedoeld geenAfval none none t := by
  refine ⟨⟨?_, by decide⟩, fun h => absurd h.1 (by decide), by decide, ⟨?_, by decide⟩⟩ <;>
    decide +kernel

/-! ## 2:29 lid 8 en 10 -/

open Wetgeving.BesluitVaststellingZomertijd in
/-- APV 2:29 lid 8: de **werkelijke** duur (in minuten) van een sluiting van `van` tot `tot` op dag
`d`. De officiële tijd volgt het Besluit vaststelling zomertijd: ligt de klokwisseling (tussen 02.00
en 03.00 uur) in de sluiting, dan duurt die een uur korter of langer. -/
def art2_29_lid8_duur (van tot : Nat) (d : Dag) : Nat :=
  if van ≤ hm 2 0 ∧ hm 3 0 ≤ tot then
    match art2_overgang d with
    | none => tot - van
    | some .begin => tot - van - art1_minuten
    | some .einde => tot - van + art1_minuten
  else tot - van

/-- De sluiting van een terras op zondag (lid 2: 02.00–07.00 uur) duurt op 11 februari 2024 vijf
uur, op 31 maart vier en op 27 oktober zes. -/
example :
    let duur (d : Datum) := art2_29_lid8_duur (hm 2 0) (hm 7 0) d.nr
    duur ⟨2024, 2, 11⟩ = 300 ∧ duur ⟨2024, 3, 31⟩ = 240 ∧ duur ⟨2024, 10, 27⟩ = 360 := by
  decide +kernel

/-- De sluiting van de inrichting op zondag (05.30–07.00 uur) ligt na beide klokwisselingen;
daar heeft lid 8 op geen enkele dag invloed. -/
theorem art2_29_lid8_inrichting_na_klokwissel (d : Dag) :
    art2_29_lid8_duur (hm 5 30) (hm 7 0) d = 90 := by
  simp [art2_29_lid8_duur, hm]

/-- APV 2:29 lid 10: op de aanvraag tot ontheffing is de positieve fictieve beschikking
(Awb § 4.1.3.3) niet van toepassing. -/
def art2_29_lid10_lexSilentioPositivo : Wetgeving.Dienstenwet.Regeling := .nietVanToepassing

/-! ## APV 2:30 Afwijking sluitingstijd; tijdelijke sluiting -/

/-- Een besluit van de burgemeester op grond van 2:30 lid 1. -/
inductive Art2_30_Besluit where
  /-- Tijdelijk andere sluitingstijden (ruimer of strenger): gesloten of open op een moment, of
  `none` als het besluit over dat moment niets zegt. -/
  | andereTijden (gesloten : Moment → Option Bool)
  /-- Tijdelijke sluiting gedurende een periode. -/
  | sluiting (p : Periode)

/-- Wat het besluit voor een moment bepaalt: gesloten, open, of niets. -/
def Art2_30_Besluit.bepaalt : Art2_30_Besluit → Moment → Option Bool
  | .andereTijden f, t => f t
  | .sluiting p, t => if p.bevat t then some true else none

open Wetgeving.AfwijkendeSluitingstijdenNissewaard2020 in
/-- De aanwijzingsbesluiten voor Nieuwjaarsnacht (2020 en 2024) en Koningsnacht (2020). -/
def art2_30_nieuwjaarEnKoningsnacht (l : Lezing) (g : Gebied) : Art2_30_Besluit :=
  .andereTijden fun t => art1_afwijking l g t.datum t.minuut

/-- APV 2:30 lid 2: art. 13b Opiumwet voorziet in de situatie. `none`: er zijn geen drugs of
voorbereidingsmiddelen aangetroffen. Of de burgemeester 13b ook gebruikt, doet er niet toe. -/
def art2_30_lid2_opiumwetVoorziet (f : Option Wetgeving.Opiumwet.Art13b_Feiten) : Bool :=
  f.any Wetgeving.Opiumwet.art13b_voorziet

/-- APV 2:30 leden 1–2: gronden voor een tijdelijk besluit, buiten door art. 13b Opiumwet geregelde
situaties. De vijf gronden zijn open normen, te beoordelen door de burgemeester. -/
def art2_30_kanBesluiten (orde veiligheid zedelijkheid gezondheid bijzonder : Prop)
    (opium : Option Wetgeving.Opiumwet.Art13b_Feiten) : Prop :=
  (orde ∨ veiligheid ∨ zedelijkheid ∨ gezondheid ∨ bijzonder) ∧
    art2_30_lid2_opiumwetVoorziet opium = false

/-- Wat een besluit van lid 1 voor een moment bepaalt, met lid 2: in een situatie van art. 13b
Opiumwet geldt 2:30 niet en bepaalt het besluit niets. Een sluiting op grond van 13b zelf is
`Opiumwet.Sluitingsbesluit`. -/
def art2_30_bepaalt (b : Option Art2_30_Besluit) (opium : Option Wetgeving.Opiumwet.Art13b_Feiten)
    (t : Moment) : Option Bool :=
  if art2_30_lid2_opiumwetVoorziet opium then none else b.bind (·.bepaalt t)

/-- APV 2:30: wanneer de inrichting gesloten moet zijn. Bepaalt een besluit niets, dan gelden de
gewone tijden van 2:29 (lid 1 en 7). -/
def art2_30_gesloten (w : Option Winkel) (b : Option Art2_30_Besluit)
    (opium : Option Wetgeving.Opiumwet.Art13b_Feiten) (t : Moment) : Prop :=
  match art2_30_bepaalt b opium t with
  | some gesloten => gesloten = true
  | none => art2_29_lid7_gesloten w t

instance (w : Option Winkel) (b : Option Art2_30_Besluit)
    (o : Option Wetgeving.Opiumwet.Art13b_Feiten) (t : Moment) :
    Decidable (art2_30_gesloten w b o t) := by
  unfold art2_30_gesloten; split <;> infer_instance

/-- Tijdens een tijdelijke sluiting (2:30) is de inrichting altijd gesloten, tenzij art. 13b
Opiumwet voorziet. -/
theorem art2_30_sluiting_altijd (w : Option Winkel) (p : Periode)
    (o : Option Wetgeving.Opiumwet.Art13b_Feiten) (t : Moment) (hp : p.bevat t = true)
    (ho : art2_30_lid2_opiumwetVoorziet o = false) :
    art2_30_gesloten w (some (.sluiting p)) o t := by
  simp [art2_30_gesloten, art2_30_bepaalt, ho, Art2_30_Besluit.bepaalt, hp]

/-- 2:30 kan de sluitingstijden **verruimen**: in de Nieuwjaarsnacht van 2024 mocht een café om 01.30
uur open zijn, wat 2:29 lid 1 op maandag verbiedt; om 02.00 uur niet meer. -/
theorem art2_30_kan_verruimen :
    let b := some (art2_30_nieuwjaarEnKoningsnacht .letterlijk .elders)
    ¬ art2_30_gesloten none b none (.op ⟨2024, 1, 1⟩ 1 30) ∧
    art2_29_lid1_inrichtingGesloten (.op ⟨2024, 1, 1⟩ 1 30) ∧
    art2_30_gesloten none b none (.op ⟨2024, 1, 1⟩ 2 0) := by decide +kernel

/-- Zonder besluit geeft 2:30 precies 2:29. -/
theorem art2_30_zonder_besluit (w : Option Winkel) (o : Option Wetgeving.Opiumwet.Art13b_Feiten)
    (t : Moment) : art2_30_gesloten w none o t ↔ art2_29_lid7_gesloten w t := by
  simp [art2_30_gesloten, art2_30_bepaalt]

/-- Lid 2 hangt van de Opiumwet af: verkoop van hennep valt onder 13b, dus daarvoor kan de
burgemeester 2:30 niet gebruiken; hennep voor eigen gebruik valt er niet onder. -/
example :
    let cafe (g : Wetgeving.Opiumwet.Gebruik) : Option Wetgeving.Opiumwet.Art13b_Feiten :=
      some { pand := .lokaal true, middelen := [({ middel := Wetgeving.Opiumwet.hennep }, g)] }
    ¬ art2_30_kanBesluiten True False False False False (cafe .verkocht) ∧
    art2_30_kanBesluiten True False False False False (cafe .andersAanwezig) := by
  refine ⟨fun h => absurd h.2 (by decide +kernel), .inl trivial, by decide +kernel⟩

end Apv.H2
