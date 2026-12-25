import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidieverlening

/-!
# Awb, afdeling 4.2.5–4.2.7 (art. 4:42–4:57): vaststelling, intrekking, betaling en terugvordering

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 4:54 en 4:55 zijn vervallen.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-! ## Afdeling 4.2.5: de subsidievaststelling -/

/-- Een beschikking tot subsidievaststelling (art. 4:42). -/
@[artikel "4:42"]
structure Subsidievaststelling where
  /-- Het vastgestelde bedrag, in euro. -/
  bedrag : Nat
  vastgesteld : Dag
  bekendgemaakt : Dag
  /-- Er ging een beschikking tot verlening aan vooraf. -/
  naVerlening : Bool
  /-- Art. 4:43 lid 1: de activiteiten zijn aangeduid. -/
  activiteitenAangeduid : Bool
  deriving DecidableEq, Repr

/-- Art. 4:42 en 4:52 lid 1: de vaststelling geeft aanspraak op betaling van het vastgestelde bedrag, na aftrek van
betaalde voorschotten (art. 4:95 lid 4). -/
@[artikel "4:42", artikel "4:52" 1]
def Subsidievaststelling.teBetalen (v : Subsidievaststelling) (voorschotten : Nat) : Nat := v.bedrag - voorschotten

/-- Art. 4:43 lid 1: zonder verlening moet de vaststelling zelf de activiteiten aanduiden. -/
@[artikel "4:43" 1]
def Subsidievaststelling.inOrde (v : Subsidievaststelling) : Bool := v.naVerlening || v.activiteitenAangeduid

/-- Art. 4:43 lid 2: bij een vaststelling zonder verlening gelden art. 4:32, 4:35 lid 2 en 3, 4:38 en 4:39
overeenkomstig. Van de gronden van art. 4:35 vallen die van lid 1 dus weg: de activiteiten zijn dan al verricht of
worden vooraf vastgesteld. -/
@[artikel "4:43" 2]
def art4_43_lid2_weigering (g : Art4_35_Gronden) : Art4_35_Gevolg :=
  art4_35_weigering
    { g with activiteitenBlijvenUit := false, verplichtingenGeschonden := false, geenVerantwoording := false }

/-- Wie de aanvraag tot vaststelling moet doen, en wanneer (art. 4:44 lid 1). -/
@[artikel "4:44" 1]
inductive Art4_44_Aanvraagwijze where
  /-- De hoofdregel: na afloop van de activiteiten of het tijdvak. -/
  | naAfloop
  /-- a: ambtshalve vaststelling binnen een bepaalde termijn (art. 4:47 onder a). -/
  | geenAmbtshalve
  /-- b: telkens na een gedeelte van het tijdvak. -/
  | perGedeelte
  /-- c: anders geregeld in de overeenkomst van art. 4:36 lid 1. -/
  | volgensOvereenkomst
  deriving DecidableEq, Repr

@[artikel "4:44" 1]
def art4_44_lid1_wijze (ambtshalveBepaald perGedeelteBepaald anderszinsOvereengekomen : Bool) : Art4_44_Aanvraagwijze :=
  if ambtshalveBepaald then .geenAmbtshalve
  else if perGedeelteBepaald then .perGedeelte
  else if anderszinsOvereengekomen then .volgensOvereenkomst
  else .naAfloop

/-- De termijnen voor de aanvraag tot vaststelling (art. 4:44 lid 2 en 3). -/
@[artikel "4:44"]
structure Art4_44_Termijnen where
  /-- Laatste dag volgens het wettelijk voorschrift. -/
  bijVoorschrift : Option Dag := none
  /-- Laatste dag volgens de verlening. -/
  bijVerlening : Option Dag := none
  /-- Lid 3: laatste dag van de termijn die het bestuursorgaan later heeft gesteld. -/
  naderGesteld : Option Dag := none
  ingediend : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:44 lid 2: de termijn uit het wettelijk voorschrift gaat voor; anders geldt die uit de verlening. -/
@[artikel "4:44" 2]
def Art4_44_Termijnen.laatsteDag (t : Art4_44_Termijnen) : Option Dag := t.bijVoorschrift <|> t.bijVerlening

/-- Art. 4:44 lid 3: het bestuursorgaan kan een termijn stellen: er is er geen, of zij is verstreken zonder aanvraag. -/
@[artikel "4:44" 3]
def Art4_44_Termijnen.magTermijnStellen (t : Art4_44_Termijnen) (nu : Dag) : Bool :=
  t.ingediend.isNone && t.laatsteDag.all (· < nu)

/-- Art. 4:44 lid 4: na de nader gestelde termijn kan de subsidie ambtshalve worden vastgesteld. -/
@[artikel "4:44" 4]
def Art4_44_Termijnen.magAmbtshalve (t : Art4_44_Termijnen) (nu : Dag) : Bool :=
  t.naderGesteld.any fun l => decide (l < nu) && !t.ingediend.any (· ≤ l)

/-- Zonder nader gestelde termijn is ambtshalve vaststelling op grond van art. 4:44 lid 4 niet mogelijk. -/
theorem art4_44_lid4_eerstTermijn (t : Art4_44_Termijnen) (nu : Dag) (h : t.naderGesteld = none) :
    t.magAmbtshalve nu = false := by simp [Art4_44_Termijnen.magAmbtshalve, h]

/-- Art. 4:45: bij de aanvraag tot vaststelling toont de ontvanger aan dat de activiteiten volgens de verplichtingen
zijn verricht, en legt hij rekening en verantwoording af. Het eerste hoeft niet bij een vaststelling vooraf. -/
@[artikel "4:45" 1, artikel "4:45" 2]
def art4_45_voldaan (vooraf activiteitenAangetoond verantwoordingAfgelegd verantwoordingVanBelang : Bool) : Bool :=
  (vooraf || activiteitenAangetoond) && (verantwoordingAfgelegd || !verantwoordingVanBelang)

/-- Tekortkomingen die art. 4:46 lid 2 en 4:48 lid 1 onder a–d beide noemen. -/
@[artikel "4:46" 2, artikel "4:48" 1]
structure Subsidietekortkoming where
  /-- a: de activiteiten hebben niet of niet geheel plaatsgevonden. -/
  activiteitenNietVerricht : Bool := false
  /-- b: niet voldaan aan de verplichtingen. -/
  verplichtingenGeschonden : Bool := false
  /-- c: onjuiste of onvolledige gegevens; juiste zouden tot een andere verlening hebben geleid. -/
  onjuisteGegevens : Bool := false
  /-- d: de verlening was anderszins onjuist, en de ontvanger wist dat of behoorde het te weten. -/
  kenbaarOnjuisteVerlening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:46 lid 2: de subsidie kan lager worden vastgesteld. -/
@[artikel "4:46" 2]
def art4_46_lid2_lagerMogelijk (t : Subsidietekortkoming) : Bool :=
  t.activiteitenNietVerricht || t.verplichtingenGeschonden || t.onjuisteGegevens || t.kenbaarOnjuisteVerlening

/-- Art. 4:46: het bedrag van de vaststelling. `verleend` is het bedrag volgens de verlening en `verlaagdNaar` het
bedrag dat het bestuursorgaan bij een tekortkoming kiest. Een hoger bedrag dan verleend volgt hier nooit uit. -/
@[artikel "4:46" 1, artikel "4:46" 2]
def art4_46_vastTeStellen (verleend : Nat) (t : Subsidietekortkoming) (verlaagdNaar : Option Nat) : Nat :=
  if art4_46_lid2_lagerMogelijk t then min verleend (verlaagdNaar.getD verleend) else verleend

/-- Art. 4:46 lid 1: zonder tekortkoming krijgt de ontvanger wat is verleend. -/
theorem art4_46_lid1_overeenkomstig (v : Nat) (l : Option Nat) : art4_46_vastTeStellen v {} l = v := rfl

/-- Art. 4:46 lid 3: de kosten die meetellen: de werkelijke kosten zonder wat in redelijkheid niet noodzakelijk was. -/
@[artikel "4:46" 3]
def art4_46_lid3_kosten (werkelijk nietNoodzakelijk : Nat) : Nat := werkelijk - nietNoodzakelijk

/-- Gronden voor ambtshalve vaststelling (art. 4:47). -/
@[artikel "4:47"]
structure Art4_47_Gronden where
  /-- a: bij wettelijk voorschrift of bij de verlening is een termijn voor ambtshalve vaststelling bepaald. -/
  termijnBepaald : Bool := false
  /-- b: art. 4:44 lid 4. -/
  aanvraagUitgebleven : Bool := false
  /-- c: verlening of vaststelling wordt ingetrokken of ten nadele gewijzigd. -/
  ingetrokkenOfGewijzigd : Bool := false
  deriving DecidableEq, Repr

@[artikel "4:47"]
def art4_47_magAmbtshalve (g : Art4_47_Gronden) : Bool :=
  g.termijnBepaald || g.aanvraagUitgebleven || g.ingetrokkenOfGewijzigd

/-! ## Afdeling 4.2.6: intrekking en wijziging -/

/-- Gronden om de verlening met terugwerkende kracht in te trekken of te wijzigen (art. 4:48 lid 1). -/
@[artikel "4:48" 1]
structure Art4_48_Gronden extends Subsidietekortkoming where
  /-- a, tweede helft: de activiteiten zullen niet of niet geheel plaatsvinden. -/
  activiteitenBlijvenUit : Bool := false
  /-- e: beroep op het begrotingsvoorbehoud (art. 4:34 lid 5). -/
  begrotingsvoorbehoud : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:48 lid 1: zolang de subsidie niet is vastgesteld, kan de verlening worden ingetrokken of gewijzigd. -/
@[artikel "4:48" 1]
def art4_48_magIntrekken (vastgesteld : Bool) (g : Art4_48_Gronden) : Bool :=
  !vastgesteld && (art4_46_lid2_lagerMogelijk g.toSubsidietekortkoming || g.activiteitenBlijvenUit ||
    g.begrotingsvoorbehoud)

/-- Elke grond voor lagere vaststelling is vóór de vaststelling ook een grond voor intrekking van de verlening. -/
theorem art4_46_lid2_ookIntrekkingsgrond (t : Subsidietekortkoming) (h : art4_46_lid2_lagerMogelijk t = true) :
    art4_48_magIntrekken false { toSubsidietekortkoming := t } = true := by simp [art4_48_magIntrekken, h]

/-- Art. 4:48 lid 2 en 4:49 lid 2: de intrekking werkt terug tot de verlening of vaststelling, tenzij het besluit anders
bepaalt. -/
@[artikel "4:48" 2, artikel "4:49" 2]
def art4_48_49_werktVanaf (oorspronkelijk : Dag) (andersBepaald : Option Dag) : Dag :=
  andersBepaald.getD oorspronkelijk

/-- Gronden om de vaststelling in te trekken of te wijzigen (art. 4:49 lid 1). -/
@[artikel "4:49" 1]
inductive Art4_49_Grond where
  /-- a: feiten die het bestuursorgaan redelijkerwijs niet kon kennen en die tot een lagere vaststelling hadden geleid.
  -/
  | nieuweFeiten
  /-- b: de vaststelling was onjuist en de ontvanger wist dat of behoorde het te weten. -/
  | kenbaarOnjuist
  /-- c: na de vaststelling is een verplichting geschonden, op deze dag. -/
  | schendingNaVaststelling (dag : Dag)
  deriving DecidableEq, Repr

/-- Art. 4:49 lid 3: de dag waarna intrekken niet meer kan. "Zijn verstreken sedert" is gelezen als: op de dag vijf jaar
later kan het nog. -/
@[artikel "4:49" 3]
def art4_49_lid3_laatsteDag (v : Subsidievaststelling) : Art4_49_Grond → Dag
  | .nieuweFeiten | .kenbaarOnjuist => jarenLater v.bekendgemaakt 5
  | .schendingNaVaststelling dag => jarenLater dag 5

/-- Art. 4:49 lid 1 en 3: de vaststelling kan op dag `nu` worden ingetrokken of ten nadele worden gewijzigd. -/
@[artikel "4:49" 1, artikel "4:49" 3]
def art4_49_magIntrekken (v : Subsidievaststelling) (g : Option Art4_49_Grond) (nu : Dag) : Bool :=
  g.any fun g => decide (nu ≤ art4_49_lid3_laatsteDag v g)

/-- Gronden voor intrekking of wijziging van de verlening voor de toekomst (art. 4:50 lid 1). -/
@[artikel "4:50" 1]
inductive Art4_50_Grond where
  /-- a -/
  | verleningOnjuist
  /-- b: veranderde omstandigheden of gewijzigde inzichten verzetten zich in overwegende mate tegen voortzetting. -/
  | veranderdeOmstandigheden
  /-- c -/
  | wettelijkVoorschrift
  deriving DecidableEq, Repr

/-- Art. 4:50 lid 1: dit kan alleen vóór de vaststelling en met een redelijke termijn. -/
@[artikel "4:50" 1]
def art4_50_magIntrekken (vastgesteld redelijkeTermijn : Bool) (g : Option Art4_50_Grond) : Bool :=
  !vastgesteld && redelijkeTermijn && g.isSome

/-- Art. 4:50 lid 2: de schade van wie op de subsidie vertrouwde, wordt vergoed bij grond a en b, niet bij c. -/
@[artikel "4:50" 2]
def art4_50_lid2_schadevergoeding : Art4_50_Grond → Bool
  | .verleningOnjuist | .veranderdeOmstandigheden => true
  | .wettelijkVoorschrift => false

/-- Een langdurige subsidierelatie (art. 4:51). -/
@[artikel "4:51"]
structure Art4_51_Weigering where
  /-- Aantal achtereenvolgende jaren waarover subsidie is verstrekt. -/
  jaren : Nat
  /-- Voor (in hoofdzaak) dezelfde voortdurende activiteiten. -/
  dezelfdeActiviteiten : Bool
  /-- Het geweigerde tijdvak sluit op het vorige aan. -/
  aansluitend : Bool
  /-- De weigering steunt op veranderde omstandigheden of gewijzigde inzichten. -/
  wegensVeranderdeOmstandigheden : Bool
  deriving DecidableEq, Repr

/-- Art. 4:51 lid 1: de weigering kan alleen met een redelijke termijn. -/
@[artikel "4:51" 1]
def Art4_51_Weigering.redelijkeTermijnNodig (w : Art4_51_Weigering) : Bool :=
  decide (3 ≤ w.jaren) && w.dezelfdeActiviteiten && w.aansluitend && w.wegensVeranderdeOmstandigheden

/-- Art. 4:51 lid 2: het aantal dagen waarover na het tijdvak nog subsidie wordt verleend, zo nodig boven het plafond.
`termijn` is de redelijke termijn in dagen, gerekend vanaf de bekendmaking van het voornemen. -/
@[artikel "4:51" 2]
def art4_51_lid2_afbouwdagen (voornemen eindTijdvak : Dag) (termijn : Nat) : Nat := voornemen + termijn - eindTijdvak

/-- Is de weigering vroeg genoeg aangekondigd, dan volgt er geen afbouwsubsidie. -/
theorem art4_51_lid2_tijdigAangekondigd (v e t : Nat) (h : v + t ≤ e) : art4_51_lid2_afbouwdagen v e t = 0 := by
  unfold art4_51_lid2_afbouwdagen; omega

/-! ## Afdeling 4.2.7: betaling en terugvordering -/

/-- Waar een afwijkende betalingstermijn of betaling in gedeelten is geregeld. -/
inductive Subsidieregeling where
  | bijVoorschrift
  /-- Bij de verlening, of zonder verlening bij de vaststelling. -/
  | bijBeschikking
  | nietGeregeld
  deriving DecidableEq, Repr

/-- Art. 4:52 lid 2: van de betalingstermijn van art. 4:87 lid 1 kan bij beschikking alleen worden afgeweken als de
subsidie niet op een wettelijk voorschrift berust. Bij wettelijk voorschrift kan het altijd (art. 4:87 lid 2). -/
@[artikel "4:52" 2]
def art4_52_lid2_afwijkendeTermijn (opVoorschrift : Bool) : Subsidieregeling → Bool
  | .bijVoorschrift => true
  | .bijBeschikking => !opVoorschrift
  | .nietGeregeld => false

/-- Art. 4:53: betaling in gedeelten, mits berekening en tijdstippen zijn bepaald: bij wettelijk voorschrift, of bij de
beschikking als de subsidie niet op een voorschrift berust. -/
@[artikel "4:53" 1, artikel "4:53" 2]
def art4_53_inGedeelten (opVoorschrift berekeningBepaald tijdstippenBepaald : Bool) (r : Subsidieregeling) : Bool :=
  berekeningBepaald && tijdstippenBepaald && art4_52_lid2_afwijkendeTermijn opVoorschrift r

/-- Art. 4:56 en 4:96 lid 2: de verplichting tot betaling is op dag `nu` opgeschort door een schriftelijke kennisgeving
van het ernstige vermoeden. De opschorting eindigt met de bekendmaking van de beschikking over intrekking of wijziging,
en uiterlijk na dertien weken. "Dan wel" is gelezen als: wat zich het eerst voordoet. -/
@[artikel "4:56", artikel "4:96" 2]
def art4_56_opgeschort (kennisgeving : Dag) (beschikking : Option Dag) (nu : Dag) : Bool :=
  decide (kennisgeving ≤ nu) && decide (nu ≤ kennisgeving + weken 13) && beschikking.all (nu ≤ ·)

/-- Vanaf veertien weken na de kennisgeving moet weer worden betaald, wat er ook met de beschikking is gebeurd. -/
theorem art4_56_nietLanger (k : Dag) (b : Option Dag) (nu : Dag) (h : k + weken 14 ≤ nu) :
    art4_56_opgeschort k b nu = false := by
  have : ¬ nu ≤ k + weken 13 := Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) k) h)
  simp [art4_56_opgeschort, this]

/-- Art. 4:57 lid 4: de laatste dag waarop onverschuldigd betaalde subsidie kan worden teruggevorderd. `schending` is de
dag van de handeling van art. 4:49 lid 1 onder c. -/
@[artikel "4:57" 4]
def art4_57_lid4_laatsteDag (vastgesteld : Dag) (schending : Option Dag) : Dag :=
  jarenLater (schending.getD vastgesteld) 5

/-- Hoe het terug te vorderen bedrag wordt geïnd. -/
@[artikel "4:57" 2, artikel "4:57" 3]
inductive Art4_57_Inning where
  /-- Lid 2. -/
  | dwangbevel
  /-- Lid 3: verrekening met subsidie aan dezelfde ontvanger voor dezelfde activiteiten over een ander tijdvak. -/
  | verrekening (zelfdeOntvanger zelfdeActiviteiten anderTijdvak : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:57 lid 2 en 3: deze manier van innen is toegestaan. Lid 2 is de wettelijke grondslag die art. 4:115 eist. -/
@[artikel "4:57" 2, artikel "4:57" 3]
def Art4_57_Inning.toegestaan : Art4_57_Inning → Bool
  | .dwangbevel => true
  | .verrekening o a t => o && a && t

/-- Art. 4:57 lid 1 en 4: onverschuldigd betaalde subsidie kan op dag `nu` worden teruggevorderd. -/
@[artikel "4:57" 1, artikel "4:57" 4]
def art4_57_magTerugvorderen (betaald verschuldigd : Nat) (vastgesteld : Dag) (schending : Option Dag) (nu : Dag) :
    Bool :=
  decide (verschuldigd < betaald) && decide (nu ≤ art4_57_lid4_laatsteDag vastgesteld schending)

/-- Voor de intrekking tellen de vijf jaar vanaf de bekendmaking (art. 4:49 lid 3), voor de terugvordering vanaf de
vaststelling (art. 4:57 lid 4). Is de vaststelling later bekendgemaakt dan vastgesteld, dan zijn er dagen waarop
intrekken nog kan en terugvorderen niet meer: hier 5 maart 2024. -/
theorem art4_57_lid4_eerderDanIntrekking :
    let v : Subsidievaststelling := {
      bedrag := 0, vastgesteld := Datum.nr ⟨2019, 3, 1⟩, bekendgemaakt := Datum.nr ⟨2019, 3, 8⟩
      naVerlening := true, activiteitenAangeduid := true }
    let nu := Datum.nr ⟨2024, 3, 5⟩
    art4_49_magIntrekken v (some .kenbaarOnjuist) nu = true ∧
      art4_57_magTerugvorderen 1000 v.bedrag v.vastgesteld none nu = false := by
  set_option maxRecDepth 8000 in decide

end Wetgeving.Awb
