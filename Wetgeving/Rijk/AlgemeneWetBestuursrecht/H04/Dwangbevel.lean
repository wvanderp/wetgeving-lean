import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Geldschulden
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.MedeBetrekking

/-!
# Awb, afdeling 4.4.4 en 4.4.5 (art. 4:112–4:125): aanmaning, dwangbevel, bezwaar en beroep

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-! ## Paragraaf 4.4.4.1: de aanmaning -/

/-- Een aanmaning (art. 4:112 en 4:113). -/
@[artikel "4:112", artikel "4:113"]
structure Aanmaning where
  toegezonden : Dag
  schriftelijk : Bool := true
  /-- Art. 4:112 lid 3: vermeldt dat bij te late betaling op kosten van de schuldenaar wordt ingevorderd. -/
  gevolgenVermeld : Bool
  /-- Art. 4:113 lid 2: de vermelde vergoeding, in euro. -/
  vergoedingVermeld : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 4:112 lid 1 en 2: de laatste dag van de aanmaningstermijn: twee weken vanaf de dag na toezending, tenzij een
wettelijk voorschrift een andere termijn geeft. -/
@[artikel "4:112" 1, artikel "4:112" 2]
def Aanmaning.laatsteDag (bijVoorschrift : Option Dag) (a : Aanmaning) : Option Dag :=
  bijVoorschrift <|> AlgemeneTermijnenwet.einddag a.toegezonden (.weken 2)

/-- Art. 4:112: de aanmaning is in orde. Zij kan alleen worden gestuurd aan wie in verzuim is (art. 4:97), en niet
tijdens uitstel van betaling (art. 4:94 lid 2). -/
@[artikel "4:112" 1, artikel "4:112" 3]
def Aanmaning.inOrde (laatsteBetaaldag : Dag) (uitstel : List Uitstel) (a : Aanmaning) : Bool :=
  decide (laatsteBetaaldag < a.toegezonden) && art4_94_lid2_magInvorderen uitstel a.toegezonden && a.schriftelijk &&
    a.gevolgenVermeld

/-- Art. 4:113 lid 1: de vergoeding voor de aanmaning, in euro: € 9 onder de grens en € 20 vanaf de grens. De wettekst
noemt € 454. Bij de tekst staat een redactionele noot dat het bedrag per 1 januari 2015 € 500 is; wie daarvan uitgaat,
geeft `grens := 500` mee. -/
@[artikel "4:113" 1]
def art4_113_lid1_vergoeding (schuld : Nat) (grens : Nat := 454) : Nat := if schuld < grens then 9 else 20

example : art4_113_lid1_vergoeding 453 = 9 ∧ art4_113_lid1_vergoeding 454 = 20 ∧
    art4_113_lid1_vergoeding 454 500 = 9 := by
  decide

/-- Art. 4:113: wat het bestuursorgaan voor de aanmaning in rekening kan brengen: alleen wat zij vermeldt, en nooit meer
dan lid 1 toelaat. -/
@[artikel "4:113" 1, artikel "4:113" 2]
def Aanmaning.verschuldigdeVergoeding (schuld : Nat) (a : Aanmaning) : Nat :=
  min (a.vergoedingVermeld.getD 0) (art4_113_lid1_vergoeding schuld)

/-- Een aanmaning die geen vergoeding noemt, kost niets, en meer dan € 20 kost zij nooit. -/
theorem Aanmaning.vergoedingBegrensd (schuld : Nat) (a : Aanmaning) :
    a.verschuldigdeVergoeding schuld ≤ 20 ∧ (a.vergoedingVermeld = none → a.verschuldigdeVergoeding schuld = 0) := by
  constructor
  · refine Nat.le_trans (Nat.min_le_right _ _) ?_
    unfold art4_113_lid1_vergoeding; split <;> omega
  · intro h; simp [verschuldigdeVergoeding, h]

/-- Uitstel van betaling houdt ook de aanmaning tegen (art. 4:94 lid 2 en 4:112). -/
theorem Aanmaning.nietTijdensUitstel (l : Dag) (u : List Uitstel) (a : Aanmaning)
    (h : art4_94_lid2_magInvorderen u a.toegezonden = false) : a.inOrde l u = false := by simp [inOrde, h]

/-! ## Paragraaf 4.4.4.2: invordering bij dwangbevel -/

/-- Een dwangbevel, met de vermeldingen van art. 4:122. -/
@[artikel "4:114", artikel "4:122"]
structure Dwangbevel where
  uitgevaardigd : Dag
  /-- Art. 4:114: een schriftelijk bevel van een bestuursorgaan om een geldsom van art. 4:85 te laten betalen. -/
  schriftelijkVanBestuursorgaan : Bool
  /-- Art. 4:122 lid 1 onder a: het woord «dwangbevel» staat bovenaan. -/
  opschrift : Bool
  /-- b -/
  hoofdsom : Bool
  /-- c: de beschikking of het voorschrift waaruit de schuld voortvloeit. -/
  grondslag : Bool
  /-- d -/
  kosten : Bool
  /-- e: het kan op kosten van de schuldenaar ten uitvoer worden gelegd. -/
  tenuitvoerleggingVermeld : Bool
  /-- Art. 4:122 lid 2 onder a: `none` als er geen aanmaningsvergoeding is, anders of het bedrag is vermeld. -/
  aanmaningsvergoeding : Option Bool := none
  /-- Lid 2 onder b: `none` als er geen rente is, anders of de ingangsdatum is vermeld. -/
  ingangRente : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 4:114: het stuk is een dwangbevel, bij een schuld waarvoor titel 4.4 geldt. -/
@[artikel "4:114"]
def art4_114_dwangbevel (bron : Geldschuldbron) (d : Dwangbevel) : Bool :=
  d.schriftelijkVanBestuursorgaan && titel4_4_geldt bron

/-- Art. 4:122: het dwangbevel vermeldt alles wat het moet vermelden. -/
@[artikel "4:122" 1, artikel "4:122" 2]
def Dwangbevel.vermeldtAlles (d : Dwangbevel) : Bool :=
  d.opschrift && d.hoofdsom && d.grondslag && d.kosten && d.tenuitvoerleggingVermeld &&
    d.aanmaningsvergoeding.getD true && d.ingangRente.getD true

/-- De feiten voor de uitvaardiging (art. 4:115 en 4:117). -/
@[artikel "4:115", artikel "4:117"]
structure Art4_117_Feiten where
  /-- Art. 4:115: de wet kent de bevoegdheid toe, bijvoorbeeld art. 4:57 lid 2 of 5:10 lid 2. -/
  bijWetToegekend : Bool
  /-- De laatste dag van de aanmaningstermijn, als er is aangemaand. -/
  eindeAanmaning : Option Dag
  /-- De dag waarop alles is betaald. -/
  volledigBetaald : Option Dag := none
  /-- Art. 4:117 lid 2: de wet laat een dwangbevel zonder aanmaning of voor het einde van de termijn toe, en dat is
  nodig. -/
  zonderAanmaning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:115 en 4:117: op dag `nu` kan een dwangbevel worden uitgevaardigd. -/
@[artikel "4:115", artikel "4:117" 1, artikel "4:117" 2]
def Art4_117_Feiten.magUitvaardigen (f : Art4_117_Feiten) (nu : Dag) : Bool :=
  f.bijWetToegekend && !f.volledigBetaald.any (· ≤ nu) && (f.zonderAanmaning || f.eindeAanmaning.any (· < nu))

/-- Zonder grondslag in een wet in formele zin is een dwangbevel niet mogelijk, hoe lang er ook niet is betaald. -/
theorem art4_115_legaliteit (f : Art4_117_Feiten) (nu : Dag) (h : f.bijWetToegekend = false) :
    f.magUitvaardigen nu = false := by simp [Art4_117_Feiten.magUitvaardigen, h]

/-- Art. 4:118: de hoorplicht van art. 4:8 geldt niet voor de aanmaning en het dwangbevel. `hoorplicht` is de uitkomst
van `art4_8_horen`. -/
@[artikel "4:118"]
def art4_118_horen (aanmaningOfDwangbevel hoorplicht : Bool) : Bool := !aanmaningOfDwangbevel && hoorplicht

/-- Wat bij het dwangbevel kan worden ingevorderd (art. 4:119), in euro. Het kan meer verplichtingen bevatten (lid 2).
-/
@[artikel "4:119" 1, artikel "4:119" 2]
def art4_119_invorderbaar (hoofdsommen : List Nat) (aanmaningsvergoeding rente kosten : Nat) : Nat :=
  hoofdsommen.sum + aanmaningsvergoeding + rente + kosten

/-- De kosten van een dwangbevel (art. 4:120). -/
@[artikel "4:120" 2]
inductive Art4_120_Kosten where
  /-- Lid 2, eerste zin: tarieven op grond van art. 434a van het Wetboek van Burgerlijke Rechtsvordering. -/
  | gerechtelijk
  /-- Lid 2, tweede zin: tarieven bij algemene maatregel van bestuur. -/
  | buitengerechtelijk
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "434a" voor Art4_120_Kosten omdat "art. 4:120 lid 2: tarieven"

/-- Art. 4:120: de kosten komen voor wie het dwangbevel krijgt, ook als hij alsnog betaalt en er niets of maar een deel
ten uitvoer is gelegd. -/
@[artikel "4:120" 1, artikel "4:120" 2, artikel "4:120" 3]
def art4_120_kosten (betekend : Bool) (tarief : Art4_120_Kosten → Nat) (gemaakt : List Art4_120_Kosten)
    (_volledigTenUitvoerGelegd : Bool) : Nat :=
  if betekend then (gemaakt.map tarief).sum else 0

/-- Art. 4:120 lid 3: betaling na de betekening maakt de kosten niet ongedaan. -/
theorem art4_120_lid3_ookBijBetaling (t : Art4_120_Kosten → Nat) (g : List Art4_120_Kosten) :
    art4_120_kosten true t g false = art4_120_kosten true t g true := rfl

/-- Art. 4:121: bij beslag op grond van een dwangbevel voor een deel van de schuld kunnen ook de termijnen worden
ingevorderd die op dat moment zijn vervallen, mits het bedrag uit het dwangbevel is op te maken. Elke termijn is een
vervaldag met een bedrag. -/
@[artikel "4:121"]
def art4_121_invorderbaar (termijnen : List (Dag × Nat)) (beslag : Dag) (uitDwangbevelOpTeMaken : Bool)
    (gedeelteInDwangbevel : Nat) : Nat :=
  if uitDwangbevelOpTeMaken then ((termijnen.filter (·.1 ≤ beslag)).map (·.2)).sum else gedeelteInDwangbevel

/-- De betekening van het dwangbevel (art. 4:123). -/
@[artikel "4:123"]
structure Art4_123_Betekening where
  /-- Lid 1: door een exploot. -/
  bijExploot : Bool
  /-- Lid 2: het exploot noemt de rechtbank waar tegen dwangbevel en tenuitvoerlegging kan worden opgekomen. -/
  rechtbankVermeld : Bool
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "438" voor Art4_123_Betekening
  omdat "art. 4:123 lid 2: executiegeschil"
vereist WetboekVanBurgerlijkeRechtsvordering art "438a" voor Art4_123_Betekening
  omdat "art. 4:123 lid 2: executiegeschil"

/-- Art. 4:123 lid 1: bekendgemaakt is het dwangbevel door betekening. Art. 3:41–3:45 gelden niet: toezending is niet
genoeg, en een rechtsmiddelverwijzing volgens art. 3:45 hoeft niet. -/
@[artikel "4:123" 1]
def Art4_123_Betekening.bekendgemaakt (b : Art4_123_Betekening) : Bool := b.bijExploot

@[artikel "4:123" 1, artikel "4:123" 2]
def Art4_123_Betekening.inOrde (b : Art4_123_Betekening) : Bool := b.bijExploot && b.rechtbankVermeld

/-- Art. 4:116: het dwangbevel is een executoriale titel. Voor de tenuitvoerlegging moet het zijn betekend. -/
@[artikel "4:116"]
def art4_116_tenuitvoerlegging (bevoegdUitgevaardigd : Bool) (d : Dwangbevel) (b : Art4_123_Betekening) : Bool :=
  bevoegdUitgevaardigd && d.schriftelijkVanBestuursorgaan && b.bekendgemaakt

/-- De weg waarlangs een bestuursorgaan een geldschuld int. -/
inductive Invorderingsweg where
  | dwangbevel
  /-- Art. 4:124: de bevoegdheden van een gewone schuldeiser, zoals een vordering bij de burgerlijke rechter. -/
  | privaatrecht
  deriving DecidableEq, Repr

/-- Art. 4:124: naast het dwangbevel ("ook") houdt het bestuursorgaan de bevoegdheden van een schuldeiser. -/
@[artikel "4:124"]
def Invorderingsweg.open_ (magDwangbevel : Bool) : Invorderingsweg → Bool
  | .dwangbevel => magDwangbevel
  | .privaatrecht => true

/-! ## Afdeling 4.4.5: bezwaar en beroep -/

/-- Een bijkomende beschikking over een geldschuld (art. 4:125 lid 1). -/
@[artikel "4:125" 1]
inductive Art4_125_Bijkomend where
  | verrekening | uitstel | voorschot | rente | kwijtschelding
  /-- Een andere beschikking, zoals de aanmaningsvergoeding: zij staat niet in de opsomming. -/
  | anders
  deriving DecidableEq, Repr

/-- Waar de lopende procedure over gaat. -/
@[artikel "4:125" 1, artikel "4:125" 2]
inductive Art4_125_Hoofdzaak where
  /-- Lid 1: de beschikking die de betalingsverplichting vaststelt. -/
  | vaststelling
  /-- Lid 2: een eerdere bijkomende beschikking. -/
  | bijkomend
  deriving DecidableEq, Repr

/-- Art. 4:125: wat er in de lopende procedure met een bijkomende beschikking gebeurt. Is de hoofdzaak zelf een
bijkomende beschikking, dan gaat het alleen om een latere over dezelfde schuld (lid 2). Lid 5 verklaart dit van
overeenkomstige toepassing op de voorlopige voorziening. -/
@[artikel "4:125" 1, artikel "4:125" 2, artikel "4:125" 3, artikel "4:125" 5]
def art4_125_lot (hoofd : Art4_125_Hoofdzaak) (b : Art4_125_Bijkomend) (zelfdeOrgaan zelfdeSchuld later betwist : Bool)
    (p : Procedure) (behandelingElders : Bool) : Meelot :=
  if b != .anders && zelfdeSchuld && (match hoofd with | .vaststelling => zelfdeOrgaan | .bijkomend => later)
  then medeBetrekking p betwist behandelingElders else .valtErbuiten

/-- Art. 4:125 lid 4: in beroep legt de belanghebbende zo mogelijk een afschrift over. -/
@[artikel "4:125" 4]
def art4_125_lid4_afschriftInOrde : Procedure → Bool → Bool → Bool := medeBetrekking_afschriftInOrde

/-- Een betwiste rentebeschikking loopt mee in het bezwaar tegen de vaststelling, zonder eigen bezwaarschrift. -/
example : art4_125_lot .vaststelling .rente true true true true .bezwaar false = .wordtMeegenomen := by decide

end Wetgeving.Awb
