import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen

/-!
# Gemeentewet, hoofdstuk VIII: plannen, provincie en Rijk (art. 108 lid 3, 109–120 en 122)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 108 lid 3 en 109 -/

/-- Art. 108 lid 3: wat het Rijk vergoedt van de kosten van medebewind: het deel dat ten laste van de gemeente blijft. Is voor de
kosten een regeling gegeven volgens art. 110 lid 5, 119 lid 4 of 120 lid 2, dan gaat die voor. Bedragen in euro. -/
@[artikel "108" 3]
def art108_lid3_vergoeding (b : Art108_Bevoegdheid) (kosten gedektUitAndereBron : Nat) (eigenCompensatieregeling : Option Nat) : Nat :=
  match b with
  | .autonomie => 0
  | .medebewind => eigenCompensatieregeling.getD (kosten - gedektUitAndereBron)

/-- Autonome taken betaalt de gemeente zelf. -/
theorem art108_lid3_autonomie (k g : Nat) (e : Option Nat) : art108_lid3_vergoeding .autonomie k g e = 0 := rfl

/-- Art. 109: onderscheid tussen gemeenten kan alleen bij of krachtens de wet, en "zo nodig". -/
@[artikel "109"]
def art109_onderscheidMag (grondslag : Option Grondwet.Grondslag) (nodig : Bool) : Bool :=
  nodig && grondslag.any (Grondwet.Wetsterm.bijOfKrachtens.toegestaan ·)

/-! ## Art. 110 en 111: plannen en beleidsverslagen -/

/-- Art. 110 lid 1: de begrippen. -/
@[artikel "110" 1]
inductive Art110_Stuk where
  /-- a: samenhangende, op elkaar afgestemde keuzes over besluiten of handelingen, om een doel te bereiken. -/
  | plan
  /-- b: een schriftelijke rapportage over het gevoerde beleid. -/
  | beleidsverslag
  /-- Lid 6: de begroting (art. 190), jaarrekening en het jaarverslag (art. 197) vallen erbuiten. -/
  | begrotingOfVerantwoording
  deriving DecidableEq, Repr

/-- Hoe het Rijk om een plan of verslag vraagt (art. 110 lid 2 en 4). -/
@[artikel "110" 2, artikel "110" 4]
inductive Art110_Vraag where
  /-- Lid 2: gevorderd in een geval dat de wet bepaalt. -/
  | gevorderd (bijWetBepaald : Bool)
  /-- Lid 4: gevraagd als onderdeel van een tijdelijke specifieke uitkering. -/
  | gevraagdBijUitkering
  deriving DecidableEq, Repr

/-- Art. 110 lid 2–6: mag het Rijk dit vragen? `jaren`: de duur; langer dan vier jaar kan alleen als de wet dat bij een vordering
bepaalt. Steeds is vooraf aangegeven hoe de gemeente wordt gecompenseerd. -/
@[artikel "110" 2, artikel "110" 3, artikel "110" 4, artikel "110" 5, artikel "110" 6]
def art110_toegestaan (s : Art110_Stuk) (v : Art110_Vraag) (jaren : Nat) (wetBepaaltAndereDuur compensatieAangegeven : Bool) : Bool :=
  s == .begrotingOfVerantwoording || (compensatieAangegeven && match v with
    | .gevorderd w => w && (decide (jaren ≤ 4) || wetBepaaltAndereDuur)
    | .gevraagdBijUitkering => decide (jaren ≤ 4))

vereist FinancieleVerhoudingswet art "17" voor art110_toegestaan omdat "de tijdelijke specifieke uitkering"

/-- Zonder antwoord op de vraag wie betaalt, komt er geen planverplichting. -/
theorem art110_nietZonderCompensatie (s : Art110_Stuk) (v : Art110_Vraag) (j : Nat) (w : Bool) (h : s ≠ .begrotingOfVerantwoording) :
    art110_toegestaan s v j w false = false := by
  cases s <;> simp_all [art110_toegestaan]

/-- De afweging bij een vordering (art. 111 lid 1 en 2). -/
@[artikel "111" 1, artikel "111" 2]
structure Art111_Afweging where
  /-- Lid 1 onder a: nodig voor afstemming met beleid van provincie of Rijk. -/
  afstemmingNodig : Bool
  /-- Lid 1 onder b: nodig voor beleid op een nieuw terrein. -/
  nieuwTerrein : Bool
  /-- Lid 2 onder a. -/
  beperktBeleidsruimteOntoelaatbaar : Bool := false
  /-- Lid 2 onder b: lasten buiten verhouding tot de baten, of een aanzienlijk beslag op de middelen. -/
  bestuurslastenTeHoog : Bool := false
  /-- Lid 2 onder c. -/
  integratieMogelijk : Bool := false
  /-- Lid 2 onder d. -/
  samenhangOnmogelijk : Bool := false
  /-- Lid 2 onder e. -/
  uitsluitendInformatie : Bool := false
  deriving DecidableEq, Repr

/-- Art. 111 lid 1 en 2: mag het plan worden gevorderd? Een van de redenen van lid 1 is nodig, en geen van de bezwaren van lid 2 doet
zich voor. -/
@[artikel "111" 1, artikel "111" 2]
def Art111_Afweging.magVorderen (a : Art111_Afweging) : Bool :=
  (a.afstemmingNodig || a.nieuwTerrein) && !a.beperktBeleidsruimteOntoelaatbaar && !a.bestuurslastenTeHoog &&
    !a.integratieMogelijk && !a.samenhangOnmogelijk && !a.uitsluitendInformatie

/-- Een plan dat alleen informatie moet opleveren kan nooit worden gevorderd, hoe nodig ook. -/
theorem Art111_Afweging.nietVoorInformatie (a : Art111_Afweging) (h : a.uitsluitendInformatie = true) : a.magVorderen = false := by
  simp [magVorderen, h]

/-- Art. 111 lid 3 en 115 lid 2: een wetsvoorstel dat afwijkt, geeft daarvoor redenen in de toelichting. De formele wetgever is niet
aan art. 110, 111 en 115 gebonden, maar moet wel uitleggen waarom hij afwijkt. -/
@[artikel "111" 3, artikel "115" 2]
def afwijkingGemotiveerd (wijktAf inToelichting : Bool) : Bool := !wijktAf || inToelichting

/-! ## Art. 112–118: overleg en advies -/

/-- Art. 112 en 113: het college krijgt desgevraagd informatie en overleg, tenzij het openbaar belang zich verzet. -/
@[artikel "112", artikel "113"]
def informatieEnOverleg (collegeVraagt vanBelangVoorGemeente openbaarBelangVerzetZich : Bool) : Bool :=
  collegeVraagt && vanBelangVoorGemeente && !openbaarBelangVerzetZich

/-- Voorstellen waarover de colleges mogen oordelen (art. 114 lid 1). -/
@[artikel "114" 1]
inductive Art114_Voorstel where
  | wet | amvb | ministerieleRegeling | provincialeVerordening
  /-- Zoals een beleidsregel. -/
  | anders
  deriving DecidableEq, Repr

/-- Het verkrijgen van het oordeel van de colleges (art. 114). -/
@[artikel "114"]
structure Art114_Oordeel where
  voorstel : Art114_Voorstel
  /-- Lid 1 onder a: er wordt regeling of bestuur gevorderd. -/
  medebewind : Bool
  /-- Lid 1 onder b: taken en bevoegdheden wijzigen in betekenende mate. -/
  wijzigtTaken : Bool
  /-- Lid 3: vooraf vragen kan niet door dringende omstandigheden. -/
  dringend : Bool := false
  deriving DecidableEq, Repr

/-- Wanneer het oordeel wordt gevraagd. -/
inductive Oordeelmoment where
  | vooraf
  /-- Lid 3: zo spoedig mogelijk daarna, en openbaar gemaakt. -/
  | achteraf
  | nietNodig
  deriving DecidableEq, Repr

/-- Art. 114 lid 1 en 3: wanneer de colleges, of een instantie die hen vertegenwoordigt (zoals de VNG), aan het woord komen. -/
@[artikel "114" 1, artikel "114" 3]
def Art114_Oordeel.moment (o : Art114_Oordeel) : Oordeelmoment :=
  if o.voorstel == .anders || !(o.medebewind || o.wijzigtTaken) then .nietNodig else if o.dringend then .achteraf else .vooraf

/-- Spoed stelt het oordeel uit, maar niet af. -/
theorem Art114_Oordeel.spoedIsUitstel (o : Art114_Oordeel) :
    o.moment = .nietNodig ↔ { o with dringend := !o.dringend }.moment = .nietNodig := by
  simp only [moment]; split <;> cases o.dringend <;> simp

/-- Art. 114 lid 2: de toelichting noemt de gevolgen voor gemeenten en het oordeel van de colleges. -/
@[artikel "114" 2]
def art114_lid2_toelichtingInOrde (gevolgen oordeel : Bool) : Bool := gevolgen && oordeel

/-- Art. 115 lid 1: een medebewindswet wijkt alleen van de Gemeentewet af als het openbaar belang dat bijzonder aanwijst. -/
@[artikel "115" 1]
def art115_lid1_magAfwijken (bijzonderAangewezen : Bool) : Bool := bijzonderAangewezen

/-- Art. 116 en 117: wat de Minister van BZK voor gemeenten doet. -/
@[artikel "116" 1, artikel "116" 2, artikel "116" 3, artikel "117" 1]
inductive Art116_Taak where
  /-- Art. 116 lid 1 en 2: coördinatie van het rijksbeleid; andere ministers overleggen vroegtijdig. -/
  | coordinatie
  /-- Art. 116 lid 1. -/
  | beleidsvrijheidBevorderen
  /-- Art. 116 lid 3: bedenkingen tegen een maatregel die niet past in het decentralisatiebeleid. -/
  | bedenkingenKenbaarMaken
  /-- Art. 117 lid 1. -/
  | decentralisatieBevorderen
  deriving DecidableEq, Repr

/-- Art. 116 lid 3: houdt de minister een maatregel van een andere minister tegen? Hij maakt bedenkingen kenbaar; een veto geeft de wet
hem niet. -/
@[artikel "116" 3]
def art116_lid3_houdtTegen (_ontoelaatbaarVoorDecentralisatie : Bool) : Bool := false

/-- Art. 117 lid 2: iets wordt pas rijks- of provinciaal beleid als gemeenten het niet doelmatig en doeltreffend kunnen. -/
@[artikel "117" 2]
def art117_lid2_magCentraliseren (doelmatigDoorGemeenten doeltreffendDoorGemeenten : Bool) : Bool :=
  !(doelmatigDoorGemeenten && doeltreffendDoorGemeenten)

/-- Art. 118: wie ministers en provincie van bericht en raad dient: het college, tenzij het uitdrukkelijk van de burgemeester wordt
gevraagd. -/
@[artikel "118"]
def art118_wie (uitdrukkelijkVanBurgemeester : Bool) : Orgaan := if uitdrukkelijkVanBurgemeester then .burgemeester else .college

/-! ## Art. 119 en 120: informatie aan Rijk en provincie -/

/-- Aan wie het college systematische informatie geeft. -/
@[artikel "119" 1, artikel "119" 2, artikel "120" 1]
inductive Informatievrager where
  | minister | cbs | provincie
  deriving DecidableEq, Repr

/-- Waarop de verplichting berust. -/
@[artikel "119" 1, artikel "120" 1]
inductive Informatiegrondslag where
  | wet | amvb | provincialeVerordening | ministerieleRegeling
  deriving DecidableEq, Repr

/-- Art. 119 lid 1 en 2 en 120 lid 1: kan de verplichting hierop berusten? Een ministeriële regeling kan alleen nadere voorschriften geven.
Aan het CBS op voordracht van de Minister van EZ. -/
@[artikel "119" 1, artikel "119" 2, artikel "120" 1]
def Informatievrager.kanBerustenOp : Informatievrager → Informatiegrondslag → Bool
  | _, .ministerieleRegeling => false
  | .provincie, _ => true
  | .minister, g => g != .provincialeVerordening
  | .cbs, g => g == .amvb

/-- Art. 119 lid 3–5 en 120 lid 2 en 3: de regeling zegt hoe de kosten worden gecompenseerd; bij een provinciale verordening is ook de
minister ingelicht. -/
@[artikel "119" 3, artikel "119" 4, artikel "119" 5, artikel "120" 2, artikel "120" 3]
def informatieregelingInOrde (g : Informatiegrondslag) (compensatieGeregeld ministerIngelicht : Bool) : Bool :=
  compensatieGeregeld && (g != .provincialeVerordening || ministerIngelicht)

/-! ## Art. 122: van rechtswege vervallen -/

/-- Een bepaling van een gemeentelijke verordening naast hogere regels (art. 121 en 122). -/
@[artikel "121", artikel "122"]
structure Verordeningsbepaling where
  /-- De hogere regeling voorziet in hetzelfde onderwerp: dezelfde materie, met hetzelfde motief. -/
  zelfdeOnderwerp : Bool
  /-- De hogere regeling is er later gekomen dan de bepaling. -/
  hogereRegelingIsLater : Bool
  strijdig : Bool
  deriving DecidableEq, Repr

/-- Art. 122: de bepaling vervalt van rechtswege als een wet, AMvB of provinciale verordening in haar onderwerp voorziet.
Interpretatiekeuze, zoals gebruikelijk: het gaat om een hogere regeling die later komt; een latere verordening valt onder art. 121. Naar
de letter ("wordt voorzien") zou ook een latere aanvullende verordening vervallen, en dat maakt art. 121 leeg. -/
@[artikel "122"]
def Verordeningsbepaling.vervallen (b : Verordeningsbepaling) : Bool := b.zelfdeOnderwerp && b.hogereRegelingIsLater

/-- Art. 121 en 122: heeft de bepaling (nog) kracht? -/
@[artikel "121", artikel "122"]
def Verordeningsbepaling.geldt (b : Verordeningsbepaling) : Bool :=
  !b.vervallen && art121_verordeningToegestaan b.zelfdeOnderwerp b.strijdig

/-- Een oude bepaling vervalt ook als zij niet in strijd is met de nieuwe wet. De raad kan haar daarna opnieuw vaststellen. -/
theorem Verordeningsbepaling.opnieuwVaststellen :
    ({ zelfdeOnderwerp := true, hogereRegelingIsLater := true, strijdig := false } : Verordeningsbepaling).geldt = false ∧
    ({ zelfdeOnderwerp := true, hogereRegelingIsLater := false, strijdig := false } : Verordeningsbepaling).geldt = true := by decide

end Wetgeving.Gemeentewet
