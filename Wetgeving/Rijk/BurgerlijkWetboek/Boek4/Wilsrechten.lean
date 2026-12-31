import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling

/-!
# Burgerlijk Wetboek Boek 4, titel 3, afdeling 1: het recht van kinderen op goederen (art. 4:19–4:27)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Komt er een stiefouder in het spel, dan kan een kind in plaats van geld goederen vragen: de "wilsrechten". Zolang de ouder of stiefouder
leeft, houdt die meestal het vruchtgebruik (Boek 3, titel 8).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De vier gevallen (art. 4:19–4:22) -/

/-- Van wie het kind nog geld krijgt uit de wettelijke verdeling, en hoe het die vergaat. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
inductive Verdelingsschuldenaar where
  /-- De eigen langstlevende ouder leeft. `aangifteNieuwHuwelijk`: hij heeft aangifte gedaan van zijn voornemen opnieuw te trouwen. -/
  | ouderLeeft (aangifteNieuwHuwelijk : Bool)
  /-- De eigen langstlevende ouder is overleden. `gehuwd`: hij was bij zijn overlijden gehuwd; `verdeeldNaar13`: zijn nalatenschap is verdeeld volgens art. 4:13. -/
  | ouderOverleden (gehuwd verdeeldNaar13 : Bool)
  | stiefouderLeeft
  | stiefouderOverleden
  deriving DecidableEq, Repr

/-- Wie de goederen moet overdragen. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
inductive Overdrachtsplichtige where
  | ouder
  | stiefouder
  | erfgenamenVanOuder
  | erfgenamenVanStiefouder
  deriving DecidableEq, Repr

/-- Art. 4:19–4:22: wie op verzoek goederen moet overdragen, en of die dan het vruchtgebruik houdt (tenzij hij daarvan afziet). `none`: het kind heeft alleen recht op geld. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
def Verdelingsschuldenaar.overdracht : Verdelingsschuldenaar → Option (Overdrachtsplichtige × Bool)
  | .ouderLeeft aangifte => if aangifte then some (.ouder, true) else none
  | .ouderOverleden gehuwd naar13 => if gehuwd then some (if naar13 then .stiefouder else .erfgenamenVanOuder, false) else none
  | .stiefouderLeeft => some (.stiefouder, true)
  | .stiefouderOverleden => some (.erfgenamenVanStiefouder, false)

/-- **Zolang er geen stiefouder in beeld is, kan een kind geen spullen vragen.** Bij een overleden ouder die alleen achterbleef erft het immers zelf. -/
theorem art4_19_geenStiefouder (n : Bool) : (Verdelingsschuldenaar.ouderLeeft false).overdracht = none ∧ (Verdelingsschuldenaar.ouderOverleden false n).overdracht = none ∧
    (Verdelingsschuldenaar.ouderLeeft true).overdracht = some (.ouder, true) := by cases n <;> decide

/-- **Wie leeft, houdt het gebruik; is hij dood, dan krijgt het kind de volle eigendom.** -/
theorem art4_21_vruchtgebruikBijLeven (v : Verdelingsschuldenaar) (p : Overdrachtsplichtige) (b : Bool) (h : v.overdracht = some (p, b)) :
    b = (match v with | .ouderLeeft _ | .stiefouderLeeft => true | _ => false) := by
  cases v with
  | ouderLeeft a => cases a <;> cases h; rfl
  | ouderOverleden g n => cases g <;> cases h; rfl
  | stiefouderLeeft => cases h; rfl
  | stiefouderOverleden => cases h; rfl

/-- Art. 4:19 en 4:21, tweede zin: houdt de ouder of stiefouder bij de overdracht het vruchtgebruik? "tenzij de ouder daarvan afziet". -/
@[artikel "4:19", artikel "4:21"]
def Verdelingsschuldenaar.houdtVruchtgebruik (v : Verdelingsschuldenaar) (zietAf : Bool) : Bool := v.overdracht.any (·.2) && !zietAf

/-- Ziet vader van het vruchtgebruik af, dan kan zijn dochter het schilderij meteen meenemen. -/
theorem art4_19_afzien (v : Verdelingsschuldenaar) : (Verdelingsschuldenaar.ouderLeeft true).houdtVruchtgebruik false = true ∧ Verdelingsschuldenaar.stiefouderLeeft.houdtVruchtgebruik false = true ∧ v.houdtVruchtgebruik true = false := by simp [Verdelingsschuldenaar.houdtVruchtgebruik, Verdelingsschuldenaar.overdracht]

/-- **Erft de stiefouder niets van vader, dan moeten vaders erfgenamen de spullen van moeder teruggeven** (art. 4:20, tweede zin). -/
theorem art4_20_onterfdeStiefouder : (Verdelingsschuldenaar.ouderOverleden true false).overdracht = some (.erfgenamenVanOuder, false) ∧
    (Verdelingsschuldenaar.ouderOverleden true true).overdracht = some (.stiefouder, false) := by decide

/-- Art. 4:19–4:22: de hoogste waarde die het kind aan goederen kan vragen: de vordering met de verhoging. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
def wilsrechtHoogstens (hoofdsom verhoging : Nat) : Nat := hoofdsom + verhoging

/-! ## Het vruchtgebruik van de langstlevende (art. 4:23) -/

/-- Op grond waarvan de kantonrechter vervreemden of bezwaren toestaat (art. 4:23 lid 1 onder b en lid 2). -/
@[artikel "4:23" 1, artikel "4:23" 2]
structure Verzorgingsgrond where
  /-- Voor zijn verzorging nodig. -/
  verzorging : Bool := false
  /-- Nodig om de schulden van de nalatenschap te voldoen (art. 4:13 lid 2). -/
  schuldenNalatenschap : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 1 onder b: wanneer de kantonrechter kan machtigen: in de gewone gevallen van art. 3:212 lid 3, en ook als de verzorging of de schulden dat nodig maken. -/
@[artikel "4:23" 1]
def art4_23_machtiging (gewoon212 : Bool) (g : Verzorgingsgrond) : Bool := gewoon212 || g.verzorging || g.schuldenNalatenschap

/-- Art. 4:23 lid 2: kan de kantonrechter de echtgenoot laten vervreemden en verteren (art. 3:215)? Alleen op zijn verzoek; de hoofdgerechtigde wordt opgeroepen. -/
@[artikel "4:23" 2]
def art4_23_verteren (g : Verzorgingsgrond) (verzoekEchtgenoot hoofdgerechtigdeOpgeroepen : Bool) : Bool :=
  (g.verzorging || g.schuldenNalatenschap) && verzoekEchtgenoot && hoofdgerechtigdeOpgeroepen

/-- **De weduwe kan het huis verkopen om haar verpleging te betalen, ook als dat de kinderen schaadt.** Een gewone vruchtgebruiker kan dat niet (art. 3:212 lid 3). -/
theorem art4_23_verpleging : art3_212_machtiging true true = false ∧ art4_23_machtiging (art3_212_machtiging true true) { verzorging := true } = true ∧
    art4_23_machtiging (art3_212_machtiging true true) {} = false ∧ art4_23_verteren { verzorging := true } true false = false ∧ art4_23_verteren { verzorging := true } true true = true := by decide

/-- De plichten van een gewone vruchtgebruiker die art. 4:23 lid 1 onder a en lid 5 raakt. -/
@[artikel "4:23" 1, artikel "4:23" 5]
structure Vruchtgebruikregime where
  jaarlijkseOpgave : Bool
  waarborg : Waarborg
  /-- Mag hij het recht zelf overdragen of bezwaren? -/
  overdraagbaar : Bool
  deriving DecidableEq, Repr

/-- Het gewone regime van Boek 3, een jaar na de vorige opgave. -/
def vruchtgebruikregimeBoek3 (vorige op : Dag) (vrijgesteld bewind : Bool) : Vruchtgebruikregime :=
  { jaarlijkseOpgave := art3_205_opgaveVerschuldigd vorige op vrijgesteld, waarborg := art3_206_waarborg vrijgesteld bewind, overdraagbaar := GebruikVorm.vruchtgebruik.overTeDragenOfTeVerhuren }

/-- Art. 4:23 lid 1 onder a en lid 5: geen opgave, geen zekerheid, geen jaarlijks tonen, en geen overdracht of bezwaring. -/
@[artikel "4:23" 1, artikel "4:23" 5]
def art4_23_regime : Vruchtgebruikregime := { jaarlijkseOpgave := false, waarborg := .geen, overdraagbaar := false }

/-- **De langstlevende hoeft minder te bewijzen dan een gewone vruchtgebruiker, maar kan haar recht niet verkopen.** Zelfs wie bij gewoon vruchtgebruik is vrijgesteld, moet de spullen nog elk jaar laten zien en opgave doen; vrijstelling van die opgave kan daar niet (art. 3:205 lid 5). -/
theorem art4_23_lichter (v op : Dag) (b w : Bool) (h : jarenLater v 1 ≤ op) : (vruchtgebruikregimeBoek3 v op b w).jaarlijkseOpgave = true ∧ art4_23_regime.jaarlijkseOpgave = false ∧
    (vruchtgebruikregimeBoek3 v op true w).waarborg = .jaarlijksTonen ∧ art4_23_regime.waarborg = .geen ∧ (vruchtgebruikregimeBoek3 v op b w).overdraagbaar = true ∧ art4_23_regime.overdraagbaar = false := by
  simp [vruchtgebruikregimeBoek3, art4_23_regime, art3_205_opgaveVerschuldigd, Vruchtgebruikplicht.rust, art3_206_waarborg, GebruikVorm.overTeDragenOfTeVerhuren, h]

/-- De vordering van de hoofdgerechtigde nadat de echtgenoot een goed vervreemdde (art. 4:23 lid 3). -/
@[artikel "4:23" 3]
structure Vervreemdingsvordering where
  /-- De waarde van het goed op het tijdstip van vervreemding. -/
  waarde : Nat
  vervreemd : Dag
  /-- Een andere verhoging (art. 4:13 lid 4). -/
  afspraak : Option Verhogingsafspraak := none
  /-- De hoofdgerechtigde en de echtgenoot kwamen iets anders overeen dan deze vordering. -/
  andersOvereengekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 3: hoe groot de vordering is: de waarde op het moment van vervreemding, niet de opbrengst zelf, met de verhoging van art. 4:13 lid 4 vanaf dat moment. `none`: er geldt een andere afspraak. -/
@[artikel "4:23" 3]
def Vervreemdingsvordering.omvang (v : Vervreemdingsvordering) (voet : Dag → Nat) (jaren : Nat) (dagen : Nat := 0) : Option Nat :=
  if v.andersOvereengekomen then none else some (v.waarde + art4_13_verhoging voet v.afspraak v.waarde v.vervreemd jaren dagen)

/-- Art. 4:23 lid 3 met art. 4:13 lid 3: wanneer hij haar kan opeisen: net als de vordering uit de verdeling zelf, en niet voordat zij bestaat. Leeskeuze: ook na het einde van een schuldsanering is zij weer niet opeisbaar, hoewel art. 4:23 lid 3 lid 5 van art. 4:13 niet noemt; dat lid hoort bij de opeisbaarheid van lid 3. -/
@[artikel "4:23" 3]
def Vervreemdingsvordering.opeisbaar (v : Vervreemdingsvordering) (l : Langstlevende) (op : Dag) : Bool := !v.andersOvereengekomen && decide (v.vervreemd ≤ op) && l.vorderingOpeisbaar op

/-- Art. 4:23 lid 3 met art. 4:15 lid 1: stelt de kantonrechter haar omvang vast? Alleen als zij het niet eens worden, en op verzoek. -/
@[artikel "4:23" 3]
def Vervreemdingsvordering.doorKantonrechter (v : Vervreemdingsvordering) (overeenstemming verzoek : Bool) : Bool := !v.andersOvereengekomen && art4_15_kantonrechter overeenstemming verzoek

/-- **Verkoopt de weduwe het huis, dan is de koopprijs van haar; het kind krijgt een vordering op haar.** Bij gewoon vruchtgebruik wordt de prijs van de hoofdgerechtigde (art. 3:213). -/
theorem art4_23_verkocht (w : Nat) (voet : Dag → Nat) (d : Dag) (n : Nat) (h : ∀ d, voet d ≤ 600) : ({ waarde := w, vervreemd := d } : Vervreemdingsvordering).omvang voet n = some w ∧ (Ontvangst.beschikking true).toekomt d = .hoofdgerechtigdeBelast := by
  simp [Vervreemdingsvordering.omvang, art4_13_geenGroei voet h, Ontvangst.toekomt]

/-- **Ook op dit geld wacht het kind tot de weduwe overlijdt of failliet gaat**, en een percentage uit het testament werkt door. Over de omvang kan het wel meteen naar de kantonrechter. -/
theorem art4_23_verkocht_wachten (d op : Dag) (h : d ≤ op) : let v : Vervreemdingsvordering := { waarde := 100000, vervreemd := d }
    v.opeisbaar {} op = false ∧ v.opeisbaar { overleden := some op } op = true ∧ v.doorKantonrechter false true = true ∧ v.doorKantonrechter true true = false ∧
    ({ waarde := 100000, vervreemd := Datum.nr ⟨2023, 1, 1⟩, afspraak := some (.percentage 400) } : Vervreemdingsvordering).omvang (fun _ => 600) 1 = some 104000 := by
  refine ⟨by simp [Vervreemdingsvordering.opeisbaar, Langstlevende.vorderingOpeisbaar, Langstlevende.inSanering], by simp [Vervreemdingsvordering.opeisbaar, Langstlevende.vorderingOpeisbaar, h], rfl, rfl, by decide +kernel⟩

/-- Art. 4:23 lid 2, derde zin, en lid 4: kunnen zo nadere regelingen over het vruchtgebruik worden getroffen? De echtgenoot en de hoofdgerechtigde samen, de kantonrechter op verzoek van een van hen, of de kantonrechter bij de beschikking die vervreemden en verteren toestaat. -/
@[artikel "4:23" 2, artikel "4:23" 4]
def art4_23_nadereRegeling (echtgenoot hoofdgerechtigde kantonrechterOpVerzoek : Bool) (bijVerteringsbeschikking : Bool := false) : Bool := (echtgenoot && hoofdgerechtigde) || kantonrechterOpVerzoek || bijVerteringsbeschikking

/-- De schulden waarvoor een schuldeiser het bezwaarde goed uitwint (art. 4:23 lid 6). -/
@[artikel "4:23" 6]
inductive Vruchtgebruikverhaal where
  | schuldNalatenschap
  /-- Een schuld van de echtgenoot waarvoor de gemeenschap met de erflater uitgewonnen kon worden. -/
  | gemeenschapsschuldEchtgenoot
  | andereSchuld
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 6: houdt het vruchtgebruik stand tegen deze schuldeiser? Zo niet, dan krijgt de echtgenoot ook geen vergoeding naar art. 3:282. -/
@[artikel "4:23" 6]
def Vruchtgebruikverhaal.vruchtgebruikWerkt : Vruchtgebruikverhaal → Bool
  | .schuldNalatenschap | .gemeenschapsschuldEchtgenoot => false
  | .andereSchuld => true

/-- Art. 4:23 lid 6, tweede zin: de vergoeding van art. 3:282 als het vruchtgebruik door de uitwinning vervalt, omdat het tegen `nietTegen` niet is in te roepen (`none`: het blijft in stand). Bij deze twee soorten schulden is die er niet. -/
@[artikel "4:23" 6]
def Vruchtgebruikverhaal.vergoeding (v : Vruchtgebruikverhaal) (nietTegen : Option Uitwinner) (netto voorgaand waarde : Nat) : Nat := if v.vruchtgebruikWerkt then art3_282_vergoeding (.beperktRecht .vruchtgebruik waarde) nietTegen netto voorgaand else 0

/-- **De bank van de overledene kan het huis vrij van vruchtgebruik verkopen, de schuldeiser van het kind niet**, en de weduwe krijgt daar geen vergoeding voor. Vervalt haar vruchtgebruik bij een schuld van het kind omdat er al een hypotheek was, dan krijgt zij die wel; blijft het in stand, dan is er niets te vergoeden. Een van beiden alleen kan de regeling niet veranderen. -/
theorem art4_23_uitwinning (n g w : Nat) (u : Option Uitwinner) : Vruchtgebruikverhaal.schuldNalatenschap.vruchtgebruikWerkt = false ∧ Vruchtgebruikverhaal.andereSchuld.vruchtgebruikWerkt = true ∧
    Vruchtgebruikverhaal.schuldNalatenschap.vergoeding u n g w = 0 ∧ Vruchtgebruikverhaal.gemeenschapsschuldEchtgenoot.vergoeding u n g w = 0 ∧ Vruchtgebruikverhaal.andereSchuld.vergoeding (some .hypotheekhouder) 100 60 50 = 40 ∧ Vruchtgebruikverhaal.andereSchuld.vergoeding none 100 60 50 = 0 ∧
    art4_23_nadereRegeling true false false = false ∧ art4_23_nadereRegeling false true false = false ∧ art4_23_nadereRegeling true true false = true ∧ art4_23_nadereRegeling false false false true = true := ⟨rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-! ## Welke goederen (art. 4:24) -/

/-- Waar een goed van de ouder of stiefouder vandaan komt (art. 4:24). -/
@[artikel "4:24" 1, artikel "4:24" 2]
inductive Goedherkomst where
  /-- Uit de nalatenschap van de eerst overledene. -/
  | nalatenschap
  /-- Uit de huwelijksgemeenschap die door diens overlijden is ontbonden; `vanZijdeLangstlevende`: het viel van de kant van de langstlevende in die gemeenschap. Dat is bij art. 4:19 en 4:20 de eigen ouder, bij art. 4:21 en 4:22 de stiefouder. -/
  | gemeenschap (vanZijdeLangstlevende : Bool)
  /-- Later gekocht: `daaruit` en `anders`: hoeveel van de prijs uit die boedel kwam en hoeveel uit andere middelen. Geleend geld telt in geen van beide mee. -/
  | inDePlaats (daaruit anders : Nat)
  /-- Bewezen: heeft er niets mee te maken. -/
  | buitenBoedel
  /-- Er is niets bewezen; `vanPlichtige`: het hoort tot het vermogen van wie moet overdragen, of tot de huwelijksgemeenschap waarin die nu is getrouwd. -/
  | onbekend (vanPlichtige : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:24: valt het goed onder de verplichting? `stiefouder`: het gaat om art. 4:21 of 4:22, waar goederen van de kant van de stiefouder zijn uitgezonderd (lid 1, tweede zin). Zonder bewijs wordt een goed van de plichtige vermoed eronder te vallen (lid 3).
Leeskeuze: lid 2 verwijst alleen naar lid 1, eerste zin; wat in de plaats kwam van een goed van de kant van de stiefouder is daarom niet uitgezonderd. -/
@[artikel "4:24" 1, artikel "4:24" 2, artikel "4:24" 3]
def Goedherkomst.valtEronder (stiefouder : Bool) : Goedherkomst → Bool
  | .nalatenschap => true
  | .onbekend vanPlichtige => vanPlichtige
  | .gemeenschap vanLangstlevende => !(stiefouder && vanLangstlevende)
  | .inDePlaats daaruit anders => decide (0 < daaruit) && decide (anders ≤ daaruit)
  | .buitenBoedel => false

/-- **Precies half betaald uit vaders erfenis is genoeg.** Alleen "minder dan de helft" valt erbuiten. Een lening telt niet mee, maar wie alles leende, kocht niets uit de erfenis. -/
theorem art4_24_helft (s : Bool) : (Goedherkomst.inDePlaats 5000 5000).valtEronder s = true ∧ (Goedherkomst.inDePlaats 4999 5001).valtEronder s = false ∧ (Goedherkomst.inDePlaats 0 0).valtEronder s = false := by cases s <;> decide

/-- **De piano die stiefmoeder zelf inbracht, kan een kind niet opeisen.** Was zij met vader in gemeenschap getrouwd (art. 4:21), dan is de piano uitgezonderd; komt zij via art. 4:20 aan de beurt, dan zat de piano nooit in de gemeenschap van vader en moeder. De piano die de eigen
ouder inbracht, valt er wel onder. Kan zij niets bewijzen, dan telt een goed dat van haar is mee. -/
theorem art4_24_piano (s : Bool) : (Goedherkomst.gemeenschap true).valtEronder true = false ∧ Goedherkomst.buitenBoedel.valtEronder s = false ∧ (Goedherkomst.gemeenschap true).valtEronder false = true ∧
    (Goedherkomst.gemeenschap false).valtEronder s = true ∧ (Goedherkomst.onbekend true).valtEronder s = true ∧ (Goedherkomst.onbekend false).valtEronder s = false := by cases s <;> decide

/-! ## Hoe het verzoek werkt (art. 4:25 en 4:26) -/

/-- Een goed dat wordt overgedragen, met wat het waard is (art. 4:25 lid 1). -/
@[artikel "4:25" 1]
structure Overdrachtswaarde where
  /-- Onmiddellijk na het overlijden. -/
  naOverlijden : Nat
  /-- Op het tijdstip van de overdracht, zonder vruchtgebruik. -/
  opOverdracht : Nat
  /-- Hoeveel het vruchtgebruik dat de ouder of stiefouder houdt, het goed minder waard maakt. -/
  drukVanVruchtgebruik : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:25 lid 1: de waarde die telt: die op de dag van overdracht, "zonder daarbij het vruchtgebruik in aanmerking te nemen". -/
@[artikel "4:25" 1]
def Overdrachtswaarde.telt (w : Overdrachtswaarde) : Nat := w.opOverdracht

/-- Art. 4:25 lid 1: wat na de overdracht van het geld overblijft: de waarde gaat eerst van de hoofdsom af, tenzij de erflater het anders bepaalde of dat bij de overdracht is gedaan (`verhogingEerst`). Meer waarde dan de vordering kan het kind niet vragen. -/
@[artikel "4:25" 1]
def art4_25_rest (hoofdsom verhoging : Nat) (w : Overdrachtswaarde) (verhogingEerst : Bool := false) : Option (Nat × Nat) :=
  if w.telt ≤ wilsrechtHoogstens hoofdsom verhoging then some (art4_17_rest hoofdsom verhoging w.telt verhogingEerst) else none

/-- **Bij overdracht telt de waarde van nu, niet die bij het overlijden, en het vruchtgebruik geeft geen korting.** Een schilderij van € 40.000 kost een kind met een vordering van € 50.000 en € 3.000 verhoging € 40.000 van de hoofdsom. -/
theorem art4_25_schilderij (o d : Nat) : art4_25_rest 50000 3000 ⟨o, 40000, d⟩ = some (10000, 3000) ∧ art4_25_rest 50000 3000 ⟨o, 53000, d⟩ = some (0, 0) ∧ art4_25_rest 50000 3000 ⟨o, 53001, d⟩ = none ∧
    art4_25_rest 50000 3000 ⟨o, 40000, d⟩ true = some (13000, 0) := by
  have h (w : Nat) (b : Bool) : art4_25_rest 50000 3000 ⟨o, w, d⟩ b = art4_25_rest 50000 3000 ⟨0, w, 0⟩ b := rfl
  simp only [h]; decide

/-- Wie ervan moet weten (art. 4:25 lid 2 en 3): alle andere kinderen die ook een verzoek kunnen doen. -/
@[artikel "4:25" 2, artikel "4:25" 3]
def art4_25_inlichten (kinderenMetRecht : List String) (betrokken : String) : List String := kinderenMetRecht.filter (· != betrokken)

/-- Art. 4:25 lid 2: is een ander kind op tijd ingelicht? Het moet "tijdig kunnen beslissen eveneens een verzoek te doen": `beslistijd` dagen (een oordeel over de omstandigheden) voordat het daarvoor te laat is. -/
@[artikel "4:25" 2]
def art4_25_opTijdIngelicht (bericht laatsteDagVoorVerzoek : Dag) (beslistijd : Nat) : Bool := decide (bericht + beslistijd ≤ laatsteDagVoorVerzoek)

/-- **Je broer pas vertellen dat je de klok vraagt als hij al is overgedragen, is te laat.** -/
theorem art4_25_teLaatVerteld (d b n : Nat) (h : d < b) : art4_25_opTijdIngelicht b d n = false ∧ art4_25_opTijdIngelicht 10 24 14 = true ∧ art4_25_opTijdIngelicht 11 24 14 = false := by
  refine ⟨by simp [art4_25_opTijdIngelicht]; omega, by decide, by decide⟩

/-- Art. 4:25 lid 3: is het verzoek nog op tijd als er een redelijke termijn is gesteld? -/
@[artikel "4:25" 3]
def art4_25_opTijd (termijnTot : Option Dag) (verzoek : Dag) : Bool := termijnTot.all (verzoek ≤ ·)

/-- **Zonder gestelde termijn kan het kind jaren later nog om de spullen vragen.** Wie zelf het verzoek doet, hoeft alleen de anderen in te lichten. -/
theorem art4_25_geenTermijn (d t : Dag) (h : t < d) : art4_25_opTijd none d = true ∧ art4_25_opTijd (some t) d = false ∧ art4_25_inlichten ["Anna", "Bram", "Cas"] "Bram" = ["Anna", "Cas"] := by
  refine ⟨rfl, by simp [art4_25_opTijd, h], by decide⟩

/-- Art. 4:25 lid 4: wie krijgt een goed waarover de plichtige en een kind, of kinderen onderling, het niet eens zijn? Op verzoek van een van hen beslist de kantonrechter, rekening houdend naar billijkheid met de belangen van ieder. De uitkomst kan ook zijn dat de plichtige het houdt. `none`: nog niet beslist. -/
@[artikel "4:25" 4]
def art4_25_toewijzing (overeenstemming : Option String) (verzoekVanPartij : Bool) (kantonrechter : String) : Option String := overeenstemming.or (if verzoekVanPartij then some kantonrechter else none)

/-- **Wil stiefmoeder de klok niet afgeven, dan kan ook een enig kind naar de kantonrechter**; die kan haar gelijk geven. Uit zichzelf beslist hij niet, en een afspraak gaat voor. -/
theorem art4_25_klok (k : String) : art4_25_toewijzing none true "stiefmoeder" = some "stiefmoeder" ∧ art4_25_toewijzing none false k = none ∧ art4_25_toewijzing (some "Anna") true "Bram" = some "Anna" := ⟨rfl, rfl, rfl⟩

/-- Wat de erflater met de plichten van art. 4:19–4:22 deed (art. 4:25 lid 6). -/
@[artikel "4:25" 6]
inductive Testamentregeling where
  | geen
  | opgeheven
  /-- Beperkt; `ditGoed`: het gevraagde goed valt er nog onder, `hoogstens`: tot welke waarde het kind nog goederen kan vragen. -/
  | beperkt (ditGoed : Bool) (hoogstens : Option Nat)
  /-- Uitgebreid buiten de vier gevallen; `ditGeval`: het testament noemt het geval dat zich voordoet, bijvoorbeeld samenwonen. -/
  | uitgebreid (ditGeval : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:25 lid 5 en 6: tot welke waarde het kind dit goed nog kan vragen; 0: geen recht. `vordering`: de vordering met de verhoging; `overgedragen`: het deel dat het kind aan een ander overdroeg. "Voor zover" het dat deed, is het recht weg. -/
@[artikel "4:25" 5, artikel "4:25" 6]
def art4_25_recht (v : Verdelingsschuldenaar) (t : Testamentregeling) (vordering overgedragen : Nat) : Nat :=
  let eigen := vordering - overgedragen
  match t with
  | .geen => if v.overdracht.isSome then eigen else 0
  | .opgeheven => 0
  | .beperkt ditGoed hoogstens => if v.overdracht.isSome && ditGoed then hoogstens.elim eigen (min eigen) else 0
  | .uitgebreid ditGeval => if v.overdracht.isSome || ditGeval then eigen else 0

/-- **Vader kan bij testament regelen dat zijn vrouw de spullen houdt, ook als zij hertrouwt**, of dat de kinderen alleen de familiestukken of tot een bepaald bedrag kunnen vragen. -/
theorem art4_25_testament (v : Verdelingsschuldenaar) (n o : Nat) : art4_25_recht v .opgeheven n o = 0 ∧ art4_25_recht .stiefouderLeeft (.beperkt false none) n o = 0 ∧ art4_25_recht .stiefouderLeeft (.beperkt true (some 10000)) 50000 0 = 10000 ∧
    art4_25_recht (.ouderLeeft false) (.uitgebreid true) 50000 0 = 50000 ∧ art4_25_recht (.ouderLeeft false) (.uitgebreid false) n o = 0 := by
  refine ⟨rfl, rfl, by decide, by decide, rfl⟩

/-- **Wie de helft van zijn vordering verkoopt, kan nog maar voor de andere helft spullen vragen**; de koper krijgt dat recht niet, wat het testament ook zegt. -/
theorem art4_25_verkocht (v : Verdelingsschuldenaar) (t : Testamentregeling) (n o : Nat) : art4_25_recht .stiefouderLeeft .geen 50000 25000 = 25000 ∧ art4_25_recht v t n o ≤ n - o ∧ art4_25_recht v t n n = 0 := by
  have h (m : Nat) : art4_25_recht v t n m ≤ n - m := by
    cases t with
    | beperkt g x => cases x <;> simp only [art4_25_recht, Option.elim] <;> split <;> omega
    | _ => simp only [art4_25_recht] <;> (try split) <;> omega
  exact ⟨by decide, h o, by have := h n; omega⟩

/-- Art. 4:26 lid 1 en 2: de laatste dag waarop de vertegenwoordiger zijn voornemen meldt aan de kantonrechter: drie maanden nadat het kind het recht kreeg, of na zijn benoeming als het kind toen geen vertegenwoordiger had. `none`: het kind heeft het vrije beheer over zijn vermogen en beslist zelf. -/
@[artikel "4:26" 1, artikel "4:26" 2]
def art4_26_meldenTot (vrijBeheer : Bool) (rechtVerkregen : Dag) (vertegenwoordigerBenoemd : Option Dag) : Option Dag :=
  if vrijBeheer then none else AlgemeneTermijnenwet.einddag (max rechtVerkregen (vertegenwoordigerBenoemd.getD rechtVerkregen)) (.maanden 3)

/-- Wat de vertegenwoordiger met de bevoegdheid van het kind wil (art. 4:26 lid 1). Beide voornemens vragen goedkeuring. -/
@[artikel "4:26" 1]
inductive Voornemen where
  | verzoekDoen
  | afzien
  deriving DecidableEq, Repr

/-- Wat de kantonrechter met het gemelde voornemen doet (art. 4:26 lid 1, derde tot en met vijfde zin). -/
@[artikel "4:26" 1]
inductive Voornemenbeslissing where
  /-- Goedgekeurd; `voorwaardenVervuld`: `none` als hij er geen voorwaarden aan verbond. -/
  | goedgekeurd (voorwaardenVervuld : Option Bool)
  | onthouden
  /-- "Zo nodig" neemt hij een eigen beslissing. -/
  | eigenBeslissing (v : Voornemen)
  deriving DecidableEq, Repr

/-- Art. 4:26 lid 1: wat er met de bevoegdheid gebeurt. `none`: voorlopig niets. -/
@[artikel "4:26" 1]
def Voornemen.uitvoeren (v : Voornemen) : Voornemenbeslissing → Option Voornemen
  | .goedgekeurd voorwaarden => if voorwaarden.getD true then some v else none
  | .onthouden => none
  | .eigenBeslissing w => some w

/-- **Ook een voogd die de spullen juist wél wil, heeft de kantonrechter nodig**, en die kan anders beslissen dan de voogd van plan was. -/
theorem art4_26_eigenBeslissing (v w : Voornemen) : v.uitvoeren (.goedgekeurd none) = some v ∧ v.uitvoeren .onthouden = none ∧ v.uitvoeren (.goedgekeurd (some false)) = none ∧ v.uitvoeren (.eigenBeslissing w) = some w := ⟨rfl, rfl, rfl, rfl⟩

/-- Met wiens belangen de kantonrechter naar billijkheid rekening houdt (art. 4:26 lid 1). -/
@[artikel "4:26" 1]
inductive Belanghebbendebijwilsrecht where
  | kind
  /-- De andere kinderen; `ookBevoegd`: aan wie de bevoegdheid eveneens toekomt. -/
  | anderKind (ookBevoegd : Bool)
  /-- Degene jegens wie de bevoegdheid bestaat. -/
  | plichtige
  | ander
  deriving DecidableEq, Repr

@[artikel "4:26" 1]
def Belanghebbendebijwilsrecht.weegtMee : Belanghebbendebijwilsrecht → Bool
  | .kind | .plichtige => true
  | .anderKind b => b
  | .ander => false

/-- Art. 4:17 lid 3, tweede zin: bij een vroege betaling aan zo'n kind beslist de kantonrechter "naar de maatstaf van artikel 26 lid 1". -/
@[artikel "4:17" 3]
def art4_17_lid3_belangen (b : Belanghebbendebijwilsrecht) : Bool := b.weegtMee

/-- **De kantonrechter kijkt niet alleen naar het kind**: ook de belangen van de stiefouder en van broers en zussen met hetzelfde recht tellen, bij de spullen en bij het geld. -/
theorem art4_26_maatstaf : [Belanghebbendebijwilsrecht.kind, .anderKind true, .plichtige].all (·.weegtMee) = true ∧ (Belanghebbendebijwilsrecht.anderKind false).weegtMee = false ∧ art4_17_lid3_belangen .plichtige = true ∧ art4_17_lid3_belangen .ander = false := by decide

/-- Wat de kantonrechter besliste over het voornemen om geen verzoek te doen (art. 4:26 lid 3). -/
@[artikel "4:26" 1, artikel "4:26" 3]
inductive Afzien where
  | nietBeslist
  | goedkeuringOnthouden
  /-- `laterAlsnog`: de kantonrechter bepaalde dat het later toch kan. -/
  | goedgekeurd (laterAlsnog : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:26 lid 3: kan het kind het verzoek nog doen? -/
@[artikel "4:26" 3]
def Afzien.kanAlsnog : Afzien → Bool
  | .nietBeslist | .goedkeuringOnthouden => true
  | .goedgekeurd l => l

/-- **Ziet een voogd met goedkeuring van de spullen af, dan zit het kind daar later aan vast.** De melding moet binnen drie maanden; zonder voogd wacht de termijn op de benoeming. Was de voogd er al, dan telt de dag waarop het kind het recht kreeg. -/
theorem art4_26_voogd : (Afzien.goedgekeurd false).kanAlsnog = false ∧ Afzien.nietBeslist.kanAlsnog = true ∧ (Afzien.goedgekeurd true).kanAlsnog = true ∧
    art4_26_meldenTot false (Datum.nr ⟨2026, 1, 15⟩) none = some (Datum.nr ⟨2026, 4, 15⟩) ∧ art4_26_meldenTot false (Datum.nr ⟨2026, 1, 15⟩) (some (Datum.nr ⟨2026, 6, 9⟩)) = some (Datum.nr ⟨2026, 9, 9⟩) ∧
    art4_26_meldenTot false (Datum.nr ⟨2026, 1, 15⟩) (some (Datum.nr ⟨2020, 6, 9⟩)) = some (Datum.nr ⟨2026, 4, 15⟩) ∧ art4_26_meldenTot true (Datum.nr ⟨2026, 1, 15⟩) none = none := by decide +kernel

/-- In welke staat het kind verkeert (art. 4:26 lid 1 en 2). -/
@[artikel "4:26" 1, artikel "4:26" 2]
inductive Staatkind where
  /-- Meerderjarig, met het vrije beheer over zijn vermogen. -/
  | vrij
  | minderjarig
  /-- Meerderjarig zonder vrij beheer, bijvoorbeeld onder curatele. -/
  | geenVrijBeheer
  /-- De geldvordering staat onder bewind. -/
  | vorderingOnderBewind
  | failliet
  | schuldsanering
  | surseance
  deriving DecidableEq, Repr

/-- Art. 4:26 lid 1 en 2: wie over de bevoegdheid gaat. Eerst wie haar uitoefent (en bij insolventie de verplichting van lid 1 heeft), dan of de kantonrechter het voornemen moet goedkeuren. Leeskeuze: bij insolventie rust "de verplichting" van lid 1, dus melden en goedkeuring vragen, op de
curator of bewindvoerder. -/
@[artikel "4:26" 1, artikel "4:26" 2]
def Staatkind.uitoefening : Staatkind → String × Bool
  | .vrij => ("kind", false)
  | .minderjarig | .geenVrijBeheer => ("wettelijke vertegenwoordiger", true)
  | .vorderingOnderBewind => (StaatEchtgenoot.goederenOnderBewind.verklaarder, false)
  | .failliet => (StaatEchtgenoot.failliet.verklaarder, true)
  | .schuldsanering => (StaatEchtgenoot.schuldsanering.verklaarder, true)
  | .surseance => ("kind met medewerking van de bewindvoerder", true)

/-- **Voor een kind onder curatele gelden dezelfde regels als voor een minderjarige: de kantonrechter kijkt mee.** Staat alleen de vordering onder bewind, dan gelden de regels van dat bewind. Voor een failliet kind treedt dezelfde persoon op als voor een failliete echtgenoot (art. 4:18 lid 3). -/
theorem art4_26_curatele : Staatkind.geenVrijBeheer.uitoefening = Staatkind.minderjarig.uitoefening ∧ Staatkind.minderjarig.uitoefening = ("wettelijke vertegenwoordiger", true) ∧ Staatkind.vrij.uitoefening = ("kind", false) ∧
    Staatkind.vorderingOnderBewind.uitoefening = ("volgens de regels van het bewind", false) ∧ Staatkind.failliet.uitoefening = ("curator", true) ∧ Staatkind.surseance.uitoefening.1 = "kind met medewerking van de bewindvoerder" := by decide

/-! ## Stiefkinderen meenemen (art. 4:27) -/

/-- Art. 4:27: hoeveel staken van kinderen in de wettelijke verdeling meedelen. Een stiefkind doet alleen mee als het testament dat zegt; dan telt het "als eigen kind", en komen zijn afstammelingen bij plaatsvervulling in zijn plaats. -/
@[artikel "4:27"]
def art4_27_meedelend (eigenKinderen stiefkinderen : List Stamtak) (testamentBetrektStiefkinderen : Bool) : Nat :=
  ((eigenKinderen ++ if testamentBetrektStiefkinderen then stiefkinderen else []).filter (·.erft 1)).length

/-- **Zonder eigen kinderen kan een testament met stiefkinderen de wettelijke verdeling toch laten werken**; zonder testament erven stiefkinderen niets. -/
theorem art4_27_alleenStiefkinderen (n : String) : art4_13_vanToepassing true .gehuwd (art4_27_meedelend [] [.tak n none []] false) false = false ∧
    art4_13_vanToepassing true .gehuwd (art4_27_meedelend [] [.tak n none []] true) false = true := by simp [art4_27_meedelend, Stamtak.erft, art4_13_vanToepassing, Relatie.echtgenootInTitel3, Relatie.echtgenootInBoek4]

/-- **Is het stiefkind al overleden, dan komen zijn kinderen in zijn plaats**; had het geen kinderen, dan telt het niet mee. -/
theorem art4_27_plaatsvervulling (n m : String) (g : Wegvalgrond) : art4_27_meedelend [.tak n none []] [.tak m (some g) [.tak n none []]] true = 2 ∧ art4_27_meedelend [.tak n none []] [.tak m (some g) []] true = 1 := by
  simp [art4_27_meedelend, Stamtak.erft, Stamtak.eenErft]

/-- **De afstammelingen van een stiefkind tellen mee tot en met de zesde graad**, gerekend vanaf de erflater alsof het zijn eigen kind was (art. 4:12 lid 3 en 4:27). -/
theorem art4_27_zesdeGraad : let weg (t : Stamtak) : Stamtak := .tak "" (some .bestaatNietMeer) [t]; let leeft : Stamtak := .tak "Noor" none []
    art4_27_meedelend [] [weg (weg (weg (weg (weg leeft))))] true = 1 ∧ art4_27_meedelend [] [weg (weg (weg (weg (weg (weg leeft)))))] true = 0 := by decide

/-- Art. 4:27, tweede zin: geldt een bepaling van deze afdeling voor het betrokken stiefkind? Ja, "behoudens voor zover de erflater anders heeft bepaald", dus per bepaling. -/
@[artikel "4:27"]
def art4_27_geldt (betrokken : Bool) (uitgezonderd : List String) (bepaling : String) : Bool := betrokken && !uitgezonderd.contains bepaling

/-- **Vader kan zijn stiefzoon wel geld laten erven maar niet de spullen**: zondert hij art. 4:21 uit, dan blijft de rest van de afdeling gelden. -/
theorem art4_27_uitzondering (u : List String) (b : String) : art4_27_geldt true ["4:21"] "4:21" = false ∧ art4_27_geldt true ["4:21"] "4:13" = true ∧ art4_27_geldt false u b = false := ⟨by decide, by decide, rfl⟩

/-- Is er niets over te dragen, dan is er ook geen vruchtgebruik; draagt de stiefouder een goed uit de nalatenschap over, dan valt dat er altijd onder, en een goed dat voor € 1 van € 2 daaruit is betaald ook. -/
theorem art4_24_uitDeNalatenschap (s : Bool) : (Verdelingsschuldenaar.ouderLeeft false).houdtVruchtgebruik s = false ∧ Goedherkomst.nalatenschap.valtEronder s = true ∧ (Goedherkomst.inDePlaats 1 1).valtEronder s = true := by cases s <;> decide

/-- **Voor een kind in de schuldsanering beslist de bewindvoerder, met goedkeuring van de kantonrechter**; bij surseance is die goedkeuring ook nodig, bij een bewind over alleen de vordering niet. -/
theorem art4_26_goedkeuring : Staatkind.schuldsanering.uitoefening = (StaatEchtgenoot.schuldsanering.verklaarder, true) ∧ Staatkind.surseance.uitoefening.2 = true ∧ Staatkind.vorderingOnderBewind.uitoefening.2 = false := by decide

end Wetgeving.BurgerlijkWetboek
