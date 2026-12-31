import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Handelingsbekwaamheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 1: uiterste wilsbeschikkingen in het algemeen (art. 4:42–4:54)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een testament is een eenzijdige, ongerichte rechtshandeling (Boek 3, titel 2). Hier staat wat daarvan afwijkt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een uiterste wilsbeschikking is (art. 4:42) -/

/-- Een beschikking die iemand voor na zijn dood wil maken (art. 4:42 lid 1). -/
@[artikel "4:42" 1]
structure BeschikkingVoorNaDeDood where
  zijdigheid : Zijdigheid := .eenzijdigOngericht
  werktPasNaOverlijden : Bool := true
  /-- Geregeld in Boek 4 of door een andere wet als uiterste wilsbeschikking aangemerkt. -/
  inWetGeregeld : Bool := true
  /-- Lid 3: in een uiterste wil opgenomen. -/
  bijUitersteWil : Bool := true
  /-- Lid 3: door de erflater zelf gemaakt, niet door een gevolmachtigde of vertegenwoordiger. -/
  persoonlijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:42 lid 1: is het een uiterste wilsbeschikking? -/
@[artikel "4:42" 1]
def BeschikkingVoorNaDeDood.isUitersteWilsbeschikking (b : BeschikkingVoorNaDeDood) : Bool := b.zijdigheid == .eenzijdigOngericht && b.werktPasNaOverlijden && b.inWetGeregeld

/-- Art. 4:42 lid 3: is zij op de goede manier gemaakt of herroepen? -/
@[artikel "4:42" 3]
def BeschikkingVoorNaDeDood.juistGemaakt (b : BeschikkingVoorNaDeDood) : Bool := b.isUitersteWilsbeschikking && b.bijUitersteWil && b.persoonlijk

/-- **Een zoon met een algemene volmacht kan het testament van zijn moeder niet wijzigen**, en een overeenkomst over later is geen testament. -/
theorem art4_42_volmacht : ({ persoonlijk := false } : BeschikkingVoorNaDeDood).juistGemaakt = false ∧ ({ zijdigheid := .meerzijdig } : BeschikkingVoorNaDeDood).isUitersteWilsbeschikking = false ∧
    ({} : BeschikkingVoorNaDeDood).juistGemaakt = true := by decide

/-- Art. 4:42 lid 2: "steeds eenzijdig herroepen": werkt een belofte om dat niet te doen? Zij belemmert een bevoegdheid uit Boek 4 en is dus nietig (art. 4:4 lid 1). -/
@[artikel "4:42" 2]
def art4_42_belofteNietHerroepen : Geldigheid := ({ voorOpenvallen := true, belemmertBevoegdheid := true, isOvereenkomst := true } : HandelingOverNalatenschap).geldigheid

/-- Art. 4:42 lid 2: kan een uiterste wilsbeschikking eenzijdig worden herroepen? "Steeds", maar alleen door de erflater zelf (lid 3); een belofte om het niet te doen telt alleen als die geldig zou zijn. -/
@[artikel "4:42" 2, artikel "4:42" 3]
def art4_42_kanHerroepen (doorErflaterZelf beloofdHetNietTeDoen : Bool) : Bool := doorErflaterZelf && !(beloofdHetNietTeDoen && art4_42_belofteNietHerroepen == .geldig)

/-- **Wie belooft zijn testament nooit te veranderen, kan het de volgende dag veranderen.** Een ander kan dat niet voor hem doen. -/
theorem art4_42_belofte (b : Bool) : art4_42_belofteNietHerroepen = .nietig ∧ art4_42_kanHerroepen true b = true ∧ art4_42_kanHerroepen false b = false := by cases b <;> decide

/-! ## Wilsgebreken en strijd met de goede zeden (art. 4:43–4:45) -/

/-- Een onjuiste beweegreden (art. 4:43 lid 2). -/
@[artikel "4:43" 2]
structure OnjuisteBeweegreden where
  /-- De ten onrechte veronderstelde omstandigheid staat in de uiterste wil zelf. -/
  staatInUitersteWil : Bool
  /-- Had hij het geweten, dan had hij de beschikking niet gemaakt. -/
  andersNietGemaakt : Bool
  deriving DecidableEq, Repr

/-- Een gebrek in de totstandkoming van een uiterste wilsbeschikking. -/
@[artikel "4:43" 1, artikel "4:43" 2]
inductive Wilsbeschikkingsgebrek where
  /-- Een gebrek uit Boek 3. -/
  | boek3 (g : Gebrek)
  | onjuisteBeweegreden (o : OnjuisteBeweegreden)
  deriving DecidableEq, Repr

/-- Art. 4:43: het gevolg. Misbruik van omstandigheden geeft geen vernietiging (lid 1). Dwaling is hier een onjuiste beweegreden en telt "slechts dan" als aan lid 2 is voldaan. `bevestigd`: de erflater bevestigde de beschikking nadat de druk weg was of hij de waarheid kende (lid 3).
Gaat het om de goede zeden, dan is met het gebrek uit Boek 3 de inhoud bedoeld; voor een verwerpelijke beweegreden geldt `Zedenstrijd`. -/
@[artikel "4:43" 1, artikel "4:43" 2, artikel "4:43" 3]
def Wilsbeschikkingsgebrek.gevolg (bevestigd : Bool) : Wilsbeschikkingsgebrek → Geldigheid
  | .boek3 .misbruikVanOmstandigheden | .boek3 .dwaling => .geldig
  | .boek3 .bedreiging | .boek3 .bedrog => if bevestigd then .geldig else .vernietigbaar
  | .boek3 g => g.gevolg .eenzijdigOngericht
  | .onjuisteBeweegreden o => if o.staatInUitersteWil && o.andersNietGemaakt && !bevestigd then .vernietigbaar else .geldig

/-- **Een testament dat door misbruik van een zwakke positie is losgekregen, is om die reden niet aantastbaar; een schenking wel.** Bedreiging en bedrog helpen wel, een stoornis ook, en tegen verzorgers is er art. 4:59. -/
theorem art4_43_misbruik (b : Bool) : (Wilsbeschikkingsgebrek.boek3 .misbruikVanOmstandigheden).gevolg b = .geldig ∧ Gebrek.misbruikVanOmstandigheden.gevolg .meerzijdig = .vernietigbaar ∧
    (Wilsbeschikkingsgebrek.boek3 .bedreiging).gevolg false = .vernietigbaar := by decide +revert

/-- **Wie ten onrechte dacht dat Jan hem bestal en hem daarom onterfde, maar de reden niet opschreef, onterfde hem geldig**; gewone dwaling is bij een testament geen aparte grond. -/
theorem art4_43_dwaling (b a : Bool) : (Wilsbeschikkingsgebrek.boek3 .dwaling).gevolg b = .geldig ∧ (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨false, a⟩).gevolg b = .geldig ∧ (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨true, true⟩).gevolg true = .geldig := by
  cases b <;> cases a <;> decide

/-- **"Ik onterf Jan omdat hij mij bestal" is aantastbaar als het niet waar is; zonder die reden in het testament niet.** Bevestigen herstelt bedrog, maar geen stoornis: dan is het testament nietig. -/
theorem art4_43_beweegreden : (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨true, true⟩).gevolg false = .vernietigbaar ∧ (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨false, true⟩).gevolg false = .geldig ∧
    (Wilsbeschikkingsgebrek.boek3 .bedrog).gevolg true = .geldig ∧ (Wilsbeschikkingsgebrek.boek3 .geestelijkeStoornis).gevolg true = .nietig := by decide

/-- Waar de strijd met de goede zeden of de openbare orde zit (art. 4:44). -/
@[artikel "4:44" 1, artikel "4:44" 2]
structure Zedenstrijd where
  inhoud : Bool := false
  /-- Lid 2: de beweegreden is strijdig, staat in de uiterste wil en was beslissend. -/
  beweegredenStrijdig : Bool := false
  beweegredenVermeld : Bool := false
  beweegredenBeslissend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:44: geldig of nietig? -/
@[artikel "4:44" 1, artikel "4:44" 2]
def Zedenstrijd.geldigheid (z : Zedenstrijd) : Geldigheid := if z.inhoud || (z.beweegredenStrijdig && z.beweegredenVermeld && z.beweegredenBeslissend) then .nietig else .geldig

/-- **Een verwerpelijk motief dat de erflater voor zich hield, tast het testament niet aan.** -/
theorem art4_44_verzwegen (b : Bool) : ({ beweegredenStrijdig := true, beweegredenBeslissend := b } : Zedenstrijd).geldigheid = .geldig ∧
    ({ beweegredenStrijdig := true, beweegredenVermeld := true, beweegredenBeslissend := true } : Zedenstrijd).geldigheid = .nietig := by cases b <;> decide

/-- Een voorwaarde of last die niet kan (art. 4:45). -/
@[artikel "4:45" 1, artikel "4:45" 2]
inductive Bijkomendbeding where
  | toegestaan
  | onmogelijk
  /-- In strijd met de goede zeden, de openbare orde of een dwingende wetsbepaling. -/
  | strijdig
  /-- Lid 2: strekt ertoe vervreemden of bezwaren uit te sluiten. -/
  | vervreemdingsverbod
  deriving DecidableEq, Repr

/-- Art. 4:45: blijft het beding staan, en blijft de beschikking geldig? `beslissend`: het beding was de beslissende beweegreden voor de beschikking. -/
@[artikel "4:45" 1, artikel "4:45" 2]
def Bijkomendbeding.gevolg (beslissend : Bool) : Bijkomendbeding → Bool × Geldigheid
  | .toegestaan => (true, .geldig)
  | .onmogelijk | .strijdig => (false, if beslissend then .nietig else .geldig)
  | .vervreemdingsverbod => (false, .geldig)

/-- **"Mijn huis is voor Anna, maar zij mag het nooit verkopen": Anna krijgt het huis en mag het verkopen**, ook als het verbod het hele doel was. Bij "op voorwaarde dat zij scheidt" kan de hele beschikking vallen. -/
theorem art4_45_verkoopverbod (b : Bool) : Bijkomendbeding.vervreemdingsverbod.gevolg b = (false, .geldig) ∧ Bijkomendbeding.strijdig.gevolg true = (false, .nietig) ∧ Bijkomendbeding.strijdig.gevolg false = (false, .geldig) := by
  cases b <;> decide

/-! ## Uitleggen en vervallen (art. 4:46–4:48) -/

/-- Waarmee een beschikking wordt uitgelegd (art. 4:46). -/
@[artikel "4:46" 1, artikel "4:46" 2, artikel "4:46" 3]
inductive Uitlegbron where
  /-- Lid 1: de verhoudingen die de wil kennelijk wil regelen en de omstandigheden waarin hij is gemaakt. -/
  | verhoudingenEnOmstandigheden
  /-- Lid 2: daden en verklaringen buiten de uiterste wil. -/
  | dadenBuitenDeWil
  /-- Lid 3: andere gegevens bij een klaarblijkelijke vergissing in een persoon of goed. -/
  | gegevensOverVergissing
  deriving DecidableEq, Repr

/-- Art. 4:46 lid 1: moet deze bron bij de uitleg worden meegenomen? Op de verhoudingen en omstandigheden "dient te worden gelet". -/
@[artikel "4:46" 1]
def Uitlegbron.verplicht (b : Uitlegbron) : Bool := b == .verhoudingenEnOmstandigheden

/-- Art. 4:46: mag deze bron worden gebruikt? `duidelijkeZin`: de beschikking heeft zonder die bron een duidelijke zin; `vergissing`: de erflater heeft zich klaarblijkelijk vergist in de aanduiding van een persoon of goed. -/
@[artikel "4:46" 1, artikel "4:46" 2, artikel "4:46" 3]
def Uitlegbron.bruikbaar (duidelijkeZin vergissing : Bool) : Uitlegbron → Bool
  | .verhoudingenEnOmstandigheden => true
  | .dadenBuitenDeWil => !duidelijkeZin
  | .gegevensOverVergissing => vergissing

/-- **"Ze zei altijd dat ik het huis kreeg" helpt niet als het testament duidelijk is.** Een duidelijke vergissing in een naam wordt wel hersteld, ook als de tekst op zichzelf helder is. -/
theorem art4_46_zeZeiAltijd (v : Bool) : Uitlegbron.dadenBuitenDeWil.bruikbaar true v = false ∧ Uitlegbron.gegevensOverVergissing.bruikbaar true true = true ∧ Uitlegbron.verhoudingenEnOmstandigheden.bruikbaar true v = true := by
  cases v <;> decide

/-- **Een uitleg die de omstandigheden niet bekijkt, deugt niet**; eigen verklaringen van de erflater hoeven nooit. Wat moet, mag ook. -/
theorem art4_46_verplicht (b : Uitlegbron) (d v : Bool) : Uitlegbron.verhoudingenEnOmstandigheden.verplicht = true ∧ Uitlegbron.dadenBuitenDeWil.verplicht = false ∧ (b.verplicht = true → b.bruikbaar d v = true) := by cases b <;> simp [Uitlegbron.verplicht, Uitlegbron.bruikbaar]

/-- Art. 4:46 lid 3: wie of wat de beschikking bij een klaarblijkelijke vergissing krijgt. `bedoeling`: wat ondubbelzinnig de bedoeling was; `none`: dat is niet vast te stellen, en dan blijft staan wat er staat. -/
@[artikel "4:46" 3]
def art4_46_uitvoering (aangeduid : String) (klaarblijkelijkVergist : Bool) (bedoeling : Option String) : String := if klaarblijkelijkVergist then bedoeling.getD aangeduid else aangeduid

/-- **"Mijn nicht Anna de Vries", die Anna de Wit heet, krijgt gewoon wat haar is nagelaten.** Is niet zeker wie hij bedoelde, of was er geen duidelijke vergissing, dan helpt lid 3 niet. -/
theorem art4_46_nicht (b : Option String) : art4_46_uitvoering "Anna de Vries" true (some "Anna de Wit") = "Anna de Wit" ∧ art4_46_uitvoering "Anna de Vries" true none = "Anna de Vries" ∧ art4_46_uitvoering "Anna de Vries" false b = "Anna de Vries" := ⟨rfl, rfl, rfl⟩

/-- Een beschikking die niet uit te voeren is (art. 4:47). -/
@[artikel "4:47"]
structure Onuitvoerbaarheid where
  blijvend : Bool
  /-- De oorzaak trad pas na het overlijden in. -/
  naOverlijden : Bool
  /-- De wet zegt het anders, of uit de uiterste wil zelf blijkt welke andere beschikking hij dan had gewild. -/
  vervangingAfTeLeiden : Bool
  deriving DecidableEq, Repr

/-- De uitkomst bij onuitvoerbaarheid. -/
@[artikel "4:47"]
inductive Beschikkingslot where
  | blijftStaan
  | vervalt
  | vervangen
  deriving DecidableEq, Repr

@[artikel "4:47"]
def Onuitvoerbaarheid.slot (o : Onuitvoerbaarheid) : Beschikkingslot := if !o.blijvend || o.naOverlijden then .blijftStaan else if o.vervangingAfTeLeiden then .vervangen else .vervalt

/-- **Brandt het schilderij voor het overlijden af, dan vervalt het legaat; daarna niet door dit artikel**, dan gelden de gewone regels over onmogelijke nakoming. -/
theorem art4_47_brand (v : Bool) : (Onuitvoerbaarheid.mk true false false).slot = .vervalt ∧ (Onuitvoerbaarheid.mk true true v).slot = .blijftStaan ∧ (Onuitvoerbaarheid.mk true false true).slot = .vervangen := by cases v <;> decide

/-- Hoe iemand die wegvalt en de overigen zijn geroepen (art. 4:48). -/
@[artikel "4:48"]
structure Samenroeping where
  inZelfdeUitersteWil : Bool := true
  /-- Tot hetzelfde, al dan niet voor bepaalde delen. -/
  totHetzelfde : Bool := true
  /-- Uit de uiterste wil zelf is af te leiden dat er geen aanwas is. -/
  testamentAnders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:48: valt een van de samen geroepenen weg, dan groeien de delen van de anderen naar evenredigheid. Dezelfde aanwas als bij vruchtgebruik (art. 3:203 lid 2). -/
@[artikel "4:48"]
def Samenroeping.aanwas (s : Samenroeping) (over : List Nat) (weg : Nat) : List Nat := if s.inZelfdeUitersteWil && s.totHetzelfde && !s.testamentAnders then BurgerlijkWetboek.aanwas over weg else over

/-- **"Mijn huis voor Anna, Bram en Cas": sterft Cas eerder, dan delen Anna en Bram zijn deel**, ook bij ongelijke delen. Is het huis voor Anna en de auto voor Cas, dan krijgt Anna de auto niet. -/
theorem art4_48_drie : ({} : Samenroeping).aanwas [30, 30] 30 = [45, 45] ∧ ({} : Samenroeping).aanwas [50, 25] 25 = [66, 33] ∧ ({ testamentAnders := true } : Samenroeping).aanwas [30, 30] 30 = [30, 30] ∧
    ({ totHetzelfde := false } : Samenroeping).aanwas [300] 20 = [300] ∧ ({ inZelfdeUitersteWil := false } : Samenroeping).aanwas [300] 20 = [300] := by decide

/-! ## Legaten van een bepaald goed (art. 4:49–4:51) -/

/-- Het gelegateerde goed bij het overlijden (art. 4:49). -/
@[artikel "4:49" 1, artikel "4:49" 2, artikel "4:49" 3]
structure GelegateerdGoed where
  /-- Lid 1: het legaat rust op een erfgenaam, niet op een legataris. -/
  tenLasteVanErfgenaam : Bool := true
  /-- Niet het goed zelf is vermaakt, maar een recht dat er nog op moet worden gevestigd, zoals vruchtgebruik. -/
  teVestigenRecht : Bool := false
  inNalatenschap : Bool
  /-- Lid 3: de erflater moest het nog aan een ander overdragen, bijvoorbeeld na verkoop, ruil of schenking, en die plicht eindigde niet door zijn dood. -/
  overdrachtVerplicht : Bool := false
  /-- Uit de uiterste wil blijkt dat hij het legaat toch wilde. -/
  tochGewild : Bool := false
  /-- Lid 2: de belaste kan het goed niet krijgen, of alleen met een onevenredig grote opoffering. -/
  nietTeVerschaffen : Bool := false
  deriving DecidableEq, Repr

/-- Wat de legataris krijgt. -/
@[artikel "4:49" 1, artikel "4:49" 2]
inductive Legaatuitkomst where
  /-- Het goed, of het recht erop dat is vermaakt. -/
  | goed
  | waarde
  | niets
  deriving DecidableEq, Repr

/-- Art. 4:49: de uitkomst; `none`: het legaat rust niet op een erfgenaam, en dan geldt dit artikel niet. -/
@[artikel "4:49" 1, artikel "4:49" 2, artikel "4:49" 3]
def GelegateerdGoed.uitkomst (g : GelegateerdGoed) : Option Legaatuitkomst :=
  if !g.tenLasteVanErfgenaam then none
  else some (if g.inNalatenschap && !g.overdrachtVerplicht then .goed else if !g.tochGewild then .niets else if g.nietTeVerschaffen then .waarde else .goed)

/-- **Verkocht oma de piano die zij aan Anna had vermaakt, dan krijgt Anna niets, ook de opbrengst niet**, zelfs als de piano nog in de kamer staat. -/
theorem art4_49_piano (n : Bool) : ({ inNalatenschap := true, overdrachtVerplicht := true, nietTeVerschaffen := n } : GelegateerdGoed).uitkomst = some .niets ∧
    ({ inNalatenschap := false, tochGewild := true, nietTeVerschaffen := true } : GelegateerdGoed).uitkomst = some .waarde ∧ ({ inNalatenschap := true } : GelegateerdGoed).uitkomst = some .goed ∧
    ({ tenLasteVanErfgenaam := false, inNalatenschap := false } : GelegateerdGoed).uitkomst = none := by cases n <;> decide

/-- **Een vruchtgebruik op een huis dat al weg is, vervalt net zo als het huis zelf.** -/
theorem art4_49_vruchtgebruik (g : GelegateerdGoed) (r : Bool) : { g with teVestigenRecht := r }.uitkomst = g.uitkomst ∧ ({ teVestigenRecht := true, inNalatenschap := false } : GelegateerdGoed).uitkomst = some .niets := ⟨rfl, by decide⟩

/-- Een gelegateerd goed op verschillende momenten (art. 4:50 lid 1). -/
@[artikel "4:50" 1]
structure Goedstaat where
  bijTestament : String
  bijOverlijden : String
  bijLevering : String
  deriving DecidableEq, Repr

/-- Art. 4:50 lid 1: in welke staat de erfgenaam het goed moet leveren: die op het ogenblik van overlijden, tenzij de erflater anders beschikte. -/
@[artikel "4:50" 1]
def Goedstaat.teLeveren (g : Goedstaat) (erflaterAnders : Option String) : String := erflaterAnders.getD g.bijOverlijden

/-- **Had de auto bij het overlijden al een deuk, dan krijgt de legataris hem met deuk; reed de erfgenaam hem daarna in de prak, dan komt hij daar niet mee weg.** -/
theorem art4_50_auto : (Goedstaat.mk "gaaf" "deuk" "wrak").teLeveren none = "deuk" ∧ (Goedstaat.mk "gaaf" "deuk" "wrak").teLeveren (some "gaaf") = "gaaf" := by decide

/-- Art. 4:50 lid 1 en 2: moet de erfgenaam een hypotheek of ander beperkt recht wegnemen voordat hij het goed levert? Alleen als de erflater dat bepaalde. -/
@[artikel "4:50" 1, artikel "4:50" 2]
def art4_50_bevrijden (erflaterBepaaltAnders : Bool) : Bool := erflaterBepaaltAnders

/-- Wat is gelegateerd terwijl een erfgenaam er aan de andere kant van staat (art. 4:50 lid 3). -/
@[artikel "4:50" 3]
inductive Vermengingslegaat where
  | vorderingOpErfgenaam
  /-- Een beperkt recht van de erflater op een goed van een erfgenaam. -/
  | rechtOpGoedVanErfgenaam
  /-- Een goed van de erflater waarop een erfgenaam een beperkt recht heeft. -/
  | goedMetRechtVanErfgenaam
  /-- Niets daarvan: dan gelden de gewone regels, en vermengen de rechten zich in één hand. -/
  | geenVanDrie
  deriving DecidableEq, Repr

/-- Art. 4:50 lid 3: gaat het recht door vermenging teniet? Bij deze drie legaten alleen als het legaat wordt verworpen. -/
@[artikel "4:50" 3]
def Vermengingslegaat.vermenging (v : Vermengingslegaat) (legaatVerworpen : Bool) : Bool := v == .geenVanDrie || legaatVerworpen

/-- **Wie een huis met hypotheek vermaakt krijgt, krijgt de hypotheek erbij.** En een zoon die geld van vader leende, is die schuld niet kwijt als vader haar aan een ander vermaakte; heeft hij vruchtgebruik op een huis dat aan een ander is vermaakt, dan houdt hij dat. -/
theorem art4_50_hypotheek (v : Vermengingslegaat) : art4_50_bevrijden false = false ∧ art4_50_bevrijden true = true ∧ Vermengingslegaat.vorderingOpErfgenaam.vermenging false = false ∧ Vermengingslegaat.rechtOpGoedVanErfgenaam.vermenging false = false ∧
    Vermengingslegaat.goedMetRechtVanErfgenaam.vermenging false = false ∧ v.vermenging true = true ∧ Vermengingslegaat.geenVanDrie.vermenging false = true := by cases v <;> decide

/-- Een legaat van een goed uit de huwelijksgemeenschap (art. 4:51). -/
@[artikel "4:51" 1, artikel "4:51" 2]
structure Gemeenschapslegaat where
  /-- Lid 2: de gemeenschap was nog niet ontbonden toen de beschikking werd gemaakt. -/
  gemeenschapBestondBijMaken : Bool := true
  /-- Het legaat rust op de gezamenlijke erfgenamen, niet op een van hen. -/
  tenLasteVanGezamenlijkeErfgenamen : Bool := true
  waarde : Nat
  /-- Welk deel van die waarde bij de verdeling aan de andere echtgenoot of diens erfgenamen is toebedeeld. -/
  toebedeeldAanAndere : Nat
  /-- De andere echtgenoot is de enige erfgenaam. -/
  andereIsEnigErfgenaam : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:51: voor welk bedrag de erfgenamen het goed zelf moeten leveren, en voor welk bedrag zij met geld kunnen volstaan; leveren mag altijd. `none`: dit artikel geldt niet; dan art. 4:49. Een geregistreerd partnerschap met gemeenschap telt net zo (art. 4:8 lid 2). -/
@[artikel "4:51" 1, artikel "4:51" 2]
def Gemeenschapslegaat.volstaanMet (g : Gemeenschapslegaat) : Option (Nat × Nat) :=
  if !g.gemeenschapBestondBijMaken || !g.tenLasteVanGezamenlijkeErfgenamen then none
  else
    let inGeld := if g.andereIsEnigErfgenaam then g.waarde else min g.waarde g.toebedeeldAanAndere
    some (g.waarde - inGeld, inGeld)

/-- **De man mag de caravan die van hen samen was, in zijn geheel vermaken.** Krijgt zijn vrouw hem bij de verdeling, dan kunnen de erfgenamen de volle waarde in geld geven; krijgt zij de helft, dan alleen voor die helft. Is zij de enige erfgenaam, dan kiest zij zelf. -/
theorem art4_51_caravan (t : Nat) : ({ waarde := 100, toebedeeldAanAndere := 0 } : Gemeenschapslegaat).volstaanMet = some (100, 0) ∧ ({ waarde := 100, toebedeeldAanAndere := 100 } : Gemeenschapslegaat).volstaanMet = some (0, 100) ∧
    ({ waarde := 100, toebedeeldAanAndere := 50 } : Gemeenschapslegaat).volstaanMet = some (50, 50) ∧ ({ waarde := 100, toebedeeldAanAndere := t, andereIsEnigErfgenaam := true } : Gemeenschapslegaat).volstaanMet = some (0, 100) ∧
    ({ gemeenschapBestondBijMaken := false, waarde := 100, toebedeeldAanAndere := t } : Gemeenschapslegaat).volstaanMet = none ∧ ({ tenLasteVanGezamenlijkeErfgenamen := false, waarde := 100, toebedeeldAanAndere := t } : Gemeenschapslegaat).volstaanMet = none := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl⟩

/-! ## Echtscheiding en naaste familie (art. 4:52 en 4:53) -/

/-- Een beschikking ten voordele van een (latere) partner (art. 4:52). -/
@[artikel "4:52"]
structure Partnerbeschikking where
  gemaaktOp : Dag
  /-- Wat zij toen van elkaar waren, in de woorden van het huwelijk of het partnerschap (art. 4:8 lid 2); `none`: nog niets. -/
  bandBijMaken : Option Partnerbegrip
  /-- Hoe en wanneer die band eindigde. -/
  einde : Option (Relatieeinde × Dag) := none
  /-- Wanneer zij van tafel en bed zijn gescheiden. -/
  tafelEnBedOp : Option Dag := none
  /-- Uit de uiterste wil zelf is af te leiden dat zij moet blijven gelden. -/
  uitWilTegendeel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:52: vervalt de beschikking? Zij waren toen gehuwd of verloofd, en de echtscheiding of scheiding van tafel en bed kwam "daarna". Een geregistreerd partnerschap en de belofte daarvan tellen net zo (art. 4:8 lid 2). -/
@[artikel "4:52", artikel "4:8" 2]
def Partnerbeschikking.vervalt (b : Partnerbeschikking) : Bool :=
  (b.bandBijMaken.bind (·.gelijkgesteld)).any (fun h => h == .gehuwd || h == .trouwbeloften) &&
    (b.einde.any (fun (e, d) => e.alsEchtscheiding && decide (b.gemaaktOp ≤ d)) || b.tafelEnBedOp.any (b.gemaaktOp ≤ ·)) && !b.uitWilTegendeel

/-- **Na een scheiding erft de ex niet meer uit het oude testament, ook als niemand het aanpaste.** Een testament voor een vriendin met wie nog niets was beloofd, blijft na een later huwelijk en een scheiding wel staan. -/
theorem art4_52_ex : let b : Partnerbeschikking := { gemaaktOp := 100, bandBijMaken := some .geregistreerd, einde := some (.echtscheiding, 200) }
    b.vervalt = true ∧ { b with bandBijMaken := none }.vervalt = false ∧ { b with bandBijMaken := some .belofteVanPartnerschap }.vervalt = true ∧ { b with einde := some (.beeindigingPartnerschap "c", 200) }.vervalt = true ∧
    { b with einde := some (.omzettingInHuwelijk, 200) }.vervalt = false ∧ { b with einde := none, tafelEnBedOp := some 200 }.vervalt = true ∧ { b with uitWilTegendeel := true }.vervalt = false := by decide

/-- **Wie na de scheiding opnieuw verliefd wordt op zijn ex en dan een testament voor haar maakt, meent het**: een scheiding van vóór het testament laat het staan. -/
theorem art4_52_opnieuw (g d : Dag) (h : d < g) : ({ gemaaktOp := g, bandBijMaken := some .belofteVanPartnerschap, einde := some (.echtscheiding, d) } : Partnerbeschikking).vervalt = false := by
  simp [Partnerbeschikking.vervalt, Nat.not_le.2 h]

/-- Art. 4:53: "aan mijn naaste bloedverwanten", zonder nadere aanduiding: vermoedelijk de bloedverwanten die de wet roept, ieder naar zijn deel bij versterf. De echtgenoot is geen bloedverwant. `bewezenAnders`: tegenbewijs, met de verdeling die hij wel bedoelde.
`none`: er is een nadere aanduiding, en dan geldt die. -/
@[artikel "4:53"]
def art4_53_verdeling (bedrag : Nat) (geroepen : List Erfhoofd) (naderAangeduid : Bool := false) (bewezenAnders : Option (List Nat) := none) : Option (List Nat) :=
  if naderAangeduid then none else some (bewezenAnders.getD (art4_11_erfdelen bedrag (geroepen.filter (·.band != .echtgenoot))))

/-- **"Aan mijn naaste familie" sluit de weduwe uit**: de twee kinderen delen het samen; en een halfbroer krijgt de helft van wat een volle broer krijgt. Het is een vermoeden: wie bewijst dat vader het anders bedoelde, wint. "Mijn naaste familie, namelijk mijn zus" is een nadere aanduiding. -/
theorem art4_53_naasteFamilie (g : List Erfhoofd) : art4_53_verdeling 900 [⟨.echtgenoot, false⟩, ⟨.kind, false⟩, ⟨.kind, false⟩] = some [450, 450] ∧ art4_53_verdeling 900 [⟨.broerOfZus, false⟩, ⟨.broerOfZus, true⟩] = some [600, 300] ∧
    art4_53_verdeling 900 g false (some [900]) = some [900] ∧ art4_53_verdeling 900 g true = none := ⟨by decide, by decide, rfl, rfl⟩

/-! ## Termijnen om te vernietigen (art. 4:54) -/

/-- Wat iemand wanneer te weten kwam (art. 4:54). -/
@[artikel "4:54" 1, artikel "4:54" 2]
structure Testamentkennis where
  dood : Option Dag := none
  uitersteWil : Option Dag := none
  vernietigingsgrond : Option Dag := none
  deriving DecidableEq, Repr

private def laatste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (max a b)
  | _, _ => none

/-- Art. 4:54 lid 1: de vordering verjaart een jaar nadat hij alles wist. Een verjaring kan worden gestuit (art. 3:316); hier staat zij zonder stuiting. "Een jaar nadat" telt zoals "drie jaren nadat" in art. 3:52 (`termijnEinde`). -/
@[artikel "4:54" 1]
def Testamentkennis.verjaring (k : Testamentkennis) : Option Dag := (laatste (laatste k.dood k.uitersteWil) k.vernietigingsgrond).map (termijnEinde · 1)

/-- Art. 4:54 lid 2: de bevoegdheid vervalt uiterlijk drie jaar nadat hij van de dood en de uiterste wil wist, ook als hij de grond niet kende. Een vervaltermijn wordt niet gestuit. -/
@[artikel "4:54" 2]
def Testamentkennis.verval (k : Testamentkennis) : Option Dag := (laatste k.dood k.uitersteWil).map (termijnEinde · 3)

/-- De laatste dag om zelf te vernietigen. -/
@[artikel "4:54" 1, artikel "4:54" 2, artikel "4:110"]
def Testamentkennis.laatsteDag (k : Testamentkennis) : Option Dag := eerste k.verjaring k.verval

/-- De laatste dag voor wie de bevoegdheid van een ander overnam: ook wat zijn rechtsvoorganger wist, laat de termijnen lopen (art. 4:54 lid 1 en 2, slot). -/
@[artikel "4:54" 1, artikel "4:54" 2]
def Testamentkennis.laatsteDagMetVoorganger (eigen voorganger : Testamentkennis) : Option Dag := eerste eigen.laatsteDag voorganger.laatsteDag

/-- Art. 4:54 lid 1 en 2: is het op deze dag nog op tijd? Als verweer tegen een vordering uit het testament (art. 3:51 lid 3) kan het beroep altijd nog. -/
@[artikel "4:54" 1, artikel "4:54" 2]
def Testamentkennis.opTijd (k : Testamentkennis) (weg : Vernietigingsweg) (op : Dag) : Bool := weg == .verweer || k.laatsteDag.all (op ≤ ·)

/-- **Wist vader al in 2020 van het bedrog, dan is zijn dochter die het in 2024 van hem erft en ontdekt, te laat.** -/
theorem art4_54_dochter : let k (j : Nat) : Testamentkennis := { dood := some (Datum.nr ⟨j, 5, 1⟩), uitersteWil := some (Datum.nr ⟨j, 5, 1⟩), vernietigingsgrond := some (Datum.nr ⟨j, 5, 1⟩) }
    (k 2024).laatsteDagMetVoorganger (k 2020) = some (Datum.nr ⟨2021, 5, 1⟩) ∧ (k 2024).laatsteDagMetVoorganger {} = some (Datum.nr ⟨2025, 5, 1⟩) := by decide +kernel

/-- **Wie niets van het testament weet, is nooit te laat**: zonder die kennis begint geen van beide termijnen van art. 4:54. -/
theorem art4_54_onwetend (d g : Option Dag) (w : Vernietigingsweg) (op : Dag) : ({ dood := d, uitersteWil := none, vernietigingsgrond := g } : Testamentkennis).opTijd w op = true := by
  cases d <;> cases g <;> simp [Testamentkennis.opTijd, Testamentkennis.laatsteDag, Testamentkennis.verjaring, Testamentkennis.verval, laatste, eerste]

/-- **Wie wordt aangesproken op een testament dat door bedrog tot stand kwam, kan zich ook na tien jaar nog verweren**, maar zelf naar de rechter gaan kan dan niet meer. -/
theorem art4_54_verweer (k : Testamentkennis) (op d : Dag) (h : k.laatsteDag = some d) (hd : d < op) : k.opTijd .verweer op = true ∧ k.opTijd (.vordering { partijen := true }) op = false ∧ k.opTijd (.verklaring { partijen := true }) op = false := by
  simp [Testamentkennis.opTijd, h, Nat.not_le.2 hd]

/-- **Komt het bedrog pas na vier jaar uit, dan is het voor een testament te laat; bij een koop niet** (art. 3:52). -/
theorem art4_54_bedrog : let k : Testamentkennis := { dood := some (Datum.nr ⟨2020, 5, 1⟩), uitersteWil := some (Datum.nr ⟨2020, 6, 1⟩), vernietigingsgrond := some (Datum.nr ⟨2024, 6, 1⟩) }
    k.laatsteDag = some (Datum.nr ⟨2023, 6, 1⟩) ∧ (Vernietigingsgrond.bedrogDwalingOfBenadeling k.vernietigingsgrond).laatsteDag = some (Datum.nr ⟨2027, 6, 1⟩) := by decide +kernel

/-- **Wie op 28 februari alles hoort, heeft in een schrikkeljaar tot en met 29 februari**, voor het ene jaar van lid 1 en voor de drie jaar van lid 2, net als bij een koop (art. 3:52). -/
theorem art4_54_schrikkeldag : let k (j : Nat) (g : Option Dag) : Testamentkennis := { dood := some (Datum.nr ⟨j, 2, 28⟩), uitersteWil := some (Datum.nr ⟨j, 2, 28⟩), vernietigingsgrond := g }; let g := some (Datum.nr ⟨2027, 2, 28⟩); let eind := some (Datum.nr ⟨2028, 2, 29⟩)
    (k 2027 g).verjaring = eind ∧ (k 2025 none).verval = eind ∧ (Vernietigingsgrond.bedrogDwalingOfBenadeling (some (Datum.nr ⟨2025, 2, 28⟩))).laatsteDag = eind := by decide +kernel

/-- Wie nooit van het testament hoorde, raakt zijn recht niet kwijt. -/
theorem art4_54_onbekend (d g : Option Dag) : (Testamentkennis.mk d none g).laatsteDag = none := by
  cases d <;> cases g <;> rfl

/-- Een beding dat gewoon mag, geldt gewoon. -/
theorem art4_45_gewoonBeding (b : Bool) : Bijkomendbeding.toegestaan.gevolg b = (true, .geldig) := rfl

/-- **Blijft het partnerschap in stand, dan blijft ook wat de ene partner de ander naliet.** Bij gehuwden (`.geregistreerd` staat voor het begrip "gehuwd", art. 4:8 lid 2) doet een scheiding van tafel en bed op de dag van het testament zelf het wel vervallen; leeskeuze: die dag geldt als "daarna". -/
theorem art4_52_nogGetrouwd (d : Dag) : ({ gemaaktOp := d, bandBijMaken := some .geregistreerd } : Partnerbeschikking).vervalt = false ∧ ({ gemaaktOp := d, bandBijMaken := some .geregistreerd, tafelEnBedOp := some d } : Partnerbeschikking).vervalt = true := by simp [Partnerbeschikking.vervalt, Partnerbegrip.gelijkgesteld]

end Wetgeving.BurgerlijkWetboek
