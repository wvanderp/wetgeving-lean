import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemeVordering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevolgenOvereenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Burgerlijk Wetboek Boek 4, titel 5, afdeling 2: legaten (art. 4:118–4:129)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Wat een legaat is en wie het betaalt (art. 4:117) staat in `Erfopvolging.lean`. Hier: wat er gebeurt als de belaste wegvalt, als er te weinig
is, en welke giften als legaat gelden.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De belaste valt weg (art. 4:118) -/

/-- Wie met het legaat was belast en wegviel (art. 4:118). -/
@[artikel "4:118" 1, artikel "4:118" 2]
inductive WeggevallenBelaste where
  /-- Lid 1: een erfgenaam. -/
  | erfgenaam
  /-- Lid 2: een legataris met een sublegaat. -/
  | legataris
  deriving DecidableEq, Repr

/-- Op wie de verplichting dan komt te rusten. -/
@[artikel "4:118" 1, artikel "4:118" 2]
inductive Opvolgerbelaste where
  | verkrijgersVanErfdeel
  /-- Wie het vervallen legaat zelf moest betalen. -/
  | belastenVanHetLegaat
  deriving DecidableEq, Repr

/-- Art. 4:118: wie het (sub)legaat nu moet betalen. `none`: het testament regelt het zelf, of de aard van de plicht verzet zich. -/
@[artikel "4:118" 1, artikel "4:118" 2]
def WeggevallenBelaste.opvolger (w : WeggevallenBelaste) (testamentVoorziet aardVerzet : Bool) : Option Opvolgerbelaste :=
  if testamentVoorziet || aardVerzet then none else some (match w with | .erfgenaam => .verkrijgersVanErfdeel | .legataris => .belastenVanHetLegaat)

/-- Art. 4:118: waarmee de opvolgers kunnen volstaan: nooit meer dan wat zij in de plaats van de weggevallene krijgen. -/
@[artikel "4:118" 1, artikel "4:118" 2]
def art4_118_volstaan (legaat genotenInPlaats : Nat) : Nat := min legaat genotenInPlaats

/-- **Een legaat verdwijnt niet als de belaste erfgenaam verwerpt**; wie zijn deel krijgt moet betalen, maar legt er zelf nooit op toe. -/
theorem art4_118_verwerpt (l g : Nat) : WeggevallenBelaste.erfgenaam.opvolger false false = some .verkrijgersVanErfdeel ∧ WeggevallenBelaste.legataris.opvolger false false = some .belastenVanHetLegaat ∧
    art4_118_volstaan l g ≤ g ∧ art4_118_volstaan 5000 3000 = 3000 := ⟨rfl, rfl, Nat.min_le_right .., by decide⟩

/-- Wie bij de nalatenschap betrokken is, als het om het melden van een legaat gaat (art. 4:119). -/
@[artikel "4:119"]
inductive Legaatbetrokkene where
  /-- Op hem rust het legaat. -/
  | belaste
  | executeur
  | ander
  deriving DecidableEq, Repr

/-- Aan wie het legaat wordt gemeld (art. 4:119). -/
@[artikel "4:119"]
inductive Kennisgeving where
  /-- "Zo spoedig mogelijk". -/
  | aanLegataris
  /-- Het adres bleef onbekend. -/
  | aanKantonrechter
  deriving DecidableEq, Repr

/-- Art. 4:119: wat deze betrokkene moet doen; `none`: niets. -/
@[artikel "4:119"]
def Legaatbetrokkene.moetMelden (b : Legaatbetrokkene) (adresBekend : Bool) : Option Kennisgeving := if b == .ander then none else some (if adresBekend then .aanLegataris else .aanKantonrechter)

/-- Art. 4:119: heeft hij aan zijn plicht voldaan? `gemeld`: aan wie hij het meldde, en of dat zo spoedig mogelijk was. -/
@[artikel "4:119"]
def Legaatbetrokkene.voldaan (b : Legaatbetrokkene) (adresBekend : Bool) (gemeld : Option (Kennisgeving × Bool)) : Bool := match b.moetMelden adresBekend, gemeld with
  | none, _ => true
  | some _, some (.aanLegataris, spoedig) => spoedig
  | some k, some (.aanKantonrechter, _) => k == .aanKantonrechter
  | some _, none => false

/-- Wat de kantonrechter kan gelasten als de legataris niet is gevonden (art. 4:119, tweede zin). -/
@[artikel "4:119"]
inductive Opsporingslast where
  | nasporingen
  | wijzeVanOproeping
  deriving DecidableEq, Repr

/-- Art. 4:119, tweede zin: wie hij dat kan gelasten: degenen die het hem moesten melden, en pas als het adres onbekend bleef. -/
@[artikel "4:119"]
def Opsporingslast.mogelijk (_l : Opsporingslast) (aan : Legaatbetrokkene) (adresBekend : Bool) : Bool := aan.moetMelden adresBekend == some .aanKantonrechter

/-- **Een legataris die niemand kan vinden, mag niet stil worden overgeslagen**, ook niet door de executeur. Wie maanden wacht met vertellen, schiet tekort. -/
theorem art4_119_onvindbaar (l : Opsporingslast) : Legaatbetrokkene.executeur.moetMelden false = some .aanKantonrechter ∧ Legaatbetrokkene.belaste.moetMelden true = some .aanLegataris ∧ Legaatbetrokkene.ander.moetMelden true = none ∧
    Legaatbetrokkene.belaste.voldaan true (some (.aanLegataris, false)) = false ∧ Legaatbetrokkene.belaste.voldaan false none = false ∧ Legaatbetrokkene.belaste.voldaan false (some (.aanKantonrechter, true)) = true ∧
    l.mogelijk .belaste false = true ∧ l.mogelijk .belaste true = false ∧ l.mogelijk .ander false = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Te weinig voor alle legaten (art. 4:120–4:122) -/

/-- Art. 4:120 lid 1: wat er voor legaten overblijft nadat alle andere schulden zijn betaald. -/
@[artikel "4:120" 1]
def Boedel.voorLegaten (b : Boedel) : Nat := b.na [.vanErflater, .lijkbezorging, .vereffening, .executele, .belasting, .wettelijkeRechten, .legitieme]

/-- De legaten naar de volgorde waarin zij worden verminderd (art. 4:120 lid 3 en 4:126 lid 1). -/
@[artikel "4:120" 3, artikel "4:126" 1, artikel "4:130" 3]
structure Legatenlast where
  /-- Gewone legaten en lasten die geld of een goed kosten (art. 4:130 lid 3; `metLast`): als eerste minder. -/
  gewoon : List Nat := []
  /-- Ter voldoening aan een natuurlijke verbintenis. -/
  natuurlijk : List Nat := []
  /-- Giften die als legaat gelden en niet meer herroepbaar waren: als laatste. -/
  giften : List Nat := []
  /-- Uit de uiterste wil vloeit een andere wijze van vermindering voort: deze groepen in plaats van `natuurlijk` en `gewoon`, wat het langst heel blijft voorop. -/
  volgensTestament : Option (List (List Nat)) := none
  deriving DecidableEq, Repr

/-- Art. 4:120 lid 2 en 3: wat ieder nog krijgt: eerst de giften, dan de natuurlijke verbintenissen, dan de gewone legaten naar evenredigheid, tenzij de uiterste wil iets anders meebrengt. In dezelfde volgorde terug als `giften, natuurlijk, gewoon`. Zo ook bij sublegaten van een legataris (art. 4:121). -/
@[artikel "4:120" 2, artikel "4:120" 3, artikel "4:121" 1, artikel "4:121" 2, artikel "4:126" 1]
def Legatenlast.uitgekeerd (l : Legatenlast) (beschikbaar : Nat) : List (List Nat) := verdeelOpbrengst beschikbaar (l.giften :: l.volgensTestament.getD [l.natuurlijk, l.gewoon])

/-- Art. 4:120 lid 2: legaten komen uit "de erfdelen van de erfgenamen op wie zij rusten". Per erfgenaam de waarde van zijn erfdeel na de andere schulden, en wat op hem rust; een legaat van allen samen rust naar erfdeel op ieder (art. 4:117 lid 3). Wat een mede-erfgenaam overhoudt, helpt de legataris niet. -/
@[artikel "4:120" 2]
def uitErfdelen (erfdelen : List (Nat × Legatenlast)) : List (List (List Nat)) := erfdelen.map fun (waarde, l) => l.uitgekeerd waarde

/-- **Moet alleen Anna een legaat van € 80 betalen en is haar helft € 50 waard, dan krijgt de legataris € 50**, ook al houdt Bram zijn € 50. Zegt het testament dat het legaat aan de voetbalclub het eerst wordt gekort, dan gebeurt dat. -/
theorem art4_120_perErfdeel : uitErfdelen [(50, { gewoon := [80] }), (50, {})] = [[[], [], [50]], [[], [], []]] ∧ ({ volgensTestament := some [[30], [60]] } : Legatenlast).uitgekeerd 45 = [[], [30], [15]] := by decide

/-- Een bedrag bij de laatste groep, die het eerst wordt verminderd: waar een gewoon legaat bij hoort als het testament zelf een volgorde geeft maar dit bedrag niet noemt. -/
def achteraan (waarde : Nat) : List (List Nat) → List (List Nat)
  | [] => [[waarde]]
  | [g] => [waarde :: g]
  | g :: gs => g :: achteraan waarde gs

/-- Een bedrag bij de eerste groep, die het laatst wordt verminderd: voor een natuurlijke verbintenis die het testament niet noemt. -/
def vooraan (waarde : Nat) : List (List Nat) → List (List Nat)
  | [] => [[waarde]]
  | g :: gs => (waarde :: g) :: gs

/-- Art. 4:130 lid 3: een last telt mee als hij strekt tot een uitgave van geld of van een goed uit de nalatenschap; hij wordt dan "tegelijk met een legaat en in gelijke mate" verminderd. Een andere last wordt niet verminderd. -/
@[artikel "4:130" 3]
def Legatenlast.metLast (l : Legatenlast) (waarde : Nat) (uitgaveVanGeldOfGoed : Bool) : Legatenlast :=
  if uitgaveVanGeldOfGoed then { l with gewoon := waarde :: l.gewoon, volgensTestament := l.volgensTestament.map (achteraan waarde) } else l

/-- **De last om € 60 aan het asiel te geven, levert evenveel in als een legaat van € 60; "verzorg de kat" blijft gewoon staan.** Bij de legitieme is het net zo (art. 4:87 lid 7). -/
theorem art4_130_lid3_asiel (l : Legatenlast) (w b : Nat) : (({ gewoon := [60] } : Legatenlast).metLast 60 true).uitgekeerd 90 = [[], [], [45, 45]] ∧ (l.metLast w false).uitgekeerd b = l.uitgekeerd b ∧
    (({ volgensTestament := some [[30], [60]] } : Legatenlast).metLast 60 true).uitgekeerd 90 = [[], [30], [30, 30]] ∧
    ((({ makingen := [60] } : Inkortingslagen).metLast 60 true).inkorten 30).flatten = [0, 0, 15, 15] := ⟨by decide, rfl, by decide, by decide⟩

/-- **Is er te weinig, dan krijgt elke gewone legataris hetzelfde deel, wie het eerst kwam ook.** De oude huishoudster aan wie de erflater moreel iets schuldig was, gaat voor. -/
theorem art4_120_teWeinig : Boedel.voorLegaten { goederen := 100, schulden := [(.vanErflater, 40), (.legitieme, 20), (.legaat, 90)] } = 40 ∧
    ({ gewoon := [30, 60] } : Legatenlast).uitgekeerd 45 = [[], [], [15, 30]] ∧ ({ gewoon := [30, 60], natuurlijk := [20] } : Legatenlast).uitgekeerd 45 = [[], [20], [8, 16]] := by decide

/-- Een legataris krijgt nooit iets ten koste van een gewone schuldeiser: samen krijgen zij hoogstens wat er na alle andere schulden is. -/
theorem art4_120_nietTenKosteVan (b : Boedel) (l : Legatenlast) : ((l.uitgekeerd b.voorLegaten).map List.sum).sum ≤ b.voorLegaten := art3_277_nietMeer _ _

/-- Art. 4:120 lid 4 en 5: wat de legataris van een met het legaat belaste erfgenaam kan vorderen. Vermindering werkt pas door een verklaring aan de legataris (`verklaard`), van de belaste erfgenamen of bij de wettelijke verdeling de echtgenoot (zoals `art4_87_lid4_verklaart`). Een erfgenaam die met zijn hele
vermogen aansprakelijk is, blijft ook dan voor het geheel gebonden. -/
@[artikel "4:120" 4, artikel "4:120" 5]
def art4_120_teVorderen (legaat verminderdTot : Nat) (verklaard erfgenaamGeheelAansprakelijk : Bool) : Nat := if verklaard && !erfgenaamGeheelAansprakelijk then verminderdTot else legaat

/-- Wie een al betaald legaat terug wil (art. 4:120 lid 4). -/
@[artikel "4:120" 4]
inductive Legaatterughaler where
  /-- De erfgenaam die betaalde. -/
  | erfgenaam
  /-- Een door de rechter benoemde vereffenaar (art. 4:216). -/
  | benoemdeVereffenaar
  /-- Een schuldeiser die te weinig kreeg (art. 4:220 lid 3). -/
  | schuldeiser
  deriving DecidableEq, Repr

/-- Art. 4:120 lid 4, tweede zin: kan een prestatie die al vóór de vermindering is verricht, nog worden aangetast? De rechtsgrond blijft in stand, zodat de erfgenaam niets terugkrijgt; alleen art. 4:216 en 4:220 lid 3 blijven mogelijk, onder hun eigen voorwaarden. Bij inkorting voor de legitieme geldt hetzelfde (art. 4:87 lid 4). -/
@[artikel "4:120" 4, artikel "4:87" 4]
def Legaatterughaler.kanTerughalen : Legaatterughaler → Bool
  | .erfgenaam => false
  | .benoemdeVereffenaar | .schuldeiser => true

/-- **Wie zuiver aanvaardt, moet de legaten die op hem rusten uit eigen zak bijpassen; wie beneficiair aanvaardt niet**, als hij de legataris vertelt dat er te weinig is. Heeft hij al betaald, dan kan hij het zelf niet terugvragen. -/
theorem art4_120_zuiver (l v : Nat) (a : Bool) : art4_120_teVorderen l v true true = l ∧ art4_120_teVorderen l v true false = v ∧ art4_120_teVorderen l v false a = l ∧ Legaatterughaler.erfgenaam.kanTerughalen = false ∧ Legaatterughaler.schuldeiser.kanTerughalen = true := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:121 lid 1: tot hoever een legataris zijn sublegaten en lasten kan verminderen: tot de waarde van wat hij zelf kreeg. Hij "is bevoegd" dat te doen; laat hij het na, dan is hij alles verschuldigd. Alleen lasten die geld of een goed kosten doen mee (`metLast`). -/
@[artikel "4:121" 1, artikel "4:121" 2]
def art4_121_sublegaten (gekregen : Nat) (sublegaten : Legatenlast) : List (List Nat) := sublegaten.uitgekeerd gekregen

/-- **Wie een schilderij van € 1.000 krijgt met de opdracht twee vrienden € 1.000 te betalen, hoeft hun samen niet meer dan € 1.000 te geven.** -/
theorem art4_121_nooitErbij (g : Nat) (s : Legatenlast) : ((art4_121_sublegaten g s).map List.sum).sum ≤ g ∧ art4_121_sublegaten 1000 { gewoon := [1000, 1000] } = [[], [], [500, 500]] :=
  ⟨art3_277_nietMeer _ _, by decide⟩

/-- Wat een legataris met een verminderd legaat doet (art. 4:122). -/
@[artikel "4:122" 1, artikel "4:122" 2]
inductive Verminderkeuze where
  /-- Lid 1: het hele goed, tegen bijbetaling in geld van de vermindering. -/
  | bijbetalen
  /-- Lid 2: niets doen; dan "kan" de ander volstaan met de verminderde waarde in geld. `krijgtTochGoed`: hij kiest ervoor het goed zelf te geven. -/
  | niets (krijgtTochGoed : Bool := false)
  deriving DecidableEq, Repr

/-- Art. 4:122: krijgt hij het goed, en hoeveel geld gaat er? Het geldbedrag is positief als hij het krijgt, negatief als hij bijbetaalt. -/
@[artikel "4:122" 1, artikel "4:122" 2]
def Verminderkeuze.gevolg (k : Verminderkeuze) (waarde vermindering : Nat) : Bool × Int := match k with
  | .bijbetalen => (true, -(vermindering : Int))
  | .niets false => (false, (waarde - vermindering : Nat))
  | .niets true => (true, 0)

/-- De erfgenaam die van het lelijke schilderij af wil, mag het gewoon geven zonder bijbetaling te krijgen. -/
theorem art4_122_tochGeven (w v : Nat) : (Verminderkeuze.niets true).gevolg w v = (true, 0) := rfl

/-- **Wie het schilderij per se wil hebben, kan het verschil bijleggen**; beide keuzes zijn even veel waard. -/
theorem art4_122_evenveel (w v : Nat) (h : v ≤ w) : (w : Int) + (Verminderkeuze.bijbetalen.gevolg w v).2 = (Verminderkeuze.niets.gevolg w v).2 ∧ (Verminderkeuze.bijbetalen.gevolg w v).1 = true := by
  refine ⟨?_, rfl⟩
  simp only [Verminderkeuze.gevolg]; omega

/-! ## De rechter, vruchten en opeisbaarheid (art. 4:123–4:125) -/

/-- Een verzoek om een legaat te wijzigen of op te heffen (art. 4:123). -/
@[artikel "4:123" 1, artikel "4:123" 2, artikel "4:123" 3]
structure Legaatwijziging where
  /-- Door de legataris of door wie met het legaat is belast; ook wie het recht of de plicht van een van hen overnam (lid 3 met art. 6:258 lid 3). -/
  doorPartij : Bool
  /-- De omstandigheden traden na het overlijden in. -/
  naOverlijden : Bool
  /-- De ander mag naar redelijkheid en billijkheid geen ongewijzigde instandhouding verwachten. -/
  ongewijzigdOnaanvaardbaar : Bool
  /-- Lid 3 met art. 6:258 lid 2: de omstandigheden komen voor rekening van wie zich erop beroept. De wet zegt "voor zover": is dat maar voor een deel zo, beoordeel dat deel dan apart. -/
  voorEigenRekening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:123 lid 1 en 3: kan de rechter ingrijpen? -/
@[artikel "4:123" 1, artikel "4:123" 3]
def Legaatwijziging.mogelijk (l : Legaatwijziging) : Bool := l.doorPartij && l.naOverlijden && l.ongewijzigdOnaanvaardbaar && !l.voorEigenRekening

/-- Wat de rechter aan een legaat of last verandert (art. 4:123 lid 2 en 3 en 4:134 lid 2 en 3). -/
@[artikel "4:123" 2, artikel "4:123" 3, artikel "4:134" 2, artikel "4:134" 3]
structure Erfrechtwijziging where
  /-- Vanaf wanneer zij volgens de uitspraak geldt; dat kan met terugwerkende kracht (art. 6:258 lid 1, tweede zin), of pas later. -/
  werktVanaf : Dag
  /-- Met voorwaarden en een termijn om er geheel van af te zien (art. 6:260 lid 1 en 2). -/
  uitspraak : Wijzigingsuitspraak
  /-- De bedoeling van de erflater is zoveel mogelijk in acht genomen (lid 2). -/
  naarBedoelingErflater : Bool
  deriving DecidableEq, Repr

/-- Art. 4:123 lid 2 en 4:134 lid 2: voldoet de uitspraak aan de opdracht om de bedoeling van de erflater zoveel mogelijk in acht te nemen? -/
@[artikel "4:123" 2, artikel "4:134" 2]
def Erfrechtwijziging.juist (e : Erfrechtwijziging) : Bool := e.naarBedoelingErflater

/-- Art. 4:123 lid 3 en 4:134 lid 3 met art. 6:258 lid 1 en 6:260: hoe de verbintenis er op dag `bekekenOp` voor staat, voor een prestatie van dag `prestatie`. De regels van een gewijzigd contract gelden; staat de wijziging vast, dan telt zij ook voor wat er vanaf `werktVanaf` moest gebeuren. Ziet een partij zelf van alles af, dan werkt dat vanaf haar eigen verklaring, zoals bij een contract (`Wijzigingsuitspraak.standVoor`): de terugwerkende kracht is die van de uitspraak. -/
@[artikel "4:123" 3, artikel "4:134" 3]
def Erfrechtwijziging.stand (e : Erfrechtwijziging) (prestatie bekekenOp : Dag) : Contractstand :=
  if e.uitspraak.uitstap.isNone && decide (prestatie < e.werktVanaf) then .ongewijzigd else { e.uitspraak with terugTot := some e.werktVanaf }.standVoor prestatie bekekenOp

/-- **De rechter kan een maandelijkse uitkering ook voor de afgelopen maanden verlagen**, en de legataris een maand geven om er liever helemaal van af te zien; tot dan verandert er niets. Ziet hij ervan af, dan houdt hij recht op de maanden van daarvoor. -/
theorem art4_123_terugwerkend : let e : Erfrechtwijziging := { werktVanaf := 100, uitspraak := { uitspraak := 200, uitstapTot := some 230 }, naarBedoelingErflater := true }
    e.stand 150 231 = .gewijzigd ∧ e.stand 150 230 = .ongewijzigd ∧ e.stand 99 231 = .ongewijzigd ∧ { e with uitspraak := { e.uitspraak with uitgestaptOp := some 220 } }.stand 150 231 = .ongewijzigd ∧ { e with uitspraak := { e.uitspraak with uitgestaptOp := some 220 } }.stand 220 231 = .geheelOntbonden ∧
    { e with werktVanaf := 300 }.stand 250 400 = .ongewijzigd ∧ { e with werktVanaf := 300 }.stand 300 400 = .gewijzigd ∧ { e with werktVanaf := 300, uitspraak := { e.uitspraak with uitgestaptOp := some 220 } }.stand 250 400 = .geheelOntbonden ∧
    { e with uitspraak := { uitspraak := 200, voorwaardeVervuld := some false } }.stand 150 300 = .ongewijzigd ∧ e.juist = true ∧ { e with naarBedoelingErflater := false }.juist = false := by decide

/-- **Was het probleem er al bij het overlijden, dan kan de rechter het legaat niet aanpassen.** Voor een testamentaire last is dat anders als hij door inkorting onuitvoerbaar werd (art. 4:134). -/
theorem art4_123_alBijOverlijden (o : Bool) : (Legaatwijziging.mk true false o false).mogelijk = false ∧ (Legaatwijziging.mk true true true false).mogelijk = true ∧ (Legaatwijziging.mk true true true true).mogelijk = false := by cases o <;> decide

/-- Wat er is gelegateerd, voor de vruchten (art. 4:124). -/
@[artikel "4:124"]
inductive Vruchtdragendlegaat where
  /-- Een bepaald goed der nalatenschap. -/
  | bepaaldGoed
  /-- Het vruchtgebruik van zo'n goed, van de hele nalatenschap of van een aandeel daarin. -/
  | vruchtgebruik
  /-- Iets anders, zoals een geldsom. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:124, eerste zin: heeft de legataris recht op vruchten die de erfgenamen op dag `geind` inden? Alleen wat zij inden nadat zijn vordering opeisbaar was. -/
@[artikel "4:124"]
def Vruchtdragendlegaat.rechtOpVruchten (l : Vruchtdragendlegaat) (erflaterAnders : Bool) (opeisbaar geind : Dag) : Bool := l != .ander && !erflaterAnders && decide (opeisbaar ≤ geind)

/-- Art. 4:124, tweede zin: kan hij die vruchten op dag `op` nog met succes vorderen? De rechtsvordering verjaart drie jaar na het innen (hier zonder stuiting); de rechter past verjaring niet uit zichzelf toe (art. 3:322 lid 1), maar hier is ervan uitgegaan dat de erfgenaam zich erop beroept. -/
@[artikel "4:124"]
def art4_124_vruchten (l : Vruchtdragendlegaat) (erflaterAnders : Bool) (opeisbaar geind op : Dag) : Bool := l.rechtOpVruchten erflaterAnders opeisbaar geind && decide (geind ≤ op) && decide (op ≤ jarenLater geind 3)

/-- **De huur van het vermaakte huis is voor de legataris vanaf de dag dat hij het kan opeisen**; de huur van daarvoor houden de erfgenamen. Een geldlegaat geeft geen recht op vruchten. -/
theorem art4_124_huur (o g : Dag) (h : g < o) (op : Dag) (l : Vruchtdragendlegaat) (a : Bool) : art4_124_vruchten l false o g op = false ∧ Vruchtdragendlegaat.ander.rechtOpVruchten a o g = false ∧ l.rechtOpVruchten true o g = false ∧
    art4_124_vruchten .vruchtgebruik false (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 2, 1⟩) (Datum.nr ⟨2029, 2, 1⟩) = true ∧ art4_124_vruchten .bepaaldGoed false (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) = true ∧
    art4_124_vruchten .bepaaldGoed false (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 2, 1⟩) (Datum.nr ⟨2029, 2, 2⟩) = false := by
  refine ⟨by simp [art4_124_vruchten, Vruchtdragendlegaat.rechtOpVruchten, Nat.not_le.2 h], by simp [Vruchtdragendlegaat.rechtOpVruchten], by simp [Vruchtdragendlegaat.rechtOpVruchten], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 4:125 lid 1: vanaf welke dag een geldlegaat opeisbaar is: zes maanden na het overlijden, tenzij het testament anders zegt. Leeskeuze: de dag nadat de zes maanden om zijn, zoals bij de legitieme (art. 4:81 lid 1, "niet [...] voordat zes maanden zijn verstreken"). -/
@[artikel "4:125" 1]
def art4_125_opeisbaar (overleden : Dag) (testament : Option Dag) : Dag := testament.getD (maandenLater overleden 6 + 1)

/-- Art. 4:125 lid 2: mag de erfgenaam die een goed tegen betaling kreeg, met betalen wachten tot de verdeling? -/
@[artikel "4:125" 2]
def art4_125_opschorten (belasteIsErfgenaam tegenVergoeding erflaterAnders alVerdeeld : Bool) : Bool := belasteIsErfgenaam && tegenVergoeding && !erflaterAnders && !alVerdeeld

/-- Art. 4:125 lid 3: is wie een geldlegaat te laat betaalt op dag `op` in verzuim? Niet door alleen het verstrijken van de termijn (art. 6:83 onder a); de andere gronden van art. 6:82 en 6:83 werken wel, zoals een ingebrekestelling of de mededeling dat hij niet zal betalen. -/
@[artikel "4:125" 3]
def art4_125_verzuim (gronden : List Verzuimgrond) (op : Dag) : Bool := (gronden.filter fun g => match g with | .termijn .. => false | _ => true).any fun g => g.vanaf.any (· ≤ op)

/-- **Bellen brengt de erfgenaam die een geldlegaat niet betaalt niet in verzuim, een brief wel**: de ingebrekestelling moet aan art. 6:82 voldoen. -/
theorem art4_125_bellen : let b : Bezorging := ⟨some 5, 5, false, none⟩
    art4_125_verzuim [.ingebrekestelling (.aanmaning .mondeling b 10 true)] 50 = false ∧ art4_125_verzuim [.ingebrekestelling (.aanmaning .schriftelijk b 10 true)] 11 = true ∧ art4_125_verzuim [.ingebrekestelling (.aanmaning .schriftelijk b 10 true)] 10 = false := by decide

/-- Art. 4:125 lid 4: uitstel door de rechtbank zoals bij art. 4:5, voor "legaten van een geldsom". -/
@[artikel "4:125" 4]
def art4_125_lid4_uitstel (geldsom : Bool) (u : Uitstelverzoek) (op : Dag) : Bool := geldsom && { u with grond := .boek4 }.uitstel op

/-- Art. 4:125 lid 4 met art. 4:5 lid 2: kan die beschikking later worden gewijzigd? -/
@[artikel "4:125" 4]
def art4_125_lid4_wijzigen (geldsom verzoekPartij toenVoorzien : Bool) : Bool := geldsom && art4_5_wijzigen verzoekPartij toenVoorzien

/-- Wint de erfgenaam een week na de beschikking de loterij, dan kan de legataris vragen het uitstel te schrappen; bij een legaat van een schilderij speelt dit niet. -/
theorem art4_125_loterij : art4_125_lid4_wijzigen true true false = true ∧ art4_125_lid4_wijzigen true true true = false ∧ art4_125_lid4_wijzigen false true false = false := by decide

/-- **Laat de termijn verstrijken en de erfgenaam is nog niet in verzuim, anders dan bij een gewone schuld**; schrijft hij "ik betaal niet", dan wel, ook zonder aanmaning. -/
theorem art4_125_ikBetaalNiet (d op : Dag) (h : d ≤ op) : art4_125_verzuim [.termijn d] op = false ∧ (Verzuimgrond.termijn d).vanaf = some (d + 1) ∧ art4_125_verzuim [.termijn d, .mededeling d] op = true ∧ art4_125_verzuim [] op = false := by
  simp [art4_125_verzuim, Verzuimgrond.vanaf, h]

/-- **Op een geldlegaat moet je een half jaar wachten.** Zijn er gewichtige redenen, dan kan de rechtbank nog langer uitstel geven. -/
theorem art4_125_wachten : art4_125_opeisbaar (Datum.nr ⟨2026, 1, 10⟩) none = Datum.nr ⟨2026, 7, 11⟩ ∧
    art4_125_opschorten true true false false = true ∧ art4_125_opschorten false true false false = false ∧
    art4_125_lid4_uitstel true { gewichtigeRedenen := true, rechterWijstToe := true, uitgesteldTot := 9 } 9 = true ∧ art4_125_lid4_uitstel true { gewichtigeRedenen := false, rechterWijstToe := true, uitgesteldTot := 9 } 9 = false ∧
    art4_125_lid4_uitstel false { gewichtigeRedenen := true, rechterWijstToe := true, uitgesteldTot := 9 } 9 = false := by decide +kernel

/-- Zonder wettelijke verdeling, vruchtgebruik of clausule in het testament wachten een geldlegaat en de legitieme even lang: zes maanden (art. 4:81 lid 1). -/
theorem art4_125_alsLegitieme (d op : Dag) : ({ begin' := d } : Legitiemeopeisbaarheid).opeisbaar op = decide (art4_125_opeisbaar d none ≤ op) := rfl

/-! ## Giften die als legaat gelden (art. 4:126–4:129) -/

/-- Een handeling die pas na de dood wordt uitgevoerd (art. 4:126 lid 1 en 2). -/
@[artikel "4:126" 1, artikel "4:126" 2]
inductive GiftBijDode where
  /-- Lid 1: een schenking of andere gift die pas na het overlijden wordt uitgevoerd. -/
  | gift
  /-- Lid 2 onder a: een beding dat een goed onder een opschortende voorwaarde of tijdsbepaling op een ander overgaat, zoals een verblijvings- of overnemingsbeding. `redelijkeTegenprestatie`: er staat een andere redelijke prestatie tegenover; `wederkerig`: het beding geldt over en weer, wat niet als tegenprestatie telt;
  `doorDoodEigenaar`: het wordt nu toegepast omdat degene van wie het goed is, overleed, en niet bijvoorbeeld omdat zij uit elkaar gingen. -/
  | verblijvingsbeding (redelijkeTegenprestatie wederkerig : Bool) (doorDoodEigenaar : Bool := true)
  /-- Lid 2 onder b: begunstiging bij een sommenverzekering, voor zover de uitkering een gift is; is dat maar een deel, neem dan dat deel. `doorDoodVerzekeringnemer`: de uitkering werd verschuldigd door het overlijden van de verzekeringnemer. -/
  | verzekering (isGift : Bool) (doorDoodVerzekeringnemer : Bool := true)
  /-- Lid 2 onder c: omzetting van een natuurlijke verbintenis, na te komen na de dood. -/
  | omzetting
  deriving DecidableEq, Repr

/-- Art. 4:126: geldt zij als legaat voor inkorting en vermindering? `alUitgevoerd`: al tijdens het leven uitgevoerd of nagekomen. -/
@[artikel "4:126" 1, artikel "4:126" 2]
def GiftBijDode.alsLegaat (g : GiftBijDode) (alUitgevoerd : Bool) : Bool := match g with
  | .gift | .omzetting => !alUitgevoerd
  | .verblijvingsbeding t _wederkerig dood => !t && dood
  | .verzekering b dood => b && dood

/-- Art. 4:126 lid 1 en 2: voor welk bedrag zij als legaat geldt, ten laste van de gezamenlijke erfgenamen: "voor zover" zij niet al bij leven is uitgevoerd. -/
@[artikel "4:126" 1, artikel "4:126" 2]
def GiftBijDode.bedragAlsLegaat (g : GiftBijDode) (waarde bijLevenUitgevoerd : Nat) : Nat := if !g.alsLegaat false then 0 else match g with
  | .gift | .omzetting => waarde - bijLevenUitgevoerd
  | _ => waarde

/-- **"Wie het langst leeft krijgt het huis" geldt als legaat, ook als het over en weer is afgesproken**; een schenking die al is uitgevoerd niet, en een half uitgevoerde voor de rest. Gaan zij uit elkaar en neemt de een het huis daarom over, dan speelt dit niet. -/
theorem art4_126_verblijving (u w : Bool) (n : Nat) : (GiftBijDode.verblijvingsbeding false w).alsLegaat u = true ∧ (GiftBijDode.verblijvingsbeding true w).alsLegaat u = false ∧ (GiftBijDode.verblijvingsbeding false w false).alsLegaat u = false ∧
    GiftBijDode.gift.alsLegaat true = false ∧ GiftBijDode.gift.bedragAlsLegaat 100 40 = 60 ∧ GiftBijDode.omzetting.bedragAlsLegaat 100 100 = 0 ∧ (GiftBijDode.verzekering true).bedragAlsLegaat n 0 = n ∧
    (GiftBijDode.verzekering true false).bedragAlsLegaat n 0 = 0 := by
  cases u <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:126 lid 1: op welke plek zo'n gift in de vermindering staat: als laatste. Kon zij tot het overlijden worden herroepen, of is bij de gift anders bepaald, dan geldt art. 4:120 lid 3 zelf: een gift uit een natuurlijke verbintenis (`natuurlijk`) na de gewone legaten, een andere ertussen. `waarde`: volgens
art. 4:126 lid 3 (`art4_126_lid3_waarde`). -/
@[artikel "4:126" 1]
def Legatenlast.metGift (l : Legatenlast) (waarde : Nat) (herroepbaar andersBepaald : Bool) (natuurlijk : Bool := false) : Legatenlast :=
  if !herroepbaar && !andersBepaald then { l with giften := waarde :: l.giften }
  else if natuurlijk then { l with natuurlijk := waarde :: l.natuurlijk, volgensTestament := l.volgensTestament.map (vooraan waarde) }
  else { l with gewoon := waarde :: l.gewoon, volgensTestament := l.volgensTestament.map (achteraan waarde) }

/-- **Een onherroepelijke schenking op papier gaat voor alle legaten, een herroepbare deelt gewoon mee**, tenzij de erflater er moreel toe verplicht was. -/
theorem art4_126_herroepbaar : (({ gewoon := [40] } : Legatenlast).metGift 40 false false).uitgekeerd 40 = [[40], [], [0]] ∧ (({ gewoon := [40] } : Legatenlast).metGift 40 true false).uitgekeerd 40 = [[], [], [20, 20]] ∧
    (({ volgensTestament := some [[30], [60]] } : Legatenlast).metGift 60 true false).uitgekeerd 90 = [[], [30], [30, 30]] ∧ (({ volgensTestament := some [[30], [60]] } : Legatenlast).metGift 30 true false true).uitgekeerd 60 = [[], [30, 30], [0]] ∧
    (({ gewoon := [40] } : Legatenlast).metGift 40 true false true).uitgekeerd 40 = [[], [40], [0]] ∧ (({ gewoon := [40] } : Legatenlast).metGift 40 false true).uitgekeerd 40 = [[], [], [20, 20]] := by decide

/-- Art. 4:127: wat een begunstigde van een sommenverzekering of derdenbeding terugbetaalt bij inkorting of vermindering, en aan wie. Voor zover dat onredelijk is niet, en alleen als op dag `op` is ingekort of verminderd, uiterlijk drie jaar nadat hij de prestatie ontving; betalen kan later. -/
@[artikel "4:127"]
def art4_127_vergoeding (ingekort onredelijk : Nat) (ontvangen op : Dag) (verdeeldNaar13 : Bool) : Option (Legitiemeschuldenaar × Nat) :=
  if op ≤ jarenLater ontvangen 3 then some (inkortingDoor verdeeldNaar13, art4_90_vergoeden ingekort onredelijk) else none

/-- **De verzekeraar betaalt gewoon uit; daarna kan de begunstigde nog drie jaar worden aangesproken.** Bij een wettelijke verdeling betaalt hij terug aan de weduwe, anders aan de erfgenamen. -/
theorem art4_127_drieJaar : art4_127_vergoeding 50000 0 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2029, 3, 1⟩) true = some (.echtgenoot, 50000) ∧
    art4_127_vergoeding 50000 20000 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2027, 3, 1⟩) false = some (.gezamenlijkeErfgenamen, 30000) ∧
    art4_127_vergoeding 50000 0 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2029, 3, 2⟩) true = none := by decide +kernel

/-- Art. 4:128, derde zin: voor welk bedrag een benoemde vereffenaar of een onbetaalde schuldeiser bij de bevoordeelde kan terughalen, zoals bij een legataris (art. 4:216 en 4:220 lid 3). Alleen wat onder art. 4:126 valt; bij een verzekering voor zover dat niet onredelijk is; een verblijvingsbeding
(lid 2 onder a) noemt de wet niet. -/
@[artikel "4:128"]
def GiftBijDode.terugTeHalen (g : GiftBijDode) (waarde bijLevenUitgevoerd onredelijk : Nat) : Nat := match g with
  | .gift | .omzetting => g.bedragAlsLegaat waarde bijLevenUitgevoerd
  | .verzekering .. => g.bedragAlsLegaat waarde bijLevenUitgevoerd - onredelijk
  | .verblijvingsbeding .. => 0

/-- **Schuldeisers kunnen de begunstigde van een polis aanspreken, maar niet wie het huis door een verblijvingsbeding kreeg.** Voor inkorting door legitimarissen gelden zij wel allebei als legataris, en allebei moeten zij meewerken aan het verzorgingsvruchtgebruik van de weduwe (art. 4:128, eerste zin). -/
theorem art4_128_verblijving (n u r : Nat) (w : Bool) : (GiftBijDode.verblijvingsbeding false w).terugTeHalen n u r = 0 ∧ (GiftBijDode.verblijvingsbeding false w).alsLegaat false = true ∧ (GiftBijDode.verzekering true).alsLegaat false = true ∧
    (GiftBijDode.verzekering true).terugTeHalen 100 0 30 = 70 ∧ (GiftBijDode.verzekering false).terugTeHalen n u r = 0 ∧ GiftBijDode.gift.terugTeHalen 100 100 0 = 0 ∧ Medewerkingsplichtige.giftbevoordeelde.gebonden = true := by
  refine ⟨rfl, rfl, rfl, by decide, by simp [GiftBijDode.terugTeHalen, GiftBijDode.bedragAlsLegaat, GiftBijDode.alsLegaat], by decide, by decide⟩

/-- Art. 4:126 lid 3: ook hier geldt de waardering van art. 4:66 en telt een gift aan de echtgenoot niet mee voor zover zij hem niet verrijkte (art. 4:68). Art. 4:69 wordt niet genoemd: ook een gebruikelijke gift telt hier voor de volle waarde. -/
@[artikel "4:126" 3]
def art4_126_lid3_waarde (g : Gift) : Nat := g.vorm.waarde - g.zonderVerrijking

/-- Een nog niet betaalde schenking telt niet verder dan de nalatenschap reikt. -/
theorem art4_126_lid3_toereikend (w u : Nat) (d : Dag) (k : Giftkarakter) : art4_126_lid3_waarde { vorm := .nietVerricht w u, prestatie := d } ≤ u ∧ art4_126_lid3_waarde { vorm := .gewoon w, prestatie := d, zonderVerrijking := w } = 0 ∧
    art4_126_lid3_waarde { vorm := .gewoon w, prestatie := d, karakter := k } = w :=
  ⟨Nat.min_le_right .., Nat.sub_self w, rfl⟩

/-- Art. 4:129: kan de opeisbaarheid van de legitieme ook worden uitgesteld bij wie door zo'n handeling is bevoordeeld? Ja, met dezelfde voorwaarde als art. 4:82: de vriendin die het huis door een verblijvingsbeding krijgt, is zo te beschermen. -/
@[artikel "4:129"]
def art4_129_uitstel (g : GiftBijDode) (alUitgevoerd : Bool) (bevoordeelde : Uitstelgerechtigde) (bijUitersteWil : Bool) : Bool := bijUitersteWil && g.alsLegaat alUitgevoerd && bevoordeelde.uitstelMogelijk

/-- **Ook hier is een notarieel samenlevingscontract nodig**, en de voorwaarde moet in het testament staan; in de polis of het samenlevingscontract zelf werkt zij niet. -/
theorem art4_129_vriendin (w : Bool) : art4_129_uitstel (.verblijvingsbeding false w) false (.levensgezel true true) true = true ∧ art4_129_uitstel (.verblijvingsbeding false w) false (.levensgezel true false) true = false ∧
    art4_129_uitstel (.verzekering true) false .echtgenoot false = false := by cases w <;> decide

/-- **Regelt het testament wie een legaat overneemt, of verzet de aard van de prestatie zich ertegen, dan gaat het niet vanzelf over.** -/
theorem art4_118_andersGeregeld (w : WeggevallenBelaste) (b : Bool) : w.opvolger true b = none ∧ w.opvolger b true = none := by cases w <;> cases b <;> decide

/-- Een nicht die niets met het legaat te maken heeft, hoeft niemand te berichten; een executeur die treuzelt met het bericht, schiet tekort. -/
theorem art4_119_treuzelen (a : Bool) (g : Option (Kennisgeving × Bool)) : Legaatbetrokkene.ander.voldaan a g = true ∧ Legaatbetrokkene.executeur.voldaan true (some (.aanLegataris, false)) = false ∧ Legaatbetrokkene.executeur.voldaan true (some (.aanLegataris, true)) = true ∧
    Legaatbetrokkene.executeur.voldaan false (some (.aanKantonrechter, false)) = true ∧ Legaatbetrokkene.executeur.voldaan false (some (.aanLegataris, true)) = true ∧ Legaatbetrokkene.executeur.voldaan true (some (.aanKantonrechter, true)) = false := by cases a <;> cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kiest de legataris de waarde na aftrek, dan krijgt hij het goed niet meer. -/
theorem art4_122_nietMeer (w v : Nat) : (Verminderkeuze.niets.gevolg w v).1 = false := rfl

/-- Op de dag dat de wijziging ingaat, geldt zij al. -/
theorem art4_123_eersteDag : let e : Erfrechtwijziging := { werktVanaf := 100, uitspraak := { uitspraak := 200, uitstapTot := some 230 }, naarBedoelingErflater := true }
    e.stand 100 300 = e.uitspraak.stand 300 ∧ e.stand 100 300 ≠ .ongewijzigd ∧ e.stand 99 300 = .ongewijzigd := by decide

end Wetgeving.BurgerlijkWetboek
