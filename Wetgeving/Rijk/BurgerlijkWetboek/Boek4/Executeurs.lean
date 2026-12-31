import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Begunstigden

/-!
# Burgerlijk Wetboek Boek 4, titel 5, afdeling 6: executeurs (art. 4:142–4:152)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

De executeur beheert de nalatenschap en betaalt de schulden. Hij verdeelt niet. `Beheerbeletsel` en `Beheerderseinde` gelden ook voor
de bewindvoerder (art. 4:157 en 4:164) en de vereffenaar (art. 4:206).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Benoemen en aanvaarden (art. 4:142 en 4:143) -/

/-- Wie een executeur aanwijst (art. 4:142 lid 1). -/
@[artikel "4:142" 1]
inductive Executeursbenoeming where
  | doorErflater
  /-- Door een andere executeur, als toegevoegde of opvolger. -/
  | doorExecuteur (erflaterGafBevoegdheid : Bool)
  /-- Door de kantonrechter, als vervanger van een benoemde die kwam te ontbreken, op verzoek van een belanghebbende. -/
  | doorKantonrechter (erflaterBepaaldeHet benoemdeOntbreekt verzoekBelanghebbende : Bool)
  /-- Door de erfgenamen samen. -/
  | doorErfgenamen
  deriving DecidableEq, Repr

/-- Art. 4:142 lid 1: is de benoeming mogelijk? Zij komt altijd terug op de uiterste wil. -/
@[artikel "4:142" 1]
def Executeursbenoeming.mogelijk : Executeursbenoeming → Bool
  | .doorErflater => true
  | .doorExecuteur b => b
  | .doorKantonrechter b o v => b && o && v
  | .doorErfgenamen => false

/-- **Zonder testament geen executeur**: de erfgenamen kunnen er geen benoemen en de kantonrechter alleen als het testament dat zegt. -/
theorem art4_142_zonderTestament (o v : Bool) : Executeursbenoeming.doorErfgenamen.mogelijk = false ∧ (Executeursbenoeming.doorKantonrechter false o v).mogelijk = false ∧ (Executeursbenoeming.doorKantonrechter true true true).mogelijk = true ∧
    (Executeursbenoeming.doorKantonrechter true o false).mogelijk = false ∧ (Executeursbenoeming.doorKantonrechter true false v).mogelijk = false ∧ (Executeursbenoeming.doorExecuteur false).mogelijk = false := by cases o <;> cases v <;> decide

/-- Waarom iemand geen beheerder van een nalatenschap of bewind kan worden of blijven. -/
@[artikel "4:143" 2, artikel "4:157" 2, artikel "4:149" 1, artikel "4:164" 1, artikel "4:206" 5]
inductive Beheerbeletsel where
  | handelingsonbekwaam
  /-- Eén of meer goederen onder bewind van Boek 1, titel 19. -/
  | beschermingsbewind
  | failliet
  | schuldsanering
  /-- Een persoon van art. 4:59: hulpverlener, geestelijk verzorger of zorginstelling. -/
  | zorgverlener
  deriving DecidableEq, Repr

/-- De drie beheerders van titel 5 en 6. -/
@[artikel "4:143" 2, artikel "4:157" 2, artikel "4:206" 5]
inductive Nalatenschapsbeheerder where
  | executeur | bewindvoerder | vereffenaar
  deriving DecidableEq, Repr

/-- Art. 4:143 lid 2 en 4:157 lid 2: wie niet kan worden benoemd. Voor een vereffenaar noemt de wet geen beletsel vooraf; zijn taak eindigt wel door dezelfde feiten (art. 4:206 lid 5). -/
@[artikel "4:143" 2, artikel "4:157" 2]
def Beheerbeletsel.verhindertBenoeming (w : Nalatenschapsbeheerder) (b : Beheerbeletsel) : Bool := match w with
  | .executeur => b != .zorgverlener
  | .bewindvoerder => true
  | .vereffenaar => false

/-- **De huisarts kan geen bewindvoerder worden, maar wel executeur**: art. 4:157 noemt de personen van art. 4:59, art. 4:143 niet. -/
theorem art4_143_huisarts : Beheerbeletsel.zorgverlener.verhindertBenoeming .executeur = false ∧ Beheerbeletsel.zorgverlener.verhindertBenoeming .bewindvoerder = true ∧ Beheerbeletsel.failliet.verhindertBenoeming .executeur = true := by decide

/-- Art. 4:143 lid 1: wordt iemand executeur? Door aanvaarding "van zijn benoeming" na het overlijden, en als de kantonrechter een termijn stelde, voordat die is verstreken. `aanvaard`: `none` als hij niet aanvaardt. -/
@[artikel "4:143" 1, artikel "4:143" 2]
def art4_143_wordtExecuteur (benoeming : Executeursbenoeming) (overleden : Dag) (aanvaard : Option Dag) (termijnTot : Option Dag) (beletsels : List Beheerbeletsel) : Bool :=
  benoeming.mogelijk && aanvaard.any (fun a => decide (overleden ≤ a) && termijnTot.all (a ≤ ·)) && beletsels.all (!·.verhindertBenoeming .executeur)

/-- **Wie bij leven beloofde executeur te worden, is dat nog niet en kan altijd weigeren.** Wie alleen door de erfgenamen is gevraagd, wordt het ook met een ja niet. -/
theorem art4_143_belofte (o a : Dag) (h : a < o) (t : Option Dag) (b : List Beheerbeletsel) (e : Executeursbenoeming) : art4_143_wordtExecuteur e o (some a) t b = false ∧ art4_143_wordtExecuteur e o none t b = false ∧
    art4_143_wordtExecuteur .doorErfgenamen o (some o) none [] = false ∧ art4_143_wordtExecuteur .doorErflater 10 (some 12) (some 11) [] = false ∧ art4_143_wordtExecuteur .doorErflater 10 (some 11) (some 11) [] = true ∧
    art4_143_wordtExecuteur .doorErflater 10 (some 11) none [.failliet] = false := by
  refine ⟨by simp [art4_143_wordtExecuteur, Nat.not_le.2 h], by simp [art4_143_wordtExecuteur], by simp [art4_143_wordtExecuteur, Executeursbenoeming.mogelijk], by decide, by decide, by decide⟩

/-- Hoe een verschil van mening tussen beheerders wordt beslist (art. 4:142 lid 3 en 4:158 lid 2). -/
@[artikel "4:142" 3, artikel "4:158" 2]
inductive Onenigheid where
  | geen
  /-- De kantonrechter beslist op verzoek van een van hen; `none`: nog niet gevraagd of beslist. -/
  | kantonrechter (staatToe : Option Bool)
  /-- Alleen bij een bewind: de uiterste wil geeft een andere regeling, met deze uitkomst (art. 4:158 lid 2). -/
  | volgensUitersteWil (staatToe : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:142 lid 2 en 3, 4:158 lid 1 en 2 en 4:206 lid 2: mag een van meer beheerders deze handeling alleen verrichten? Ieder alleen, tenzij anders bepaald; zijn zij het oneens, dan volgens de beslissing daarover. Bij executeurs kan alleen de erflater voorschrijven dat zij samen handelen, bij een
bewind ook de kantonrechter, en bij benoemde vereffenaars alleen de rechter. Voor vereffenaars die het oneens zijn, kent de wet geen aparte regel: ieder blijft alleen bevoegd. Leeskeuze: zijn executeurs of bewindvoerders het oneens, dan wachten zij de kantonrechter af, ook als die nog niet is gevraagd. -/
@[artikel "4:142" 2, artikel "4:142" 3, artikel "4:158" 1, artikel "4:158" 2, artikel "4:206" 2]
def meerBeheerders (w : Nalatenschapsbeheerder) (samenVolgensWil samenVolgensRechter : Bool) (o : Onenigheid) : Bool :=
  if w == .vereffenaar then !samenVolgensRechter else match o with
  | .geen => !samenVolgensWil && !(samenVolgensRechter && w != .executeur)
  | .kantonrechter k => k.getD false
  | .volgensUitersteWil u => if w == .bewindvoerder then u else false

/-- **Van twee executeurs kan ieder alleen de rekeningen betalen**, tot zij het oneens zijn; dan beslist de kantonrechter. Bij een bewind mag het testament zeggen dat de oudste beslist. -/
theorem art4_142_twee (w : Nalatenschapsbeheerder) (hw : w ≠ .vereffenaar) (r : Bool) : meerBeheerders w false false .geen = true ∧ meerBeheerders w false false (.kantonrechter none) = false ∧ meerBeheerders w false r (.kantonrechter (some true)) = true ∧ meerBeheerders w true r .geen = false ∧
    meerBeheerders .bewindvoerder false false (.volgensUitersteWil true) = true ∧ meerBeheerders .executeur false false (.volgensUitersteWil true) = false ∧ meerBeheerders .executeur false true .geen = true ∧ meerBeheerders .bewindvoerder false true .geen = false := by
  cases w <;> cases r <;> simp_all <;> decide

/-- **Twee vereffenaars die het oneens zijn, blijven allebei bevoegd**, tenzij de rechter bepaalde dat zij samen moeten tekenen. -/
theorem art4_206_twee (o : Onenigheid) (w : Bool) : meerBeheerders .vereffenaar w false o = true ∧ meerBeheerders .vereffenaar w true o = false := ⟨rfl, rfl⟩

/-- Art. 4:142 lid 3, tweede zin, en 4:158 lid 3: kan de kantonrechter de werkzaamheden verdelen? Bij executeurs als zij hem een verschil van mening voorleggen; bij bewindvoerders op verzoek en om een gewichtige reden. -/
@[artikel "4:142" 3, artikel "4:158" 3]
def kanWerkVerdelen (w : Nalatenschapsbeheerder) (verzocht verschilVanMening gewichtigeReden : Bool) : Bool := verzocht && match w with
  | .executeur => verschilVanMening
  | .bewindvoerder => gewichtigeReden
  | .vereffenaar => false

/-- Kibbelen twee executeurs, dan kan de rechter de een het huis en de ander de belastingen geven; uit zichzelf doet hij dat niet. -/
theorem art4_142_verdelen (o g : Bool) (w : Nalatenschapsbeheerder) : kanWerkVerdelen .executeur true true g = true ∧ kanWerkVerdelen .executeur true false g = false ∧ kanWerkVerdelen .bewindvoerder true o true = true ∧ kanWerkVerdelen .bewindvoerder true o false = false ∧
    kanWerkVerdelen w false o g = false := by cases w <;> cases o <;> cases g <;> decide

/-- Bij vereffenaars kan de kantonrechter het werk niet verdelen, ook niet als zij ruziën; art. 4:206 lid 2 kent alleen de regel dat ieder alleen of dat zij samen handelen. -/
theorem art4_206_nietVerdelen (z v g : Bool) : kanWerkVerdelen .vereffenaar z v g = false := by cases z <;> rfl

/-! ## Taak, loon en bevoegdheid (art. 4:144–4:148) -/

/-- Wat een executeur wil doen. -/
@[artikel "4:144" 1, artikel "4:145" 2, artikel "4:146" 1, artikel "4:147" 1]
inductive Executeurshandeling where
  /-- Art. 4:144 lid 1. -/
  | beheren
  /-- Een schuld van de nalatenschap; `tijdensBeheer`: zij behoort tijdens zijn beheer uit de goederen te worden voldaan. -/
  | schuldenVoldoen (tijdensBeheer : Bool)
  /-- Een testamentaire last die hem is opgelegd, zoals het regelen van de uitvaart. -/
  | opgelegdeLast
  /-- Art. 4:145 lid 2: de erfgenamen vertegenwoordigen, ook voor de rechter; `bijZijnTaak`: bij de vervulling van zijn taak. -/
  | erfgenamenVertegenwoordigen (bijZijnTaak : Bool)
  /-- Art. 4:146 lid 1. -/
  | boedelnotarisAanwijzen
  /-- Art. 4:147 lid 1: een goed verkopen, omdat dat nodig is voor schulden of voor lasten. -/
  | teGeldeMaken (nodigVoorSchulden : Bool) (nodigVoorLasten : Bool := false)
  /-- De nalatenschap verdelen. -/
  | verdelen
  deriving DecidableEq, Repr

/-- De taak zoals de erflater haar gaf (art. 4:144 lid 1). Zwijgt hij, dan hoort beide erbij. -/
@[artikel "4:144" 1, artikel "4:145" 2]
structure Executeurstaak where
  beheer : Bool := true
  schulden : Bool := true
  /-- Zijn beheer is geëindigd (art. 4:150). -/
  beheerGeeindigd : Bool := false
  /-- Zijn hele taak is geëindigd (art. 4:149 lid 1), bijvoorbeeld door ontslag. -/
  taakGeeindigd : Bool := false
  deriving DecidableEq, Repr

/-- Heeft hij nu het beheer? -/
@[artikel "4:144" 1, artikel "4:145" 2]
def Executeurstaak.beheert (t : Executeurstaak) : Bool := t.beheer && !t.beheerGeeindigd && !t.taakGeeindigd

/-- Art. 4:144–4:147: is de executeur bevoegd? Een opgelegde last staat los van het beheer ("Onverminderd de testamentaire lasten"), maar niet van zijn taak. Verkopen mag hij alleen voor schulden die hij zelf moet voldoen ("tot zijn taak behorende") en voor lasten. -/
@[artikel "4:144" 1, artikel "4:145" 2, artikel "4:146" 1, artikel "4:147" 1]
def Executeurshandeling.bevoegd (t : Executeurstaak) : Executeurshandeling → Bool
  | .beheren | .boedelnotarisAanwijzen => t.beheert
  | .schuldenVoldoen tijdens => t.beheert && t.schulden && tijdens
  | .erfgenamenVertegenwoordigen taak => t.beheert && taak
  | .teGeldeMaken schulden lasten => t.beheert && ((schulden && t.schulden) || lasten)
  | .opgelegdeLast => !t.taakGeeindigd
  | .verdelen => false

/-- **De executeur mag het huis verkopen als dat voor de schulden nodig is, maar niet beslissen wie wat krijgt.** -/
theorem art4_144_nietVerdelen (t : Executeurstaak) : Executeurshandeling.verdelen.bevoegd t = false ∧ (Executeurshandeling.teGeldeMaken true).bevoegd {} = true ∧ (Executeurshandeling.teGeldeMaken false).bevoegd t = false :=
  ⟨rfl, rfl, by simp [Executeurshandeling.bevoegd]⟩

/-- **Een executeur die alleen de uitvaart mag regelen, blijft van de bankrekening af**, en een executeur die wel beheert maar volgens het testament geen schulden betaalt, laat die liggen. Na het einde van zijn beheer vertegenwoordigt hij niemand meer. -/
theorem art4_144_beperkt (b : Bool) : let uitvaart : Executeurstaak := { beheer := false }; let klaar : Executeurstaak := { beheerGeeindigd := true }
    Executeurshandeling.opgelegdeLast.bevoegd uitvaart = true ∧ Executeurshandeling.beheren.bevoegd uitvaart = false ∧ (Executeurshandeling.schuldenVoldoen true).bevoegd { schulden := false } = false ∧ (Executeurshandeling.schuldenVoldoen true).bevoegd {} = true ∧
    (Executeurshandeling.schuldenVoldoen false).bevoegd {} = false ∧ (Executeurshandeling.erfgenamenVertegenwoordigen b).bevoegd klaar = false ∧ (Executeurshandeling.erfgenamenVertegenwoordigen true).bevoegd {} = true ∧ (Executeurshandeling.erfgenamenVertegenwoordigen false).bevoegd {} = false ∧
    Executeurshandeling.boedelnotarisAanwijzen.bevoegd {} = true := by cases b <;> decide

/-- Een percent van een bedrag. -/
def eenPercent (bedrag : Nat) : Nat := bedrag / 100

/-- Wie de kantonrechter om een andere beloning vraagt (art. 4:159 lid 3, ook via art. 4:144 lid 3). -/
@[artikel "4:144" 3, artikel "4:159" 3]
inductive Beloningsverzoeker where
  | ambtshalve
  /-- De bewindvoerder of executeur zelf. -/
  | beheerder
  /-- De rechthebbende; bij een executeur een erfgenaam. -/
  | rechthebbende
  /-- Iemand in wiens belang het bewind is ingesteld. -/
  | inWiensBelang
  | ander
  deriving DecidableEq, Repr

/-- Een andere beloning die de kantonrechter vaststelt (art. 4:159 lid 3). -/
@[artikel "4:144" 3, artikel "4:159" 3]
structure Beloningsbeslissing where
  bedrag : Nat
  onvoorzieneOmstandigheden : Bool := true
  verzoeker : Beloningsverzoeker := .beheerder
  /-- Voor bepaalde tijd: de laatste dag; `none`: voor onbepaalde tijd. -/
  geldtTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:159 lid 3: geldt zij op deze dag? Alleen op grond van onvoorziene omstandigheden, ambtshalve of op verzoek van een van de genoemden. -/
@[artikel "4:144" 3, artikel "4:159" 3]
def Beloningsbeslissing.geldt (b : Beloningsbeslissing) (op : Dag) : Bool := b.onvoorzieneOmstandigheden && b.verzoeker != .ander && b.geldtTot.all (op ≤ ·)

/-- Het loon volgens wet, uiterste wil en kantonrechter, voor executeurs en bewindvoerders samen. -/
@[artikel "4:144" 2, artikel "4:144" 3, artikel "4:159" 1, artikel "4:159" 3]
def beheerdersloon (vermogen : Nat) (uitersteWil : Option Nat) (kantonrechter : Option Beloningsbeslissing) (op : Dag) : Nat :=
  ((kantonrechter.filter (·.geldt op)).map (·.bedrag)).getD (uitersteWil.getD (eenPercent vermogen))

/-- Art. 4:144 lid 2 en 3: het loon van alle executeurs samen: eenmalig een procent van het vermogen op de sterfdag, tenzij de uiterste wil anders zegt of de kantonrechter het bij onvoorziene omstandigheden anders regelt. -/
@[artikel "4:144" 2, artikel "4:144" 3, artikel "4:159" 3]
def executeursloon (vermogenOpSterfdag : Nat) (uitersteWil : Option Nat) (kantonrechter : Option Beloningsbeslissing) (op : Dag := 0) : Nat := beheerdersloon vermogenOpSterfdag uitersteWil kantonrechter op

/-- Hoe meer beheerders hun loon verdelen (art. 4:159 lid 2 en 4:142 lid 3). -/
@[artikel "4:144" 3, artikel "4:159" 2, artikel "4:142" 3]
structure Loonverdeling where
  aantal : Nat
  /-- De uiterste wil regelt de verdeling; dan geldt art. 4:159 lid 2 niet. -/
  uitersteWil : Option (List Nat) := none
  /-- De kantonrechter bepaalt een andere verdeling. -/
  kantonrechter : Option (List Nat) := none
  /-- De kantonrechter mag van de uiterste wil afwijken: bij onvoorziene omstandigheden (art. 4:159 lid 3), of omdat executeurs van mening verschillen (art. 4:142 lid 3, tweede zin). -/
  kantonrechterGaatVoorWil : Bool := false
  /-- Zij komen "tezamen", dus allemaal, een andere verdeling overeen: de verhouding en wie instemden. -/
  afspraak : Option (List Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 4:159 lid 2, ook voor executeurs (art. 4:144 lid 3): wat elk van het loon krijgt. Bevat de uiterste wil een regeling, dan die, tenzij de kantonrechter daarvan mag afwijken; anders gelijk, tenzij de kantonrechter anders bepaalt of zij het samen anders afspreken. Leeskeuze: de kantonrechter gaat voor de afspraak. De lijsten zijn verhoudingen. -/
@[artikel "4:144" 3, artikel "4:159" 2, artikel "4:142" 3]
def Loonverdeling.verdeel (v : Loonverdeling) (loon : Nat) : List Nat :=
  let afspraak := (v.afspraak.filter fun a => a.2 == v.aantal).map (·.1)
  evenredig loon (((if v.kantonrechterGaatVoorWil then v.kantonrechter else none).or (v.uitersteWil.or (v.kantonrechter.or afspraak))).getD (List.replicate v.aantal 1))

/-- **Bij een vermogen van € 400.000 krijgen twee executeurs samen € 4.000, ieder € 2.000**, eenmalig. De kantonrechter kan daar alleen om iets onvoorziens van afwijken, en voor een bepaalde tijd. -/
theorem art4_144_loon : executeursloon 400000 none none = 4000 ∧ ({ aantal := 2 } : Loonverdeling).verdeel (executeursloon 400000 none none) = [2000, 2000] ∧ executeursloon 400000 (some 0) none = 0 ∧ executeursloon 400000 (some 0) (some { bedrag := 1500 }) = 1500 ∧
    executeursloon 400000 none (some { bedrag := 9000, onvoorzieneOmstandigheden := false }) = 4000 ∧ executeursloon 400000 none (some { bedrag := 9000, verzoeker := .ander }) = 4000 ∧
    executeursloon 400000 none (some { bedrag := 9000, geldtTot := some 50 }) 50 = 9000 ∧ executeursloon 400000 none (some { bedrag := 9000, geldtTot := some 50 }) 51 = 4000 := by decide

/-- **Twee bewindvoerders mogen € 1.000 ook als 700 en 300 verdelen, maar alleen als zij het allebei willen**, of als de kantonrechter het zo bepaalt. Verdeelt het testament zelf, dan geldt dat. -/
theorem art4_159_verdeling (l : List Nat) (k : Option (List Nat)) (a : Option (List Nat × Nat)) : ({ aantal := 2, afspraak := some ([7, 3], 2) } : Loonverdeling).verdeel 1000 = [700, 300] ∧ ({ aantal := 3, afspraak := some ([7, 3, 0], 2) } : Loonverdeling).verdeel 900 = [300, 300, 300] ∧
    ({ aantal := 2, kantonrechter := some [7, 3] } : Loonverdeling).verdeel 1000 = [700, 300] ∧ ({ aantal := 2, uitersteWil := some l, kantonrechter := k, afspraak := a } : Loonverdeling).verdeel 1000 = evenredig 1000 l ∧
    ({ aantal := 2, uitersteWil := some [1, 1], kantonrechter := some [7, 3], kantonrechterGaatVoorWil := true } : Loonverdeling).verdeel 1000 = [700, 300] ∧ ({ aantal := 2, uitersteWil := some [1, 1], kantonrechterGaatVoorWil := true } : Loonverdeling).verdeel 1000 = [500, 500] :=
  ⟨by decide, by decide, by decide, rfl, by decide, by decide⟩

/-- De stand rond een executeur als een erfgenaam over een goed wil beschikken (art. 4:145 lid 1 en 4:152). -/
@[artikel "4:145" 1]
structure Beheerblokkade where
  /-- Er is een executeur benoemd met de taak dit goed te beheren. -/
  executeurVoorDitGoed : Bool := true
  /-- Hij heeft de benoeming afgewezen. Dat hij nog niet heeft aanvaard, is niet genoeg. -/
  benoemingAfgewezen : Bool := false
  beheerGeeindigd : Bool := false
  medewerkingExecuteur : Bool := false
  machtigingKantonrechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:145 lid 1: kan een erfgenaam over dit goed van de nalatenschap of zijn aandeel daarin beschikken? Zolang de executeur beheert, alleen met diens medewerking of een machtiging van de kantonrechter. Dat geldt ook al vóór de aanvaarding, tenzij de executeur de benoeming afwijst. -/
@[artikel "4:145" 1]
def Beheerblokkade.erfgenaamBeschikt (b : Beheerblokkade) : Bool :=
  !b.executeurVoorDitGoed || b.benoemingAfgewezen || b.beheerGeeindigd || b.medewerkingExecuteur || b.machtigingKantonrechter

/-- **Een erfgenaam kan de auto niet snel verkopen voordat de executeur begint**: de blokkade werkt vanaf de benoeming in het testament. Beheert de executeur alleen het huis, dan is de auto vrij. -/
theorem art4_145_auto : ({} : Beheerblokkade).erfgenaamBeschikt = false ∧ ({ benoemingAfgewezen := true } : Beheerblokkade).erfgenaamBeschikt = true ∧ ({ medewerkingExecuteur := true } : Beheerblokkade).erfgenaamBeschikt = true ∧
    ({ machtigingKantonrechter := true } : Beheerblokkade).erfgenaamBeschikt = true ∧ ({ beheerGeeindigd := true } : Beheerblokkade).erfgenaamBeschikt = true ∧ ({ executeurVoorDitGoed := false } : Beheerblokkade).erfgenaamBeschikt = true := by decide

/-- Wat er bij het begin van een executele met beheer moet gebeuren (art. 4:146). -/
@[artikel "4:146" 1, artikel "4:146" 2]
inductive Beginplicht where
  /-- Lid 1: van de aanvaarding van zijn opdracht kennis geven aan de erfgenamen. -/
  | kennisgevingAanErfgenamen
  /-- Lid 2: "met bekwame spoed" een boedelbeschrijving, met een voorlopige staat van de schulden. -/
  | boedelbeschrijvingMetSchulden
  /-- Lid 2: de hem bekende schuldeisers oproepen om hun vorderingen in te dienen. -/
  | bekendeSchuldeisersOproepen
  deriving DecidableEq, Repr

/-- Art. 4:146: op wie rust de plicht? De boedelnotaris stelt de erfgenamen op de hoogte; de rest doet de executeur. -/
@[artikel "4:146" 1, artikel "4:146" 2]
def Beginplicht.rustOp : Beginplicht → String
  | .kennisgevingAanErfgenamen => "boedelnotaris"
  | .boedelbeschrijvingMetSchulden | .bekendeSchuldeisersOproepen => "executeur"

/-- Art. 4:146: welke plichten er zijn. De kennisgeving alleen als hij een boedelnotaris aanwees, die de opdracht aanvaardde. -/
@[artikel "4:146" 1, artikel "4:146" 2]
def art4_146_plichten (metBeheer boedelnotarisAangewezen : Bool) : List Beginplicht :=
  if !metBeheer then [] else (if boedelnotarisAangewezen then [.kennisgevingAanErfgenamen] else []) ++ [.boedelbeschrijvingMetSchulden, .bekendeSchuldeisersOproepen]

/-- **Een executeur met beheer moet zelf een lijst van bezit en schulden maken en de schuldeisers aanschrijven**, ook als er een notaris bij is; een executeur zonder beheer niet. -/
theorem art4_146_begin (n : Bool) : (art4_146_plichten true n).contains .boedelbeschrijvingMetSchulden = true ∧ (art4_146_plichten true n).contains .bekendeSchuldeisersOproepen = true ∧ (art4_146_plichten true n).contains .kennisgevingAanErfgenamen = n ∧ art4_146_plichten false n = [] ∧
    Beginplicht.kennisgevingAanErfgenamen.rustOp = "boedelnotaris" ∧ Beginplicht.boedelbeschrijvingMetSchulden.rustOp = "executeur" := by cases n <;> decide

/-- Bij wie een schuldeiser zijn vordering indient (art. 4:146 lid 2). -/
@[artikel "4:146" 2]
def art4_146_indienenBij (boedelnotaris : Option String) : String := boedelnotaris.getD "een van de executeurs"

/-- Art. 4:146 lid 2, slot: de aanmelding stuit de verjaring; er begint een nieuwe termijn op de dag na de aanmelding (art. 3:319). -/
@[artikel "4:146" 2, artikel "4:214" 3]
def aanmeldingStuit (op : Dag) : Stuiting := { op := op, gevolg := .nieuweTermijn op }

/-- **Een schuldeiser die zijn rekening op tijd bij de notaris inlevert, hoeft niet te procederen**: een vordering die op 1 maart zou verjaren, loopt na een aanmelding in februari vijf jaar door. -/
theorem art4_146_stuiting : verjaringMet (Datum.nr ⟨2026, 3, 1⟩) 5 [aanmeldingStuit (Datum.nr ⟨2026, 2, 10⟩)] = some (Datum.nr ⟨2031, 2, 10⟩) ∧
    verjaringMet (Datum.nr ⟨2026, 3, 1⟩) 5 [aanmeldingStuit (Datum.nr ⟨2026, 3, 2⟩)] = some (Datum.nr ⟨2026, 3, 1⟩) ∧ art4_146_indienenBij none = "een van de executeurs" := by decide +kernel

/-- Een voorgenomen verkoop door de executeur (art. 4:147). -/
@[artikel "4:147" 2, artikel "4:147" 3, artikel "4:147" 4]
structure Tegeldemaking where
  taak : Executeurstaak := {}
  nodigVoorSchulden : Bool
  nodigVoorLasten : Bool := false
  /-- Lid 2: hij overlegde zoveel mogelijk met de erfgenamen en de vruchtgebruikers over de keuze en de wijze. -/
  overlegd : Bool := true
  /-- Lid 3: het testament eist toestemming. -/
  toestemmingVoorgeschreven : Bool := false
  toestemmingErfgenamen : Bool := false
  /-- Lid 4: ook van wie het vruchtgebruik van de nalatenschap of een aandeel daarin is vermaakt; waar als die er niet is. -/
  toestemmingVruchtgebruikers : Bool := true
  machtigingKantonrechter : Bool := false
  /-- Lid 2: een erfgenaam of vruchtgebruiker van de nalatenschap (lid 4) heeft bezwaar. -/
  bezwaar : Bool := false
  /-- Hij kreeg de gelegenheid de kantonrechter te laten beslissen. -/
  gelegenheidGegeven : Bool := false
  /-- Is de beslissing van de kantonrechter ingeroepen, dan wachtte hij haar af. -/
  beslissingAfgewacht : Bool := true
  /-- De kantonrechter besliste over het bezwaar; `false`: de verkoop mag zo niet. -/
  kantonrechterStaatToe : Option Bool := none
  /-- De erflater beschikte anders over het overleg. -/
  overlegUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:147: handelt hij met deze verkoop zoals het hoort? -/
@[artikel "4:147" 1, artikel "4:147" 2, artikel "4:147" 3, artikel "4:147" 4]
def Tegeldemaking.correct (t : Tegeldemaking) : Bool :=
  (Executeurshandeling.teGeldeMaken t.nodigVoorSchulden t.nodigVoorLasten).bevoegd t.taak && (!t.toestemmingVoorgeschreven || (t.toestemmingErfgenamen && t.toestemmingVruchtgebruikers) || t.machtigingKantonrechter) &&
    (t.overlegUitgesloten || (t.overlegd && (!t.bezwaar || (t.gelegenheidGegeven && t.beslissingAfgewacht && t.kantonrechterStaatToe.getD true))))

/-- **Bezwaar van een kind houdt de verkoop van de caravan niet vanzelf tegen, maar geeft het wel de kans naar de kantonrechter te gaan**, en die kan haar verbieden. Zonder iemand iets te vragen verkopen mag niet. -/
theorem art4_147_caravan : let t : Tegeldemaking := { nodigVoorSchulden := true }
    { t with bezwaar := true }.correct = false ∧ { t with bezwaar := true, gelegenheidGegeven := true }.correct = true ∧ { t with bezwaar := true, gelegenheidGegeven := true, kantonrechterStaatToe := some false }.correct = false ∧ { t with overlegd := false }.correct = false ∧
    { t with toestemmingVoorgeschreven := true }.correct = false ∧ { t with toestemmingVoorgeschreven := true, toestemmingErfgenamen := true }.correct = true ∧ { t with toestemmingVoorgeschreven := true, toestemmingErfgenamen := true, toestemmingVruchtgebruikers := false }.correct = false ∧
    { t with toestemmingVoorgeschreven := true, machtigingKantonrechter := true }.correct = true ∧ { t with nodigVoorSchulden := false, toestemmingErfgenamen := true }.correct = false ∧ { t with taak := { beheer := false } }.correct = false := by decide

/-- Iemand die bij de nalatenschap belang heeft, voor de bepalingen over de executeur (art. 4:152). -/
@[artikel "4:152"]
inductive Executelebelang where
  | erfgenaam
  /-- De echtgenoot die een vruchtgebruik van titel 3, afdeling 2, heeft. -/
  | echtgenootMetVruchtgebruik
  /-- Bijvoorbeeld een legataris of legitimaris. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:152, eerste zin: telt hij voor deze hele afdeling als erfgenaam? Dus bij het beschikken (4:145), het overleg over een verkoop (4:147), inlichtingen (4:148), ontslag (4:149 lid 2) en het beëindigen van het beheer (4:150). -/
@[artikel "4:152"]
def Executelebelang.alsErfgenaam (b : Executelebelang) : Bool := b != .ander

/-- Art. 4:148 en 4:152: geeft de executeur hem alle gewenste inlichtingen? Alleen "omtrent de uitoefening van zijn taak" (`overZijnTaak`). -/
@[artikel "4:148", artikel "4:152"]
def art4_148_inlichten (b : Executelebelang) (overZijnTaak : Bool := true) : Bool := b.alsErfgenaam && overZijnTaak

/-- **Een onterfde weduwe die van het huis vruchtgebruik heeft, kan de executeur om uitleg vragen**; een legataris kan dat niet. -/
theorem art4_152_weduwe : art4_148_inlichten .echtgenootMetVruchtgebruik = true ∧ art4_148_inlichten .erfgenaam = true ∧ art4_148_inlichten .ander = false ∧ art4_148_inlichten .erfgenaam false = false := by decide

/-! ## Het einde (art. 4:149–4:151) -/

/-- Waardoor een beheerder ophoudt (art. 4:149 lid 1 en 4:164 lid 1). -/
@[artikel "4:149" 1, artikel "4:164" 1]
inductive Beheerderseinde where
  /-- Zijn werk is klaar, of het bewind is geëindigd. -/
  | voltooid
  | tijdverloop
  | dood
  /-- Schuldsanering, faillissement, curatele of beschermingsbewind. -/
  | beletsel (b : Beheerbeletsel)
  /-- Alleen bij de executeur: de nalatenschap moet volgens de wet worden vereffend. -/
  | vereffeningVerplicht
  | gevalUitUitersteWil
  | ontslag
  deriving DecidableEq, Repr

/-- Art. 4:149 lid 1, 4:164 lid 1 en 4:206 lid 5: eindigt de taak hierdoor? Dat iemand zorgverlener wordt, is geen einde; een bewindvoerder blijft bij vereffening aan. Voor een vereffenaar noemt de wet tijdverloop en gevallen uit de uiterste wil niet. -/
@[artikel "4:149" 1, artikel "4:164" 1, artikel "4:206" 5]
def Beheerderseinde.eindigt (w : Nalatenschapsbeheerder) : Beheerderseinde → Bool
  | .beletsel b => b != .zorgverlener
  | .vereffeningVerplicht => w == .executeur
  | .tijdverloop | .gevalUitUitersteWil => w != .vereffenaar
  | .voltooid | .dood | .ontslag => true

/-- **Aanvaardt één erfgenaam beneficiair en moet er worden vereffend, dan is de executeur zijn taak kwijt; de bewindvoerder over een legaat niet.** -/
theorem art4_149_vereffening : Beheerderseinde.vereffeningVerplicht.eindigt .executeur = true ∧ Beheerderseinde.vereffeningVerplicht.eindigt .bewindvoerder = false ∧ (Beheerderseinde.beletsel .failliet).eindigt .executeur = true ∧
    Beheerderseinde.tijdverloop.eindigt .executeur = true ∧ Beheerderseinde.gevalUitUitersteWil.eindigt .bewindvoerder = true ∧ Beheerderseinde.tijdverloop.eindigt .vereffenaar = false ∧ Beheerderseinde.gevalUitUitersteWil.eindigt .vereffenaar = false := by decide

/-- **Een executeur, bewindvoerder of vereffenaar die sterft, wordt ontslagen of klaar is, is zijn taak altijd kwijt**: dat geldt voor alle drie. -/
theorem art4_149_altijdEinde (w : Nalatenschapsbeheerder) : Beheerderseinde.dood.eindigt w = true ∧ Beheerderseinde.ontslag.eindigt w = true ∧ Beheerderseinde.voltooid.eindigt w = true := ⟨rfl, rfl, rfl⟩

/-- Wie om ontslag kan vragen (art. 4:149 lid 2 en 4:164 lid 2). -/
@[artikel "4:149" 2, artikel "4:164" 2, artikel "4:206" 5]
inductive Ontslagverzoeker where
  | zelf
  /-- Een mede-executeur, medebewindvoerder of medevereffenaar. -/
  | medebeheerder
  /-- Bij een executeur ook de echtgenoot met vruchtgebruik (art. 4:152). -/
  | erfgenaam
  /-- Bij een bewind: de rechthebbende of iemand in wiens belang het is ingesteld. -/
  | belanghebbendeBijBewind
  /-- Bij een vereffening. -/
  | schuldeiserNalatenschap
  | openbaarMinisterie
  | ambtshalve
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:149 lid 2, 4:164 lid 2 en 4:206 lid 5: kan het ontslag worden verleend? Op eigen verzoek altijd, anders om gewichtige redenen en op verzoek van de juiste persoon. Bij de vereffenaar beslist de rechtbank. -/
@[artikel "4:149" 2, artikel "4:164" 2, artikel "4:206" 5]
def Ontslagverzoeker.ontslagMogelijk (v : Ontslagverzoeker) (w : Nalatenschapsbeheerder) (gewichtigeRedenen : Bool) : Bool := match v with
  | .zelf => true
  | .medebeheerder | .openbaarMinisterie | .ambtshalve => gewichtigeRedenen
  | .erfgenaam => gewichtigeRedenen && w != .bewindvoerder
  | .belanghebbendeBijBewind => gewichtigeRedenen && w == .bewindvoerder
  | .schuldeiserNalatenschap => gewichtigeRedenen && w == .vereffenaar
  | .ander => false

/-- **Een onterfd kind of legataris kan de executeur niet laten ontslaan, een erfgenaam wel**, en een schuldeiser alleen een vereffenaar. -/
theorem art4_149_wieVraagt (g : Bool) : Ontslagverzoeker.ander.ontslagMogelijk .executeur g = false ∧ Ontslagverzoeker.erfgenaam.ontslagMogelijk .executeur true = true ∧ Ontslagverzoeker.erfgenaam.ontslagMogelijk .executeur false = false ∧
    Ontslagverzoeker.schuldeiserNalatenschap.ontslagMogelijk .executeur g = false ∧ Ontslagverzoeker.schuldeiserNalatenschap.ontslagMogelijk .vereffenaar true = true := by cases g <;> decide

/-- **Wie zelf weg wil, heeft geen reden nodig.** De rechthebbende kan de bewindvoerder om een gewichtige reden laten ontslaan, maar de executeur en de vereffenaar niet. -/
theorem art4_164_rechthebbende (w : Nalatenschapsbeheerder) (g : Bool) : Ontslagverzoeker.zelf.ontslagMogelijk w g = true ∧ Ontslagverzoeker.belanghebbendeBijBewind.ontslagMogelijk .bewindvoerder g = g ∧
    Ontslagverzoeker.belanghebbendeBijBewind.ontslagMogelijk .executeur g = false ∧ Ontslagverzoeker.belanghebbendeBijBewind.ontslagMogelijk .vereffenaar g = false := by cases g <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Het ontslag, en wat er loopt zolang de kantonrechter het onderzoekt (art. 4:149 lid 1 onder f en lid 2 en 4:164 lid 1 onder e en lid 2). -/
@[artikel "4:149" 1, artikel "4:149" 2, artikel "4:164" 1, artikel "4:164" 2]
structure Ontslagprocedure where
  /-- Sinds wanneer het onderzoek loopt. -/
  onderzoekSinds : Dag
  /-- Sinds wanneer hij is geschorst; dat kan alleen "hangende het onderzoek". -/
  geschorstSinds : Option Dag := none
  /-- De dag met ingang waarvan het ontslag is verleend; `none`: nog niet beslist of afgewezen. -/
  ontslagMetIngangVan : Option Dag := none
  /-- De dag waarop het onderzoek eindigde, door een afwijzing of door een beslissing tot ontslag. `none`: het loopt nog. Leeskeuze: een schorsing vervalt bij afwijzing, maar duurt bij ontslag voort tot het ontslag ingaat. -/
  onderzoekTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Kan hij op deze dag zijn taak uitoefenen? Niet vanaf de dag van het ontslag, en niet zolang hij is geschorst. -/
@[artikel "4:149" 1, artikel "4:149" 2, artikel "4:164" 1, artikel "4:164" 2]
def Ontslagprocedure.inFunctie (o : Ontslagprocedure) (op : Dag) : Bool := !o.ontslagMetIngangVan.any (· ≤ op) && !o.geschorstSinds.any fun d => decide (o.onderzoekSinds ≤ d) && decide (d ≤ op) && o.onderzoekTot.all (d < ·) && (o.ontslagMetIngangVan.isSome || o.onderzoekTot.all (op < ·))

/-- Art. 4:149 lid 2, 4:164 lid 2 en 4:206 lid 5: kan de rechter nu voorlopige voorzieningen in het beheer treffen of hem schorsen? Alleen "hangende het onderzoek". Bij een vereffenaar is die rechter de rechtbank. -/
@[artikel "4:149" 2, artikel "4:164" 2, artikel "4:206" 5]
def Ontslagprocedure.voorzieningMogelijk (o : Ontslagprocedure) (op : Dag) : Bool := decide (o.onderzoekSinds ≤ op) && o.onderzoekTot.all (op < ·) && o.ontslagMetIngangVan.all (op < ·)

/-- **Wijst de kantonrechter het ontslag af, dan is ook de schorsing voorbij.** -/
theorem art4_149_afgewezen : let o : Ontslagprocedure := { onderzoekSinds := 10, geschorstSinds := some 20, onderzoekTot := some 40 }
    o.inFunctie 39 = false ∧ o.inFunctie 40 = true ∧ o.voorzieningMogelijk 9 = false ∧ o.voorzieningMogelijk 10 = true ∧ o.voorzieningMogelijk 40 = false ∧ { o with onderzoekTot := none, ontslagMetIngangVan := some 30 }.voorzieningMogelijk 30 = false ∧ { o with onderzoekTot := some 30, ontslagMetIngangVan := some 100 }.voorzieningMogelijk 50 = false ∧ { o with onderzoekTot := some 30, ontslagMetIngangVan := some 100 }.inFunctie 50 = false ∧
    { o with onderzoekTot := some 30, geschorstSinds := some 35, ontslagMetIngangVan := some 100 }.inFunctie 50 = true := by decide

/-- **Schorsen kan vanaf de eerste dag van het onderzoek, en niet meer op de dag waarop dat eindigt** ("hangende het onderzoek"). Zolang het loopt, kan de kantonrechter ingrijpen. -/
theorem art4_149_hangende : let o : Ontslagprocedure := { onderzoekSinds := 10 }
    { o with geschorstSinds := some 10 }.inFunctie 10 = false ∧ { o with onderzoekTot := some 30, geschorstSinds := some 30, ontslagMetIngangVan := some 100 }.inFunctie 50 = true ∧ { o with onderzoekTot := some 30, geschorstSinds := some 29, ontslagMetIngangVan := some 100 }.inFunctie 50 = false ∧
    o.voorzieningMogelijk 50 = true := by decide

/-- **De kantonrechter kan een executeur meteen stilzetten en later beslissen**; het ontslag werkt pas vanaf de dag die hij noemt. -/
theorem art4_149_schorsen : let o : Ontslagprocedure := { onderzoekSinds := 10, ontslagMetIngangVan := some 40 }
    o.inFunctie 39 = true ∧ o.inFunctie 40 = false ∧ { o with geschorstSinds := some 20 }.inFunctie 20 = false ∧ { o with geschorstSinds := some 20 }.inFunctie 19 = true ∧ { o with geschorstSinds := some 5 }.inFunctie 20 = true := by decide

/-- Wie na het einde nog moet doen wat niet kan wachten of iets moet melden (art. 4:149 lid 3 en 4, 4:165 lid 2 en 3). -/
@[artikel "4:149" 3, artikel "4:149" 4, artikel "4:165" 2, artikel "4:165" 3]
inductive Waarnemer where
  | gewezenBeheerder
  | curator
  | bewindvoerderVanHem
  | erfgenamenVanHem
  deriving DecidableEq, Repr

/-- De waarnemer na het einde. Een curator, bewindvoerder of erfgenaam moet alleen iets als hij van de executele of het bewind weet (`none` als hij het niet weet). De erfgenamen van een executeur melden het aan de erfgenamen, die van een bewindvoerder vragen de kantonrechter om een ander. -/
@[artikel "4:149" 3, artikel "4:149" 4, artikel "4:165" 2, artikel "4:165" 3]
def Beheerderseinde.waarnemer (e : Beheerderseinde) (draagtKennis : Bool) : Option Waarnemer := match e with
  | .dood => if draagtKennis then some .erfgenamenVanHem else none
  | .beletsel .failliet | .beletsel .handelingsonbekwaam => if draagtKennis then some .curator else none
  | .beletsel .schuldsanering | .beletsel .beschermingsbewind => if draagtKennis then some .bewindvoerderVanHem else none
  | _ => some .gewezenBeheerder

/-- Wat een waarnemer moet doen (art. 4:149 lid 3 en 4 en 4:165 lid 2 en 3). -/
@[artikel "4:149" 3, artikel "4:149" 4, artikel "4:165" 2, artikel "4:165" 3]
inductive Waarneemplicht where
  /-- Doen wat niet zonder nadeel kan worden uitgesteld. -/
  | nietUitTeStellen
  /-- Het overlijden meedelen aan de erfgenamen van degene die hem benoemde. -/
  | overlijdenMelden
  /-- De kantonrechter verzoeken een andere bewindvoerder te benoemen. -/
  | nieuweBewindvoerderVragen
  deriving DecidableEq, Repr

/-- Art. 4:149 lid 3 en 4 en 4:165 lid 2 en 3: wat hij moet doen; `none`: niets (meer). De erfgenamen van een overleden beheerder hoeven alleen te melden of te vragen; de anderen moeten waarnemen "totdat degene die na hem tot het beheer bevoegd is, dit heeft aanvaard". Voor een vereffenaar bepaalt de wet dit niet. -/
@[artikel "4:149" 3, artikel "4:149" 4, artikel "4:165" 2, artikel "4:165" 3]
def Waarnemer.plicht (n : Waarnemer) (w : Nalatenschapsbeheerder) (opvolgerAanvaardde : Option Dag) (op : Dag) : Option Waarneemplicht := if w == .vereffenaar then none else match n with
  | .erfgenamenVanHem => some (if w == .bewindvoerder then .nieuweBewindvoerderVragen else .overlijdenMelden)
  | _ => if opvolgerAanvaardde.any (· ≤ op) then none else some .nietUitTeStellen

/-- **Wie als executeur ontslag neemt, moet lekkende daken nog laten repareren tot er een opvolger is**; gaat hij failliet, dan is dat voor zijn curator. Sterft hij, dan hoeven zijn erfgenamen dat alleen te melden; die van een bewindvoerder vragen de kantonrechter om een ander. -/
theorem art4_149_lek (k : Bool) (d op : Dag) (w : Nalatenschapsbeheerder) (n : Waarnemer) (h : d ≤ op) (hw : w ≠ .vereffenaar) : Beheerderseinde.ontslag.waarnemer k = some .gewezenBeheerder ∧ (Beheerderseinde.beletsel .failliet).waarnemer true = some .curator ∧ Beheerderseinde.dood.waarnemer false = none ∧
    Waarnemer.gewezenBeheerder.plicht w none op = some .nietUitTeStellen ∧ Waarnemer.gewezenBeheerder.plicht w (some d) op = none ∧ Waarnemer.erfgenamenVanHem.plicht .executeur none op = some .overlijdenMelden ∧ Waarnemer.erfgenamenVanHem.plicht .bewindvoerder none op = some .nieuweBewindvoerderVragen ∧ n.plicht .vereffenaar none op = none := by
  refine ⟨by cases k <;> rfl, by decide, by decide, by cases w <;> simp_all [Waarnemer.plicht], by simp [Waarnemer.plicht, h], rfl, rfl, rfl⟩

/-- De stand van de afwikkeling (art. 4:150). -/
@[artikel "4:150" 1, artikel "4:150" 2, artikel "4:150" 3]
structure Afwikkeling where
  overleden : Dag
  /-- De dag waarop een executeur de nalatenschap in beheer kon nemen. -/
  beheerMogelijkSinds : Dag
  /-- De schulden en lasten die nog open staan, met de dag waarop de afwikkeling tot zijn taak gaat behoren (een dag in het verleden: dat doet zij al). -/
  openstaand : List Dag
  /-- Lid 3: de erfgenamen gaven hem de nodige middelen om die af te wikkelen. -/
  middelenVerschaft : Bool := false
  /-- De kantonrechter verlengde de termijn op verzoek van een executeur tot en met deze dag, ook achteraf. -/
  verlengdTot : Option Dag := none
  /-- Lid 2: "de erfgenamen" doen het samen; een van hen alleen kan het niet. Leeskeuze: de echtgenoot met vruchtgebruik van art. 4:152 kan het zelfstandig, want de bevoegdheid komt "mede aan die echtgenoot toe". -/
  allenDoenMee : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:150 lid 2 onder b: de laatste dag waarop hij na het begin mag blijven beheren als de erfgenamen dat niet meer willen: een jaar en zes maanden; verlengen maakt die tijd nooit korter. -/
@[artikel "4:150" 2]
def Afwikkeling.beheerTot (a : Afwikkeling) : Dag := max (maandenLater a.beheerMogelijkSinds 18) (a.verlengdTot.getD 0)

/-- Art. 4:150 lid 2 onder a: is alles voldaan wat al tot zijn taak behoort, of "nog binnen het jaar na het overlijden" daartoe zou kunnen gaan behoren? Wat pas later opkomt, telt niet. -/
@[artikel "4:150" 2]
def Afwikkeling.allesVoldaan (a : Afwikkeling) (op : Dag) : Bool := a.openstaand.all fun d => decide (op < d) && decide (jarenLater a.overleden 1 < d)

/-- Wat er na een beëindiging door de erfgenamen van het beheer overblijft (art. 4:150 lid 2 en 3). -/
@[artikel "4:150" 2, artikel "4:150" 3]
inductive Beheerrest where
  | niets
  /-- Alleen de middelen die hij kreeg voor de laatste schulden en lasten; "voor het overige" is zijn beheer voorbij. -/
  | alleenVerschafteMiddelen
  deriving DecidableEq, Repr

/-- Art. 4:150 lid 2 en 3 en 4:152: kan deze belanghebbende met de anderen het beheer nu beëindigen, en wat blijft er dan over? `none`: het kan niet. Ook de echtgenoot met vruchtgebruik heeft deze bevoegdheid. -/
@[artikel "4:150" 2, artikel "4:150" 3, artikel "4:152"]
def Afwikkeling.beeindigen (a : Afwikkeling) (door : Executelebelang) (op : Dag) : Option Beheerrest :=
  if !door.alsErfgenaam || (door == .erfgenaam && !a.allenDoenMee) then none
  else if a.allesVoldaan op || decide (a.beheerTot < op) then some .niets
  else if a.middelenVerschaft then some .alleenVerschafteMiddelen else none

/-- **Na anderhalf jaar kunnen de erfgenamen de executeur het beheer afnemen, ook als hij niet klaar is**, tenzij de kantonrechter hem meer tijd gaf. Geven zij hem geld voor de laatste schuld, dan kan het eerder, maar houdt hij dat geld in beheer. -/
theorem art4_150_anderhalfJaar : let a : Afwikkeling := { overleden := Datum.nr ⟨2025, 1, 5⟩, beheerMogelijkSinds := Datum.nr ⟨2025, 2, 1⟩, openstaand := [Datum.nr ⟨2025, 1, 5⟩] }
    a.beeindigen .erfgenaam (Datum.nr ⟨2026, 8, 1⟩) = none ∧ a.beeindigen .erfgenaam (Datum.nr ⟨2026, 8, 2⟩) = some .niets ∧ a.beeindigen .echtgenootMetVruchtgebruik (Datum.nr ⟨2026, 8, 2⟩) = some .niets ∧ a.beeindigen .ander (Datum.nr ⟨2026, 8, 2⟩) = none ∧ { a with allenDoenMee := false }.beeindigen .erfgenaam (Datum.nr ⟨2026, 8, 2⟩) = none ∧ { a with allenDoenMee := false }.beeindigen .echtgenootMetVruchtgebruik (Datum.nr ⟨2026, 8, 2⟩) = some .niets ∧
    { a with verlengdTot := some (Datum.nr ⟨2027, 2, 1⟩) }.beeindigen .erfgenaam (Datum.nr ⟨2026, 8, 2⟩) = none ∧ { a with verlengdTot := some (Datum.nr ⟨2026, 2, 1⟩) }.beeindigen .erfgenaam (Datum.nr ⟨2026, 8, 1⟩) = none ∧
    { a with middelenVerschaft := true }.beeindigen .erfgenaam (Datum.nr ⟨2025, 3, 1⟩) = some .alleenVerschafteMiddelen := by decide +kernel

/-- **Een schuld die pas na anderhalf jaar moet worden betaald, houdt het einde niet tegen; een die nog binnen het eerste jaar opkomt wel.** -/
theorem art4_150_eersteJaar : let a (d : Datum) : Afwikkeling := { overleden := Datum.nr ⟨2025, 1, 5⟩, beheerMogelijkSinds := Datum.nr ⟨2025, 2, 1⟩, openstaand := [d.nr] }
    (a ⟨2026, 7, 1⟩).beeindigen .erfgenaam (Datum.nr ⟨2025, 6, 1⟩) = some .niets ∧ (a ⟨2026, 1, 5⟩).beeindigen .erfgenaam (Datum.nr ⟨2025, 6, 1⟩) = none ∧ (a ⟨2026, 1, 6⟩).beeindigen .erfgenaam (Datum.nr ⟨2025, 6, 1⟩) = some .niets ∧
    (a ⟨2026, 1, 6⟩).beeindigen .erfgenaam (Datum.nr ⟨2026, 1, 6⟩) = none := by decide +kernel

/-- **Eén open schuld is genoeg om de executeur te laten zitten**, ook als een andere pas later opkomt; is er niets meer te betalen, dan kunnen de erfgenamen het beheer meteen beëindigen. -/
theorem art4_150_eenOpenSchuld : let a : Afwikkeling := { overleden := Datum.nr ⟨2025, 1, 5⟩, beheerMogelijkSinds := Datum.nr ⟨2025, 2, 1⟩, openstaand := [Datum.nr ⟨2025, 1, 5⟩, Datum.nr ⟨2026, 7, 1⟩] }
    a.beeindigen .erfgenaam (Datum.nr ⟨2025, 6, 1⟩) = none ∧ { a with openstaand := [] }.beeindigen .erfgenaam (Datum.nr ⟨2025, 6, 1⟩) = some .niets := by decide +kernel

/-- Art. 4:150 lid 1 en 4 en 4:151: wat de executeur doet als zijn taak klaar is. -/
@[artikel "4:150" 1, artikel "4:150" 4, artikel "4:151"]
inductive Afronding where
  /-- De goederen ter beschikking van de erfgenamen stellen. -/
  | aanErfgenamen
  /-- Erfgenamen opsporen of afgeven aan de Staat, met art. 4:225 en 4:226. -/
  | zoalsVereffenaar
  deriving DecidableEq, Repr

/-- Art. 4:150 lid 1 en 4: kan hij zelf zijn beheer beëindigen, en hoe? `none`: de taak waarvoor hij het beheer kreeg, is nog niet volbracht. -/
@[artikel "4:150" 1, artikel "4:150" 4]
def art4_150_afronding (taakVolbracht alleErfgenamenBekend allenBereid : Bool) : Option Afronding :=
  if !taakVolbracht then none else some (if alleErfgenamenBekend && allenBereid then .aanErfgenamen else .zoalsVereffenaar)

/-- Art. 4:151 en 4:207: aan wie de gewezen executeur of vereffenaar rekening en verantwoording aflegt: aan wie na hem tot het beheer bevoegd is. Dat gaat "op de wijze als voor bewindvoerders is bepaald": kan die persoon de rekening niet opnemen of is onzeker wie hij is, dan aan de kantonrechter, tenzij de uiterste wil iemand anders aanwijst (`volgensUitersteWil`, art. 4:161 lid 2). -/
@[artikel "4:151", artikel "4:207"]
def rekeningAan (opvolger : Option String) (kanOpnemenEnBekend : Bool := true) (volgensUitersteWil : Option String := none) : String := if kanOpnemenEnBekend then opvolger.getD "de erfgenamen" else volgensUitersteWil.getD "de kantonrechter"

/-- **Ook een vriendschappelijke executeur moet aan het eind verantwoording afleggen**: aan de vereffenaar als die hem opvolgt, anders aan de erfgenamen, en aan de kantonrechter als niet zeker is wie dat zijn. Zolang er nog schulden te betalen zijn, kan hij zijn beheer niet zelf beëindigen (art. 4:150 lid 1); wel kan hij om ontslag vragen. -/
theorem art4_151_rekening (o : Option String) (a b : Bool) : rekeningAan none = "de erfgenamen" ∧ rekeningAan (some "vereffenaar") = "vereffenaar" ∧ rekeningAan o false = "de kantonrechter" ∧ rekeningAan o false (some "oom Jan") = "oom Jan" ∧
    art4_150_afronding true true false = some .zoalsVereffenaar ∧ art4_150_afronding true false true = some .zoalsVereffenaar ∧ art4_150_afronding true true true = some .aanErfgenamen ∧ art4_150_afronding false a b = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Zonder bezwaar is geen gang naar de kantonrechter nodig, en bepaalde de erflater dat er niet hoeft te worden overlegd, dan ook met bezwaar niet. -/
theorem art4_147_vrijgesteld : ({ nodigVoorSchulden := true } : Tegeldemaking).correct = true ∧ ({ nodigVoorSchulden := true, overlegd := false, bezwaar := true, overlegUitgesloten := true } : Tegeldemaking).correct = true := by decide

/-- **Mag de executeur volgens het testament de schulden niet betalen, dan mag hij daarvoor ook het huis niet verkopen**; voor een last wel. Een ontslagen executeur mag ook de opgelegde last niet meer uitvoeren, een executeur zonder beheer nog wel. -/
theorem art4_147_nietZijnTaak : (Executeurshandeling.teGeldeMaken true).bevoegd { schulden := false } = false ∧ (Executeurshandeling.teGeldeMaken true true).bevoegd { schulden := false } = true ∧ (Executeurshandeling.teGeldeMaken false true).bevoegd {} = true ∧ Executeurshandeling.opgelegdeLast.bevoegd { taakGeeindigd := true } = false ∧
    Executeurshandeling.opgelegdeLast.bevoegd { beheerGeeindigd := true } = true ∧ Executeurshandeling.beheren.bevoegd { taakGeeindigd := true } = false ∧
    ({ nodigVoorSchulden := true, bezwaar := true, gelegenheidGegeven := true, beslissingAfgewacht := false } : Tegeldemaking).correct = false := by decide

/-- Voor een vereffenaar noemt de wet vooraf geen beletsel, en wie na de gestelde termijn aanvaardt, wordt geen executeur. -/
theorem art4_143_teLaat (b : Beheerbeletsel) : b.verhindertBenoeming .vereffenaar = false ∧ art4_143_wordtExecuteur .doorErflater 10 (some 21) (some 20) [] = false ∧ art4_143_wordtExecuteur .doorErflater 10 (some 20) (some 20) [] = true ∧ art4_143_wordtExecuteur .doorErflater 10 (some 500) none [] = true := ⟨rfl, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
