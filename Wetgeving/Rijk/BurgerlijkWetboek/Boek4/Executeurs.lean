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
  /-- Door de kantonrechter, als vervanger, op verzoek van een belanghebbende. -/
  | doorKantonrechter (erflaterBepaaldeHet benoemdeOntbreekt : Bool)
  /-- Door de erfgenamen samen. -/
  | doorErfgenamen
  deriving DecidableEq, Repr

/-- Art. 4:142 lid 1: is de benoeming mogelijk? Zij komt altijd terug op de uiterste wil. -/
@[artikel "4:142" 1]
def Executeursbenoeming.mogelijk : Executeursbenoeming → Bool
  | .doorErflater => true
  | .doorExecuteur b => b
  | .doorKantonrechter b o => b && o
  | .doorErfgenamen => false

/-- **Zonder testament geen executeur**: de erfgenamen kunnen er geen benoemen en de kantonrechter alleen als het testament dat zegt. -/
theorem art4_142_zonderTestament (o : Bool) : Executeursbenoeming.doorErfgenamen.mogelijk = false ∧ (Executeursbenoeming.doorKantonrechter false o).mogelijk = false ∧ (Executeursbenoeming.doorKantonrechter true true).mogelijk = true := by cases o <;> decide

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

/-- Art. 4:143 lid 1: wordt iemand executeur? Door aanvaarding na het overlijden, en als de kantonrechter een termijn stelde, voordat die is verstreken. -/
@[artikel "4:143" 1]
def art4_143_wordtExecuteur (overleden aanvaard : Dag) (termijnTot : Option Dag) (beletsels : List Beheerbeletsel) : Bool :=
  decide (overleden ≤ aanvaard) && termijnTot.all (aanvaard ≤ ·) && beletsels.all (!·.verhindertBenoeming .executeur)

/-- **Wie bij leven beloofde executeur te worden, is dat nog niet en kan altijd weigeren.** -/
theorem art4_143_belofte (o a : Dag) (h : a < o) (t : Option Dag) (b : List Beheerbeletsel) : art4_143_wordtExecuteur o a t b = false ∧ art4_143_wordtExecuteur 10 12 (some 11) [] = false ∧ art4_143_wordtExecuteur 10 11 (some 11) [] = true := by
  refine ⟨by simp [art4_143_wordtExecuteur, Nat.not_le.2 h], by decide, by decide⟩

/-- Art. 4:142 lid 2 en 3 en 4:158: mag een van meer beheerders alleen handelen, en wie beslist bij onenigheid? Ieder alleen, tenzij anders beschikt; bij verschil van mening de kantonrechter. -/
@[artikel "4:142" 2, artikel "4:142" 3, artikel "4:158" 1, artikel "4:158" 2, artikel "4:158" 3]
def meerBeheerders (samenVoorgeschreven verschilVanMening kantonrechterStaatToe : Bool) : Bool := if verschilVanMening then kantonrechterStaatToe else !samenVoorgeschreven

/-- **Van twee executeurs kan ieder alleen de rekeningen betalen**, tot zij het oneens zijn. -/
theorem art4_142_twee (k : Bool) : meerBeheerders false false k = true ∧ meerBeheerders false true false = false ∧ meerBeheerders true false k = false := by cases k <;> decide

/-! ## Taak, loon en bevoegdheid (art. 4:144–4:148) -/

/-- Wat een executeur wil doen. -/
@[artikel "4:144" 1, artikel "4:145" 2, artikel "4:146" 1, artikel "4:147" 1]
inductive Executeurshandeling where
  /-- Art. 4:144 lid 1. -/
  | beheren
  | schuldenVoldoen
  /-- Art. 4:145 lid 2: de erfgenamen vertegenwoordigen, ook voor de rechter. -/
  | erfgenamenVertegenwoordigen
  /-- Art. 4:146 lid 1. -/
  | boedelnotarisAanwijzen
  /-- Art. 4:147 lid 1: een goed verkopen; `nodigVoorSchuldenOfLasten`. -/
  | teGeldeMaken (nodigVoorSchuldenOfLasten : Bool)
  /-- De nalatenschap verdelen. -/
  | verdelen
  deriving DecidableEq, Repr

/-- Art. 4:144–4:147: is de executeur bevoegd? `metBeheer`: de erflater beperkte de taak niet. -/
@[artikel "4:144" 1, artikel "4:145" 2, artikel "4:146" 1, artikel "4:147" 1]
def Executeurshandeling.bevoegd (metBeheer : Bool) : Executeurshandeling → Bool
  | .beheren | .schuldenVoldoen | .erfgenamenVertegenwoordigen | .boedelnotarisAanwijzen => metBeheer
  | .teGeldeMaken nodig => metBeheer && nodig
  | .verdelen => false

/-- **De executeur mag het huis verkopen als dat voor de schulden nodig is, maar niet beslissen wie wat krijgt.** -/
theorem art4_144_nietVerdelen (b : Bool) : Executeurshandeling.verdelen.bevoegd b = false ∧ (Executeurshandeling.teGeldeMaken true).bevoegd true = true ∧ (Executeurshandeling.teGeldeMaken false).bevoegd true = false := ⟨rfl, rfl, rfl⟩

/-- Een percent van een bedrag. -/
def eenPercent (bedrag : Nat) : Nat := bedrag / 100

/-- Art. 4:144 lid 2 en 3: het loon van alle executeurs samen: eenmalig een procent van het vermogen op de sterfdag, tenzij de uiterste wil anders zegt of de kantonrechter het bij onvoorziene omstandigheden anders regelt (art. 4:159 lid 3). -/
@[artikel "4:144" 2, artikel "4:144" 3, artikel "4:159" 3]
def executeursloon (vermogenOpSterfdag : Nat) (uitersteWil kantonrechter : Option Nat) : Nat := kantonrechter.getD (uitersteWil.getD (eenPercent vermogenOpSterfdag))

/-- Art. 4:159 lid 2: het loon gelijk over de beheerders verdeeld, als wil, rechter of afspraak niets anders zeggen. -/
@[artikel "4:144" 3, artikel "4:159" 2, artikel "4:142" 3]
def loonPerBeheerder (loon aantal : Nat) : Nat := loon / aantal

/-- **Bij een vermogen van € 400.000 krijgen twee executeurs samen € 4.000, ieder € 2.000**, hoe lang het ook duurt. -/
theorem art4_144_loon : executeursloon 400000 none none = 4000 ∧ loonPerBeheerder (executeursloon 400000 none none) 2 = 2000 ∧ executeursloon 400000 (some 0) none = 0 ∧ executeursloon 400000 (some 0) (some 1500) = 1500 := by decide

/-- Art. 4:145 lid 1: kan een erfgenaam over een goed van de nalatenschap of zijn aandeel daarin beschikken? Zolang de executeur beheert, alleen met diens medewerking of een machtiging van de kantonrechter. Dat geldt ook al vóór de aanvaarding, tenzij de executeur de benoeming afwijst. -/
@[artikel "4:145" 1]
def art4_145_erfgenaamBeschikt (executeurMetBeheerBenoemd nietAanvaard beheerGeeindigd medewerkingOfMachtiging : Bool) : Bool :=
  !executeurMetBeheerBenoemd || nietAanvaard || beheerGeeindigd || medewerkingOfMachtiging

/-- **Een erfgenaam kan de auto niet snel verkopen voordat de executeur begint**: de blokkade werkt vanaf de benoeming in het testament. -/
theorem art4_145_auto : art4_145_erfgenaamBeschikt true false false false = false ∧ art4_145_erfgenaamBeschikt true true false false = true ∧ art4_145_erfgenaamBeschikt true false false true = true ∧ art4_145_erfgenaamBeschikt true false true false = true := by decide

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
  nodigVoorSchuldenOfLasten : Bool
  /-- Lid 3: het testament eist toestemming van de erfgenamen. -/
  toestemmingVoorgeschreven : Bool := false
  toestemmingErfgenamen : Bool := false
  machtigingKantonrechter : Bool := false
  /-- Lid 2: een erfgenaam of vruchtgebruiker van de nalatenschap (lid 4) heeft bezwaar. -/
  bezwaar : Bool := false
  /-- Hij kreeg de gelegenheid de kantonrechter te laten beslissen. -/
  gelegenheidGegeven : Bool := false
  /-- De erflater stelde de executeur vrij van het overleg. -/
  overlegUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:147: handelt hij met deze verkoop zoals het hoort? -/
@[artikel "4:147" 1, artikel "4:147" 2, artikel "4:147" 3, artikel "4:147" 4]
def Tegeldemaking.correct (t : Tegeldemaking) : Bool :=
  (Executeurshandeling.teGeldeMaken t.nodigVoorSchuldenOfLasten).bevoegd true && (!t.toestemmingVoorgeschreven || t.toestemmingErfgenamen || t.machtigingKantonrechter) &&
    (t.overlegUitgesloten || !t.bezwaar || t.gelegenheidGegeven)

/-- **Bezwaar van een kind houdt de verkoop van de caravan niet tegen, maar geeft het wel de kans naar de kantonrechter te gaan.** -/
theorem art4_147_caravan : ({ nodigVoorSchuldenOfLasten := true, bezwaar := true } : Tegeldemaking).correct = false ∧ ({ nodigVoorSchuldenOfLasten := true, bezwaar := true, gelegenheidGegeven := true } : Tegeldemaking).correct = true ∧
    ({ nodigVoorSchuldenOfLasten := true, toestemmingVoorgeschreven := true } : Tegeldemaking).correct = false ∧ ({ nodigVoorSchuldenOfLasten := false, toestemmingErfgenamen := true } : Tegeldemaking).correct = false := by decide

/-- Art. 4:148 en 4:152: aan wie de executeur alle gewenste inlichtingen geeft. De echtgenoot met vruchtgebruik uit titel 3, afdeling 2, telt hier als erfgenaam; andere legatarissen of legitimarissen niet. -/
@[artikel "4:148", artikel "4:152"]
def art4_148_inlichten (isErfgenaam echtgenootMetVruchtgebruik : Bool) : Bool := isErfgenaam || echtgenootMetVruchtgebruik

/-- **Een onterfde weduwe die van het huis vruchtgebruik heeft, kan de executeur om uitleg vragen**, en met de erfgenamen zijn beheer beëindigen. -/
theorem art4_152_weduwe : art4_148_inlichten false true = true ∧ art4_148_inlichten false false = false := by decide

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

/-- Art. 4:149 lid 1 en 4:164 lid 1: eindigt de taak hierdoor? Dat iemand zorgverlener wordt, is geen einde; en een bewindvoerder blijft bij vereffening aan. -/
@[artikel "4:149" 1, artikel "4:164" 1]
def Beheerderseinde.eindigt (w : Nalatenschapsbeheerder) : Beheerderseinde → Bool
  | .beletsel b => b != .zorgverlener
  | .vereffeningVerplicht => w == .executeur
  | _ => true

/-- **Aanvaardt één erfgenaam beneficiair en moet er worden vereffend, dan is de executeur zijn taak kwijt; de bewindvoerder over een legaat niet.** -/
theorem art4_149_vereffening : Beheerderseinde.vereffeningVerplicht.eindigt .executeur = true ∧ Beheerderseinde.vereffeningVerplicht.eindigt .bewindvoerder = false ∧ (Beheerderseinde.beletsel .failliet).eindigt .executeur = true := by decide

/-- Wie om ontslag kan vragen (art. 4:149 lid 2 en 4:164 lid 2). -/
@[artikel "4:149" 2, artikel "4:164" 2, artikel "4:206" 5]
inductive Ontslagverzoeker where
  | zelf
  /-- Een mede-executeur, medebewindvoerder of medevereffenaar. -/
  | medebeheerder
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

/-- **Wie als executeur ontslag neemt, moet lekkende daken nog laten repareren tot er een opvolger is**; gaat hij failliet, dan is dat voor zijn curator. -/
theorem art4_149_lek (k : Bool) : Beheerderseinde.ontslag.waarnemer k = some .gewezenBeheerder ∧ (Beheerderseinde.beletsel .failliet).waarnemer true = some .curator ∧ Beheerderseinde.dood.waarnemer false = none := by cases k <;> decide

/-- De stand van de afwikkeling (art. 4:150). -/
@[artikel "4:150" 1, artikel "4:150" 2, artikel "4:150" 3]
structure Afwikkeling where
  overleden : Dag
  /-- De dag waarop een executeur de nalatenschap in beheer kon nemen. -/
  beheerMogelijkSinds : Dag
  /-- De schulden zijn betaald en lasten nagekomen die nu tot zijn taak horen of nog binnen een jaar na het overlijden daartoe kunnen gaan horen. -/
  allesVoldaan : Bool
  /-- Lid 3: de erfgenamen gaven hem genoeg middelen voor de rest. -/
  middelenVerschaft : Bool := false
  /-- De kantonrechter verlengde de termijn tot en met deze dag, ook achteraf. -/
  verlengdTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:150 lid 2 onder b: de laatste dag waarop hij na het begin mag blijven beheren als de erfgenamen dat niet meer willen: een jaar en zes maanden. -/
@[artikel "4:150" 2]
def Afwikkeling.beheerTot (a : Afwikkeling) : Dag := a.verlengdTot.getD (maandenLater a.beheerMogelijkSinds 18)

/-- Art. 4:150 lid 2 en 3: kunnen de erfgenamen (en de echtgenoot van art. 4:152) het beheer nu beëindigen? -/
@[artikel "4:150" 2, artikel "4:150" 3, artikel "4:152"]
def Afwikkeling.erfgenamenKunnenBeeindigen (a : Afwikkeling) (op : Dag) : Bool := a.allesVoldaan || a.middelenVerschaft || decide (a.beheerTot < op)

/-- **Na anderhalf jaar kunnen de erfgenamen de executeur het beheer afnemen, ook als hij niet klaar is**, tenzij de kantonrechter hem meer tijd gaf. Dat geldt nog als die tijd pas later is gegeven. -/
theorem art4_150_anderhalfJaar : let a : Afwikkeling := { overleden := Datum.nr ⟨2025, 1, 5⟩, beheerMogelijkSinds := Datum.nr ⟨2025, 2, 1⟩, allesVoldaan := false }
    a.erfgenamenKunnenBeeindigen (Datum.nr ⟨2026, 8, 1⟩) = false ∧ a.erfgenamenKunnenBeeindigen (Datum.nr ⟨2026, 8, 2⟩) = true ∧
    { a with verlengdTot := some (Datum.nr ⟨2027, 2, 1⟩) }.erfgenamenKunnenBeeindigen (Datum.nr ⟨2026, 8, 2⟩) = false ∧ { a with middelenVerschaft := true }.erfgenamenKunnenBeeindigen (Datum.nr ⟨2025, 3, 1⟩) = true := by decide +kernel

/-- Art. 4:150 lid 1 en 4 en 4:151: wat de executeur doet als zijn taak klaar is. -/
@[artikel "4:150" 1, artikel "4:150" 4, artikel "4:151"]
inductive Afronding where
  /-- De goederen ter beschikking van de erfgenamen stellen. -/
  | aanErfgenamen
  /-- Erfgenamen opsporen of afgeven aan de Staat, met art. 4:225 en 4:226. -/
  | zoalsVereffenaar
  deriving DecidableEq, Repr

@[artikel "4:150" 1, artikel "4:150" 4]
def art4_150_afronding (alleErfgenamenBekend allenBereid : Bool) : Afronding := if alleErfgenamenBekend && allenBereid then .aanErfgenamen else .zoalsVereffenaar

/-- Art. 4:151, 4:207 en 4:165: aan wie de gewezen beheerder rekening en verantwoording aflegt: aan wie na hem beheert, op de wijze van een bewindvoerder. -/
@[artikel "4:151", artikel "4:161" 1, artikel "4:207"]
def rekeningAan (opvolger : Option String) : String := opvolger.getD "de erfgenamen"

/-- **Ook een vriendschappelijke executeur moet aan het eind verantwoording afleggen**: aan de vereffenaar als die hem opvolgt, anders aan de erfgenamen. -/
theorem art4_151_rekening : rekeningAan none = "de erfgenamen" ∧ rekeningAan (some "vereffenaar") = "vereffenaar" ∧ art4_150_afronding true false = .zoalsVereffenaar ∧ art4_150_afronding true true = .aanErfgenamen := by decide

/-- Zonder bezwaar is geen gang naar de kantonrechter nodig, en stelde de erflater hem vrij van overleg, dan ook met bezwaar niet. -/
theorem art4_147_vrijgesteld : ({ nodigVoorSchuldenOfLasten := true } : Tegeldemaking).correct = true ∧ ({ nodigVoorSchuldenOfLasten := true, bezwaar := true, overlegUitgesloten := true } : Tegeldemaking).correct = true := by decide

end Wetgeving.BurgerlijkWetboek
