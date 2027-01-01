import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Opstal

/-!
# Burgerlijk Wetboek Boek 5, titel 9, afdeling 1: appartementsrechten (art. 5:106–5:123)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Een appartementsrecht is een aandeel in de goederen van de splitsing (`Appartementsrecht.goed`), dus of het een registergoed is volgt uit Boek 3. De gemeenschap van appartementseigenaars valt pas na opheffing onder titel 7 van Boek 3
(art. 3:189). Schulden worden verdeeld met `Appartementsverdeling`. De vereniging van eigenaars staat in `VerenigingVanEigenaars.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Splitsen (art. 5:106, 5:107 en 5:109) -/

/-- Wat er wordt gesplitst (art. 5:106 lid 1–3 en 6). Een groep gebouwen in één splitsing telt als gebouw. -/
@[artikel "5:106" 1, artikel "5:106" 2, artikel "5:106" 3, artikel "5:106" 6]
inductive Splitsingsobject where
  /-- Lid 1: een gebouw met toebehoren en de grond erbij. `nogTeStichten`: art. 5:107, met het oog op een te bouwen of te wijzigen gebouw. -/
  | gebouwMetGrond (nogTeStichten : Bool)
  /-- Lid 2: een stuk grond. -/
  | grond
  /-- Lid 3: een appartementsrecht (ondersplitsing); `akteVerbiedt`: de splitsingsakte bepaalt anders. -/
  | appartementsrecht (akteVerbiedt : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:106 lid 7: hoe de grondeigenaar op het verzoek om toestemming reageert. -/
@[artikel "5:106" 7]
inductive Splitsingstoestemming where
  | gegeven
  /-- Hij weigert. Of dat zonder redelijke grond is en of dat `kennelijk` zo is, oordeelt de rechter. -/
  | geweigerd (zonderRedelijkeGrond kennelijk : Bool)
  | geenVerklaring
  deriving DecidableEq, Repr

/-- Art. 5:106 lid 7: alleen een weigering "kennelijk zonder redelijke grond" is te vervangen. Dat woord staat niet in art. 5:91 lid 4, 5:121 lid 1 en 5:140 lid 1, die verder dezelfde regel geven (`Toestemming`). -/
@[artikel "5:106" 7]
def Splitsingstoestemming.alsToestemming : Splitsingstoestemming → Toestemming
  | .gegeven => .gegeven
  | .geweigerd zonderGrond kennelijk => .geweigerd (zonderGrond && kennelijk)
  | .geenVerklaring => .geenVerklaring

/-- Art. 5:106 lid 1–3 en 7 en 5:107: mag wie dit recht heeft splitsen? Een erfpachter of opstaller heeft toestemming van de grondeigenaar nodig, of een machtiging. -/
@[artikel "5:106" 1, artikel "5:106" 2, artikel "5:106" 3, artikel "5:106" 7, artikel "5:107"]
def Splitsingsobject.magSplitsen (o : Splitsingsobject) (r : Recht) (t : Splitsingstoestemming) (machtigingVerleend : Bool) : Bool := match o with
  | .appartementsrecht verbiedt => r == .appartementsrecht && !verbiedt
  | _ => match r with
    | .eigendom => true
    | .erfpacht | .opstal => t.alsToestemming.voldoende machtigingVerleend
    | _ => false

/-- **Een eigenaar splitst zijn pand zonder iemand iets te vragen, ook al moet het nog worden gebouwd; een erfpachter heeft de grondeigenaar nodig en een vruchtgebruiker kan het nooit.** Een appartement is zelf weer te splitsen, tenzij de akte dat verbiedt. -/
theorem art5_106_wieSplitst (t : Splitsingstoestemming) (m b : Bool) : (Splitsingsobject.gebouwMetGrond b).magSplitsen .eigendom t m = true ∧ (Splitsingsobject.gebouwMetGrond b).magSplitsen .erfpacht (.geweigerd false false) m = false ∧
    Splitsingsobject.grond.magSplitsen .opstal .geenVerklaring true = true ∧ Splitsingsobject.grond.magSplitsen .vruchtgebruik t m = false ∧ (Splitsingsobject.appartementsrecht false).magSplitsen .appartementsrecht t m = true ∧
    (Splitsingsobject.appartementsrecht true).magSplitsen .appartementsrecht t m = false ∧ (Splitsingsobject.gebouwMetGrond b).magSplitsen .erfpacht .gegeven m = true := by
  refine ⟨rfl, by cases m <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Over de redenen van de grondeigenaar mag twijfel bestaan**: is zijn weigering onredelijk maar niet kennelijk, dan kan de rechter haar bij een splitsing niet vervangen (art. 5:106 lid 7), en bij een verandering in de flat wel (art. 5:121 lid 1).
Ook een kennelijk onredelijke weigering vraagt nog een verleende machtiging. -/
theorem art5_106_lid7_kennelijk (o : Bool) : let s := Splitsingsobject.gebouwMetGrond o
    s.magSplitsen .erfpacht (.geweigerd true false) true = false ∧ s.magSplitsen .erfpacht (.geweigerd true true) true = true ∧ s.magSplitsen .erfpacht (.geweigerd false true) true = false ∧ s.magSplitsen .erfpacht (.geweigerd true true) false = false ∧
    (Toestemming.geweigerd true).voldoende true = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Is dit de kantonrechter die in deze titel beslist? Steeds die van het arrondissement "waarin het gebouw of het grootste gedeelte daarvan is gelegen". `ligging`: hoeveel van het gebouw in elk arrondissement ligt. Zijn twee delen even groot, dan kan het in beide, zoals bij art. 5:91
lid 4 (`grootsteGedeelteIn`). -/
@[artikel "5:106" 7, artikel "5:120" 3, artikel "5:121" 1, artikel "5:127a" 1, artikel "5:128" 2, artikel "5:138", artikel "5:140" 1, artikel "5:140a" 1, artikel "5:144" 1]
def gebouwKantonrechter (ligging : List (String × Nat)) (arrondissement : String) : Bool := (grootsteGedeelteIn ligging).contains arrondissement

/-- **Ligt een complex op de grens, dan beslist de rechter van het grootste stuk**, in welke volgorde de delen ook staan. -/
theorem gebouwKantonrechter_grens : gebouwKantonrechter [("Rotterdam", 30), ("Den Haag", 70)] "Den Haag" = true ∧ gebouwKantonrechter [("Den Haag", 70), ("Rotterdam", 30)] "Rotterdam" = false ∧ gebouwKantonrechter [("Rotterdam", 1)] "Amsterdam" = false := by decide

/-- Een gedeelte waarvan een appartementseigenaar het uitsluitend gebruik krijgt (art. 5:106 lid 4). -/
@[artikel "5:106" 4]
structure Privegedeelte where
  /-- Een gedeelte van een gebouw; anders van een stuk grond. -/
  inGebouw : Bool
  /-- Blijkens de inrichting bestemd om als afzonderlijk geheel te worden gebruikt. -/
  blijktUitInrichting : Bool
  /-- Alleen bij een stuk grond (lid 2) is ook aanduiding genoeg, zoals witte strepen. -/
  blijktUitAanduiding : Bool := false
  deriving DecidableEq, Repr

@[artikel "5:106" 4]
def Privegedeelte.kan (p : Privegedeelte) : Bool := p.blijktUitInrichting || (!p.inGebouw && p.blijktUitAanduiding)

/-- **Parkeerplaatsen op een terrein kunnen met strepen worden afgebakend, een kamer in een gebouw niet.** -/
theorem art5_106_strepen : Privegedeelte.kan ⟨false, false, true⟩ = true ∧ Privegedeelte.kan ⟨true, false, true⟩ = false ∧ Privegedeelte.kan ⟨true, true, false⟩ = true := by decide

/-- Een appartementsrecht (art. 5:106 lid 4 en 5): een aandeel in een goed van de splitsing, met het gebruik van een gedeelte. De eigenaar is de appartementseigenaar. -/
@[artikel "5:106" 4, artikel "5:106" 5]
structure Appartementsrecht where
  eigenaar : String
  /-- Het gesplitste recht: eigendom, erfpacht of opstal op grond met gebouw, of een appartementsrecht. -/
  inGoed : Goed
  gedeelte : Privegedeelte
  /-- Lid 4, tweede zin: mede het uitsluitend gebruik van een stuk van de grond bij het gebouw, zoals een tuin. -/
  metGrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:106 lid 4: kan dit een appartementsrecht zijn? Het gedeelte moet als afzonderlijk geheel zijn bestemd. Grond kan daar alleen bij een gebouw bij komen; voor die grond stelt de tweede zin de eis van inrichting niet. -/
@[artikel "5:106" 4]
def Appartementsrecht.kan (a : Appartementsrecht) : Bool := a.gedeelte.kan && (!a.metGrond || a.gedeelte.inGebouw)

/-- **De tuin kan bij de benedenwoning horen, ook zonder hek**, maar een tuin maakt van een kamer zonder eigen inrichting nog geen appartement. -/
theorem art5_106_lid4_tuin (e : String) (g : Goed) : Appartementsrecht.kan { eigenaar := e, inGoed := g, gedeelte := ⟨true, true, false⟩, metGrond := true } = true ∧ Appartementsrecht.kan { eigenaar := e, inGoed := g, gedeelte := ⟨true, false, true⟩, metGrond := true } = false ∧
    Appartementsrecht.kan { eigenaar := e, inGoed := g, gedeelte := ⟨false, false, true⟩ } = true ∧ Appartementsrecht.kan { eigenaar := e, inGoed := g, gedeelte := ⟨false, false, true⟩, metGrond := true } = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 5:106 lid 4 en 5:117 lid 1: het appartementsrecht als goed. -/
@[artikel "5:106" 4, artikel "5:117" 1]
def Appartementsrecht.goed (a : Appartementsrecht) : Goed := .aandeel a.inGoed

/-- **Een appartement koopt men bij de notaris, zoals een huis**: het aandeel volgt het goed waar het in zit, ook bij erfpacht en ook na ondersplitsing (art. 3:96). -/
theorem art5_117_registergoed (e : String) (p : Privegedeelte) (t : Bool) (o : Leveringsomstandigheden) : (Appartementsrecht.goed ⟨e, voorbeeldGrond, p, t⟩).levering o = [.akteEnInschrijving] ∧
    (Appartementsrecht.goed ⟨e, .beperktRecht .erfpacht voorbeeldGrond, p, t⟩).levering o = [.akteEnInschrijving] ∧ (Appartementsrecht.goed ⟨e, .aandeel voorbeeldGrond, p, t⟩).registergoed = true :=
  ⟨(art3_89_registergoed _ o).1 rfl, (art3_89_registergoed _ o).1 rfl, rfl⟩

/-! ## De akte van splitsing (art. 5:109–5:112) -/

/-- Wat het reglement moet inhouden (art. 5:112 lid 1). -/
@[artikel "5:112" 1]
inductive Reglementsonderdeel where
  /-- a -/
  | gezamenlijkeSchulden
  /-- b -/
  | exploitatierekeningEnBijdragen
  /-- c -/
  | gebruikGemeenschappelijkeGedeelten
  /-- d -/
  | verzekering
  /-- e: de oprichting van de vereniging van eigenaars, met haar statuten. -/
  | vereniging
  deriving DecidableEq, Repr

def Reglementsonderdeel.alle : List Reglementsonderdeel := [.gezamenlijkeSchulden, .exploitatierekeningEnBijdragen, .gebruikGemeenschappelijkeGedeelten, .verzekering, .vereniging]

/-- De statuten van een vereniging van eigenaars (art. 5:112 lid 2). -/
@[artikel "5:112" 2]
structure VveStatuten where
  naam : String
  zetel : Option String
  /-- De naam vermeldt de ligging van het gebouw of de grond. -/
  liggingInNaam : Bool
  doel : Bool := true
  /-- Onder c: periodieke bijdragen, ten minste jaarlijks. -/
  jaarlijkseBijdragen : Bool := true
  /-- Onder d: de wijze van bijeenroeping en het aantal stemmen van ieder. -/
  bijeenroepingEnStemmen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:112 lid 2 onder a: de naam begint met "Vereniging van Eigenaars" of de afkorting "V. v. E.". -/
@[artikel "5:112" 2]
def vveNaamBegin (naam : String) : Bool := ["Vereniging van Eigenaars", "V. v. E."].any fun b => b.toList.isPrefixOf naam.toList

/-- Art. 5:112 lid 2: voldoen de statuten? -/
@[artikel "5:112" 2]
def VveStatuten.volledig (s : VveStatuten) : Bool := vveNaamBegin s.naam && s.liggingInNaam && s.zetel.isSome && s.doel && s.jaarlijkseBijdragen && s.bijeenroepingEnStemmen

/-- **"VvE Dorpsstraat 1" voldoet naar de letter niet**: de wet schrijft de afkorting met punten en spaties voor. -/
theorem art5_112_afkorting : vveNaamBegin "VvE Dorpsstraat 1" = false ∧ vveNaamBegin "V. v. E. Dorpsstraat 1" = true ∧ vveNaamBegin "Vereniging van Eigenaars Dorpsstraat 1" = true := by decide

/-- **Elk onderdeel van art. 5:112 lid 2 is verplicht**: zonder ligging, zetel, doel, jaarlijkse bijdragen of stemregeling voldoen de statuten niet. -/
theorem art5_112_elkOnderdeel : let s : VveStatuten := { naam := "Vereniging van Eigenaars Dorpsstraat 1", zetel := some "Spijkenisse", liggingInNaam := true }
    s.volledig = true ∧ VveStatuten.volledig { s with naam := "Flatclub" } = false ∧ VveStatuten.volledig { s with liggingInNaam := false } = false ∧ VveStatuten.volledig { s with zetel := none } = false ∧
    VveStatuten.volledig { s with doel := false } = false ∧ VveStatuten.volledig { s with jaarlijkseBijdragen := false } = false ∧ VveStatuten.volledig { s with bijeenroepingEnStemmen := false } = false := by decide

/-- Een akte van splitsing met haar tekening (art. 5:109 lid 2 en 3, 5:111 en 5:112). -/
@[artikel "5:109" 2, artikel "5:109" 3, artikel "5:111"]
structure Splitsingsakte where
  /-- Art. 5:109 lid 1. -/
  notarieel : Bool := true
  ingeschreven : Bool := true
  /-- Art. 5:109 lid 2: een tekening met de begrenzing, volgens de eisen van de Kadasterwet. Zij hoort bij de akte (lid 3). -/
  tekeningVoldoet : Bool := true
  /-- Art. 5:111 onder a. -/
  ligging : Bool := true
  /-- Onder b: de omschrijving, die naar de tekening mag verwijzen, en bij welk recht elk gedeelte hoort. -/
  omschrijvingGedeelten : Bool := true
  /-- Onder c. -/
  kadastraleAanduidingEnEigenaar : Bool := true
  /-- Onder d: wat het reglement zelf regelt. -/
  reglement : List Reglementsonderdeel
  /-- Onder d: wat een modelreglement regelt dat in de registers ter plaatse is ingeschreven en nauwkeurig is aangeduid. -/
  modelreglement : List Reglementsonderdeel := []
  statuten : Option VveStatuten
  deriving DecidableEq, Repr

vereist Kadasterwet voor Splitsingsakte omdat "art. 5:109 lid 2: de eisen aan de tekening bij de akte van splitsing"

/-- Art. 5:111 en 5:112 lid 1 en 2: voldoet de inhoud? De eisen aan de tekening staan in art. 5:109 lid 2 en tellen hier niet mee; verwijst de omschrijving naar een tekening waaruit de grenzen niet blijken, dan is `omschrijvingGedeelten` onwaar. -/
@[artikel "5:111", artikel "5:112" 1]
def Splitsingsakte.inhoudVoldoet (a : Splitsingsakte) : Bool := a.ligging && a.omschrijvingGedeelten && a.kadastraleAanduidingEnEigenaar &&
  Reglementsonderdeel.alle.all (fun o => a.reglement.contains o || a.modelreglement.contains o) && a.statuten.any (·.volledig)

/-- Art. 5:109 lid 2, 5:111 en 5:112 lid 1 en 2: voldoet de akte met haar tekening? -/
@[artikel "5:109" 2, artikel "5:109" 3, artikel "5:111", artikel "5:112" 1]
def Splitsingsakte.voldoet (a : Splitsingsakte) : Bool := a.tekeningVoldoet && a.inhoudVoldoet

/-- Art. 5:109 lid 1 en 5:107: bestaan de appartementsrechten? Zij ontstaan bij de inschrijving, ook als het gebouw er nog niet staat. -/
@[artikel "5:109" 1, artikel "5:107"]
def Splitsingsakte.ontstaan (a : Splitsingsakte) (_gebouwStaatEr : Bool) : Bool := a.notarieel && a.ingeschreven

def voorbeeldVveStatuten : VveStatuten := { naam := "Vereniging van Eigenaars Dorpsstraat 1", zetel := some "Spijkenisse", liggingInNaam := true }

/-- **Een appartement op papier is al een appartement**: zodra de akte is ingeschreven bestaat het recht, ook voor de eerste paal. En ontbreekt er iets in de akte, zoals de verzekering, dan bestaat het ook; de rechter kan dan wel wijziging bevelen
(art. 5:144 lid 1 onder a). Een modelreglement mag het gat vullen. -/
theorem art5_111_gat : let a : Splitsingsakte := { reglement := [.gezamenlijkeSchulden, .exploitatierekeningEnBijdragen, .gebruikGemeenschappelijkeGedeelten, .vereniging], statuten := some voorbeeldVveStatuten }
    a.voldoet = false ∧ a.ontstaan false = true ∧ Splitsingsakte.voldoet { a with modelreglement := [.verzekering] } = true ∧ Splitsingsakte.ontstaan { a with ingeschreven := false } true = false := by decide

/-- **Ook elk onderdeel van de akte zelf is verplicht** (art. 5:111). Zonder goede tekening, ligging, omschrijving, kadastrale aanduiding of statuten voldoet zij niet. -/
theorem art5_111_elkOnderdeel : let a : Splitsingsakte := { reglement := Reglementsonderdeel.alle, statuten := some voorbeeldVveStatuten }
    a.voldoet = true ∧ Splitsingsakte.voldoet { a with tekeningVoldoet := false } = false ∧ Splitsingsakte.voldoet { a with ligging := false } = false ∧ Splitsingsakte.voldoet { a with omschrijvingGedeelten := false } = false ∧
    Splitsingsakte.voldoet { a with kadastraleAanduidingEnEigenaar := false } = false ∧ Splitsingsakte.voldoet { a with statuten := none } = false ∧ Splitsingsakte.ontstaan { a with notarieel := false } true = false := by decide

/-- Art. 5:110: een splitsing door een onbevoegde wordt geldig door een geldige overdracht van of vestiging op een appartementsrecht. Elk gebrek wordt geheeld als iemand een appartementsrecht door verjaring verkrijgt. -/
@[artikel "5:110" 1, artikel "5:110" 2]
def splitsingGeldig (bevoegd andersGebrek geldigeOverdrachtOfVestiging verkregenDoorVerjaring : Bool) : Bool :=
  verkregenDoorVerjaring || ((bevoegd || geldigeOverdrachtOfVestiging) && !andersGebrek)

/-- **Koopt iemand een appartement van een verkoper die niet mocht splitsen, en is die koop zelf geldig, dan is de hele splitsing gered**, ook voor de andere appartementen. Een gebrek in de akte wordt zo niet hersteld, door verjaring wel. -/
theorem art5_110_gered : splitsingGeldig false false false false = false ∧ splitsingGeldig false false true false = true ∧ splitsingGeldig false true true false = false ∧ splitsingGeldig false true false true = true := by decide

/-- Wat het reglement verder kan inhouden (art. 5:112 lid 3 en 4). -/
@[artikel "5:112" 3, artikel "5:112" 4]
inductive Reglementskeuze where
  /-- Lid 3: het lidmaatschap van een andere vereniging of coöperatie; `volgensDieStatuten`: het past bij de statuten daarvan. -/
  | anderLidmaatschap (volgensDieStatuten : Bool)
  /-- Lid 4: regels over het gebruik van de privégedeelten. -/
  | gebruikPrivegedeelten
  /-- Lid 4: de vergadering kan om gewichtige redenen het gebruik ontzeggen; `redenenInReglement`: die redenen staan nader in het reglement. -/
  | ontzegging (redenenInReglement : Bool)
  deriving DecidableEq, Repr

@[artikel "5:112" 3, artikel "5:112" 4]
def Reglementskeuze.kan : Reglementskeuze → Bool
  | .anderLidmaatschap b | .ontzegging b => b
  | .gebruikPrivegedeelten => true

/-- Art. 5:120 lid 1 en 2: mag de eigenaar of een gebruiker het privégedeelte gebruiken? Het reglement kan regels geven (art. 5:112 lid 4); die gelden ook voor een gebruiker. `ontzegd`: de vergadering ontzegde het gebruik om een reden uit het reglement. -/
@[artikel "5:120" 1, artikel "5:120" 2]
def art5_120_magGebruiken (volgensReglement : Bool) (ontzegd : Option Reglementskeuze) : Bool := volgensReglement && !ontzegd.any (·.kan)

/-- **Een eigenaar kan uit zijn eigen appartement worden gezet, maar alleen om redenen die in het reglement staan.** -/
theorem art5_120_uitgezet : art5_120_magGebruiken true (some (.ontzegging true)) = false ∧ art5_120_magGebruiken true (some (.ontzegging false)) = true ∧ art5_120_magGebruiken true none = true ∧ art5_120_magGebruiken false none = false := by decide

/-- **Het reglement mag altijd regels geven over de privégedeelten**, maar een lidmaatschap van een andere vereniging alleen als dat bij haar statuten past, en een ontzegging alleen om redenen die erin staan (art. 5:112 lid 3 en 4). -/
theorem art5_112_lid3_lid4 (b : Bool) : Reglementskeuze.gebruikPrivegedeelten.kan = true ∧ (Reglementskeuze.anderLidmaatschap b).kan = b ∧ (Reglementskeuze.ontzegging b).kan = b := ⟨rfl, rfl, rfl⟩

/-! ## Aandelen en schulden (art. 5:113, 5:115 en 5:116) -/

/-- De appartementen met hun breukdeel. Zonder andere verhouding in de akte (aandelen) of het reglement (schulden) is ieders deel gelijk (art. 5:113 lid 1 en 2). -/
@[artikel "5:113" 1, artikel "5:113" 2]
structure Appartementsverdeling where
  eigenaars : List String
  /-- Een andere verhouding: voor de aandelen uit de akte, voor schulden en kosten uit het reglement. -/
  afwijkend : Option (List Nat) := none
  deriving DecidableEq, Repr

@[artikel "5:113" 1, artikel "5:113" 2]
def Appartementsverdeling.delen (v : Appartementsverdeling) : List Nat := v.afwijkend.getD (v.eigenaars.map fun _ => 1)

/-- Art. 5:113 lid 1, tweede zin: vermeldt de akte wat zij moet vermelden? Wijken de aandelen af, dan blijkt eruit "op welke grondslag die verhouding berust", zoals de oppervlakte. Voor de verdeling van schulden en kosten (lid 2) geldt die eis niet. -/
@[artikel "5:113" 1]
def Appartementsverdeling.grondslagBlijkt (v : Appartementsverdeling) (grondslag : Option String) : Bool := v.afwijkend.isNone || grondslag.isSome

/-- **Krijgt het penthouse een groter aandeel, dan moet de akte zeggen waarom**; bij gelijke aandelen hoeft dat niet. -/
theorem art5_113_grondslag (es : List String) (d : List Nat) (g : String) : Appartementsverdeling.grondslagBlijkt ⟨es, some d⟩ none = false ∧ Appartementsverdeling.grondslagBlijkt ⟨es, some d⟩ (some g) = true ∧ Appartementsverdeling.grondslagBlijkt ⟨es, none⟩ none = true := ⟨rfl, rfl, rfl⟩

/-- Art. 5:113 lid 2: wat ieder bijdraagt in schulden en kosten. -/
@[artikel "5:113" 2]
def Appartementsverdeling.bijdragen (v : Appartementsverdeling) (bedrag : Nat) : List Nat := evenredig bedrag v.delen

/-- **Zonder afspraak betaalt de studio evenveel als het penthouse.** Het reglement kan een andere verdeling geven, en samen betalen zij nooit meer dan de schuld. -/
theorem art5_113_penthouse (v : Appartementsverdeling) (b : Nat) : (Appartementsverdeling.mk ["studio", "penthouse"] none).bijdragen 100000 = [50000, 50000] ∧ (Appartementsverdeling.mk ["studio", "penthouse"] (some [1, 4])).bijdragen 100000 = [20000, 80000] ∧
    (v.bijdragen b).sum ≤ b := ⟨by decide, by decide, evenredig_nietMeer b _⟩

/-- Zonder andere verhouding telt elk appartement voor één gelijk deel (art. 5:113 lid 1); met een andere verhouding gelden de delen uit de akte of het reglement. -/
theorem art5_113_gelijk (a b : String) (d : List Nat) : Appartementsverdeling.delen ⟨[a, b], none⟩ = [1, 1] ∧ Appartementsverdeling.delen ⟨[a, b], some d⟩ = d := ⟨rfl, rfl⟩

/-- Een schuld waarvoor de eigenaars gezamenlijk aansprakelijk zijn (art. 5:113 lid 3 en 4) of een schuld van de vereniging (lid 5). De verdeling is bij beide gelijk. -/
@[artikel "5:113" 3, artikel "5:113" 4, artikel "5:113" 5, artikel "5:113" 6]
structure Appartementsschuld where
  bedrag : Nat
  /-- Een geldlening van art. 5:126 lid 4. Die schuld is deelbaar (lid 6). -/
  geldlening : Bool := false
  /-- De prestatie is deelbaar. -/
  deelbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:113 lid 6: de schuld uit een geldlening is altijd deelbaar. Leeskeuze: dat geldt ook voor de aansprakelijkheid voor schulden van de vereniging in lid 5, hoewel lid 6 alleen "de leden 2 en 3" noemt; de lening van art. 5:126 lid 4 is juist een schuld van de
vereniging. Andere lezing: bij lid 5 telt alleen of de prestatie zelf deelbaar is. Bij een geldschuld is dat gewoonlijk zo en is de uitkomst gelijk. -/
@[artikel "5:113" 6]
def Appartementsschuld.isDeelbaar (s : Appartementsschuld) : Bool := s.deelbaar || s.geldlening

/-- Art. 5:113 lid 3 en 5: waarvoor een schuldeiser elke eigenaar kan aanspreken: voor zijn deel, of bij een ondeelbare prestatie voor het geheel. Lid 4 en 5: de vereniging zelf is altijd voor het geheel verbonden. Eerst de eigenaars, dan de vereniging. -/
@[artikel "5:113" 3, artikel "5:113" 4, artikel "5:113" 5]
def Appartementsschuld.aanTeSpreken (s : Appartementsschuld) (v : Appartementsverdeling) : List Nat × Nat := (if s.isDeelbaar then v.bijdragen s.bedrag else v.eigenaars.map fun _ => s.bedrag, s.bedrag)

/-- Art. 5:113 lid 5: is iemand op `ontstaan` appartementseigenaar geweest, dan is hij verbonden voor een schuld van de vereniging. Bij een geldlening wordt hij bij overdracht ontslagen voor zover de schuld in de opgave aan de koper stond (art. 5:122 lid 5). Lid 5 gaat alleen over schulden van de vereniging. -/
@[artikel "5:113" 5]
def Appartementsschuld.oudEigenaarVerbonden (s : Appartementsschuld) (ontstaan eigenaarVan overgedragenOp : Dag) (deel opgegeven : Nat) : Nat :=
  if decide (eigenaarVan ≤ ontstaan) && decide (ontstaan ≤ overgedragenOp) then if s.geldlening then deel - opgegeven else deel else 0

/-- **Wie verkoopt, blijft aansprakelijk voor de oude dakrekening, maar niet voor de lening die in de opgave aan de koper stond.** Is de lening vergeten, dan zit de verkoper er nog aan vast. -/
theorem art5_113_lening (o e v : Dag) (d : Nat) (h1 : e ≤ o) (h2 : o ≤ v) : let lening : Appartementsschuld := { bedrag := 100000, geldlening := true, deelbaar := false }
    lening.oudEigenaarVerbonden o e v d d = 0 ∧ lening.oudEigenaarVerbonden o e v d 0 = d ∧ Appartementsschuld.oudEigenaarVerbonden { lening with geldlening := false } o e v d d = d ∧
    lening.aanTeSpreken ⟨["A", "B"], none⟩ = ([50000, 50000], 100000) ∧ Appartementsschuld.aanTeSpreken { lening with geldlening := false } ⟨["A", "B"], none⟩ = ([100000, 100000], 100000) := by
  refine ⟨by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by decide, by decide⟩

/-- **Alleen wie eigenaar was toen de schuld ontstond, zit eraan vast** (art. 5:113 lid 5): niet wie al had verkocht en niet wie pas later kocht. De dag van de koop en die van de verkoop tellen mee. -/
theorem art5_113_lid5_toenEigenaar (d : Nat) : let s : Appartementsschuld := { bedrag := 100000 }; let voor (ontstaan : Dag) := s.oudEigenaarVerbonden ontstaan 10 20 d 0
    voor 9 = 0 ∧ voor 10 = d ∧ voor 20 = d ∧ voor 21 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 5:115 lid 1: ieders deel in een canon of retributie die opeisbaar wordt nadat het recht in de splitsing is betrokken (`betrokken`: de dag van inschrijving). `none`: een eerdere termijn wordt niet verdeeld en blijft een schuld van wie toen erfpachter was. Leeskeuze: een
termijn die op de dag van inschrijving zelf opeisbaar wordt, is niet "daarna" opeisbaar. -/
@[artikel "5:115" 1]
def Appartementsverdeling.canondelen (v : Appartementsverdeling) (betrokken opeisbaar : Dag) (canon : Nat) : Option (List Nat) := if betrokken < opeisbaar then some (v.bijdragen canon) else none

/-- **De canon van vóór de splitsing blijft voor wie splitste.** Ingeschreven op 1 maart 2026: de termijn van 1 januari wordt niet verdeeld, die van 1 januari daarna wel. -/
theorem art5_115_lid1_daarna : let v : Appartementsverdeling := ⟨["A", "B"], none⟩; let i := Datum.nr ⟨2026, 3, 1⟩
    v.canondelen i (Datum.nr ⟨2026, 1, 1⟩) 1000 = none ∧ v.canondelen i i 1000 = none ∧ v.canondelen i (Datum.nr ⟨2027, 1, 1⟩) 1000 = some [500, 500] := by decide +kernel

/-- Art. 5:115 lid 2: de vereniging is hoofdelijk verbonden voor de canon of retributie die een eigenaar schuldig is. `delen`: ieders deel volgens `Appartementsverdeling.canondelen`. -/
@[artikel "5:115" 2]
def art5_115_verenigingBetaalt (v : Appartementsverdeling) (delen : Option (List Nat)) (onbetaaldDoor : List String) : Nat := (((v.eigenaars.zip (delen.getD [])).filter fun x => onbetaaldDoor.contains x.1).map (·.2)).sum

/-- De canon van een gesplitste erfpacht of opstal (art. 5:116). -/
@[artikel "5:116" 1, artikel "5:116" 2, artikel "5:116" 4]
structure Appartementscanon where
  /-- De termijnen van de gehele canon waarvan geen deel is betaald. -/
  geheelOnbetaald : List Canontermijn
  /-- De termijnen van het deel van dit ene appartement. -/
  deelOnbetaald : List Canontermijn
  deriving DecidableEq, Repr

/-- Art. 5:116 lid 7: mag de grondeigenaar het, na de wet en wat een beding in de akte erover zegt? Een beding dat hem meer toestaat dan dit artikel, is ten nadele van de appartementseigenaar en dus nietig; een beding dat hem minder toestaat, geldt. `none`: er is geen beding. -/
@[artikel "5:116" 7]
def art5_116_naBeding (volgensWet : Bool) (volgensBeding : Option Bool) : Bool := volgensWet && volgensBeding.getD true

/-- Art. 5:116 lid 1–3: de opzegging van de hele erfpacht door de eigenaar wegens de canon. Zij is alleen geldig als de gehele canon over twee opeenvolgende jaren onbetaald bleef. `ingeschrevenen`: de betekeningen aan beperkt gerechtigden en beslagleggers, ook die op één appartement (lid 3). -/
@[artikel "5:116" 1, artikel "5:116" 2, artikel "5:116" 3]
def Appartementscanon.opzegging (c : Appartementscanon) (op tegen : Dag) (ingeschrevenen : List (Option Dag)) : Erfpachtopzegging :=
  { grond := .tekortkoming c.geheelOnbetaald false, op, tegen, betekendAanIngeschrevenen := ingeschrevenen }

/-- Art. 5:116 lid 2 en 7: mag de eigenaar zo opzeggen? -/
@[artikel "5:116" 2, artikel "5:116" 7]
def Appartementscanon.magOpzeggen (c : Appartementscanon) (op tegen : Dag) (ingeschrevenen : List (Option Dag)) (beding : Option Bool := none) : Bool := art5_116_naBeding (c.opzegging op tegen ingeschrevenen).geldig beding

/-- Art. 5:116 lid 4 en 7: kan de rechter dit ene appartement aan de grondeigenaar toewijzen? De dagvaarding moet binnen acht dagen aan alle ingeschrevenen zijn betekend, op straffe van niet-ontvankelijkheid. -/
@[artikel "5:116" 4, artikel "5:116" 7]
def Appartementscanon.toewijzingMogelijk (c : Appartementscanon) (gedagvaard : Dag) (betekeningen : List (Option Dag)) (beding : Option Bool := none) : Bool :=
  art5_116_naBeding (verzuimTweeJaren c.deelOnbetaald gedagvaard && betekeningen.all fun b => b.any fun d => (AlgemeneTermijnenwet.einddag gedagvaard (.dagen 8)).any (d ≤ ·)) beding

/-- **Eén wanbetaler kan de andere bewoners hun huis niet kosten.** Betaalt alleen hij niet, dan kan de grondeigenaar de erfpacht niet opzeggen, maar wel zijn appartement laten toewijzen. De vereniging is voor zijn deel ook aan te spreken. -/
theorem art5_116_wanbetaler : let op := Datum.nr ⟨2026, 3, 2⟩; let c : Appartementscanon := ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩
    c.magOpzeggen op (Datum.nr ⟨2026, 6, 1⟩) [] = false ∧ c.toewijzingMogelijk op [some op] = true ∧ c.toewijzingMogelijk op [none] = false ∧
    (let v : Appartementsverdeling := ⟨["A", "B", "C", "D"], none⟩; art5_115_verenigingBetaalt v (v.canondelen (Datum.nr ⟨2020, 3, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) 400000) ["B"] = 100000) := by decide +kernel

/-- **Een beding kan de grondeigenaar beperken, maar hem geen sneller einde geven** (art. 5:116 lid 7). Bij twee jaar achterstand van allen mag hij opzeggen, tenzij de akte dat uitsluit; bij één jaar mag hij het niet, wat de akte ook zegt. -/
theorem art5_116_lid7_beding (b : Bool) : let op := Datum.nr ⟨2026, 3, 2⟩; let t := Datum.nr ⟨2026, 6, 1⟩; let twee : Appartementscanon := ⟨[onbetaaldeCanon 2025, onbetaaldeCanon 2026], []⟩; let een : Appartementscanon := ⟨[onbetaaldeCanon 2026], []⟩
    twee.magOpzeggen op t [] = true ∧ twee.magOpzeggen op t [] (some false) = false ∧ een.magOpzeggen op t [] (some b) = false ∧ Appartementscanon.toewijzingMogelijk ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩ op [] (some false) = false := by cases b <;> decide +kernel

/-- **Eén vergeten bank is genoeg om de eis te laten stranden** (art. 5:116 lid 4), ook als de andere op tijd is ingelicht. Staat er niemand ingeschreven, dan hoeft er niets te worden betekend; is er maar één jaar achterstand, dan kan toewijzing niet. -/
theorem art5_116_lid4_allen : let op := Datum.nr ⟨2026, 3, 2⟩; let c : Appartementscanon := ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩
    c.toewijzingMogelijk op [some op, none] = false ∧ c.toewijzingMogelijk op [some op, some op] = true ∧ c.toewijzingMogelijk op [] = true ∧ Appartementscanon.toewijzingMogelijk ⟨[], [onbetaaldeCanon 2026]⟩ op [] = false := by decide +kernel

/-- **De bank van de wanbetaler moet het binnen acht dagen horen**, anders is de eis niet-ontvankelijk, ook als er een beding is dat dit niet nodig noemt. Gedagvaard op 2 maart 2026: betekend uiterlijk 10 maart. -/
theorem art5_116_achtDagen (b : Bool) : let op := Datum.nr ⟨2026, 3, 2⟩; let c : Appartementscanon := ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩
    c.toewijzingMogelijk op [some (Datum.nr ⟨2026, 3, 10⟩)] (some true) = true ∧ c.toewijzingMogelijk op [some (Datum.nr ⟨2026, 3, 11⟩)] (some b) = false := by cases b <;> decide +kernel

/-- Art. 5:116 lid 5: gaat het appartement op de grondeigenaar over? Na inschrijving van het toewijzende vonnis, en dat kan pas als het in kracht van gewijsde is. -/
@[artikel "5:116" 5]
def art5_116_gaatOver (toegewezen inKrachtVanGewijsde ingeschreven : Bool) : Bool := art3_27_inschrijfbaar toegewezen inKrachtVanGewijsde && ingeschreven

/-- Art. 5:116 lid 5, 6 en 7: wat de grondeigenaar na de overgang betaalt: de waarde bij de inschrijving min zijn vordering met de kosten. De akte van vestiging kan bepalen hoe de waarde wordt vastgesteld (`waarde`). `volgensBeding`: het bedrag volgens een beding in de akte dat van lid 5
afwijkt; geeft dat minder, dan is het nietig. -/
@[artikel "5:116" 5, artikel "5:116" 6, artikel "5:116" 7]
def art5_116_vergoeding (over : Bool) (waarde vordering : Nat) (volgensBeding : Option Nat := none) : Nat := if over then waardevergoeding waarde vordering volgensBeding else 0

/-- Wat op een appartement rust. -/
@[artikel "5:116" 5]
inductive Appartementslast where
  | beperktRecht (r : Recht)
  | beslag
  | voorrecht
  deriving DecidableEq, Repr

/-- Art. 5:116 lid 5: wat na de toewijzing nog op het appartement rust. De beperkte rechten en beslagen "gaan teniet"; een voorrecht noemt de wet hier niet. -/
@[artikel "5:116" 5]
def art5_116_lastenDaarna (over : Bool) (lasten : List Appartementslast) : List Appartementslast := if over then lasten.filter (· == .voorrecht) else lasten

/-- Zolang hoger beroep openstaat, blijft de bewoner eigenaar; daarna krijgt hij de waarde min zijn schuld. -/
theorem art5_116_hogerBeroep (w v : Nat) : art5_116_gaatOver true false true = false ∧ art5_116_gaatOver true true true = true ∧ art5_116_gaatOver true true false = false ∧ art5_116_gaatOver false true true = false ∧ art5_116_vergoeding false w v = 0 ∧ art5_116_vergoeding true w v = w - v := by
  simp [art5_116_gaatOver, art3_27_inschrijfbaar, art5_116_vergoeding, waardevergoeding]

/-- **De hypotheek op het appartement van de wanbetaler verdwijnt met de toewijzing**, en daarom moest de bank de dagvaarding krijgen (`art5_116_achtDagen`). Tot die tijd blijft zij rusten. -/
theorem art5_116_lid5_hypotheekWeg : art5_116_lastenDaarna (art5_116_gaatOver true true true) [.beperktRecht .hypotheek, .beslag, .beperktRecht .vruchtgebruik] = [] ∧ art5_116_lastenDaarna (art5_116_gaatOver true false true) [.beperktRecht .hypotheek, .beslag] = [.beperktRecht .hypotheek, .beslag] ∧
    art5_116_lastenDaarna true [.voorrecht] = [.voorrecht] := by decide

/-- **"Bij wanbetaling krijgt u niets terug" is nietig**, een hogere vergoeding afspreken mag (art. 5:116 lid 7). -/
theorem art5_116_lid7_vergoeding : art5_116_vergoeding true 200000 30000 (some 0) = 170000 ∧ art5_116_vergoeding true 200000 30000 (some 190000) = 190000 ∧ art5_116_vergoeding true 200000 30000 = 170000 := by decide

/-! ## Wat er op het gebouw en op een appartement rust (art. 5:114, 5:117, 5:118 en 5:118a) -/

/-- Een recht dat bij de splitsing al op de goederen rustte (art. 5:114). -/
@[artikel "5:114" 1, artikel "5:114" 2, artikel "5:114" 3]
inductive BestaandeLast where
  /-- Hypotheek, beslag of voorrecht; `opAlles`: op alle betrokken registergoederen. -/
  | verhaalsrecht (opAlles : Bool)
  /-- Erfdienstbaarheid, erfpacht, opstal of vruchtgebruik. -/
  | gebruiksrecht
  deriving DecidableEq, Repr

@[artikel "5:114" 1, artikel "5:114" 2, artikel "5:114" 3]
inductive LastNaSplitsing where
  /-- Op elk appartementsrecht, voor de gehele schuld. -/
  | opElkAppartementGeheleSchuld
  /-- Op het oude deel, dat apart uitgewonnen kan worden; daardoor eindigt de splitsing voor dat deel. -/
  | opOudeDeelMetBeeindiging
  | ongewijzigd
  deriving DecidableEq, Repr

@[artikel "5:114" 1, artikel "5:114" 2, artikel "5:114" 3]
def BestaandeLast.naSplitsing : BestaandeLast → LastNaSplitsing
  | .verhaalsrecht true => .opElkAppartementGeheleSchuld
  | .verhaalsrecht false => .opOudeDeelMetBeeindiging
  | .gebruiksrecht => .ongewijzigd

/-- Art. 5:114 lid 1: voor welk bedrag elk appartement voor de oude hypotheek is uit te winnen. -/
@[artikel "5:114" 1]
def BestaandeLast.perAppartement (l : BestaandeLast) (schuld aantal : Nat) : List Nat := match l.naSplitsing with
  | .opElkAppartementGeheleSchuld => List.replicate aantal schuld
  | _ => []

/-- **Wie een appartement koopt in een pand waar nog een hypotheek op rust, staat met zijn appartement in voor de hele schuld van de projectontwikkelaar**, niet voor een deel. -/
theorem art5_114_ontwikkelaar (s n : Nat) : (BestaandeLast.verhaalsrecht true).perAppartement s (n + 1) = s :: List.replicate n s ∧ (BestaandeLast.verhaalsrecht false).naSplitsing = .opOudeDeelMetBeeindiging ∧ BestaandeLast.gebruiksrecht.naSplitsing = .ongewijzigd := ⟨rfl, rfl, rfl⟩

/-- Een beschikking na de splitsing (art. 5:117 en 5:118). -/
@[artikel "5:117" 1, artikel "5:117" 2, artikel "5:117" 3, artikel "5:117" 4]
inductive Splitsingsbeschikking where
  /-- Lid 1: over een appartementsrecht. -/
  | appartementsrecht
  /-- Lid 2: over de goederen van de splitsing zelf, of een deel; `uitwinningOudRecht`: art. 5:114 lid 2. -/
  | goederenZelf (uitwinningOudRecht : Bool)
  /-- Lid 3: de splitsing voor een deel beëindigen; `doorAktewijziging`. -/
  | gedeeltelijkBeeindigen (doorAktewijziging : Bool)
  /-- Lid 4: een erfdienstbaarheid ten laste van een onroerende zaak; `alleEigenaars`: door allen samen. -/
  | erfdienstbaarheid (alleEigenaars : Bool)
  deriving DecidableEq, Repr

@[artikel "5:117" 1, artikel "5:117" 2, artikel "5:117" 3, artikel "5:117" 4]
def Splitsingsbeschikking.kan : Splitsingsbeschikking → Bool
  | .appartementsrecht => true
  | .goederenZelf b | .gedeeltelijkBeeindigen b | .erfdienstbaarheid b => b

/-- **Zolang de splitsing bestaat kunnen alle eigenaars samen de binnenplaats niet verkopen, maar er wel een recht van overpad op geven.** Verdeling kan ook niet: titel 7 van Boek 3 geldt pas na de opheffing (art. 3:189). -/
theorem art5_117_binnenplaats (b : Aandeelbeschikking) (t v : Bool) : (Splitsingsbeschikking.goederenZelf false).kan = false ∧ (Splitsingsbeschikking.erfdienstbaarheid true).kan = true ∧ Splitsingsbeschikking.appartementsrecht.kan = true ∧
    art3_175_kanBeschikken (.appartementen false) b t v = none ∧ (Gemeenschapssoort.appartementen true).bijzonder = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wat een eigenaar zonder de anderen op zijn privégedeelte kan vestigen (art. 5:118 en 5:118a). -/
@[artikel "5:118" 1, artikel "5:118" 2, artikel "5:118a" 1]
inductive Privevestiging where
  /-- Art. 5:118 lid 1: een erfdienstbaarheid ten laste van zijn gedeelte. -/
  | erfdienstbaarheidTenLaste
  /-- Art. 5:118 lid 2: een ten behoeve van zijn gedeelte aannemen of er afstand van doen; `uitsluitendEigenGedeelte`. -/
  | erfdienstbaarheidTenBehoeve (uitsluitendEigenGedeelte : Bool)
  /-- Art. 5:118a lid 1. -/
  | erfpacht
  /-- Art. 5:118a lid 1: opstal, maar niet voor gebouwen, werken en beplantingen die in de splitsing zijn betrokken. -/
  | opstal (inSplitsingBetrokken : Bool)
  /-- Huur of een ander gebruik (art. 5:120 lid 1). -/
  | inGebruikGeven
  deriving DecidableEq, Repr

/-- Art. 5:118 lid 1 en 2 en 5:118a lid 1: kan hij het alleen? De akte van splitsing kan het verbieden. -/
@[artikel "5:118" 1, artikel "5:118" 2, artikel "5:118a" 1, artikel "5:120" 1]
def Privevestiging.kanAlleen (p : Privevestiging) (splitsingsakteVerbiedt : Bool) : Bool := match p with
  | .erfdienstbaarheidTenLaste | .erfpacht => !splitsingsakteVerbiedt
  | .erfdienstbaarheidTenBehoeve eigen => !splitsingsakteVerbiedt && eigen
  | .opstal betrokken => !splitsingsakteVerbiedt && !betrokken
  | .inGebruikGeven => true

/-- Art. 5:118 lid 3: zo'n erfdienstbaarheid eindigt als het uitsluitend gebruik van het gedeelte eindigt. -/
@[artikel "5:118" 3]
def art5_118_blijft (uitsluitendGebruikLoopt : Bool) : Bool := uitsluitendGebruikLoopt

/-- **De eigenaar van het dakappartement mag een opstalrecht geven voor nieuwe zonnepanelen, maar niet voor het dak zelf.** Eindigt de splitsing, dan is een erfdienstbaarheid op zijn gedeelte weg. -/
theorem art5_118a_zonnepanelen : (Privevestiging.opstal false).kanAlleen false = true ∧ (Privevestiging.opstal true).kanAlleen false = false ∧ Privevestiging.erfpacht.kanAlleen true = false ∧ Privevestiging.inGebruikGeven.kanAlleen true = true ∧
    art5_118_blijft false = false ∧ (Privevestiging.erfdienstbaarheidTenBehoeve false).kanAlleen false = false := by decide

/-- **De akte van splitsing kan elke vestiging op een privégedeelte verbieden** (art. 5:118 lid 1 en 2 en 5:118a lid 1), maar niet dat de eigenaar zijn gedeelte verhuurt (art. 5:120 lid 1). -/
theorem art5_118_akteVerbiedt (b : Bool) : Privevestiging.erfdienstbaarheidTenLaste.kanAlleen b = !b ∧ (Privevestiging.erfdienstbaarheidTenBehoeve true).kanAlleen b = !b ∧ Privevestiging.erfpacht.kanAlleen b = !b ∧ (Privevestiging.opstal false).kanAlleen b = !b ∧
    Privevestiging.inGebruikGeven.kanAlleen b = true := by cases b <;> decide

/-- Wie het appartement naast of in plaats van de eigenaar heeft, voor het stemrecht (art. 5:118a lid 3 en 5:123 lid 3). -/
@[artikel "5:118a" 3, artikel "5:123" 3]
inductive Stemgerechtigde where
  | eigenaar | andereGerechtigde
  deriving DecidableEq, Repr

/-- Art. 5:118a lid 3 en 5:123 lid 3: wie stemt in de vergadering als er een beperkt recht op het appartement rust: de erfpachter en de vruchtgebruiker wel, de opstaller niet. Bij de vestiging kan anders worden bepaald. -/
@[artikel "5:118a" 3, artikel "5:123" 3]
def stemrechtAppartement (r : Recht) (andersBepaald : Bool) : Stemgerechtigde :=
  let wet : Stemgerechtigde := match r with | .erfpacht | .vruchtgebruik => .andereGerechtigde | _ => .eigenaar
  if andersBepaald then (if wet = .eigenaar then .andereGerechtigde else .eigenaar) else wet

/-- **De weduwe met vruchtgebruik van een appartement stemt zelf in de vergadering**, terwijl ze dat bij een ander goed zonder eigen regel alleen kan als het vruchtgebruik erfrechtelijk is of het zo is afgesproken (art. 3:219). Voor aandelen gelden art. 2:88 en 2:197. -/
theorem art5_123_weduweStemt : stemrechtAppartement .vruchtgebruik false = .andereGerechtigde ∧ (Vruchtgebruikhandeling.stemmen false).bevoegd = false ∧
    art3_219_stemgerechtigde false (some (stemrechtAppartement .vruchtgebruik false == .andereGerechtigde)) none = .vruchtgebruiker ∧ art3_219_stemgerechtigde true (some (stemrechtAppartement .vruchtgebruik true == .andereGerechtigde)) none = .hoofdgerechtigde ∧ stemrechtAppartement .opstal false = .eigenaar ∧ stemrechtAppartement .erfpacht false = .andereGerechtigde ∧
    stemrechtAppartement .vruchtgebruik true = .eigenaar := by decide

/-- Art. 5:118a lid 2: de akte van vestiging bepaalt in hoeverre de erfpachter of opstaller naast de eigenaar aansprakelijk is voor de bijdragen. `procent`: dat deel. Eerst de eigenaar, dan de ander. -/
@[artikel "5:118a" 2]
def art5_118a_aansprakelijk (bijdrage procent : Nat) : Nat × Nat := (bijdrage, bijdrage * min procent 100 / 100)

/-- De eigenaar blijft altijd voor alles aansprakelijk, wat de akte ook over de erfpachter zegt. -/
theorem art5_118a_eigenaarBlijft (b p : Nat) : (art5_118a_aansprakelijk b p).1 = b ∧ (art5_118a_aansprakelijk b p).2 ≤ b := by
  refine ⟨rfl, ?_⟩
  simp only [art5_118a_aansprakelijk]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100 b]; exact Nat.mul_le_mul_left b (Nat.min_le_right _ _))

/-! ## Bouwen, veranderen en gebruiken (art. 5:108 en 5:119–5:121) -/

/-- Art. 5:108: de eigenaars moeten elkaar houden aan de bouw en inrichting uit de akte. De rechter kan zijn uitspraak aanhouden als er een verzoek tot wijziging of opheffing loopt op grond van art. 5:144 lid 1 onder c, d of h (`verzoekLoopt`). Eerst of nakoming kan
worden gevorderd, dan of aanhouden kan. -/
@[artikel "5:108" 1, artikel "5:108" 2]
def art5_108_nakoming (volgensAkte : Bool) (verzoekLoopt : Bool) : Bool × Bool := (!volgensAkte, !volgensAkte && verzoekLoopt)

/-- Een verandering in het eigen gedeelte (art. 5:119). -/
@[artikel "5:119" 1, artikel "5:119" 2, artikel "5:119" 3, artikel "5:119" 4]
structure Appartementsverandering where
  /-- Alleen een andere wijze van gebruik, zonder verbouwing (lid 4), zoals een praktijk aan huis. -/
  alleenGebruik : Bool := false
  nadeelAnderGedeelte : Bool
  toestemmingAnderen : Bool := false
  /-- Lid 2: de verzekeringspremie voor en na. -/
  premieVoor : Nat := 0
  premieNa : Nat := 0
  /-- Lid 3: wat de goederen bij opheffing door de verandering minder waard zijn. -/
  waardedaling : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5:119 lid 4: waarin het reglement van het artikel afwijkt. `none`: het zwijgt en de wet geldt. -/
@[artikel "5:119" 4]
structure Veranderingsreglement where
  /-- Of deze verandering mag (lid 1). -/
  mag : Option Bool := none
  /-- Of het weggenomene van hem alleen wordt (lid 1). -/
  weggenomenVanHem : Option Bool := none
  /-- Of hij moet melden (lid 2). -/
  melden : Option Bool := none
  /-- Of het premieverschil voor hem is (lid 2). -/
  premieVoorHem : Option Bool := none
  /-- Of een waardedaling tegen hem telt (lid 3). -/
  dalingVoorHem : Option Bool := none
  /-- Een andere wijze van gebruik telt voor lid 2 als verandering. -/
  gebruikTeltMee : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:119 lid 1 en 4: mag een verbouwing zonder of met toestemming? Zonder toestemming alleen als een ander gedeelte er geen nadeel van heeft. Over een andere wijze van gebruik beslist art. 5:120 (`art5_120_magGebruiken`), niet dit lid. -/
@[artikel "5:119" 1, artikel "5:119" 4]
def Appartementsverandering.mag (v : Appartementsverandering) (r : Veranderingsreglement := {}) : Bool := r.mag.getD (!v.nadeelAnderGedeelte || v.toestemmingAnderen)

/-- Art. 5:119 lid 1, tweede zin: wordt hij enig eigenaar van wat hij bij de verandering wegneemt? Alleen bij een geoorloofde verandering; anders blijft het van allen samen. -/
@[artikel "5:119" 1, artikel "5:119" 4]
def Appartementsverandering.weggenomenVanHem (v : Appartementsverandering) (r : Veranderingsreglement := {}) : Bool := r.weggenomenVanHem.getD (!v.alleenGebruik && v.mag r)

/-- Art. 5:119 lid 2 en 4: valt dit onder lid 2? Een verbouwing altijd, een andere wijze van gebruik alleen als het reglement haar gelijkstelt. -/
@[artikel "5:119" 2, artikel "5:119" 4]
def Appartementsverandering.valtOnderLid2 (v : Appartementsverandering) (r : Veranderingsreglement := {}) : Bool := !v.alleenGebruik || r.gebruikTeltMee

/-- Art. 5:119 lid 2, eerste zin: is aan de meldplicht voldaan? `onverwijldGemeld`: hij gaf de vereniging onverwijld kennis. Ook een verandering zonder nadeel moet worden gemeld. -/
@[artikel "5:119" 2, artikel "5:119" 4]
def Appartementsverandering.meldplichtNagekomen (v : Appartementsverandering) (onverwijldGemeld : Bool) (r : Veranderingsreglement := {}) : Bool := !(v.valtOnderLid2 r && r.melden.getD true) || onverwijldGemeld

/-- Art. 5:119 lid 2–4: het premieverschil komt voor zijn rekening en die van zijn opvolgers, en een waardedaling telt bij opheffing van de splitsing tegen hem, ook als de verandering geoorloofd was. Leeskeuze: alleen een hogere premie is een verschil voor zijn rekening. -/
@[artikel "5:119" 2, artikel "5:119" 3, artikel "5:119" 4]
def Appartementsverandering.voorRekening (v : Appartementsverandering) (bijOpheffing : Bool) (r : Veranderingsreglement := {}) : Nat :=
  (if v.valtOnderLid2 r && r.premieVoorHem.getD true then v.premieNa - v.premieVoor else 0) + if bijOpheffing && !v.alleenGebruik && r.dalingVoorHem.getD true then v.waardedaling else 0

/-- **Een open keuken mag zonder te vragen, maar de rekening ervan komt later.** Wie een muur weghaalt die niemand mist, hoeft het alleen te melden, en de stenen zijn van hem; kost het gebouw daardoor bij de opheffing waarde, dan betaalt hij of zijn koper. -/
theorem art5_119_openKeuken : let keuken : Appartementsverandering := { nadeelAnderGedeelte := false, premieVoor := 100, premieNa := 130, waardedaling := 5000 }
    keuken.mag = true ∧ keuken.voorRekening false = 30 ∧ keuken.voorRekening true = 5030 ∧ keuken.mag { mag := some false } = false ∧ Appartementsverandering.mag { nadeelAnderGedeelte := true } = false ∧ Appartementsverandering.mag { nadeelAnderGedeelte := true, toestemmingAnderen := true } = true ∧
    keuken.meldplichtNagekomen false = false ∧ keuken.meldplichtNagekomen true = true ∧ art5_108_nakoming false true = (true, true) := by decide

/-- **Wie zonder toestemming een muur sloopt die de buurman nodig heeft, wordt geen eigenaar van de stenen** (art. 5:119 lid 1, tweede zin). -/
theorem art5_119_lid1_weggenomen : Appartementsverandering.weggenomenVanHem { nadeelAnderGedeelte := false } = true ∧ Appartementsverandering.weggenomenVanHem { nadeelAnderGedeelte := true } = false ∧ Appartementsverandering.weggenomenVanHem { nadeelAnderGedeelte := true, toestemmingAnderen := true } = true ∧
    Appartementsverandering.weggenomenVanHem { nadeelAnderGedeelte := false } { weggenomenVanHem := some false } = false ∧ Appartementsverandering.weggenomenVanHem { nadeelAnderGedeelte := false } { mag := some false } = false ∧ Appartementsverandering.weggenomenVanHem { alleenGebruik := true, nadeelAnderGedeelte := false } = false := by decide

/-- **Het reglement kan van elk onderdeel van art. 5:119 afwijken** (lid 4): de hogere premie en de waardedaling voor allen samen laten, of de melding schrappen. -/
theorem art5_119_lid4_afwijken : let v : Appartementsverandering := { nadeelAnderGedeelte := false, premieVoor := 100, premieNa := 130, waardedaling := 5000 }
    v.voorRekening true { premieVoorHem := some false } = 5000 ∧ v.voorRekening true { dalingVoorHem := some false } = 30 ∧ v.meldplichtNagekomen false { melden := some false } = true := by decide

/-- **Wie van zijn flat een frituur maakt zonder te verbouwen, hoeft dat alleen te melden en de hogere premie te betalen als het reglement gebruik met verbouwen gelijkstelt** (art. 5:119 lid 4, slot). Voor de waardedaling van lid 3 kan die gelijkstelling niet. -/
theorem art5_119_lid4_gebruik : let v : Appartementsverandering := { alleenGebruik := true, nadeelAnderGedeelte := false, premieVoor := 100, premieNa := 300, waardedaling := 5000 }
    v.voorRekening true = 0 ∧ v.meldplichtNagekomen false = true ∧ v.voorRekening true { gebruikTeltMee := true } = 200 ∧ v.meldplichtNagekomen false { gebruikTeltMee := true } = false := by decide

/-- Een nieuwe reglementsbepaling tegenover een huurder of andere gebruiker (art. 5:120 lid 2 en 3 en 5:128 lid 2). -/
@[artikel "5:120" 2, artikel "5:120" 3, artikel "5:128" 2]
structure Gebruikersregel where
  /-- Een voorschrift over gebruik, beheer of onderhoud; anders geldt het alleen als het reglement het op gebruikers van toepassing verklaart (`vanToepassingVerklaard`). -/
  overGebruikBeheerOnderhoud : Bool
  vanToepassingVerklaard : Bool := false
  /-- De dag waarop zijn huurovereenkomst tot stand kwam; `none`: hij is een andere gebruiker dan een huurder. -/
  huurovereenkomst : Option Dag := none
  /-- De dag waarop de reglementsbepaling is ingeschreven. -/
  ingeschreven : Dag := 0
  /-- Geen reglementsbepaling, maar een regel van de vergadering (art. 5:128). -/
  vanVergadering : Bool := false
  ingestemd : Toestemming := .geenVerklaring
  /-- De kantonrechter besliste op verzoek van een eigenaar dat de bepaling gaat gelden. -/
  rechterBesliste : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:120 lid 3 en 5:128 lid 2: is zijn instemming nodig? Die van een huurder als de bepaling na de huurovereenkomst is ingeschreven; bij een regel van de vergadering die van elke gebruiker. -/
@[artikel "5:120" 3, artikel "5:128" 2]
def Gebruikersregel.instemmingNodig (g : Gebruikersregel) : Bool := g.vanVergadering || g.huurovereenkomst.any (· < g.ingeschreven)

@[artikel "5:120" 2, artikel "5:120" 3, artikel "5:128" 2]
def Gebruikersregel.geldt (g : Gebruikersregel) : Bool := (g.overGebruikBeheerOnderhoud || g.vanToepassingVerklaard) && (!g.instemmingNodig || g.ingestemd == .gegeven || g.rechterBesliste)

/-- **Een nieuw hondenverbod geldt voor de zittende huurder niet, tenzij hij of de kantonrechter ermee instemt.** Voor wie op of na de dag van inschrijving huurt, geldt het meteen, en voor een gebruiker die geen huurder is ook. De rechter kan het ook opleggen als de huurder een
goede reden had om te weigeren: art. 5:120 lid 3 stelt dat, anders dan art. 5:121, niet als grens. -/
theorem art5_120_hondenverbod (i : Dag) : let r : Gebruikersregel := { overGebruikBeheerOnderhoud := true, huurovereenkomst := some i, ingeschreven := i + 1, ingestemd := .geweigerd false }
    r.geldt = false ∧ Gebruikersregel.geldt { r with rechterBesliste := true } = true ∧ Gebruikersregel.geldt { r with ingestemd := .gegeven } = true ∧ Gebruikersregel.geldt { r with huurovereenkomst := some (i + 1) } = true ∧ Gebruikersregel.geldt { r with huurovereenkomst := none } = true ∧
    Gebruikersregel.geldt { r with huurovereenkomst := none, overGebruikBeheerOnderhoud := false } = false ∧ Gebruikersregel.geldt { r with huurovereenkomst := none, overGebruikBeheerOnderhoud := false, vanToepassingVerklaard := true } = true ∧ (Toestemming.geweigerd false).vervangbaar = false := by
  simp [Gebruikersregel.geldt, Gebruikersregel.instemmingNodig, Toestemming.vervangbaar]

/-- Art. 5:120 lid 4: na opheffing van de splitsing moeten de gerechtigden een verhuur voortzetten als de duur past bij het plaatselijk gebruik en de voorwaarden niet ongewoon bezwarend zijn. De uitzondering van art. 3:212 lid 2 geldt hier niet: daar gaat het om de vruchtgebruiker die over het goed mocht beschikken. -/
@[artikel "5:120" 4]
def art5_120_verhuurNaOpheffing (langerDanPlaatselijkGebruik ongewoneBezwarendeVoorwaarden : Bool) : Bool := art3_217_gestandDoen true false false ongewoneBezwarendeVoorwaarden false false (.gewoon langerDanPlaatselijkGebruik)

/-- **Na opheffing van de splitsing staat een bewoner zwakker dan na vruchtgebruik of erfpacht**: art. 5:120 lid 4 kent geen bescherming van het hoofdverblijf zoals art. 3:217 lid 5 en 5:94 lid 4. -/
theorem art5_120_bewoner : art5_120_verhuurNaOpheffing true false = false ∧ art5_120_verhuurNaOpheffing false false = true ∧ art5_120_verhuurNaOpheffing false true = false ∧ art3_217_gestandDoen true false false false false true (.gewoon true) = true ∧ art5_94_gestandDoen false false false false true (.gewoon true) = true := by decide

/-- Wie de kantonrechter om een machtiging vraagt (art. 5:121 lid 1 en 4). -/
@[artikel "5:121" 1, artikel "5:121" 4]
inductive Machtigingsverzoeker where
  /-- Degene die de medewerking of toestemming nodig heeft. -/
  | behoeftige
  /-- De gemeente. `voor`: de stemmen van wie al instemden, van het totaal; `gebrekkigeStaat`: het gebouw voldoet niet aan de regels voor bestaande bouw (art. 4.3 Omgevingswet) of dat dreigt ernstig; `beheerOfOnderhoud`: het gaat om beheer of onderhoud. -/
  | gemeente (voor totaal : Nat) (gebrekkigeStaat beheerOfOnderhoud : Bool)
  deriving DecidableEq, Repr

/-- Waar de handeling plaatsvindt (art. 5:121 lid 1). -/
@[artikel "5:121" 1]
inductive Handelingsplaats where
  /-- Gedeelten die niet bestemd zijn om als afzonderlijk geheel te worden gebruikt, zoals het dak. -/
  | gemeenschappelijk
  /-- Een privégedeelte, met wat het reglement volgens art. 5:112 lid 3 en 4 regelt. -/
  | prive (reglement : List Reglementskeuze)
  deriving DecidableEq, Repr

/-- Art. 5:121 lid 1: gaat het artikel over deze handeling? Bij een privégedeelte alleen "in het geval van een beding als bedoeld in artikel 112 lid 4": een regeling over het gebruik, het beheer en het onderhoud ervan. De bevoegdheid om het gebruik te ontzeggen is volgens dat lid deel van "een
zodanige regeling" en telt dus ook, als de redenen in het reglement staan. -/
@[artikel "5:121" 1, artikel "5:112" 4]
def Handelingsplaats.valtOnder121 : Handelingsplaats → Bool
  | .gemeenschappelijk => true
  | .prive reglement => reglement.any fun k => k.kan && match k with | .anderLidmaatschap _ => false | .gebruikPrivegedeelten | .ontzegging _ => true

/-- Art. 5:121 lid 1 en 4: kan de kantonrechter de machtiging verlenen? Ook de gemeente vraagt een machtiging als in lid 1, dus voor een handeling waar lid 1 over gaat. -/
@[artikel "5:121" 1, artikel "5:121" 4]
def Machtigingsverzoeker.kanKrijgen (v : Machtigingsverzoeker) (p : Handelingsplaats) (t : Toestemming) : Bool := p.valtOnder121 && t.vervangbaar && match v with
  | .behoeftige => true
  | .gemeente voor totaal gebrek beheer => decide (totaal ≤ 2 * voor) && gebrek && beheer

vereist Omgevingswet art "4.3" lid 1 voor Machtigingsverzoeker.kanKrijgen omdat "art. 5:121 lid 4: de regels voor het in stand houden van bouwwerken"

/-- De kostenverdeling die de kantonrechter bepaalt (art. 5:121 lid 2): de delen van de eigenaars en dat van de vereniging. Wie niet hoeft bij te dragen, krijgt 0. -/
@[artikel "5:121" 2]
structure Machtigingskosten where
  eigenaars : List Nat
  vereniging : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5:121 lid 2: gaat de handeling met kosten gepaard, dan kan de rechter op verzoek ook bepalen in welke verhouding eigenaars of de vereniging bijdragen. Zonder zijn verdeling geldt art. 5:113
lid 2, maar alleen voor kosten "die ingevolge de wet of het reglement voor rekening van de gezamenlijke appartementseigenaars komen"; over andere kosten, zoals die van een airco voor één flat, gaat deze regel dan niet. Eerst de eigenaars, dan de vereniging. -/
@[artikel "5:121" 2]
def art5_121_kosten (v : Appartementsverdeling) (doorRechter : Option Machtigingskosten) (kosten : Nat) : List Nat × Nat := match doorRechter with
  | none => (v.bijdragen kosten, 0)
  | some r => let delen := evenredig kosten (r.vereniging :: r.eigenaars); (delen.drop 1, delen.headD 0)

/-- Art. 5:121 lid 3: wie het latere onderhoud draagt. Alleen bij "een nieuw werk of nieuwe installatie" kan de rechter daarvoor een verdeling vaststellen, en alleen over eigenaars ("van alle of bepaalde appartementsrechten"): de vereniging staat wel in lid 2, niet hier. Zonder zijn verdeling gaat het alleen om onderhoud dat voor rekening van de gezamenlijke eigenaars komt (art. 5:113 lid 2). -/
@[artikel "5:121" 3]
def art5_121_onderhoud (v : Appartementsverdeling) (nieuwWerk : Bool) (doorRechter : Option (List Nat)) (kosten : Nat) : List Nat := Appartementsverdeling.bijdragen { v with afwijkend := (if nieuwWerk then doorRechter else none).or v.afwijkend } kosten

/-- **Bij een lekkend dak kan de gemeente naar de rechter zodra de helft van de stemmen voor herstel is**, ook als niemand uit het gebouw iets doet. -/
theorem art5_121_dak : let g (voor : Nat) (gebrek beheer : Bool) := (Machtigingsverzoeker.gemeente voor 10 gebrek beheer).kanKrijgen .gemeenschappelijk
    g 5 true true .geenVerklaring = true ∧ g 4 true true .geenVerklaring = false ∧ g 5 true true (.geweigerd false) = false ∧ g 5 false true .geenVerklaring = false ∧ g 5 true false .geenVerklaring = false ∧ Machtigingsverzoeker.behoeftige.kanKrijgen .gemeenschappelijk (.geweigerd true) = true := by decide

/-- **De kosten van een nieuwe lift kan de rechter bij wie boven woont leggen, of voor een deel bij de vereniging** (art. 5:121 lid 2). Doet hij niets en zijn het gezamenlijke kosten, dan draagt ieder een gelijk deel (art. 5:113 lid 2). -/
theorem art5_121_lift : let v : Appartementsverdeling := ⟨["beneden", "boven"], none⟩
    art5_121_kosten v (some { eigenaars := [0, 1] }) 8000 = ([0, 8000], 0) ∧ art5_121_kosten v (some { eigenaars := [0, 3], vereniging := 1 }) 8000 = ([0, 6000], 2000) ∧ art5_121_kosten v none 8000 = ([4000, 4000], 0) := by decide

/-- **Wie de lift niet gebruikt, kan ook van het onderhoud worden vrijgesteld**, maar alleen als de lift nieuw is (art. 5:121 lid 3). Voor de oude lift blijft de verdeling van art. 5:113 lid 2 gelden. -/
theorem art5_121_lid3_liftonderhoud : let v : Appartementsverdeling := ⟨["beneden", "boven"], none⟩
    art5_121_onderhoud v true (some [0, 1]) 600 = [0, 600] ∧ art5_121_onderhoud v false (some [0, 1]) 600 = [300, 300] ∧ art5_121_onderhoud v true none 600 = [300, 300] := by decide

/-- **Zegt het reglement niets over de privégedeelten, dan kan de rechter het nee van de buurman niet vervangen** (art. 5:121 lid 1). Wie in zijn eigen flat iets wil dat de buren nadeel geeft, houdt dan hun toestemming nodig (art. 5:119 lid 1), hoe onredelijk hun weigering ook is. -/
theorem art5_121_lid1_privegedeelte (t : Toestemming) (v : Machtigingsverzoeker) : v.kanKrijgen (.prive []) t = false ∧ v.kanKrijgen (.prive [.anderLidmaatschap true]) t = false ∧ Machtigingsverzoeker.behoeftige.kanKrijgen (.prive [.gebruikPrivegedeelten]) (.geweigerd true) = true ∧
    Machtigingsverzoeker.behoeftige.kanKrijgen (.prive [.anderLidmaatschap true, .ontzegging true]) (.geweigerd true) = true ∧ v.kanKrijgen (.prive [.ontzegging false]) t = false ∧
    Appartementsverandering.mag { nadeelAnderGedeelte := true } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Verkoop en vruchtgebruik van een appartement (art. 5:122 en 5:123) -/

/-- Wanneer een bijdrage opeisbaar wordt, gezien vanaf het boekjaar van de overgang (art. 5:122 lid 3 en 4). -/
@[artikel "5:122" 3, artikel "5:122" 4]
inductive Bijdragetijd where
  /-- Vóór het voorafgaande boekjaar. -/
  | ouder
  /-- In het lopende of het voorafgaande boekjaar (lid 3). -/
  | recent
  /-- Na het lopende boekjaar (lid 4, tweede zin). -/
  | later
  deriving DecidableEq, Repr

/-- Een bijdrage voor één appartement, met wat het reglement erover zegt (art. 5:122 lid 3 en 4). -/
@[artikel "5:122" 3, artikel "5:122" 4]
structure Appartementsbijdrage where
  bedrag : Nat
  /-- Het boekjaar waarin zij opeisbaar is geworden of wordt. -/
  boekjaar : Nat
  /-- Lid 4: het deel waarvoor volgens het reglement alleen de vroegere eigenaar verbonden is. -/
  alleenVerkoper : Nat := 0
  /-- Lid 4, eerste zin: het deel waarvoor volgens het reglement alleen de verkrijger aansprakelijk is. -/
  alleenKoper : Nat := 0
  /-- Zij wordt pas na de dag van de overdracht of toedeling opeisbaar, ook als dat nog in het lopende boekjaar is. -/
  naOverdracht : Bool := false
  deriving DecidableEq, Repr

@[artikel "5:122" 3, artikel "5:122" 4]
def Appartementsbijdrage.tijd (b : Appartementsbijdrage) (lopend : Nat) : Bijdragetijd := if lopend < b.boekjaar then .later else if lopend ≤ b.boekjaar + 1 then .recent else .ouder

/-- Art. 5:122 lid 3 en 4: waarvoor de vroegere eigenaar aansprakelijk is. Oude bijdragen blijven zijn schuld. Voor recente is hij hoofdelijk verbonden, behalve voor het deel dat het reglement alleen bij de verkrijger legt. Voor latere alleen als het reglement dat bepaalt. -/
@[artikel "5:122" 3, artikel "5:122" 4]
def Appartementsbijdrage.verkoper (b : Appartementsbijdrage) (lopend : Nat) : Nat := match b.tijd lopend with
  | .ouder => b.bedrag
  | .recent => b.bedrag - b.alleenKoper
  | .later => min b.bedrag b.alleenVerkoper

/-- Art. 5:122 lid 3 en 4: waarvoor de verkrijger aansprakelijk is, nog zonder de grens van lid 5. Voor oude bijdragen niet; voor recente en latere wel, behalve voor het deel dat het reglement bij de vroegere eigenaar legt. -/
@[artikel "5:122" 3, artikel "5:122" 4]
def Appartementsbijdrage.koper (b : Appartementsbijdrage) (lopend : Nat) : Nat := if b.tijd lopend = .ouder then 0 else b.bedrag - b.alleenVerkoper

/-- De verklaring over één appartement die aan de akte van overdracht of toedeling wordt gehecht (art. 5:122 lid 5 en 6). `none` bij een opgave: zij ontbreekt. Is er niets schuldig, dan staat er `some 0`. -/
@[artikel "5:122" 5, artikel "5:122" 6]
structure Bestuursverklaring where
  /-- Lid 5: afgegeven door het bestuur van de vereniging. -/
  doorBestuur : Bool := true
  /-- Lid 5: wat de eigenaar op de dag van de overdracht aan de vereniging schuldig is, voor de bijdragen van lid 3 en de schulden van art. 5:113 lid 2. -/
  aanVereniging : Option Nat
  /-- Lid 5: waarvoor hij op die dag aansprakelijk is wegens de geldlening van art. 5:126 lid 4 (art. 5:113 lid 5). -/
  lening : Option Nat
  /-- Lid 6: de omvang van het reservefonds. -/
  reservefonds : Option Nat
  /-- Lid 6: de schulden van de vereniging. -/
  schuldenVereniging : Option Nat
  deriving DecidableEq, Repr

/-- Art. 5:122 lid 5 en 6: staat alles in de verklaring? -/
@[artikel "5:122" 5, artikel "5:122" 6]
def Bestuursverklaring.volledig (v : Bestuursverklaring) : Bool := v.doorBestuur && v.aanVereniging.isSome && v.lening.isSome && v.reservefonds.isSome && v.schuldenVereniging.isSome

/-- Een overdracht of toedeling van een appartementsrecht (art. 5:122 lid 3–6). -/
@[artikel "5:122" 3, artikel "5:122" 5]
structure Appartementsoverdracht where
  /-- Het lopende boekjaar. -/
  boekjaar : Nat
  bijdragen : List Appartementsbijdrage := []
  /-- Het deel van dit appartement in de geldlening van de vereniging (art. 5:113 lid 5 en 5:126 lid 4). -/
  lening : Nat := 0
  /-- Wat aan de akte is gehecht. -/
  verklaring : Option Bestuursverklaring := none
  deriving DecidableEq, Repr

/-- Art. 5:122 lid 5: zorgde de notaris dat er een volledige verklaring van het bestuur aan de akte is gehecht? -/
@[artikel "5:122" 5, artikel "5:122" 6]
def Appartementsoverdracht.notarisDeedZijnPlicht (a : Appartementsoverdracht) : Bool := a.verklaring.any (·.volledig)

/-- Art. 5:122 lid 5: de grens die uit een opgave blijkt; een post die in de verklaring ontbreekt, blijkt er niet uit en telt als 0. Leeskeuze: zonder verklaring van het bestuur geldt de grens niet, want er is dan geen opgave waaruit een bedrag blijkt. -/
@[artikel "5:122" 5]
def Appartementsoverdracht.begrensd (a : Appartementsoverdracht) (post : Bestuursverklaring → Option Nat) (bedrag : Nat) : Nat := (a.verklaring.filter (·.doorBestuur)).elim bedrag fun v => min bedrag ((post v).getD 0)

/-- Art. 5:122 lid 3–5: wat de koper aan bijdragen schuldig kan zijn aan de vereniging. Leeskeuze: de grens van lid 5 geldt voor bijdragen die op de dag van de overdracht al opeisbaar waren. De opgave noemt wat de eigenaar op die dag "schuldig is" en waarvoor hij dan "aansprakelijk
is"; een bijdrage die pas daarna opeisbaar wordt, staat er dus niet in, ook niet als dat nog in het lopende boekjaar is ("nog zullen worden", lid 3). Andere lezing: de koper is ook daarvoor "niet verder aansprakelijk" dan de opgave; dan betaalt hij tot het einde van het boekjaar geen lopende
bijdragen. -/
@[artikel "5:122" 3, artikel "5:122" 4, artikel "5:122" 5]
def Appartementsoverdracht.koper (a : Appartementsoverdracht) : Nat :=
  let (inOpgave, daarna) := a.bijdragen.partition fun b => b.tijd a.boekjaar == .recent && !b.naOverdracht
  let som (bs : List Appartementsbijdrage) := (bs.map (·.koper a.boekjaar)).sum
  a.begrensd (·.aanVereniging) (som inOpgave) + som daarna

/-- Art. 5:122 lid 3 en 4: wat de verkoper aan bijdragen schuldig blijft. -/
@[artikel "5:122" 3, artikel "5:122" 4]
def Appartementsoverdracht.verkoper (a : Appartementsoverdracht) : Nat := (a.bijdragen.map (·.verkoper a.boekjaar)).sum

/-- Art. 5:122 lid 5: waarvoor de bank de koper voor de geldlening van de vereniging kan aanspreken: "tevens jegens derden" niet meer dan uit de opgave blijkt. -/
@[artikel "5:122" 5]
def Appartementsoverdracht.koperTegenBank (a : Appartementsoverdracht) : Nat := a.begrensd (·.lening) a.lening

/-- Een volledige verklaring met deze achterstand en dit deel in de lening. -/
def voorbeeldVerklaring (achterstand lening : Nat) : Bestuursverklaring := { aanVereniging := some achterstand, lening := some lening, reservefonds := some 50000, schuldenVereniging := some 0 }

/-- **De koper betaalt nooit meer achterstand dan de notaris hem liet zien**, en een vergeten achterstand haalt de vereniging bij de verkoper. Zonder verklaring, of met een die niet van het bestuur komt, is er geen grens. -/
theorem art5_122_verklaring (r o l j : Nat) : let a : Appartementsoverdracht := { boekjaar := j, bijdragen := [{ bedrag := r, boekjaar := j }], verklaring := some (voorbeeldVerklaring o l) }
    a.koper = min r o ∧ a.verkoper = r ∧ Appartementsoverdracht.koper { a with verklaring := none } = r ∧ Appartementsoverdracht.koper { a with verklaring := some { voorbeeldVerklaring o l with doorBestuur := false } } = r ∧
    Appartementsoverdracht.koper { a with verklaring := some { voorbeeldVerklaring o l with aanVereniging := none } } = 0 := by
  simp [Appartementsoverdracht.koper, Appartementsoverdracht.verkoper, Appartementsoverdracht.begrensd, Appartementsbijdrage.koper, Appartementsbijdrage.verkoper, Appartementsbijdrage.tijd, voorbeeldVerklaring, Option.filter]

/-- **Alleen dit en het vorige boekjaar gaan mee naar de koper** (art. 5:122 lid 3). Verkoop in 2026: een bijdrage uit 2025 of 2026 kan de vereniging bij allebei halen, een uit 2024 alleen bij de verkoper en een uit 2027 alleen bij de koper. -/
theorem art5_122_lid3_boekjaren (x : Nat) : let b (jaar : Nat) : Appartementsbijdrage := { bedrag := x, boekjaar := jaar }; let beiden (jaar : Nat) := ((b jaar).verkoper 2026, (b jaar).koper 2026)
    beiden 2024 = (x, 0) ∧ beiden 2025 = (x, x) ∧ beiden 2026 = (x, x) ∧ beiden 2027 = (0, x) := by
  simp [Appartementsbijdrage.koper, Appartementsbijdrage.verkoper, Appartementsbijdrage.tijd]

/-- **De servicekosten van na de koop betaalt de koper gewoon, ook als de verklaring van de notaris op nul staat** (art. 5:122 lid 3 en 5). Overdracht op 1 maart, bijdrage van 300 opeisbaar in oktober van hetzelfde boekjaar: de vereniging kan haar bij de koper halen, en ook bij de verkoper, die
hoofdelijk verbonden blijft. Was zij al vóór de overdracht opeisbaar en vergeten, dan hoeft de koper haar niet te betalen. -/
theorem art5_122_lid5_naOverdracht : let a (na : Bool) : Appartementsoverdracht := { boekjaar := 2026, bijdragen := [{ bedrag := 300, boekjaar := 2026, naOverdracht := na }], verklaring := some (voorbeeldVerklaring 0 0) }
    ((a true).koper, (a true).verkoper) = (300, 300) ∧ ((a false).koper, (a false).verkoper) = (0, 300) := by decide

/-- **Het reglement kan de achterstand helemaal of voor een deel bij de een of de ander leggen** (art. 5:122 lid 4, eerste zin). Van 100 kan het 30 alleen bij de verkoper leggen: dan is de koper voor 70 aansprakelijk en de verkoper voor alles. -/
theorem art5_122_reglement (r j : Nat) : let b : Appartementsbijdrage := { bedrag := r, boekjaar := j }
    Appartementsbijdrage.koper { b with alleenVerkoper := r } j = 0 ∧ Appartementsbijdrage.verkoper { b with alleenVerkoper := r } j = r ∧ Appartementsbijdrage.verkoper { b with alleenKoper := r } j = 0 ∧ Appartementsbijdrage.koper { b with alleenKoper := r } j = r ∧
    Appartementsbijdrage.koper ⟨100, j, 30, 0, false⟩ j = 70 ∧ Appartementsbijdrage.verkoper ⟨100, j, 30, 0, false⟩ j = 100 := by
  simp [Appartementsbijdrage.koper, Appartementsbijdrage.verkoper, Appartementsbijdrage.tijd]

/-- **De verkoper kan nog jaren aan het nieuwe dak meebetalen, als het reglement dat zegt** (art. 5:122 lid 4, tweede zin). Verkocht in 2026, dakbijdrage opeisbaar in 2028: hij is dan verbonden in plaats van de koper, niet naast hem. Zonder zo'n bepaling betaalt alleen de koper. -/
theorem art5_122_lid4_dakbijdrage (x : Nat) : let dak : Appartementsbijdrage := { bedrag := x, boekjaar := 2028, alleenVerkoper := x }; let zonder := { dak with alleenVerkoper := 0 }
    (dak.verkoper 2026, dak.koper 2026) = (x, 0) ∧ (zonder.verkoper 2026, zonder.koper 2026) = (0, x) ∧ (∀ d ≤ x, Appartementsbijdrage.verkoper { dak with alleenVerkoper := d } 2026 + Appartementsbijdrage.koper { dak with alleenVerkoper := d } 2026 = x) ∧
    Appartementsoverdracht.koper { boekjaar := 2026, bijdragen := [zonder], verklaring := some (voorbeeldVerklaring 0 0) } = x := by
  refine ⟨?_, ?_, fun d h => ?_, ?_⟩ <;> simp [Appartementsoverdracht.koper, Appartementsoverdracht.begrensd, Appartementsbijdrage.koper, Appartementsbijdrage.verkoper, Appartementsbijdrage.tijd, voorbeeldVerklaring, Option.filter]
  omega

/-- **De bank krijgt haar deel van de lening altijd rond, maar van de koper niet meer dan in de opgave stond** (art. 5:122 lid 5 en 5:113 lid 5). Aandeel 4.000, opgave 1.000: de koper betaalt hoogstens 1.000 en de verkoper blijft voor 3.000 verbonden. Zonder verklaring is de koper voor
alles aan te spreken. -/
theorem art5_122_lid5_lening (d o e s v : Dag) (h1 : e ≤ s) (h2 : s ≤ v) : let lening : Appartementsschuld := { bedrag := 100000, geldlening := true }
    let a : Appartementsoverdracht := { boekjaar := 2026, lening := d, verklaring := some (voorbeeldVerklaring 0 o) }
    a.koperTegenBank = min d o ∧ a.koperTegenBank + lening.oudEigenaarVerbonden s e v d o = d ∧ Appartementsoverdracht.koperTegenBank { a with lening := 4000, verklaring := some (voorbeeldVerklaring 0 1000) } = 1000 ∧ Appartementsoverdracht.koperTegenBank { a with verklaring := none } = d := by
  simp [Appartementsoverdracht.koperTegenBank, Appartementsoverdracht.begrensd, voorbeeldVerklaring, Option.filter, Appartementsschuld.oudEigenaarVerbonden, h1, h2]
  omega

/-- **Een verklaring die het reservefonds vergeet, is niet volledig** (art. 5:122 lid 6), en dan heeft de notaris niet voor de juiste bijlage gezorgd (lid 5). Dat geldt ook als de schulden, de achterstand of de lening ontbreken, het bestuur haar niet afgaf, of er helemaal geen is. -/
theorem art5_122_lid6_reservefonds : let v := voorbeeldVerklaring 0 0; let n (v : Option Bestuursverklaring) := Appartementsoverdracht.notarisDeedZijnPlicht { boekjaar := 2026, verklaring := v }
    n (some v) = true ∧ n (some { v with reservefonds := none }) = false ∧ n (some { v with schuldenVereniging := none }) = false ∧ n (some { v with aanVereniging := none }) = false ∧ n (some { v with lening := none }) = false ∧ n (some { v with doorBestuur := false }) = false ∧
    n none = false := by decide

/-- **De bijdragen waarvoor koper en verkoper samen instaan, zijn ook de bevoorrechte**: art. 3:286 noemt het lopende en het vorige kalenderjaar, art. 5:122 lid 3 het lopende en het vorige boekjaar. Valt het boekjaar samen met het kalenderjaar, dan gaat het om precies dezelfde bijdragen; die van
twee jaar terug vallen buiten beide. -/
theorem art5_122_en_3_286 (b : Appartementsbijdrage) (jaar : Nat) : (b.tijd jaar = .recent ↔ art3_286_bijdrageBevoorrecht b.boekjaar jaar = true) ∧ (b.boekjaar + 2 = jaar → b.tijd jaar = .ouder ∧ art3_286_bijdrageBevoorrecht b.boekjaar jaar = false) := by
  simp only [Appartementsbijdrage.tijd, art3_286_bijdrageBevoorrecht, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · split
    · simp; omega
    · split <;> simp <;> omega
  · intro h
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, by omega, by omega⟩

/-- Art. 5:122 lid 1 en 2: de rechten als appartementseigenaar gaan mee, tenzij anders bepaald, en de verkrijger meldt zijn verkrijging onverwijld schriftelijk aan de vereniging. Eerst of de rechten meegaan, dan of aan de meldplicht is voldaan. -/
@[artikel "5:122" 1, artikel "5:122" 2]
def art5_122_overgang (andersBepaald : Bool) (melding : Option Verklaringsvorm) (onverwijld : Bool) : Bool × Bool := (!andersBepaald, onverwijld && melding.any (·.voldoet true))

/-- De voorzitter bellen is geen melding: de wet vraagt een schriftelijke mededeling, en die vorm volgt de regel van art. 3:37 lid 2. -/
theorem art5_122_bellen : art5_122_overgang false (some .mondeling) true = (true, false) ∧ (art5_122_overgang false none true).2 = false := by decide

/-- Art. 5:123 lid 1, eerste zin: wie tegenover de vereniging en de schuldeisers aansprakelijk is voor de gezamenlijke schulden en de bijdragen. De vruchtgebruiker "treedt in de plaats van" de eigenaar, dus die is het dan niet meer. -/
@[artikel "5:123" 1]
def art5_123_aansprakelijk (eigenaar : String) (vruchtgebruiker : Option String) : String := vruchtgebruiker.getD eigenaar

/-- **De rekening van de vereniging gaat naar de weduwe met vruchtgebruik, niet naar haar kind dat eigenaar is.** Bij erfpacht op een appartement is dat anders: daar blijft de eigenaar voor alles aansprakelijk (art. 5:118a lid 2). -/
theorem art5_123_lid1_inDePlaats (bijdrage procent : Nat) : art5_123_aansprakelijk "kind" (some "weduwe") = "weduwe" ∧ art5_123_aansprakelijk "kind" none = "kind" ∧ (art5_118a_aansprakelijk bijdrage procent).1 = bijdrage := ⟨rfl, rfl, rfl⟩

/-- Wat er bij vruchtgebruik van een appartement is betaald (art. 5:123 lid 1 en 2). -/
@[artikel "5:123" 1, artikel "5:123" 2]
structure Servicekosten where
  soort : Last
  bedrag : Nat
  /-- De rente vanaf de betaling: tot terugbetaling bij gewone lasten, tot het einde van het vruchtgebruik bij andere. -/
  rente : Nat
  betaaldDoorVruchtgebruiker : Bool
  deriving DecidableEq, Repr

/-- Art. 5:123 lid 1 en 2: wat de een van de ander terugkrijgt. Positief: de vruchtgebruiker betaalt aan de eigenaar; negatief: andersom, bij het einde van het vruchtgebruik. -/
@[artikel "5:123" 1, artikel "5:123" 2]
def Servicekosten.verrekening (s : Servicekosten) : Int := match s.betaaldDoorVruchtgebruiker, s.soort.voorVruchtgebruiker with
  | true, true => 0
  | true, false => -(s.bedrag : Int)
  | false, true => s.bedrag + s.rente
  | false, false => s.rente

/-- **De weduwe die als vruchtgebruiker het nieuwe dak betaalde, krijgt dat aan het einde terug.** Tussen haar en de eigenaar telt dezelfde verdeling als in art. 3:220: gewone lasten voor haar, buitengewone voor hem. -/
theorem art5_123_dak (b r : Nat) : Servicekosten.verrekening ⟨.buitengewoneHerstelling, b, r, true⟩ = -(b : Int) ∧ Servicekosten.verrekening ⟨.gewoneLastOfHerstelling, b, r, true⟩ = 0 ∧ Servicekosten.verrekening ⟨.gewoneLastOfHerstelling, b, r, false⟩ = b + r ∧
    Servicekosten.verrekening ⟨.buitengewoneHerstelling, b, r, false⟩ = r := ⟨rfl, rfl, rfl, rfl⟩

/-- Wat er met een appartement gebeurt (art. 5:122 lid 1 en 5:123 lid 4). -/
@[artikel "5:122" 1, artikel "5:123" 4]
inductive Appartementsgebeurtenis where
  /-- Overdracht van het appartementsrecht, of een andere overgang onder bijzondere titel. -/
  | bijzondereTitel
  /-- Toedeling bij een verdeling. -/
  | toedeling
  /-- Overgang onder algemene titel, zoals door erfopvolging. -/
  | algemeneTitel
  | vruchtgebruikGevestigd
  | vruchtgebruikOvergedragen
  | vruchtgebruikGeeindigd
  | verhuurd
  deriving DecidableEq, Repr

/-- Art. 5:122 en 5:123 lid 4: gelden de regels over de bijdragen en de verklaring (art. 5:122) en het ontslag uit de lening (art. 5:113 lid 5)? Bij overgang onder bijzondere titel en toedeling, en ook bij vestiging, overdracht en einde van vruchtgebruik. -/
@[artikel "5:122" 1, artikel "5:123" 4]
def Appartementsgebeurtenis.volgt122 : Appartementsgebeurtenis → Bool
  | .bijzondereTitel | .toedeling | .vruchtgebruikGevestigd | .vruchtgebruikOvergedragen | .vruchtgebruikGeeindigd => true
  | .algemeneTitel | .verhuurd => false

/-- **Wie een appartement erft, krijgt geen verklaring van het bestuur, wie het koopt of er vruchtgebruik van krijgt wel.** Een huurder heeft er niets mee te maken. -/
theorem art5_123_lid4_erfenis : ([.bijzondereTitel, .toedeling, .vruchtgebruikGevestigd, .vruchtgebruikOvergedragen, .vruchtgebruikGeeindigd].all Appartementsgebeurtenis.volgt122) = true ∧ Appartementsgebeurtenis.algemeneTitel.volgt122 = false ∧ Appartementsgebeurtenis.verhuurd.volgt122 = false := by decide

end Wetgeving.BurgerlijkWetboek
