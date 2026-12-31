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

/-- Art. 5:106 lid 1–3 en 7 en 5:107: mag wie dit recht heeft splitsen? Een erfpachter of opstaller heeft toestemming van de grondeigenaar nodig, of een machtiging. -/
@[artikel "5:106" 1, artikel "5:106" 2, artikel "5:106" 3, artikel "5:106" 7, artikel "5:107"]
def Splitsingsobject.magSplitsen (o : Splitsingsobject) (r : Recht) (t : Toestemming) (machtigingVerleend : Bool) : Bool := match o with
  | .appartementsrecht verbiedt => r == .appartementsrecht && !verbiedt
  | _ => match r with
    | .eigendom => true
    | .erfpacht | .opstal => t.voldoende machtigingVerleend
    | _ => false

/-- **Een eigenaar splitst zijn pand zonder iemand iets te vragen, ook al moet het nog worden gebouwd; een erfpachter heeft de grondeigenaar nodig en een vruchtgebruiker kan het nooit.** -/
theorem art5_106_wieSplitst (t : Toestemming) (m b : Bool) : (Splitsingsobject.gebouwMetGrond b).magSplitsen .eigendom t m = true ∧ (Splitsingsobject.gebouwMetGrond b).magSplitsen .erfpacht (.geweigerd false) m = false ∧
    Splitsingsobject.grond.magSplitsen .opstal .geenVerklaring true = true ∧ Splitsingsobject.grond.magSplitsen .vruchtgebruik t m = false ∧ (Splitsingsobject.appartementsrecht false).magSplitsen .appartementsrecht t m = true := by
  refine ⟨rfl, by cases m <;> rfl, rfl, rfl, rfl⟩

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
  deriving DecidableEq, Repr

/-- Art. 5:106 lid 4 en 5:117 lid 1: het appartementsrecht als goed. -/
@[artikel "5:106" 4, artikel "5:117" 1]
def Appartementsrecht.goed (a : Appartementsrecht) : Goed := .aandeel a.inGoed

/-- **Een appartement koopt men bij de notaris, zoals een huis**: het aandeel volgt het goed waar het in zit, ook bij erfpacht en ook na ondersplitsing (art. 3:96). -/
theorem art5_117_registergoed (e : String) (p : Privegedeelte) (o : Leveringsomstandigheden) : (Appartementsrecht.goed ⟨e, voorbeeldGrond, p⟩).levering o = [.akteEnInschrijving] ∧
    (Appartementsrecht.goed ⟨e, .beperktRecht .erfpacht voorbeeldGrond, p⟩).levering o = [.akteEnInschrijving] ∧ (Appartementsrecht.goed ⟨e, .aandeel voorbeeldGrond, p⟩).registergoed = true :=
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

/-- Art. 5:111 en 5:112 lid 1 en 2: voldoet de inhoud? -/
@[artikel "5:109" 2, artikel "5:111", artikel "5:112" 1]
def Splitsingsakte.voldoet (a : Splitsingsakte) : Bool := a.tekeningVoldoet && a.ligging && a.omschrijvingGedeelten && a.kadastraleAanduidingEnEigenaar &&
  Reglementsonderdeel.alle.all (fun o => a.reglement.contains o || a.modelreglement.contains o) && a.statuten.any (·.volledig)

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

/-! ## Aandelen en schulden (art. 5:113, 5:115 en 5:116) -/

/-- De appartementen met hun breukdeel. Zonder andere verhouding in de akte (aandelen) of het reglement (schulden) is ieders deel gelijk (art. 5:113 lid 1 en 2). -/
@[artikel "5:113" 1, artikel "5:113" 2]
structure Appartementsverdeling where
  eigenaars : List String
  /-- Een andere verhouding, met de grondslag in de akte. -/
  afwijkend : Option (List Nat) := none
  deriving DecidableEq, Repr

@[artikel "5:113" 1, artikel "5:113" 2]
def Appartementsverdeling.delen (v : Appartementsverdeling) : List Nat := v.afwijkend.getD (v.eigenaars.map fun _ => 1)

/-- Art. 5:113 lid 2 en 5:115 lid 1: wat ieder bijdraagt in schulden en kosten, of in de canon of retributie. -/
@[artikel "5:113" 2, artikel "5:115" 1]
def Appartementsverdeling.bijdragen (v : Appartementsverdeling) (bedrag : Nat) : List Nat := evenredig bedrag v.delen

/-- **Zonder afspraak betaalt de studio evenveel als het penthouse.** Het reglement kan een andere verdeling geven, en samen betalen zij nooit meer dan de schuld. -/
theorem art5_113_penthouse (v : Appartementsverdeling) (b : Nat) : (Appartementsverdeling.mk ["studio", "penthouse"] none).bijdragen 100000 = [50000, 50000] ∧ (Appartementsverdeling.mk ["studio", "penthouse"] (some [1, 4])).bijdragen 100000 = [20000, 80000] ∧
    (v.bijdragen b).sum ≤ b := ⟨by decide, by decide, evenredig_nietMeer b _⟩

/-- Een schuld van de vereniging of van de gezamenlijke eigenaars (art. 5:113 lid 3–6). -/
@[artikel "5:113" 3, artikel "5:113" 4, artikel "5:113" 5, artikel "5:113" 6]
structure Appartementsschuld where
  bedrag : Nat
  /-- Een schuld van de vereniging (lid 5); anders een waarvoor de eigenaars gezamenlijk aansprakelijk zijn (lid 3 en 4). -/
  vanVereniging : Bool
  /-- Een geldlening van art. 5:126 lid 4. Die schuld is deelbaar (lid 6). -/
  geldlening : Bool := false
  /-- De prestatie is deelbaar. -/
  deelbaar : Bool := true
  deriving DecidableEq, Repr

@[artikel "5:113" 6]
def Appartementsschuld.isDeelbaar (s : Appartementsschuld) : Bool := s.deelbaar || s.geldlening

/-- Art. 5:113 lid 3 en 5: waarvoor een schuldeiser elke eigenaar kan aanspreken: voor zijn deel, of bij een ondeelbare prestatie voor het geheel. Lid 4 en 5: de vereniging zelf is altijd voor het geheel verbonden. Eerst de eigenaars, dan de vereniging. -/
@[artikel "5:113" 3, artikel "5:113" 4, artikel "5:113" 5]
def Appartementsschuld.aanTeSpreken (s : Appartementsschuld) (v : Appartementsverdeling) : List Nat × Nat := (if s.isDeelbaar then v.bijdragen s.bedrag else v.eigenaars.map fun _ => s.bedrag, s.bedrag)

/-- Art. 5:113 lid 5: is iemand op `ontstaan` appartementseigenaar geweest, dan is hij verbonden voor een schuld van de vereniging. Bij een geldlening wordt hij bij overdracht ontslagen voor zover de schuld in de opgave aan de koper stond (art. 5:122 lid 5). -/
@[artikel "5:113" 5]
def Appartementsschuld.oudEigenaarVerbonden (s : Appartementsschuld) (ontstaan eigenaarVan overgedragenOp : Dag) (deel opgegeven : Nat) : Nat :=
  if decide (eigenaarVan ≤ ontstaan) && decide (ontstaan ≤ overgedragenOp) then if s.geldlening then deel - opgegeven else deel else 0

/-- **Wie verkoopt, blijft aansprakelijk voor de oude dakrekening, maar niet voor de lening die in de opgave aan de koper stond.** Is de lening vergeten, dan zit de verkoper er nog aan vast. -/
theorem art5_113_lening (o e v : Dag) (d : Nat) (h1 : e ≤ o) (h2 : o ≤ v) : let lening : Appartementsschuld := { bedrag := 100000, vanVereniging := true, geldlening := true, deelbaar := false }
    lening.oudEigenaarVerbonden o e v d d = 0 ∧ lening.oudEigenaarVerbonden o e v d 0 = d ∧ Appartementsschuld.oudEigenaarVerbonden { lening with geldlening := false } o e v d d = d ∧
    lening.aanTeSpreken ⟨["A", "B"], none⟩ = ([50000, 50000], 100000) ∧ Appartementsschuld.aanTeSpreken { lening with geldlening := false } ⟨["A", "B"], none⟩ = ([100000, 100000], 100000) := by
  refine ⟨by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by simp [Appartementsschuld.oudEigenaarVerbonden, h1, h2], by decide, by decide⟩

/-- Art. 5:115 lid 2: de vereniging is hoofdelijk verbonden voor de canon of retributie die een eigenaar schuldig is. -/
@[artikel "5:115" 2]
def art5_115_verenigingBetaalt (v : Appartementsverdeling) (canon : Nat) (onbetaaldDoor : List String) : Nat := (((v.eigenaars.zip (v.bijdragen canon)).filter fun x => onbetaaldDoor.contains x.1).map (·.2)).sum

/-- De canon van een gesplitste erfpacht of opstal (art. 5:116). -/
@[artikel "5:116" 1, artikel "5:116" 2, artikel "5:116" 4]
structure Appartementscanon where
  /-- De termijnen van de gehele canon waarvan geen deel is betaald. -/
  geheelOnbetaald : List Canontermijn
  /-- De termijnen van het deel van dit ene appartement. -/
  deelOnbetaald : List Canontermijn
  deriving DecidableEq, Repr

/-- Art. 5:116 lid 1–3: kan de eigenaar de hele erfpacht opzeggen wegens de canon? Alleen als de gehele canon over twee opeenvolgende jaren onbetaald bleef. `ingeschrevenen`: de betekeningen aan beperkt gerechtigden en beslagleggers, ook die op één appartement (lid 3). -/
@[artikel "5:116" 1, artikel "5:116" 2, artikel "5:116" 3]
def Appartementscanon.opzegging (c : Appartementscanon) (op tegen : Dag) (ingeschrevenen : List (Option Dag)) : Erfpachtopzegging :=
  { grond := .tekortkoming c.geheelOnbetaald false, op, tegen, betekendAanIngeschrevenen := ingeschrevenen }

/-- Art. 5:116 lid 4: kan de rechter dit ene appartement aan de grondeigenaar toewijzen? De dagvaarding moet binnen acht dagen aan alle ingeschrevenen zijn betekend, op straffe van niet-ontvankelijkheid. Een beding ten nadele van de
appartementseigenaar is nietig (lid 7) en telt hier dus niet. -/
@[artikel "5:116" 4, artikel "5:116" 7]
def Appartementscanon.toewijzingMogelijk (c : Appartementscanon) (gedagvaard : Dag) (betekeningen : List (Option Dag)) (_beding : Bool := false) : Bool :=
  verzuimTweeJaren c.deelOnbetaald gedagvaard && betekeningen.all fun b => b.any fun d => (AlgemeneTermijnenwet.einddag gedagvaard (.dagen 8)).any (d ≤ ·)

/-- **Eén wanbetaler kan de andere bewoners hun huis niet kosten.** Betaalt alleen hij niet, dan kan de grondeigenaar de erfpacht niet opzeggen, maar wel zijn appartement laten toewijzen. De vereniging is voor zijn deel ook aan te spreken. -/
theorem art5_116_wanbetaler : let op := Datum.nr ⟨2026, 3, 2⟩; let c : Appartementscanon := ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩
    (c.opzegging op (Datum.nr ⟨2026, 6, 1⟩) []).geldig = false ∧ c.toewijzingMogelijk op [some op] = true ∧ c.toewijzingMogelijk op [none] = false ∧
    art5_115_verenigingBetaalt ⟨["A", "B", "C", "D"], none⟩ 400000 ["B"] = 100000 := by decide +kernel

/-- **De bank van de wanbetaler moet het binnen acht dagen horen**, anders is de eis niet-ontvankelijk, ook als er een beding is dat dit niet nodig noemt. Gedagvaard op 2 maart 2026: betekend uiterlijk 10 maart. -/
theorem art5_116_achtDagen (b : Bool) : let op := Datum.nr ⟨2026, 3, 2⟩; let c : Appartementscanon := ⟨[], [onbetaaldeCanon 2025, onbetaaldeCanon 2026]⟩
    c.toewijzingMogelijk op [some (Datum.nr ⟨2026, 3, 10⟩)] b = true ∧ c.toewijzingMogelijk op [some (Datum.nr ⟨2026, 3, 11⟩)] b = false := by cases b <;> decide +kernel

/-- Art. 5:116 lid 5 en 6: na de inschrijving van het onherroepelijke vonnis gaat het appartement over, vervallen de beperkte rechten en beslagen, en betaalt de grondeigenaar de waarde min zijn vordering. Eerst of het overgaat, dan het bedrag.
De akte van vestiging kan bepalen hoe de waarde wordt vastgesteld (`waarde`). -/
@[artikel "5:116" 5, artikel "5:116" 6]
def art5_116_overgang (toegewezen inKrachtVanGewijsde ingeschreven : Bool) (waarde vordering : Nat) : Bool × Nat :=
  let over := art3_27_inschrijfbaar toegewezen inKrachtVanGewijsde && ingeschreven
  (over, if over then waardevergoeding waarde vordering else 0)

/-- Zolang hoger beroep openstaat, blijft de bewoner eigenaar; daarna krijgt hij de waarde min zijn schuld. -/
theorem art5_116_hogerBeroep (w v : Nat) : art5_116_overgang true false true w v = (false, 0) ∧ art5_116_overgang true true true w v = (true, w - v) ∧ (art5_116_overgang true true false w v).1 = false := ⟨rfl, rfl, rfl⟩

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
@[artikel "5:119" 1, artikel "5:119" 2, artikel "5:119" 3]
structure Appartementsverandering where
  nadeelAnderGedeelte : Bool
  toestemmingAnderen : Bool := false
  /-- Lid 2: de verzekeringspremie voor en na. -/
  premieVoor : Nat := 0
  premieNa : Nat := 0
  /-- Lid 3: wat de goederen bij opheffing door de verandering minder waard zijn. -/
  waardedaling : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5:119 lid 1 en 4: mag het? Het reglement kan anders bepalen. -/
@[artikel "5:119" 1, artikel "5:119" 4]
def Appartementsverandering.mag (v : Appartementsverandering) (reglement : Option Bool := none) : Bool := reglement.getD (!v.nadeelAnderGedeelte || v.toestemmingAnderen)

/-- Art. 5:119 lid 2 en 3: het premieverschil komt voor zijn rekening en die van zijn opvolgers, en een waardedaling telt bij opheffing van de splitsing tegen hem, ook als de verandering geoorloofd was. Leeskeuze: alleen een hogere premie is een verschil voor zijn rekening. -/
@[artikel "5:119" 2, artikel "5:119" 3]
def Appartementsverandering.voorRekening (v : Appartementsverandering) (bijOpheffing : Bool) : Nat := (v.premieNa - v.premieVoor) + if bijOpheffing then v.waardedaling else 0

/-- **Een open keuken mag zonder te vragen, maar de rekening ervan komt later.** Wie een muur weghaalt die niemand mist, hoeft het alleen te melden; kost het gebouw daardoor bij de opheffing waarde, dan betaalt hij of zijn koper. -/
theorem art5_119_openKeuken : let keuken : Appartementsverandering := { nadeelAnderGedeelte := false, premieVoor := 100, premieNa := 130, waardedaling := 5000 }
    keuken.mag = true ∧ keuken.voorRekening false = 30 ∧ keuken.voorRekening true = 5030 ∧ keuken.mag (some false) = false ∧ Appartementsverandering.mag { nadeelAnderGedeelte := true } = false ∧ art5_108_nakoming false true = (true, true) := by decide

/-- Een nieuwe reglementsbepaling tegenover een huurder of andere gebruiker (art. 5:120 lid 2 en 3 en 5:128 lid 2). -/
@[artikel "5:120" 2, artikel "5:120" 3, artikel "5:128" 2]
structure Gebruikersregel where
  /-- Een voorschrift over gebruik, beheer of onderhoud; anders geldt het alleen als het reglement het op gebruikers van toepassing verklaart (`vanToepassingVerklaard`). -/
  overGebruikBeheerOnderhoud : Bool
  vanToepassingVerklaard : Bool := false
  /-- Lid 3: hij is huurder en de bepaling is na zijn huurovereenkomst ingeschreven. Ook: een gebruiksregel van de vergadering (art. 5:128). -/
  instemmingNodig : Bool := false
  ingestemd : Toestemming := .geenVerklaring
  /-- De kantonrechter besliste op verzoek van een eigenaar dat de bepaling gaat gelden. -/
  rechterBesliste : Bool := false
  deriving DecidableEq, Repr

@[artikel "5:120" 2, artikel "5:120" 3, artikel "5:128" 2]
def Gebruikersregel.geldt (g : Gebruikersregel) : Bool := (g.overGebruikBeheerOnderhoud || g.vanToepassingVerklaard) && (!g.instemmingNodig || g.ingestemd == .gegeven || g.rechterBesliste)

/-- **Een nieuw hondenverbod geldt voor de zittende huurder niet, tenzij hij of de kantonrechter ermee instemt.** Voor wie daarna komt huren geldt het meteen. De rechter kan het ook opleggen als de huurder een goede reden had om te weigeren: art. 5:120 lid 3 stelt dat, anders dan art. 5:121, niet als
grens. -/
theorem art5_120_hondenverbod : let r : Gebruikersregel := { overGebruikBeheerOnderhoud := true, instemmingNodig := true, ingestemd := .geweigerd false }
    r.geldt = false ∧ Gebruikersregel.geldt { r with rechterBesliste := true } = true ∧ Gebruikersregel.geldt { r with instemmingNodig := false } = true ∧ (Toestemming.geweigerd false).vervangbaar = false := by decide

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

/-- Art. 5:121 lid 1 en 4: kan de kantonrechter de machtiging verlenen? -/
@[artikel "5:121" 1, artikel "5:121" 4]
def Machtigingsverzoeker.kanKrijgen (v : Machtigingsverzoeker) (t : Toestemming) : Bool := t.vervangbaar && match v with
  | .behoeftige => true
  | .gemeente voor totaal gebrek beheer => decide (totaal ≤ 2 * voor) && gebrek && beheer

vereist Omgevingswet art "4.3" lid 1 voor Machtigingsverzoeker.kanKrijgen omdat "art. 5:121 lid 4: de regels voor het in stand houden van bouwwerken"

/-- Art. 5:121 lid 2 en 3: gaat de handeling met kosten gepaard, dan kan de rechter op verzoek ook de verdeling bepalen, en bij een nieuw werk of nieuwe installatie de verdeling van het latere onderhoud. `doorRechter`: zijn verdeling. -/
@[artikel "5:121" 2, artikel "5:121" 3]
def art5_121_kosten (v : Appartementsverdeling) (doorRechter : Option (List Nat)) (kosten : Nat) : List Nat := Appartementsverdeling.bijdragen { v with afwijkend := doorRechter.or v.afwijkend } kosten

/-- **Bij een lekkend dak kan de gemeente naar de rechter zodra de helft van de stemmen voor herstel is**, ook als niemand uit het gebouw iets doet. De kosten van een nieuwe lift kan de rechter bij wie boven woont leggen. -/
theorem art5_121_dakEnLift : (Machtigingsverzoeker.gemeente 5 10 true true).kanKrijgen .geenVerklaring = true ∧ (Machtigingsverzoeker.gemeente 4 10 true true).kanKrijgen .geenVerklaring = false ∧ (Machtigingsverzoeker.gemeente 5 10 true true).kanKrijgen (.geweigerd false) = false ∧
    Machtigingsverzoeker.behoeftige.kanKrijgen (.geweigerd true) = true ∧ art5_121_kosten ⟨["beneden", "boven"], none⟩ (some [0, 1]) 8000 = [0, 8000] := by decide

/-! ## Verkoop en vruchtgebruik van een appartement (art. 5:122 en 5:123) -/

/-- De bijdragen van één appartement bij een overgang (art. 5:122 lid 3–6). -/
@[artikel "5:122" 3, artikel "5:122" 4, artikel "5:122" 5, artikel "5:122" 6]
structure Appartementsoverdracht where
  /-- Bijdragen die in het lopende of voorafgaande boekjaar opeisbaar werden of worden. -/
  recenteBijdragen : Nat
  /-- Wat de verklaring van het bestuur noemt; zij vermeldt ook het reservefonds en de schulden van de vereniging (lid 6). `none`: er is geen verklaring aan de akte gehecht. -/
  opgave : Option Nat
  /-- Lid 4: het reglement laat alleen de een of alleen de ander aansprakelijk zijn. -/
  volgensReglement : Option Stemgerechtigde := none
  deriving DecidableEq, Repr

/-- Art. 5:122 lid 3–5: wat de koper tegenover de vereniging schuldig kan zijn: hoogstens wat in de opgave staat. Leeskeuze: zonder verklaring geldt die grens niet, want er is dan geen opgave waaruit een bedrag blijkt. In `volgensReglement` staat
`.eigenaar` voor de vroegere eigenaar. -/
@[artikel "5:122" 3, artikel "5:122" 4, artikel "5:122" 5]
def Appartementsoverdracht.koper (a : Appartementsoverdracht) : Nat := if a.volgensReglement == some .eigenaar then 0 else a.opgave.elim a.recenteBijdragen (min a.recenteBijdragen)

/-- Art. 5:122 lid 3 en 4: de verkoper blijft voor alles aansprakelijk, tenzij het reglement alleen de koper aanwijst. -/
@[artikel "5:122" 3, artikel "5:122" 4]
def Appartementsoverdracht.verkoper (a : Appartementsoverdracht) : Nat := if a.volgensReglement == some .andereGerechtigde then 0 else a.recenteBijdragen

/-- **De koper betaalt nooit meer achterstand dan de notaris hem liet zien**, en een vergeten achterstand haalt de vereniging bij de verkoper. -/
theorem art5_122_verklaring (r o : Nat) : Appartementsoverdracht.koper ⟨r, some o, none⟩ ≤ o ∧ Appartementsoverdracht.koper ⟨r, some 0, none⟩ = 0 ∧ Appartementsoverdracht.verkoper ⟨r, some 0, none⟩ = r ∧ Appartementsoverdracht.koper ⟨r, none, none⟩ = r := by
  refine ⟨Nat.min_le_right _ _, by simp [Appartementsoverdracht.koper], rfl, rfl⟩

/-- **Het reglement kan de achterstand helemaal bij de een of de ander leggen.** Wijst het alleen de verkoper aan, dan betaalt de koper niets, en andersom. -/
theorem art5_122_reglement (r : Nat) (o : Option Nat) : Appartementsoverdracht.koper ⟨r, o, some .eigenaar⟩ = 0 ∧ Appartementsoverdracht.verkoper ⟨r, o, some .eigenaar⟩ = r ∧ Appartementsoverdracht.verkoper ⟨r, o, some .andereGerechtigde⟩ = 0 ∧
    Appartementsoverdracht.koper ⟨r, none, some .andereGerechtigde⟩ = r := ⟨rfl, rfl, rfl, rfl⟩

/-- **De bijdragen waarvoor de koper instaat, zijn ook de bevoorrechte**: art. 3:286 noemt het lopende en het vorige kalenderjaar, art. 5:122 het lopende en het vorige boekjaar. Valt het boekjaar samen met het kalenderjaar, dan gaat het om dezelfde
schuld; die van twee jaar terug valt buiten beide. -/
theorem art5_122_en_3_286 (jaar : Nat) : art3_286_bijdrageBevoorrecht jaar jaar = true ∧ art3_286_bijdrageBevoorrecht jaar (jaar + 1) = true ∧ art3_286_bijdrageBevoorrecht jaar (jaar + 2) = false := by
  simp [art3_286_bijdrageBevoorrecht]

/-- Art. 5:122 lid 1 en 2: de rechten als appartementseigenaar gaan mee, tenzij anders bepaald, en de verkrijger meldt zijn verkrijging onverwijld schriftelijk aan de vereniging. Eerst of de rechten meegaan, dan of aan de meldplicht is voldaan. -/
@[artikel "5:122" 1, artikel "5:122" 2]
def art5_122_overgang (andersBepaald : Bool) (melding : Option Verklaringsvorm) (onverwijld : Bool) : Bool × Bool := (!andersBepaald, onverwijld && melding.any (·.voldoet true))

/-- De voorzitter bellen is geen melding: de wet vraagt een schriftelijke mededeling, en die vorm volgt de regel van art. 3:37 lid 2. -/
theorem art5_122_bellen : art5_122_overgang false (some .mondeling) true = (true, false) ∧ (art5_122_overgang false none true).2 = false := by decide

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

/-- **De vereniging stuurt de rekening voor een nieuw dak naar de weduwe, maar aan het einde krijgt zij die terug.** Tussen haar en de eigenaar telt dezelfde verdeling als in art. 3:220: gewone lasten voor haar, buitengewone voor hem. -/
theorem art5_123_dak (b r : Nat) : Servicekosten.verrekening ⟨.buitengewoneHerstelling, b, r, true⟩ = -(b : Int) ∧ Servicekosten.verrekening ⟨.gewoneLastOfHerstelling, b, r, true⟩ = 0 ∧ Servicekosten.verrekening ⟨.gewoneLastOfHerstelling, b, r, false⟩ = b + r ∧
    Servicekosten.verrekening ⟨.buitengewoneHerstelling, b, r, false⟩ = r := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 5:123 lid 4: de regels over de bijdragen en de verklaring (art. 5:122) en het ontslag uit de lening (art. 5:113 lid 5) gelden ook bij vestiging, overdracht en einde van vruchtgebruik, maar niet bij verhuur. -/
@[artikel "5:123" 4]
def art5_123_verklaringNodig (r : Recht) (vestigingOverdrachtOfEinde : Bool) : Bool := r == .eigendom || r == .appartementsrecht || (r == .vruchtgebruik && vestigingOverdrachtOfEinde)

theorem art5_123_huurder : art5_123_verklaringNodig .huur true = false ∧ art5_123_verklaringNodig .vruchtgebruik true = true ∧ art5_123_verklaringNodig .appartementsrecht false = true := by decide

end Wetgeving.BurgerlijkWetboek
