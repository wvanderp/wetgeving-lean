import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.CooperatieToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvToezicht

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 6: de structuurvennootschap (art. 2:153–2:164a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wanneer het regime geldt, wie commissaris kan zijn en welke besluiten goedkeuring vragen, staat in `Boek2/Structuurregime.lean`. De bv heeft in art. 2:262–2:274a vrijwel dezelfde regels.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vrijgesteld, verzwakt of volledig (art. 2:153 lid 3 en 2:155–2:157) -/

/-- Waarom een grote vennootschap geen opgaaf hoeft te doen (art. 2:153 lid 3). -/
@[artikel "2:153" 3]
inductive Structuurvrijstelling where
  /-- a: afhankelijke maatschappij van een rechtspersoon waarop het regime al van toepassing is (ook een SE of SCE met dezelfde statuten). -/
  | afhankelijkVanStructuur
  /-- b: zij beheert en financiert alleen groepsmaatschappijen en deelnemingen. `binnen`, `totaal`: werknemers van haar en de groep in Nederland en overal. -/
  | internationaleHolding (alleenBeheer : Bool) (binnen totaal : Nat)
  /-- c: zij verleent (vrijwel) alleen diensten aan zo'n holding en haar groep. -/
  | dienstverlenerHolding
  /-- d: samenwerkingsverband: structuurrechtspersonen (of hun afhankelijke maatschappijen) hebben samen zoveel van het kapitaal. -/
  | samenwerking (deelnemers kapitaal geplaatst : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:153 lid 3: de vrijstelling geldt. -/
@[artikel "2:153" 3]
def Structuurvrijstelling.geldt : Structuurvrijstelling → Bool
  | .afhankelijkVanStructuur | .dienstverlenerHolding => true
  | .internationaleHolding b n t => b && decide (2 * n < t)
  | .samenwerking d k g => decide (2 ≤ d ∧ g ≤ 2 * k)

/-- Wie de aandelen heeft, voor het verzwakte regime (art. 2:155 en 2:155a). -/
@[artikel "2:155" 1, artikel "2:155" 2, artikel "2:155a" 1]
inductive Structuureigenaar where
  /-- Art. 2:155: buitenlandse rechtspersonen (alleen, samen, of met een structuurrechtspersoon) met zoveel kapitaal. `binnen`, `totaal`: de werknemers van vennootschap, die rechtspersonen en hun groepen in Nederland en overal. -/
  | buitenlandsConcern (kapitaal geplaatst binnen totaal : Nat)
  /-- Art. 2:155a lid 1 onder a: een mens, of mensen die samenwerken, met zoveel kapitaal. -/
  | mensen (kapitaal geplaatst : Nat)
  /-- Onder b: een stichting, vereniging of publiekrechtelijke rechtspersoon, voor eigen rekening. -/
  | stichtingVerenigingOfOverheid (kapitaal geplaatst : Nat)
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:155 en 2:155a: art. 2:162 en 2:164a lid 2 gelden niet: de algemene vergadering blijft de bestuurders benoemen. Bij een buitenlands concern is de helft van het kapitaal genoeg, maar niet als de meeste werknemers in Nederland werken; bij mensen, stichtingen en
overheden moet het om het hele kapitaal gaan. -/
@[artikel "2:155" 1, artikel "2:155" 2, artikel "2:155" 3, artikel "2:155a" 1]
def Structuureigenaar.verzwakt : Structuureigenaar → Bool
  | .buitenlandsConcern k g n t => decide (g ≤ 2 * k ∧ 2 * n ≤ t)
  | .mensen k g | .stichtingVerenigingOfOverheid k g => decide (g ≤ k)
  | .anders => false

/-- Wie met de mens van art. 2:155a gelijkstaat. -/
@[artikel "2:155a" 2]
inductive Familielid where
  | echtgenootOfPartner
  /-- Een bloedverwant na zijn overlijden, met de dag waarop zij een onderlinge regeling aangingen. -/
  | bloedverwant (v : Verwantschap) (overleden : Dag) (regeling : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 2:155a lid 2: gelijkgesteld: de partner, en bloedverwanten in rechte lijn die binnen zes maanden na het overlijden een regeling tot samenwerking maakten. -/
@[artikel "2:155a" 2]
def Familielid.gelijkgesteld : Familielid → Bool
  | .echtgenootOfPartner => true
  | .bloedverwant v o r => v.rechteLijn && r.any fun d => decide (o ≤ d ∧ d ≤ Kalender.maandenLater o 6)

/-- Hoe streng het structuurregime voor een nv is. -/
@[artikel "2:154" 1, artikel "2:155" 1, artikel "2:157" 1, artikel "2:157" 2]
inductive Regimesterkte where
  | geen
  /-- Commissarissen volgens art. 2:158–2:161a, maar de vergadering benoemt het bestuur. -/
  | verzwakt
  | volledig
  deriving DecidableEq, Repr

/-- Art. 2:154, 2:155, 2:155a en 2:157: de sterkte op deze dag. Vrijwillig kan zij het volledige of het verzwakte regime kiezen; onder het verzwakte regime kan zij art. 2:162 alsnog overnemen. `vrijwillig`: gekozen, met of zonder art. 2:162. -/
@[artikel "2:154" 1, artikel "2:155" 1, artikel "2:155a" 1, artikel "2:157" 1, artikel "2:157" 2]
def regimesterkte (opgaaf : Option Structuuropgaaf) (vrijstellingen : List Structuurvrijstelling) (e : Structuureigenaar) (vrijwillig : Option Bool) (op : Dag) : Regimesterkte :=
  if opgaaf.any (·.regimeGeldt op) && !vrijstellingen.any (·.geldt) then (if e.verzwakt && !vrijwillig.getD false then .verzwakt else .volledig)
  else match vrijwillig with
    | some true => .volledig
    | some false => .verzwakt
    | none => .geen

/-- **Is de moeder een buitenlands concern, dan houden de aandeelhouders het recht om de directie te kiezen**, tenzij het meeste personeel in Nederland werkt. Een familie moet daarvoor alle aandelen hebben. Een nv onder een structuurvennootschap is helemaal vrij. -/
theorem art2_155_moeder : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }; let d := Datum.nr ⟨2026, 1, 1⟩
    regimesterkte (some o) [] .anders none d = .volledig ∧ regimesterkte (some o) [] (.buitenlandsConcern 50 100 40 100) none d = .verzwakt ∧ regimesterkte (some o) [] (.buitenlandsConcern 50 100 51 100) none d = .volledig ∧
    regimesterkte (some o) [] (.buitenlandsConcern 49 100 40 100) none d = .volledig ∧ regimesterkte (some o) [] (.mensen 100 100) none d = .verzwakt ∧ regimesterkte (some o) [] (.mensen 99 100) none d = .volledig ∧
    regimesterkte (some o) [] (.stichtingVerenigingOfOverheid 100 100) none d = .verzwakt ∧ regimesterkte (some o) [] (.stichtingVerenigingOfOverheid 99 100) none d = .volledig ∧
    regimesterkte (some o) [.afhankelijkVanStructuur] .anders none d = .geen ∧ regimesterkte (some o) [] (.mensen 100 100) (some true) d = .volledig ∧ regimesterkte none [] .anders (some false) d = .verzwakt ∧ regimesterkte none [] .anders (some true) d = .volledig ∧
    regimesterkte none [] .anders none d = .geen ∧ regimesterkte (some o) [.internationaleHolding false 0 100] .anders none d = .volledig := by decide +kernel

/-- **Precies de helft van het personeel in Nederland is voor een holding te veel**: de meerderheid moet in het buitenland werken. Twee structuurconcerns met samen de helft van een dochter maken haar vrij, één niet. Kinderen kunnen het familiebedrijf in het lichte regime houden, neven niet. -/
theorem art2_153_lid3_holding : let d := Datum.nr ⟨2026, 3, 1⟩
    (Structuurvrijstelling.internationaleHolding true 49 100).geldt = true ∧ (Structuurvrijstelling.internationaleHolding true 50 100).geldt = false ∧ (Structuurvrijstelling.internationaleHolding false 0 100).geldt = false ∧ Structuurvrijstelling.dienstverlenerHolding.geldt = true ∧
    (Structuurvrijstelling.samenwerking 2 50 100).geldt = true ∧ (Structuurvrijstelling.samenwerking 1 100 100).geldt = false ∧ (Structuurvrijstelling.samenwerking 2 49 100).geldt = false ∧ (Structuureigenaar.buitenlandsConcern 50 100 50 100).verzwakt = true ∧ Familielid.echtgenootOfPartner.gelijkgesteld = true ∧
    (Familielid.bloedverwant ⟨0, 1⟩ d (some (Datum.nr ⟨2026, 9, 1⟩))).gelijkgesteld = true ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some (Datum.nr ⟨2026, 9, 2⟩))).gelijkgesteld = false ∧ (Familielid.bloedverwant ⟨0, 1⟩ d none).gelijkgesteld = false ∧
    (Familielid.bloedverwant ⟨2, 2⟩ d (some d)).gelijkgesteld = false ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some (d - 1))).gelijkgesteld = false := by decide +kernel

/-! ## Het regime weer verlaten (art. 2:154 lid 4–7) -/

/-- Wat er gebeurt als een structuurvennootschap onder een vrijstelling of het verzwakte regime komt te vallen. -/
@[artikel "2:154" 4, artikel "2:154" 5, artikel "2:154" 6]
structure Regimekeuze where
  /-- Lid 4: het bestuur stelt in de eerstvolgende vergadering voor om het regime los te laten of te houden. -/
  voorstelInEerstvolgendeVergadering : Bool := true
  stemming : Stemming
  /-- De dag van dat besluit. -/
  besloten : Dag
  /-- Lid 5: de dag van het voorstel tot statutenwijziging. -/
  statutenvoorstel : Option Dag := none
  statutenGewijzigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 4: het besluit is genomen, met een volstrekte meerderheid; de statuten kunnen daar niets aan toevoegen. -/
@[artikel "2:154" 4]
def Regimekeuze.genomen (k : Regimekeuze) (_statutenVragenMeer : Bool) : Bool := k.voorstelInEerstvolgendeVergadering && k.stemming.volstrekt

/-- Wie de ondernemingskamer vraagt de statuten vast te stellen (art. 2:154 lid 6). -/
@[artikel "2:154" 6]
inductive Statutenverzoeker where
  /-- Een aangewezen vertegenwoordiger van het bestuur of de raad van commissarissen. -/
  | vertegenwoordigerBestuurOfRaad
  | houder (a : Agendaverzoek)
  | ondernemingsraad
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 6: hij is bevoegd: ook wie een onderwerp op de agenda kan zetten (art. 2:114a). -/
@[artikel "2:154" 6]
def Statutenverzoeker.bevoegd : Statutenverzoeker → Bool
  | .vertegenwoordigerBestuurOfRaad => true
  | .houder a => a.genoeg
  | .ondernemingsraad => false

/-- Art. 2:154 lid 5: het voorstel kwam binnen twaalf maanden. Uitkomst: (op tijd, de ondernemingskamer kan de statuten vaststellen op verzoek van deze persoon). -/
@[artikel "2:154" 5]
def Regimekeuze.statuten (k : Regimekeuze) (verzoek : Option Statutenverzoeker) : Bool × Bool := (k.statutenvoorstel.any (· ≤ Kalender.maandenLater k.besloten 12), !k.statutenGewijzigd && verzoek.any (·.bevoegd))

/-- Art. 2:154 lid 7: de ondernemingskamer regelt zo nodig de gevolgen, en de griffier legt een afschrift van de beschikking neer bij het handelsregister. -/
@[artikel "2:154" 7]
def art2_154_lid7_neergelegd (beschikkingGegeven afschriftNeergelegd : Bool) : Bool := !beschikkingGegeven || afschriftNeergelegd

/-- **Lukt het de aandeelhouders niet om de statuten aan te passen, dan schrijft de rechter ze.** Drie procent van het kapitaal kan dat vragen, de ondernemingsraad niet. Een zwaardere meerderheid in de statuten houdt de keuze niet tegen. -/
theorem art2_154_rechterSchrijft : let d := Datum.nr ⟨2026, 5, 1⟩; let k : Regimekeuze := { stemming := { voor := 51, uitgebracht := 100 }, besloten := d, statutenvoorstel := some (Datum.nr ⟨2027, 5, 1⟩) }
    let h (n : Nat) : Statutenverzoeker := .houder { kapitaal := n, geplaatst := 100, ontvangen := d }
    k.genomen true = true ∧ ({ k with stemming := { voor := 50, uitgebracht := 100 } } : Regimekeuze).genomen false = false ∧ ({ k with voorstelInEerstvolgendeVergadering := false } : Regimekeuze).genomen false = false ∧ k.statuten (some (h 3)) = (true, true) ∧ k.statuten (some (h 2)) = (true, false) ∧
    k.statuten (some .ondernemingsraad) = (true, false) ∧ k.statuten (some .vertegenwoordigerBestuurOfRaad) = (true, true) ∧ k.statuten none = (true, false) ∧ ({ k with statutenGewijzigd := true } : Regimekeuze).statuten (some (h 3)) = (true, false) ∧
    (({ k with statutenvoorstel := some (Datum.nr ⟨2027, 5, 2⟩) } : Regimekeuze).statuten none).1 = false ∧ (({ k with statutenvoorstel := none } : Regimekeuze).statuten none).1 = false ∧
    art2_154_lid7_neergelegd true false = false ∧ art2_154_lid7_neergelegd false false = true ∧ art2_154_lid7_neergelegd true true = true := by decide +kernel

/-! ## Commissarissen benoemen (art. 2:158 en 2:159) -/

/-- Art. 2:158 lid 6: voor hoeveel zetels de ondernemingsraad een versterkt recht van aanbeveling heeft: een derde, waarbij het aantal leden eerst naar beneden wordt afgerond op een veelvoud van drie. -/
@[artikel "2:158" 6]
def art2_158_versterkt (leden : Nat) : Nat := leden / 3

/-- Een aanbeveling van de ondernemingsraad voor een versterkte zetel. -/
@[artikel "2:158" 6, artikel "2:158" 7]
structure VersterkteAanbeveling where
  /-- De raad van commissarissen maakt bezwaar omdat hij verwacht dat de kandidaat ongeschikt is of de raad niet naar behoren wordt samengesteld. -/
  bezwaar : Option Bezwaargrond := none
  redenenMeegedeeld : Bool := true
  /-- De dag waarop het overleg met de ondernemingsraad begon, en de dag van het verzoek aan de ondernemingskamer. -/
  overlegBegonnen : Dag
  verzoek : Option Dag := none
  /-- De ondernemingskamer acht het bezwaar gegrond. -/
  bezwaarGegrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 7: het verzoek aan de ondernemingskamer kan worden behandeld: na mededeling van redenen en vier weken overleg. -/
@[artikel "2:158" 7]
def VersterkteAanbeveling.verzoekOntvankelijk (a : VersterkteAanbeveling) : Bool := a.redenenMeegedeeld && a.verzoek.any fun d => decide (a.overlegBegonnen + 28 < d)

/-- Art. 2:158 lid 6–8: de raad moet de kandidaat op de voordracht zetten, tenzij de ondernemingskamer een bezwaar op een van de twee gronden gegrond verklaarde. -/
@[artikel "2:158" 6, artikel "2:158" 7, artikel "2:158" 8]
def VersterkteAanbeveling.opVoordracht (a : VersterkteAanbeveling) : Bool := !((a.bezwaar == some .ongeschikt || a.bezwaar == some .samenstelling) && a.verzoekOntvankelijk && a.bezwaarGegrond)

/-- Art. 2:158 lid 8: de ondernemingsraad wordt opgeroepen; daarna staat er niets meer open en er volgt geen kostenveroordeling, net als bij de coöperatie (art. 2:63f lid 10). -/
@[artikel "2:158" 8]
def art2_158_lid8_procedure (raadOpgeroepen : Bool) : Bool × Bool × Bool := art2_63f_procedure false raadOpgeroepen true

/-- **De ondernemingsraad mag bij acht commissarissen er twee aandragen, bij negen drie.** Weigeren kan de raad alleen via de ondernemingskamer, en niet voordat vier weken is gepraat. -/
theorem art2_158_versterktRecht : let d := Datum.nr ⟨2026, 9, 1⟩; let a : VersterkteAanbeveling := { overlegBegonnen := d }
    art2_158_versterkt 8 = 2 ∧ art2_158_versterkt 9 = 3 ∧ art2_158_versterkt 3 = 1 ∧ art2_158_versterkt 5 = 1 ∧ a.opVoordracht = true ∧ ({ a with bezwaar := some .ongeschikt } : VersterkteAanbeveling).opVoordracht = true ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = false ∧ ({ a with bezwaar := some .samenstelling, verzoek := some (d + 29), bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 28), bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = true ∧ ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29) } : VersterkteAanbeveling).opVoordracht = true ∧
    ({ a with bezwaar := some .mededelingGebrekkig, verzoek := some (d + 29), bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = true ∧
    ({ a with bezwaar := some .ongeschikt, redenenMeegedeeld := false, verzoek := some (d + 29), bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = true ∧ art2_158_lid8_procedure true = (true, false, false) ∧ art2_158_lid8_procedure false = (false, false, false) := by decide +kernel

/-- Art. 2:158 lid 3: de profielschets is in orde: over omvang en samenstelling, en besproken met de algemene vergadering en de ondernemingsraad, ook na elke wijziging. -/
@[artikel "2:158" 3]
def art2_158_lid3_profiel (omvangEnSamenstelling besprokenMetVergadering besprokenMetRaad : Bool) : Bool := omvangEnSamenstelling && besprokenMetVergadering && besprokenMetRaad

/-- Een voordracht van de raad van commissarissen aan de algemene vergadering. -/
@[artikel "2:158" 4, artikel "2:158" 5, artikel "2:158" 9]
structure VoordrachtStructuur where
  /-- Lid 4: met redenen, tegelijk bekend aan vergadering en ondernemingsraad, die op tijd een standpunt kon bepalen. -/
  gemotiveerd : Bool := true
  raad : Raadsstandpunt := { eigenRaad := true, gelegenheidVoorOproeping := true }
  /-- Lid 5: vergadering en ondernemingsraad wisten op tijd van de vacature, de reden, het profiel en een eventueel versterkt recht, zodat zij iemand konden aanbevelen. -/
  vacatureGemeld : Bool := true
  /-- De stemming: voor de benoeming, en tegen de voordracht. -/
  voorBenoeming : Stemming
  tegenVoordracht : Stemming
  /-- Lid 9: een tweede vergadering, nadat in de eerste wel de meerderheid tegen was maar geen derde van het kapitaal. -/
  tweedeVergadering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 9: de voordracht is afgewezen: met een volstrekte meerderheid die ten minste een derde van het kapitaal vertegenwoordigt; in de tweede vergadering is de meerderheid genoeg. -/
@[artikel "2:158" 9]
def VoordrachtStructuur.afgewezen (v : VoordrachtStructuur) : Bool := v.tegenVoordracht.metDerdeKapitaal || (v.tweedeVergadering && v.tegenVoordracht.volstrekt)

/-- Art. 2:158 lid 9, tweede zin: er kan een tweede vergadering komen. -/
@[artikel "2:158" 9]
def VoordrachtStructuur.tweedeVergaderingMogelijk (v : VoordrachtStructuur) : Bool := !v.tweedeVergadering && v.tegenVoordracht.volstrekt && !v.tegenVoordracht.metDerdeKapitaal

/-- Art. 2:158 lid 4 en 9: wie de kandidaat benoemt. Benoemt de vergadering hem niet en wijst zij de voordracht ook niet af, dan doet de raad van commissarissen het zelf. `none`: afgewezen of niet goed voorgedragen; de raad maakt een nieuwe voordracht. -/
@[artikel "2:158" 4, artikel "2:158" 9]
def VoordrachtStructuur.benoemdDoor (v : VoordrachtStructuur) : Option BenoemerCommissaris :=
  if !(v.gemotiveerd && v.raad.magNaarVergadering && v.vacatureGemeld) || v.afgewezen then none else if v.voorBenoeming.volstrekt then some .algemeneVergadering else some .raadVanCommissarissen

/-- **Niet komen opdagen is instemmen.** Wijst de vergadering de kandidaat niet met een derde van het kapitaal af, dan benoemt de raad van commissarissen hem gewoon. Bij de coöperatie (art. 2:63f) beslist dan de ondernemingskamer. -/
theorem art2_158_stilte : let nee : Stemming := { voor := 40, uitgebracht := 50, kapitaalVoor := 40, geplaatst := 100 }; let v : VoordrachtStructuur := { voorBenoeming := { voor := 10, uitgebracht := 50 }, tegenVoordracht := { voor := 0, uitgebracht := 50 } }
    v.benoemdDoor = some .raadVanCommissarissen ∧ ({ v with voorBenoeming := { voor := 26, uitgebracht := 50 } } : VoordrachtStructuur).benoemdDoor = some .algemeneVergadering ∧ ({ v with tegenVoordracht := nee } : VoordrachtStructuur).benoemdDoor = none ∧
    ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 } } : VoordrachtStructuur).benoemdDoor = some .raadVanCommissarissen ∧ ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 } } : VoordrachtStructuur).tweedeVergaderingMogelijk = true ∧
    ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 }, tweedeVergadering := true } : VoordrachtStructuur).benoemdDoor = none ∧ ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 }, tweedeVergadering := true } : VoordrachtStructuur).tweedeVergaderingMogelijk = false ∧
    ({ v with tegenVoordracht := nee } : VoordrachtStructuur).tweedeVergaderingMogelijk = false ∧ v.tweedeVergaderingMogelijk = false ∧ ({ v with gemotiveerd := false } : VoordrachtStructuur).benoemdDoor = none ∧
    ({ v with raad := { eigenRaad := true } } : VoordrachtStructuur).benoemdDoor = none ∧ ({ v with vacatureGemeld := false } : VoordrachtStructuur).benoemdDoor = none ∧ (VoordrachtCooperatie.benoemdDoor { kennisgeving := 0, daartoeBijeen := some 70, verzoekBenoeming := some (71, .raadVanCommissarissen) }) = some .ondernemingskamer ∧
    raadVoltallig 2 = false ∧ art2_158_lid3_profiel true true false = false ∧ art2_158_lid3_profiel true false true = false ∧ art2_158_lid3_profiel false true true = false ∧ art2_158_lid3_profiel true true true = true := by decide +kernel

/-- Art. 2:158 lid 10 en 2:162: de vergadering kan haar recht om aan te bevelen (of bij een bestuurder te worden gehoord) aan een commissie van aandeelhouders overdragen, voor telkens hooguit twee jaar, en altijd terugnemen. Uitkomst: de commissie heeft het recht op deze
dag. -/
@[artikel "2:158" 10]
def art2_158_lid10_commissie (overgedragen : Dag) (jaren : Nat) (teruggenomen : Option Dag) (op : Dag) : Bool := decide (jaren ≤ 2 ∧ overgedragen ≤ op ∧ op ≤ Kalender.jarenLater overgedragen jaren) && teruggenomen.all (op < ·)

/-- Hoe meer ondernemingsraden hun recht gebruiken (art. 2:158 lid 11 en 2:107a lid 4). -/
@[artikel "2:158" 11, artikel "2:107a" 4]
inductive Radenrecht where
  | afzonderlijk | gezamenlijk
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 11: elk apart, maar het versterkte recht van lid 6 samen. Bij het standpunt over grote besluiten (art. 2:107a lid 4) altijd samen. -/
@[artikel "2:158" 11]
def art2_158_lid11_hoe (versterkteAanbeveling : Bool) : Radenrecht := if versterkteAanbeveling then .gezamenlijk else .afzonderlijk

/-- Een lid van art. 2:158 waarvan de statuten afwijken. -/
@[artikel "2:158" 12]
def art2_158_lid12_magAfwijken (lid zin : Nat) (raadKeurtGoed ondernemingsraadStemtIn : Bool) : Bool := raadKeurtGoed && ondernemingsraadStemtIn && ([2, 4, 5, 6, 7].contains lid || (lid == 9 && decide (3 ≤ zin)))

/-- **Van het recht om een kandidaat weg te stemmen kan niemand de aandeelhouders beroven**: de eerste twee zinnen van lid 9 liggen vast. Over het versterkte recht valt te praten, als commissarissen en ondernemingsraad het goed vinden. -/
theorem art2_158_afwijken : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_158_lid12_magAfwijken 9 1 true true = false ∧ art2_158_lid12_magAfwijken 9 2 true true = false ∧ art2_158_lid12_magAfwijken 9 5 true true = true ∧ art2_158_lid12_magAfwijken 6 1 true true = true ∧ art2_158_lid12_magAfwijken 6 1 true false = false ∧ art2_158_lid12_magAfwijken 6 1 false true = false ∧
    art2_158_lid12_magAfwijken 3 1 true true = false ∧ art2_158_lid12_magAfwijken 1 1 true true = false ∧ art2_158_lid12_magAfwijken 8 1 true true = false ∧ art2_158_lid12_magAfwijken 2 1 true true = true ∧ art2_158_lid12_magAfwijken 4 1 true true = true ∧ art2_158_lid12_magAfwijken 7 1 true true = true ∧
    art2_158_lid12_magAfwijken 5 1 true true = true ∧ art2_158_lid12_magAfwijken 9 3 true true = true ∧ art2_158_lid10_commissie d 2 none (Datum.nr ⟨2028, 9, 1⟩) = true ∧ art2_158_lid10_commissie d 2 none (Datum.nr ⟨2028, 9, 2⟩) = false ∧ art2_158_lid10_commissie d 3 none d = false ∧
    art2_158_lid10_commissie d 2 (some (d + 5)) (d + 5) = false ∧ art2_158_lid10_commissie d 2 (some (d + 5)) (d + 4) = true ∧ art2_158_lid10_commissie d 2 none (d - 1) = false ∧ art2_158_lid11_hoe true = .gezamenlijk ∧ art2_158_lid11_hoe false = .afzonderlijk := by decide +kernel

/-- Art. 2:159 lid 1: ontbreken alle commissarissen, anders dan na een opzegging van het vertrouwen (art. 2:161a), dan benoemt de algemene vergadering; anders loopt het via de raad of de ondernemingskamer. -/
@[artikel "2:159" 1]
def art2_159_benoemer (commissarissen : Nat) (naOpzeggingVertrouwen : Bool) : BenoemerCommissaris := if 0 < commissarissen then .raadVanCommissarissen else if naOpzeggingVertrouwen then .ondernemingskamer else .algemeneVergadering

/-- Art. 2:159 lid 2: wie de vergadering bijeenroept, vertelt de ondernemingsraad op tijd dat er commissarissen worden benoemd, en voor welke plaatsen zijn versterkte recht geldt. -/
@[artikel "2:159" 2]
def art2_159_lid2_ingelicht (tijdig versterkteZetelsVermeld : Bool) : Bool := tijdig && versterkteZetelsVermeld

/-- Art. 2:159 lid 3: ook als de vergadering benoemt, geldt het versterkte recht van de ondernemingsraad (art. 2:158 lid 6–8, 10 en 11). Uitkomst: het aantal zetels daarvoor. -/
@[artikel "2:159" 3]
def art2_159_lid3_versterkt (nieuweRaad : Nat) : Nat := art2_158_versterkt nieuweRaad

/-- **Verdwijnt de hele raad door een vliegtuigongeluk, dan kiest de vergadering; stuurt zij hem weg, dan kiest de rechter.** -/
theorem art2_159_weg : art2_159_benoemer 0 false = .algemeneVergadering ∧ art2_159_benoemer 0 true = .ondernemingskamer ∧ art2_159_benoemer 2 false = .raadVanCommissarissen ∧ art2_159_benoemer 1 true = .raadVanCommissarissen ∧ art2_159_lid3_versterkt 3 = 1 ∧
    art2_159_lid2_ingelicht true false = false ∧ art2_159_lid2_ingelicht false true = false ∧ art2_159_lid2_ingelicht true true = true := by decide

/-- Art. 2:160a: de beloningscommissie van de raad is goed samengesteld: er zit iemand in die de ondernemingsraad met zijn versterkte recht aanbeval. Alleen nodig als de raad de beloning van bestuurders vaststelt en zo'n commissie heeft. -/
@[artikel "2:160a"]
def art2_160a_commissie (raadBepaaltBeloning commissieIngesteld lidMetVersterkteAanbeveling : Bool) : Bool := !(raadBepaaltBeloning && commissieIngesteld) || lidMetVersterkteAanbeveling

/-- **Praten de commissarissen in een clubje over het loon van de directie, dan zit de man of vrouw van de ondernemingsraad erbij.** -/
theorem art2_160a_clubje (l : Bool) : art2_160a_commissie true true false = false ∧ art2_160a_commissie true true true = true ∧ art2_160a_commissie true false l = true ∧ art2_160a_commissie false true l = true := by cases l <;> decide

/-! ## Het vertrouwen opzeggen (art. 2:161a) -/

/-- Een besluit om het vertrouwen in de hele raad van commissarissen op te zeggen. -/
@[artikel "2:161a" 1, artikel "2:161a" 2]
structure Wantrouwensbesluit where
  stemming : Stemming
  gemotiveerd : Bool := true
  /-- De dag waarop het bestuur de ondernemingsraad over voorstel en gronden inlichtte, en die van de vergadering. -/
  raadIngelicht : Option Dag
  vergadering : Dag
  /-- Een standpunt van de ondernemingsraad is doorgegeven aan raad en vergadering; `none`: er is geen standpunt. -/
  standpuntDoorgegeven : Option Bool := none
  /-- De commissarissen zijn na een eerdere opzegging door de ondernemingskamer aangesteld. -/
  aangesteldDoorOndernemingskamer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:161a lid 1–3: het besluit is geldig en alle commissarissen zijn direct ontslagen. -/
@[artikel "2:161a" 1, artikel "2:161a" 2, artikel "2:161a" 3]
def Wantrouwensbesluit.ontslaatRaad (w : Wantrouwensbesluit) : Bool :=
  w.stemming.metDerdeKapitaal && w.gemotiveerd && w.raadIngelicht.any (fun d => decide (d + 30 ≤ w.vergadering)) && w.standpuntDoorgegeven.getD true && !w.aangesteldDoorOndernemingskamer

/-- Wat er na het ontslag moet gebeuren (art. 2:161a lid 3 en 4). -/
@[artikel "2:161a" 3, artikel "2:161a" 4]
inductive NaWantrouwen where
  /-- Het bestuur vraagt de ondernemingskamer onverwijld tijdelijke commissarissen. -/
  | verzoekOndernemingskamer
  /-- De tijdelijke raad zorgt binnen de gestelde termijn voor een nieuwe raad volgens art. 2:158. -/
  | nieuweRaadBevorderen
  | klaar
  deriving DecidableEq, Repr

/-- Art. 2:161a lid 3 en 4: de volgende stap. -/
@[artikel "2:161a" 3, artikel "2:161a" 4]
def volgendeStapNaWantrouwen (tijdelijkeRaad nieuweRaad : Bool) : NaWantrouwen := if nieuweRaad then .klaar else if tijdelijkeRaad then .nieuweRaadBevorderen else .verzoekOndernemingskamer

/-- **Aandeelhouders van een structuurvennootschap kunnen één commissaris niet ontslaan, maar wel allemaal tegelijk.** De ondernemingsraad moet dat dertig dagen van tevoren weten. Tijdelijke commissarissen van de rechter kunnen zij niet wegsturen. In de bedenktijd kan het ook niet (art.
2:114b). -/
theorem art2_161a_allemaal : let v := Datum.nr ⟨2026, 9, 30⟩; let w : Wantrouwensbesluit := { stemming := { voor := 60, uitgebracht := 100, kapitaalVoor := 34, geplaatst := 100 }, raadIngelicht := some (v - 30), vergadering := v }
    w.ontslaatRaad = true ∧ ({ w with raadIngelicht := some (v - 29) } : Wantrouwensbesluit).ontslaatRaad = false ∧ ({ w with raadIngelicht := none } : Wantrouwensbesluit).ontslaatRaad = false ∧ ({ w with stemming := { w.stemming with kapitaalVoor := 33 } } : Wantrouwensbesluit).ontslaatRaad = false ∧
    ({ w with gemotiveerd := false } : Wantrouwensbesluit).ontslaatRaad = false ∧ ({ w with standpuntDoorgegeven := some false } : Wantrouwensbesluit).ontslaatRaad = false ∧ ({ w with standpuntDoorgegeven := some true } : Wantrouwensbesluit).ontslaatRaad = true ∧
    ({ w with aangesteldDoorOndernemingskamer := true } : Wantrouwensbesluit).ontslaatRaad = false ∧ art2_144_mag .algemeneVergadering .algemeneVergadering true = false ∧ Vergaderbevoegdheid.vertrouwenOpzeggen.opgeschort true false = true ∧
    volgendeStapNaWantrouwen false false = .verzoekOndernemingskamer ∧ volgendeStapNaWantrouwen true false = .nieuweRaadBevorderen ∧ volgendeStapNaWantrouwen true true = .klaar := by decide +kernel

/-! ## Het bestuur benoemen, en één bestuur (art. 2:162 en 2:164a) -/

/-- Art. 2:162 en 2:164a lid 2: de raad van commissarissen, of bij één bestuur de niet uitvoerende bestuurders, benoemt of ontslaat een (uitvoerende) bestuurder. De vergadering hoort van een benoeming vooraf, en wordt over een ontslag gehoord. Een bindende voordracht kan niet. -/
@[artikel "2:162", artikel "2:164a" 2]
def art2_162_geldig (s : Regimesterkte) (ontslag vergaderingIngelicht vergaderingGehoord bindendeVoordracht : Bool) : Bool := s == .volledig && if ontslag then vergaderingGehoord else vergaderingIngelicht && !bindendeVoordracht

/-- Art. 2:158 lid 1 en 2:164a lid 1: de structuurvennootschap heeft het vereiste toezicht: een raad van commissarissen, of niet uitvoerende bestuurders, in beide gevallen ten minste drie. Voor hen gelden art. 2:158–2:161a. -/
@[artikel "2:158" 1, artikel "2:164a" 1]
def art2_164a_toezicht (commissarissen : Option Nat) (nietUitvoerend : Option Nat) : Bool := commissarissen.any raadVoltallig || nietUitvoerend.any raadVoltallig

/-- **Onder het volledige regime kiezen de commissarissen de directie, onder het verzwakte de aandeelhouders.** Ontslaan kan de raad pas na een gesprek met de vergadering. Een nv kan voor één bestuur kiezen, een coöperatie nu nog niet (art. 2:63k). -/
theorem art2_162_directie : art2_162_geldig .volledig false true false false = true ∧ art2_162_geldig .volledig false false false false = false ∧ art2_162_geldig .volledig false true false true = false ∧ art2_162_geldig .volledig true true false false = false ∧ art2_162_geldig .volledig true false true false = true ∧
    art2_162_geldig .verzwakt false true true false = false ∧ art2_162_geldig .geen false true true false = false ∧ art2_164a_toezicht none (some 3) = true ∧ art2_164a_toezicht none (some 2) = false ∧ art2_164a_toezicht (some 3) none = true ∧ art2_164a_toezicht none none = false ∧
    art2_63k_lid1_zonderRaad peildatum true = false := by decide

/-! ## Grenzen -/

/-- **Zonder verzoek aan de ondernemingskamer moet de aanbevolen kandidaat op de voordracht.** Een familieregeling kan al op de sterfdag worden gesloten, en een commissie begint op de dag van de overdracht. -/
theorem art2_158_zonderVerzoek : let d := Datum.nr ⟨2026, 9, 1⟩
    ({ overlegBegonnen := d, bezwaar := some .ongeschikt, bezwaarGegrond := true } : VersterkteAanbeveling).opVoordracht = true ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some d)).gelijkgesteld = true ∧ art2_158_lid10_commissie d 2 none d = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
