import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.SplitsingVennootschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 5: splitsing van nv en bv, besluit, uitstappen en akte (art. 2:334ee, 2:334ee1 en 2:334ff)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `SplitsingVennootschap.lean`. `SplitsingVennootschapstraject.akteMag` is de weg naar de akte met alle eisen van afdeling 4 en 5, en met de uitzonderingen van art. 2:334hh. De gekozen lezingen in de koppen van `FusieVennootschapBesluit.lean` (over art. 2:330, 2:330a en 2:331) gelden hier ook: de woorden zijn dezelfde.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334ee lid 1: een beleggingsfonds (icbe) heeft hier geen plafond van drie vierden: art. 2:330 lid 1 heeft daar een zin over, en dit lid niet. Andere lezing: de zin is vergeten en geldt ook hier.
- Art. 2:334ee lid 3: ook de notulen van een vereniging, coöperatie of onderlinge die een nv of bv opricht, zijn een notariële akte. Een stichting heeft geen algemene vergadering, en besluit de curator, dan is er ook geen. Andere lezing: het artikel gaat alleen over vennootschappen.
- Art. 2:334ee1 lid 1: naar de letter kan een houder van stemrechtloze aandelen ook geld vragen als zijn bv alleen een nieuwe nv-dochter opricht, hoewel hij dan zelf geen aandeel in een nv krijgt; art. 2:334hh noemt dit artikel niet. Andere lezing: het artikel beschermt alleen wie in een nv terechtkomt.
- Art. 2:334ee1 lid 3: de "splitsende en de reeds bestaande verkrijgende vennootschappen" besluiten allemaal hetzelfde: welke verkrijgers de schadeloosstelling voldoen. Een groepsmaatschappij besluit niet mee. Andere lezing: genoeg is dat ieder besluit dat een verkrijger het doet.
- Art. 2:334ee1 lid 3: "hoofdelijk" zijn de verkrijgers die volgens dat besluit moeten voldoen; zonder besluit is alleen de splitsende vennootschap de schuldenaar, want bij haar wordt het verzoek gedaan. Andere lezing: alle vennootschappen zijn altijd hoofdelijk verbonden.
- Art. 2:334ff lid 1, tweede zin: voor de splitsende vennootschap met alleen nieuwe dochters gelden lid 2 en 3 ook ("Dit besluit"). Art. 2:334ff lid 4 heeft eigen woorden en geen verwijzing; daar gelden zij niet, zoals bij art. 2:331 lid 4. Andere lezing: lid 2 en 3 gelden voor elk bestuursbesluit.
- Art. 2:334ff lid 4: "de verkrijgende vennootschappen" houden samen alle aandelen; het maakt niet uit of elk er heeft. Andere lezing: elke verkrijger moet aandeelhouder zijn.
- Art. 2:334cc lid 1 onder d met 2:334ff: krijgt ieder zijn eigen vennootschap, dan besluit altijd de algemene vergadering van de splitsende vennootschap, nooit haar bestuur. Andere lezing: lid 4 van art. 2:334ff gaat voor.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het besluit van de algemene vergadering (art. 2:334ee) -/

attribute [artikel "2:334ee" 1] titel7TweeDerdenBijLageOpkomst Titel7Besluitstand.stemming
attribute [artikel "2:334ee" 1, artikel "2:334ee" 2] titel7VergaderingBesloot
attribute [artikel "2:334ee" 2] Titel7Soortgroep.akkoord
attribute [artikel "2:334ee" 3] Titel7Vergaderweg.notulenInOrde

/-- **De vergadering besluit over een splitsing als over een fusie, behalve bij een beleggingsfonds.** Is 49 procent van het kapitaal er, dan zijn twee derden van de stemmen nodig, bij 50 procent niet. Een benadeelde groep keurt goed op of voor de dag van het besluit, en niet binnen de maand; de notaris schrijft ook haar notulen. Eisen de statuten vier
vijfden, dan moet een fonds dat bij een splitsing ook halen, en bij een fusie is drie vierden genoeg (art. 2:330 lid 1). -/
theorem art2_334ee_besluit : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := { fusieBvBesluit with op := Datum.nr ⟨2026, 10, 9⟩ }; let s (voor er : Nat) : Titel7Besluit := { b with stemming := { voor, uitgebracht := 20, vertegenwoordigd := er, geplaatst := 100 } }; let ok (b : Titel7Besluit) (gs : List Titel7Soortgroep) := titel7VergaderingBesloot b { fusieVergaderweg with groepen := gs } d
    let g (op : Dag) := [fusieSoortgroep (some op)]; let fonds := { s 15 80 with algemeneEis := some ⟨4, 5, false⟩ }
    ok (s 13 49) [] = false ∧ ok (s 14 49) [] = true ∧ ok (s 11 50) [] = true ∧ ok (s 10 50) [] = false ∧ ok b (g (Datum.nr ⟨2026, 10, 9⟩)) = true ∧ ok b (g (Datum.nr ⟨2026, 10, 10⟩)) = false ∧ ok b (g (Datum.nr ⟨2026, 10, 2⟩)) = true ∧ ok b (g (Datum.nr ⟨2026, 10, 1⟩)) = false ∧ ok b [fusieSoortgroep none] = false ∧
    ok fonds [] = false ∧ titel7VergaderingBesloot fonds fusieVergaderweg d true = true := by decide +kernel

/-! ## Het besluit van het bestuur (art. 2:334ff) -/

attribute [artikel "2:334ff" 1, artikel "2:334ff" 2, artikel "2:334ff" 3, artikel "2:334ff" 4] Titel7Bestuursbesluit Titel7Bestuursbesluit.kan
attribute [artikel "2:334ff" 1, artikel "2:334ff" 4] Titel7Bestuursrol titel7BestuurBesloot
attribute [artikel "2:334ff" 3] Titel7Bijeenroepingsverzoek Titel7Bestuursbesluit.vergaderingVerzocht
attribute [artikel "2:334ff" 2, artikel "2:334ff" 3] titel7EigenAankondiging

/-- Art. 2:334ff lid 4: "de verkrijgende vennootschappen" houden "alle aandelen … in de splitsende vennootschap". -/
@[artikel "2:334ff" 4]
def Splitsing.vanVerkrijgers (s : Splitsing) : Bool := !s.splitser.houders.isEmpty && s.splitser.houders.all fun h => s.partijen.any fun p => p.nummer == h && p.nummer != s.splitser.nummer && p.vennootschap

/-- Art. 2:334ff lid 1 en 4 en 2:334ii lid 2: waarom het bestuur van partij `p` misschien zelf kan besluiten. Een verkrijgende vennootschap en een groepsmaatschappij die de aandelen toekent altijd (lid 1); de splitsende vennootschap als de verkrijgers haar helemaal hebben (lid 4), of als alle verkrijgers haar eigen nieuwe dochters zijn (lid 1, tweede zin). -/
@[artikel "2:334ff" 1, artikel "2:334ff" 4, artikel "2:334ii" 2]
def Splitsing.bestuursrol (s : Splitsing) (p : Fusiepartij) : Titel7Bestuursrol :=
  if !p.vennootschap || !s.deelnemers.any (·.nummer == p.nummer) then .geen else if p.nummer != s.splitser.nummer then .verkrijgend else if s.vanVerkrijgers then .volleDochter else if s.alleenNieuweDochters then .verkrijgend else .geen

/-- **Brengt een bv haar bedrijf onder in een nieuwe dochter, dan kan haar bestuur dat zelf besluiten.** Komt er ook maar één andere verkrijger bij, of krijgen haar aandeelhouders iets, dan niet. Is zij zelf helemaal van de verkrijgers, dan kan het wel. Bij een fusie kan het bestuur van wie verdwijnt dat alleen in dat laatste geval. -/
theorem art2_334ff_lid1_4_wie : let bv := Rechtsvorm.beslotenVennootschap; let u := splitsingUitzakking; let alle := Splitsingstoekenning.alleAanSplitser 30 10; let rol (s : Splitsing) := s.bestuursrol s.splitser; let b (h : List Nat) (k : List Splitsingsverkrijger) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv h, verkrijgers := k }
    let twee := splitsingBestaand 2 bv [8] .geen; let drie := splitsingNieuw 3 bv .aanHouders
    rol u = .verkrijgend ∧ rol { u with verkrijgers := splitsingNieuw 3 bv .aanHouders :: u.verkrijgers } = .geen ∧ rol splitsingZuiver = .geen ∧ rol { u with splitser := fusiePartij 1 .vereniging [7] } = .geen ∧ rol (b [2] [twee, drie]) = .volleDochter ∧ rol (b [2, 9] [twee, drie]) = .geen ∧ rol (b [3] [twee, drie]) = .geen ∧ rol (b [] [twee, drie]) = .geen ∧
    rol (b [2, 4] [twee, splitsingBestaand 4 bv [8] .geen]) = .volleDochter ∧ rol (b [2, 5] [splitsingViaMoeder bv, drie]) = .geen ∧ (b [2] [twee, drie]).bestuursrol (fusiePartij 2 bv [8]) = .verkrijgend ∧ (b [9] [splitsingViaMoeder bv, drie]).bestuursrol (fusiePartij 5 bv [4]) = .verkrijgend ∧ (b [2] [twee, drie]).bestuursrol (fusiePartij 3 bv []) = .geen ∧
    rol { u with verkrijgers := [splitsingNieuw 2 .naamlozeVennootschap alle, splitsingNieuw 3 bv alle] } = .verkrijgend ∧ ({ partijen := [fusiePartij 2 bv [8], fusiePartij 1 bv [9]], verkrijger := .partij 2 } : Fusie).bestuursrol (fusiePartij 1 bv [9]) = .geen := by decide

/-- **Een twintigste van het kapitaal kan de vergadering bijeenroepen, ook als het bestuur alleen een dochter wil oprichten.** Vijf van de honderd is genoeg, vier niet, tot en met een maand na de aankondiging. Het voornemen moet in de aankondiging staan, en de statuten kunnen het uitsluiten of de drempel verlagen. Hebben de verkrijgers alle aandelen, dan
speelt dat niet. -/
theorem art2_334ff_lid2_3_twintigste : let d := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2026, 10, 1⟩; let u := { splitsingUitzakking with splitser := fusiePartij 1 .beslotenVennootschap [4, 5] }; let c : Concern := ⟨[⟨1, 100, 0, 0, 100⟩], [splitsingAandelen 4 .gewoon 4, splitsingAandelen 5 .gewoon 5]⟩; let b := fusieBestuursbesluit (eind + 1)
    let st : Titel7Besluitstand := { nummer := 1, voorstel := ["fusie"], concern := u.concern c, eigenAankondiging := some d, aangekondigd := some d }; let kan (b : Titel7Bestuursbesluit) := b.kan (u.bestuursrol u.splitser) st; let met (n : Nat) (op : Dag) := { b with verzoeken := [⟨n, op, true⟩] }
    kan b = true ∧ kan (met 5 eind) = false ∧ kan (met 5 (eind + 1)) = true ∧ kan (met 4 eind) = true ∧ kan { met 4 eind with statutenDrempel := some 4 } = false ∧ kan { met 4 eind with statutenDrempel := some 5 } = true ∧ kan { b with voornemenVermeld := false } = false ∧ kan { b with statutenSluitenUit := true } = false ∧
    { met 5 eind with voornemenVermeld := false }.kan .volleDochter st = true ∧ { b with statutenSluitenUit := true }.kan .volleDochter st = false := by decide +kernel

/-! ## Schadeloosstelling (art. 2:334ee1) -/

attribute [artikel "2:334ee1" 1] Titel7Aandeelsoort.kanUittreden Titel7Uittreder Titel7Uittreder.termijnVanaf Titel7Uittreder.verzoekGeldig Titel7Uittreder.termijnVoorbij
attribute [artikel "2:334ee1" 2] Titel7Waardebepaling Titel7Waardebepaling.bedrag Titel7Waardebepaling.berichtLigt
attribute [artikel "2:334ee1" 3] Titel7Uittreder.vervalt titel7VerkrijgerVoldoet titel7NotarisMagPasseren

/-- Art. 2:334ee1 lid 3, derde zin: hoeveel van deze aandelen vervallen als de splitsing op dag `vanKracht` ingaat (`Fusie.vervallenDoor330a`, over de fusie van `Splitsing.uitstapfusie`). -/
@[artikel "2:334ee1" 3]
def Splitsing.vervallenDoor334ee1 (s : Splitsing) (c : Concern) (us : List Titel7Uittreder) (vanKracht : Dag) (b : Belang) : Nat := s.uitstapfusie.vervallenDoor330a .verkrijger (s.uitstapconcern c) us vanKracht b

/-- Art. 2:334ee1 lid 1 en 2: wat er op dag `op` aan schadeloosstelling verschuldigd is (`none`: nog niet vastgesteld), met wat is betaald. -/
@[artikel "2:334ee1" 1, artikel "2:334ee1" 2]
def Splitsing.schadeloosstellingen (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (us : List Titel7Uittreder) (op : Dag) : List (Option Nat × Nat) :=
  s.uitstapfusie.schadeloosstellingen .verkrijger (s.uitstapconcern c) ((splitsingRuil 0 []).alsFeiten a.waardegroepen) us op

/-- Art. 2:334ee1 lid 3, eerste zin: wie besluiten dat een verkrijger de schadeloosstelling voldoet: "de splitsende en de reeds bestaande verkrijgende vennootschappen". -/
@[artikel "2:334ee1" 3]
def Splitsing.besluitenOverVoldoen (s : Splitsing) : List Nat := (s.partijen.filter (·.vennootschap)).map (·.nummer)

/-- Art. 2:334ee1 lid 3, eerste zin: "een of meer van de verkrijgende vennootschappen" die de schadeloosstelling moeten voldoen, omdat alle vennootschappen dat besloten. `besluiten`: per vennootschap welke verkrijgers zij aanwees. Leeg: zo'n besluit is er niet. -/
@[artikel "2:334ee1" 3]
def Splitsing.voldoeners (s : Splitsing) (besluiten : List (Nat × List Nat)) : List Nat :=
  let wie := (besluiten.lookup s.splitser.nummer).getD []
  if wie.all s.ontvangers.contains && s.besluitenOverVoldoen.all fun n => (besluiten.lookup n).any fun ander => ander.all wie.contains && wie.all ander.contains then wie else []

/-- Art. 2:334ee1 lid 3, tweede zin: wat de houder van `schuldenaar` kan vorderen als er samen `betaald` is: "De verplichting tot betaling van de schadeloosstelling is hoofdelijk", dus van ieder die moet voldoen het geheel. Zonder besluit is dat de splitsende vennootschap. -/
@[artikel "2:334ee1" 1, artikel "2:334ee1" 3]
def Splitsing.schadeloosstellingVan (s : Splitsing) (besluiten : List (Nat × List Nat)) (bedrag betaald schuldenaar : Nat) : Nat :=
  let wie := if (s.voldoeners besluiten).isEmpty then [s.splitser.nummer] else s.voldoeners besluiten
  if wie.contains schuldenaar then ((art6_6_verdeling false (some .hoofdelijk) none false).teVorderen bedrag wie.length).1 - betaald else 0

/-- Art. 2:334ee1 lid 1 en 3: wat de schadeloosstelling betreft mag de akte op dag `op`: niemand kan er nog om vragen, en alles is betaald, of verkrijgers moeten het voldoen. -/
@[artikel "2:334ee1" 1, artikel "2:334ee1" 3]
def Splitsing.schadeloosgesteld (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (us : List Titel7Uittreder) (besluiten : List (Nat × List Nat)) (op : Dag) : Bool :=
  s.uitstapfusie.uittredenVoorbij .verkrijger (s.uitstapconcern c) us op && titel7NotarisMagPasseren (s.schadeloosstellingen c a us op) s.besluitenOverVoldoen (if (s.voldoeners besluiten).isEmpty then [] else s.besluitenOverVoldoen)

/-- Voor voorbeelden: persoon 9 vraagt geld voor 10 aandelen in bv 1. -/
def splitsingUittreder (soort : Titel7Aandeelsoort) (meegedeeldOp gevraagdOp : Option Dag) : Titel7Uittreder := { fusieUittreder soort meegedeeldOp gevraagdOp with vennootschap := 1, aan := 1 }

/-- **Eerst geld, dan de akte, tenzij de verkrijgers het gaan betalen, en dan elk voor het geheel.** Alle bestaande vennootschappen moeten dezelfde verkrijgers aanwijzen; wijst een van hen een ander aan of zwijgt zij, dan blijft het bij de oude bv. Ook twee verkrijgers samen kan, en een nieuwe; bij een fusie is er maar één. Wie 200 van de 500 kreeg, kan van elk
nog 300 vragen. -/
theorem art2_334ee1_lid3_hoofdelijk : let n := splitsingNaarBestaande; let van (b : List (Nat × List Nat)) (betaald : Nat) := [1, 2, 3].map (n.schadeloosstellingVan b 500 betaald)
    van [] 0 = [500, 0, 0] ∧ van [(1, [2]), (2, [2])] 0 = [0, 500, 0] ∧ van [(1, [2, 3]), (2, [3, 2])] 200 = [0, 300, 300] ∧ van [(1, [2])] 0 = [500, 0, 0] ∧ van [(1, [2]), (2, [3])] 0 = [500, 0, 0] ∧ van [(1, [3]), (2, [3])] 500 = [0, 0, 0] ∧ van [(1, [1]), (2, [1])] 0 = [500, 0, 0] ∧
    splitsingZuiver.voldoeners [(1, [3])] = [3] ∧ titel7SchadeloosstellingVan [1, 2] [1, 2] 2 1 = 1 := by decide +kernel

/-- **Tien stemloze aandelen van 50 euro: met 499 euro kan de akte niet, met 500 wel.** Ook niet zolang zijn maand nog loopt, of als niemand hem heeft verteld dat hij geld kan vragen. Alleen waarvoor hij vroeg, vervalt. Zijn alle verkrijgers bv's, dan kan hij niets vragen en staat er niets in de weg. Van een bv moet bekend zijn wie haar
aandeelhouders zijn, van een nv niet. -/
theorem art2_334ee1_betalen : let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap; let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let st := Titel7Aandeelsoort.stemrechtloos; let c : Concern := ⟨[], [splitsingAandelen 8 .gewoon 90, splitsingAandelen 9 st 10]⟩
    let s (splitser drie : Rechtsvorm) (h : List Nat) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 splitser h, verkrijgers := [splitsingNieuw 2 bv .aanHouders, splitsingNieuw 3 drie .aanHouders] }; let a : Splitsingsaandelen := { ruil := [(2, splitsingRuil 100 [{ splitsingVerhouding st 1 1 with waarde := some (fusieDeskundigen 50) }])], verdeling := none }
    let u := splitsingUittreder st (some een) (some (een + 9)); let stil := splitsingUittreder st (some een) none; let z := s bv nv [8, 9]; let ok (us : List Titel7Uittreder) (b : List (Nat × List Nat)) (op : Dag) := z.schadeloosgesteld c a us b op
    ok [{ u with betaald := 499 }] [] twee = false ∧ ok [{ u with betaald := 500 }] [] twee = true ∧ ok [u] [(1, [3])] twee = true ∧ ok [stil] [] twee = true ∧ ok [stil] [] (twee - 1) = false ∧ ok [] [] twee = false ∧ ok [{ stil with meegedeeldOp := none }] [(1, [3])] twee = false ∧
    ok [{ u with aan := 2 }] [] twee = true ∧ (s bv bv [8, 9]).schadeloosgesteld c a [] [] twee = true ∧ (s bv nv []).schadeloosgesteld ⟨[], []⟩ a [] [] twee = false ∧ (s nv nv []).schadeloosgesteld ⟨[], []⟩ a [] [] twee = true ∧
    z.vervallenDoor334ee1 c [{ u with aantal := 4 }] (twee + 1) (splitsingAandelen 9 st 10) = 4 ∧ z.vervallenDoor334ee1 c [u] (een + 9) (splitsingAandelen 9 st 10) = 0 ∧ z.vervallenDoor334ee1 c [u] (twee + 1) (splitsingAandelen 8 .gewoon 90) = 0 := by decide +kernel

/-- **Wie is uitgekocht, krijgt nergens aandelen, ook niet in de bv waar het hem niet om ging, en is zijn oude kwijt.** Vroeg hij voor een deel van zijn aandelen geld, dan gaat hij met de rest mee. Dat geldt ook als de oude bv blijft bestaan. Heeft hij er vrij en verpand, dan gaat wat vervalt er één keer af. -/
theorem art2_334ee1_lid3_vervallen : let bv := Rechtsvorm.beslotenVennootschap; let st := Titel7Aandeelsoort.stemrechtloos; let twee := Datum.nr ⟨2026, 10, 2⟩; let g := [splitsingVerhouding .gewoon 1 1, splitsingVerhouding st 1 5]
    let s : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [8, 9], verkrijgers := [splitsingNieuw 2 bv .aanHouders, splitsingNieuw 3 .naamlozeVennootschap .aanHouders] }; let a : Splitsingsaandelen := { ruil := [(2, splitsingRuil 100 g), (3, splitsingRuil 100 g)], verdeling := none }; let c (bs : List Belang) : Concern := ⟨[], splitsingAandelen 8 .gewoon 90 :: bs⟩
    let na (s : Splitsing) (bs : List Belang) (n : Nat) := let k := s.belangenUit (c bs) a (s.vervallenDoor334ee1 (c bs) [{ splitsingUittreder st (some (twee - 31)) (some (twee - 20)) with aantal := n }] (twee + 1)); k.map fun b => (b.houder, b.aandelen, s.nieuweBelangen k b); let t := splitsingAandelen 9 st 10
    let blijft : Splitsing := { s with beschrijving := splitsingLening (some 1) :: s.beschrijving }; let pand : Belang := { splitsingAandelen 9 st 4 with houding := .verpand 6 .geen true false }
    na s [t] 10 = [(8, some 90, [2, 3]), (9, some 0, [])] ∧ na s [t] 5 = [(8, some 90, [2, 3]), (9, some 5, [2, 3])] ∧ na s [t] 6 = [(8, some 90, [2, 3]), (9, some 4, [])] ∧ na blijft [t] 10 = [(8, some 90, [2, 3]), (9, some 0, [])] ∧
    na s [pand, splitsingAandelen 9 st 6] 5 = [(8, some 90, [2, 3]), (9, some 0, []), (9, some 5, [2, 3])] ∧
    (let k := blijft.belangenUit (c [t]) a (fun b => if b.houder == 9 then 10 else 0); k.map fun b => (blijft.beperktRecht k b 500).map (·.bestaandeBlijft)) = [some true, some false] := by decide +kernel

/-! ## De hele weg naar de akte (art. 2:334n met afdeling 5) -/

/-- De weg naar de akte als er een nv of bv wordt gesplitst of opgericht. -/
@[artikel "2:334v", artikel "2:334n" 2]
structure SplitsingVennootschapstraject where
  /-- Alles van afdeling 4, met het besluit van elke vergadering. Ook een groepsmaatschappij die aandelen toekent, staat hierin als partij. Wat de houders hebben, staat in `basis.concern`; `basis.belangen` volgt hier daaruit (`Splitsing.belangenUit`), en wat daar is ingevuld, telt niet als deze afdeling geldt. -/
  basis : Splitsingstraject
  aandelen : Splitsingsaandelen
  /-- Wat het voorstel over de aandelen vermeldt (art. 2:334y), en over wie waar aandeelhouder wordt (art. 2:334cc lid 1 onder a). -/
  overAandelen : List (Nat × Titel7Aandelenvermelding)
  overVerdeling : List (Nat × List Nat)
  /-- De criteria voor die verdeling die elk bestuur in zijn toelichting noemt (art. 2:334cc lid 1 onder b). -/
  criteria : Nat → List String
  /-- Waar de aandelen en de certificaten van de splitsende vennootschap worden verhandeld. -/
  genoteerd : Notering × Notering
  /-- Van een nv die blijft bestaan: wat zij moet dekken (art. 2:334w). `none`: niet opgegeven. -/
  kapitaal : Option Splitsingskapitaal
  onderzoek : Splitsingsonderzoek
  /-- Per verkrijger waar een nv de aandelen toekent: de inbreng (art. 2:334bb). -/
  inbreng : Nat → Option Splitsingsinbreng
  /-- Hoe elke nv of bv besluit; bij een andere partij of de notulen van haar vergadering notarieel zijn. -/
  weg : Nat → Titel7Besluitweg
  /-- De groep waar een rechtspersoon bij hoort (art. 2:24b en 2:334ii lid 2). -/
  groepVan : Nat → Option Nat
  /-- De houders van stemrechtloze en winstrechtloze aandelen: wat hun is meegedeeld en of zij geld vroegen. Wie ontbreekt, houdt de akte tegen. -/
  uittreders : List Titel7Uittreder
  /-- Per vennootschap welke verkrijgers volgens haar besluit de schadeloosstelling voldoen (art. 2:334ee1 lid 3). -/
  overVoldoen : List (Nat × List Nat)

/-- Deze regel van afdeling 5, of van afdeling 4 die art. 2:334hh opzij kan zetten, geldt voor dit traject. -/
@[artikel "2:334v", artikel "2:334hh" 1, artikel "2:334hh" 2]
def SplitsingVennootschapstraject.geldt (t : SplitsingVennootschapstraject) (x : SplitsingAfdeling5) : Bool := t.basis.splitsing.afdeling5 t.basis.concern t.aandelen x

/-- Hoeveel aandelen vervallen door een verzoek om schadeloosstelling, bij een akte op dag `op`. -/
@[artikel "2:334ee1" 3]
def SplitsingVennootschapstraject.weg334ee1 (t : SplitsingVennootschapstraject) (op : Dag) : Belang → Nat := t.basis.splitsing.vervallenDoor334ee1 t.basis.concern t.uittreders (titel7VanKracht op)

/-- Wat voor het besluit van vennootschap `n` vastligt. -/
@[artikel "2:334m" 1, artikel "2:334ff" 2, artikel "2:334ff" 3]
def SplitsingVennootschapstraject.stand (t : SplitsingVennootschapstraject) (n : Nat) : Titel7Besluitstand :=
  { nummer := n, concern := t.basis.splitsing.concern t.basis.concern, voorstel := t.basis.plan.inhoud, eigenAankondiging := titel7EigenAankondiging t.basis.rondes n, aangekondigd := t.basis.aangekondigd }

/-- Art. 2:334m, 2:334ee, 2:334ff en 2:334cc lid 1 onder d: deze nv of bv besloot op dag `op` of eerder zelf goed. Krijgt iedere aandeelhouder zijn eigen vennootschap, dan besluit de vergadering van de splitsende vennootschap met de zwaardere meerderheid. -/
@[artikel "2:334m" 1, artikel "2:334ee" 1, artikel "2:334ee" 2, artikel "2:334ee" 3, artikel "2:334ff" 1, artikel "2:334cc" 1]
def SplitsingVennootschapstraject.beslootVennootschap (t : SplitsingVennootschapstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let b := (t.basis.besluit p.nummer).getD titel7Ledenbesluit; let st := t.stand p.nummer
  titel7VennootschapBesloot p.vorm b (t.weg p.nummer) (t.basis.splitsing.bestuursrol p) st false op && match t.weg p.nummer with
    | .vergadering _ => (t.basis.besluit p.nummer).isSome && (t.aandelen.verdeling.isNone || p.nummer != t.basis.splitsing.splitser.nummer || splitsingVerdelingsmeerderheid (st.stemming b.stemming))
    | .bestuur _ => t.aandelen.verdeling.isNone || p.nummer != t.basis.splitsing.splitser.nummer

/-- Art. 2:334m, 2:334ee, 2:334ff en 2:334b lid 7: voor deze partij is er op dag `op` een goed besluit: van haarzelf of van de curator, en bij surseance met goedkeuring van de bewindvoerder. Is zij geen nv of bv, dan geldt afdeling 4, met notariële notulen van haar algemene vergadering. -/
@[artikel "2:334m" 1, artikel "2:334ee" 3, artikel "2:334ff" 1, artikel "2:334b" 7]
def SplitsingVennootschapstraject.besloten (t : SplitsingVennootschapstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  if p.vennootschap then (t.beslootVennootschap p op || t.basis.curatorBesloot p op) && t.basis.bewindvoerderAkkoord p.nummer op
  else t.basis.besloten p op && (p.vorm == .stichting || t.basis.curatorBesloot p op || match t.weg p.nummer with
    | .vergadering w => w.notulenNotarieel
    | .bestuur _ => false)

/-- Art. 2:334f lid 2 onder l met 2:334ee lid 2: iemand moet het besluit van partij `p` goedkeuren: wie afdeling 4 aanwijst, of een groep aandeelhouders aan wier rechten de splitsing afbreuk doet. Besluit het bestuur zelf, dan valt er geen besluit van de vergadering goed te keuren (kop van `FusieVennootschapBesluit.lean`); de bewindvoerder moet wel
akkoord gaan. -/
@[artikel "2:334f" 2, artikel "2:334ee" 2, artikel "2:334ff" 1]
def SplitsingVennootschapstraject.goedkeuringNodig (t : SplitsingVennootschapstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  if !p.vennootschap then t.basis.goedkeuringNodig p op else match t.weg p.nummer with
    | .vergadering w => t.basis.goedkeuringNodig p op || (!t.basis.curatorBesloot p op && w.groepen.any (·.afbreuk))
    | .bestuur _ => { t.basis with besluit := fun _ => none }.goedkeuringNodig p op

/-- Art. 2:334ee1 lid 2, tweede zin: het bericht van de deskundigen ligt op dag `op` op het kantoor van elke partij, behalve een stichting. Moet het voorstel de schadeloosstelling noemen (art. 2:334y), dan moet zij ook zijn bepaald. -/
@[artikel "2:334ee1" 2, artikel "2:334h" 2]
def SplitsingVennootschapstraject.berichtenLiggen (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  (t.basis.splitsing.uittreedbaar t.basis.concern).all fun b => match (titel7GroepVan t.aandelen.waardegroepen b).bind (·.waarde) with
    | none => !t.geldt .voorstel334y
    | some w => t.basis.splitsing.deelnemers.all fun p => p.vorm == .stichting || t.basis.rondes.any fun ps => (titel7RondeVan ps p.nummer).any fun r => w.berichtLigt b.deskundigenbericht r.neerlegging op

/-- Art. 2:334f, 2:334y en 2:334cc lid 1 onder a met 2:334hh: het voorstel heeft een inhoud en is in orde. Bij alleen nieuwe dochters hoeven de commissarissen het niet goed te keuren of te tekenen. -/
@[artikel "2:334f" 1, artikel "2:334f" 2, artikel "2:334f" 4, artikel "2:334y", artikel "2:334cc" 1, artikel "2:334hh" 1]
def SplitsingVennootschapstraject.voorstelInOrde (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  let s := t.basis.splitsing; let p := t.basis.plan; let c := t.basis.concern
  let feiten := { t.basis.feiten op with goedkeuringNodig := s.deelnemers.any (t.goedkeuringNodig · op), belangen := s.belangenUit c t.aandelen fun _ => 0, waardePer := t.basis.waardePer (!t.geldt .toelichting334g) }
  !p.inhoud.isEmpty && s.voorstelInOrde feiten p.opgesteldDoor p.vermeldingen (if t.geldt .raad334f then p.ondertekening else p.ondertekening.map fun (n, o) => (n, { o with raad := none })) &&
    s.aandelenInVoorstel c t.aandelen t.overAandelen && t.aandelen.verdelingVermeld t.overVerdeling && t.berichtenLiggen op

/-- Art. 2:334g, 2:334z en 2:334cc lid 1 onder b met 2:334hh: elk bestuur gaf de toelichting die nodig is. -/
@[artikel "2:334g" 1, artikel "2:334z", artikel "2:334cc" 1, artikel "2:334hh" 2]
def SplitsingVennootschapstraject.toelichtingenInOrde (t : SplitsingVennootschapstraject) : Bool := t.basis.splitsing.deelnemers.all (t.basis.splitsing.toelichtingMetRuil t.basis.concern t.aandelen t.basis.toelichting t.criteria)

/-- Art. 2:334aa lid 6: de stukken van de accountants liggen op dag `op` bij elke partij: elk stuk in een van de rondes, en na een wijziging van het voorstel de verklaringen opnieuw. -/
@[artikel "2:334aa" 6, artikel "2:334h" 5]
def SplitsingVennootschapstraject.accountantsstukkenLiggen (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  let nodig := t.basis.splitsing.accountantsstukken t.basis.concern t.aandelen t.onderzoek
  t.basis.splitsing.deelnemers.all fun p =>
    let ligt (s : Titel7Accountantsstuk) (ps : List Titel7Ronde) := (titel7RondeVan ps p.nummer).any (s.ligt · p.vorm op)
    (nodig false).all (t.basis.rondes.any <| ligt ·) && (nodig true).all (t.basis.rondes.getLast?.any <| ligt ·)

/-- Art. 2:334aa en 2:334cc lid 1 onder c: de accountants deden wat nodig is, mochten worden aangewezen, en hun stukken liggen er. -/
@[artikel "2:334aa" 1, artikel "2:334aa" 2, artikel "2:334aa" 3, artikel "2:334aa" 4, artikel "2:334aa" 6, artikel "2:334cc" 1]
def SplitsingVennootschapstraject.accountantsInOrde (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  !t.geldt .accountant334aa || (t.basis.splitsing.accountantInOrde t.basis.concern t.aandelen t.onderzoek t.kapitaal ((t.basis.rondes.getLastD []).map (·.cijfers)) && t.basis.splitsing.accountantsMogen t.onderzoek && t.accountantsstukkenLiggen op)

/-- Art. 2:334bb: bij elke verkrijger waar een nv aandelen toekent, is de inbreng in orde. -/
@[artikel "2:334bb" 1, artikel "2:334bb" 2, artikel "2:334hh" 2]
def SplitsingVennootschapstraject.inbrengInOrde (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  let s := t.basis.splitsing
  !t.geldt .inbreng334bb || s.verkrijgers.all fun v => s.inbrengInOrde v (s.toegekend t.basis.concern t.aandelen (t.weg334ee1 op) v) (((t.aandelen.bij v).map (·.nogTeStorten)).getD 0) (t.inbreng v.nummer) op

/-- Art. 2:334v–2:334ii: wat afdeling 5 naast het voorstel, de stukken en de besluiten vraagt: gedekt kapitaal, een ruil die mag, accountants, inbreng, een verdeling die mag, schadeloosstelling, en een groepsmaatschappij die erbij hoort. -/
@[artikel "2:334w", artikel "2:334x" 1, artikel "2:334aa" 1, artikel "2:334bb" 1, artikel "2:334cc" 1, artikel "2:334ee1" 3, artikel "2:334ii" 2]
def SplitsingVennootschapstraject.eigenEisen (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  let s := t.basis.splitsing; let c := t.basis.concern
  (!t.geldt .kapitaal334w || s.kapitaalGedekt t.kapitaal) && s.ruilMag c t.aandelen (t.weg334ee1 op) t.genoteerd (titel7VanKracht op) && t.accountantsInOrde op && t.inbrengInOrde op && s.verdelingMag t.aandelen &&
    s.schadeloosgesteld c t.aandelen t.uittreders t.overVoldoen op && s.groepenMogen c t.groepVan

/-- Art. 2:334n lid 1 en 2 met afdeling 5: de akte van splitsing mag op deze dag worden verleden. Wordt er geen nv of bv gesplitst of opgericht, dan geldt alleen afdeling 4 (`Splitsingstraject.akteMag`). Anders gelden de eisen van afdeling 4 met de uitzonderingen van art. 2:334hh en 2:334ff, en die van afdeling 5. -/
@[artikel "2:334n" 1, artikel "2:334n" 2, artikel "2:334v", artikel "2:334hh" 1, artikel "2:334hh" 2]
def SplitsingVennootschapstraject.akteMag (t : SplitsingVennootschapstraject) (op : Dag) : Bool :=
  let b := t.basis; let s := b.splitsing
  if !art2_334v_geldt s then b.akteMag op
  else s.toegestaan (s.belangenUit b.concern t.aandelen (t.weg334ee1 op)) && t.voorstelInOrde op && b.curatorTekent && b.stukkenLiggen op (!t.geldt .toelichting334g) && t.toelichtingenInOrde && s.deelnemers.all (t.besloten · op) &&
    (!t.geldt .nieuws334i || b.nieuwsGemeld op) && b.adviezenLiggen op && b.bijzonderInOrde && t.eigenEisen op && titel7AkteMag b.aangekondigd (b.verzetten.map b.alsVerzet) op

/-- Voor voorbeelden: een traject met alles wat nodig is, als er niets bijzonders is: aankondiging op 1 september 2026, besluiten op 2 oktober, en bij elke vennootschap een eigen accountant. -/
def splitsingVennootschapstraject (s : Splitsing) (a : Splitsingsaandelen) (c : Concern) : SplitsingVennootschapstraject :=
  let nrs := s.vennootschappen.map (·.nummer); let t := splitsingTraject s
  { basis := { t with
      concern := c, toelichting := fun _ => fusieToelichting
      rondes := t.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) => fusieAccountantsronde nrs (r.metStukken [] (s.deelnemers.map (.toelichting ·.nummer)))
      besluit := fun n => (s.deelnemers.find? (·.nummer == n)).bind fun p => if p.vennootschap then some { fusieBvBesluit with vorm := p.vorm, voorstel := ["splitsing"], inhoud := ["splitsing"] } else t.besluit n }
    aandelen := a, overAandelen := s.aandelenvermeldingen c a, overVerdeling := a.verdeling.getD [], criteria := fun _ => [], genoteerd := (.geen, .geen), kapitaal := none, onderzoek := splitsingOnderzoek nrs, inbreng := fun _ => none
    weg := fun _ => .vergadering fusieVergaderweg, groepVan := fun _ => none, uittreders := [], overVoldoen := [] }

/-- Een bestuursbesluit tot "splitsing" van deze dag, met het voornemen in de aankondiging. -/
def splitsingBestuursbesluit (op : Dag) : Titel7Bestuursbesluit := { fusieBestuursbesluit op with inhoud := ["splitsing"] }

/-- Dezelfde weg, maar zonder stukken van een accountant. -/
def SplitsingVennootschapstraject.zonderAccountant (t : SplitsingVennootschapstraject) : SplitsingVennootschapstraject :=
  { t with basis := { t.basis with rondes := (splitsingTraject t.basis.splitsing).rondes }, onderzoek := splitsingOnderzoek [] }

/-- **Splitsen zich alleen verenigingen of stichtingen, dan verandert deze afdeling niets.** -/
theorem art2_334v_geenVennootschap (t : SplitsingVennootschapstraject) (op : Dag) (h : art2_334v_geldt t.basis.splitsing = false) : t.akteMag op = t.basis.akteMag op := by simp [SplitsingVennootschapstraject.akteMag, h]

/-- **Een bv zet haar bedrijf in een nieuwe dochter met alleen een besluit van haar bestuur, zonder accountant en zonder haar commissarissen.** Een maand en een dag na de aankondiging kan de akte. Vraagt een twintigste op tijd om een vergadering, staat het voornemen niet in de aankondiging, of ligt er geen toelichting, dan niet; wel als de vergadering
dan zelf besluit. Nieuws moet zij blijven melden. Ook een vereniging kan dit, maar niet bij bestuursbesluit. Krijgen de aandeelhouders van de bv de aandelen, dan kan het bestuur het ook niet alleen. -/
theorem art2_334ff_heleWeg : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let leeg : Splitsingsaandelen := { ruil := [], verdeling := none }; let c : Concern := ⟨[⟨1, 100, 0, 0, 100⟩], [splitsingAandelen 9 .gewoon 100]⟩; let b := splitsingBestuursbesluit twee
    let t (s : Splitsing) (w : Titel7Besluitweg) : SplitsingVennootschapstraject := let t := (splitsingVennootschapstraject s leeg c).zonderAccountant; { t with basis := { t.basis with besluit := fun n => match w with | .bestuur _ => none | .vergadering _ => t.basis.besluit n }, weg := fun _ => w }
    let u := t splitsingUitzakking (.bestuur b); let met (b : Titel7Bestuursbesluit) := (t splitsingUitzakking (.bestuur b)).akteMag twee; let av := Titel7Besluitweg.vergadering fusieVergaderweg; let v : Splitsing := { splitsingUitzakking with splitser := fusiePartij 1 .vereniging [7, 9] }
    u.akteMag twee = true ∧ u.akteMag (twee - 1) = false ∧ met { b with verzoeken := [⟨9, een + 9, true⟩] } = false ∧ met { b with voornemenVermeld := false } = false ∧ met { b with inhoud := ["iets anders"] } = false ∧ met { b with op := twee + 1 } = false ∧ (t splitsingUitzakking av).akteMag twee = true ∧
    { u with basis := { u.basis with plan := { u.basis.plan with ondertekening := [(1, ⟨[4], [(4, .gezet)], some (false, [6])⟩)] } } }.akteMag twee = true ∧ { u with basis := { u.basis with toelichting := fun _ => {} } }.akteMag twee = false ∧ { u with basis := { u.basis with nieuws := [⟨1, een + 9, true, true, false, []⟩] } }.akteMag twee = false ∧
    (t v av).akteMag twee = true ∧ (t v (.bestuur b)).akteMag twee = false ∧ (t v (.vergadering { fusieVergaderweg with notulenNotarieel := false })).akteMag twee = false ∧ (t { splitsingUitzakking with splitser := fusiePartij 1 .stichting [] } av).akteMag twee = true ∧
    ({ splitsingVennootschapstraject splitsingZuiver splitsingGewoneAandelen c with weg := fun _ => .bestuur b }).akteMag twee = false := by decide +kernel

/-- **Wordt de nieuwe dochter een nv, dan is er toch een accountant nodig, voor de inbreng** (art. 2:334bb). Dat zij zelf een nv is, maakt niet dat zij haar kapitaal moet aantonen: dat vervalt (art. 2:334hh lid 1). -/
theorem art2_334hh_lid1_nvDochter : let twee := Datum.nr ⟨2026, 10, 2⟩; let nv := Rechtsvorm.naamlozeVennootschap; let s (moeder dochter : Rechtsvorm) : Splitsing := { splitsingUitzakking with splitser := fusiePartij 1 moeder [9], verkrijgers := [splitsingNieuw 2 dochter (.alleAanSplitser 30 10)] }
    let t (moeder dochter : Rechtsvorm) (i : Option Splitsingsinbreng) := ({ (splitsingVennootschapstraject (s moeder dochter) { ruil := [(2, splitsingRuil 30 [])], verdeling := none } ⟨[], []⟩).zonderAccountant with inbreng := fun _ => i }).akteMag twee; let bv := Rechtsvorm.beslotenVennootschap
    t bv nv none = false ∧ t bv nv (some (splitsingInbreng 30 [1])) = true ∧ t bv nv (some (splitsingInbreng 29 [1])) = false ∧ t nv nv (some (splitsingInbreng 30 [1])) = true ∧ t nv bv none = true := by decide +kernel

/-- Voor voorbeelden: aandeelhouders 8 (40 aandelen) en 9 (60) halen bv 1 uit elkaar: 8 krijgt bv 2, 9 krijgt bv 3. Iedereen was op de vergadering en drie vierden stemde voor. -/
def splitsingBroers : SplitsingVennootschapstraject :=
  let g := [splitsingVerhouding .gewoon 1 1]
  let t := splitsingVennootschapstraject { splitsingZuiver with splitser := fusiePartij 1 .beslotenVennootschap [8, 9] } { ruil := [(2, splitsingRuil 40 g), (3, splitsingRuil 60 g)], verdeling := some [(8, [2]), (9, [3])] } ⟨[⟨1, 100, 0, 0, 100⟩], [splitsingAandelen 8 .gewoon 40, splitsingAandelen 9 .gewoon 60]⟩
  { t with basis := { t.basis with besluit := fun n => (t.basis.besluit n).map fun b => { b with stemming := { voor := 75, uitgebracht := 100, vertegenwoordigd := 95, geplaatst := 100 } } }
           criteria := fun _ => ["wie welk bedrijf leidt"], onderzoek := { t.onderzoek with verdelingRedelijk := fun _ => some true } }

/-- **Twee aandeelhouders gaan uit elkaar, ieder met een eigen bv.** Daarvoor moet alles kloppen: 75 van de 100 stemmen, 95 procent van het kapitaal in de zaal, de namen in het voorstel, de criteria in de toelichting, en een accountant die de verdeling redelijk vindt. Zien beide van dat oordeel af, dan hoeft het niet. Het bestuur kan dit niet zelf
besluiten, en met een derde aandeelhouder die nergens terechtkomt, kan het ook niet. -/
theorem art2_334cc_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let t := splitsingBroers; let st (voor er : Nat) : SplitsingVennootschapstraject := { t with basis := { t.basis with besluit := fun n => (t.basis.besluit n).map fun b => { b with stemming := { voor, uitgebracht := 100, vertegenwoordigd := er, geplaatst := 100 } } } }
    let o (b : Option Bool) (af : List Nat) := { t with onderzoek := { t.onderzoek with verdelingRedelijk := fun _ => b, zonderVerdelingsoordeel := af } }
    t.akteMag twee = true ∧ t.akteMag (twee - 1) = false ∧ (st 74 95).akteMag twee = false ∧ (st 75 94).akteMag twee = false ∧ { t with overVerdeling := [] }.akteMag twee = false ∧ { t with criteria := fun _ => [] }.akteMag twee = false ∧ (o (some false) []).akteMag twee = false ∧ (o none [8]).akteMag twee = false ∧ (o none [8, 9]).akteMag twee = true ∧
    { t with weg := fun _ => .bestuur (splitsingBestuursbesluit twee) }.akteMag twee = false ∧ { t with basis := { t.basis with splitsing := { t.basis.splitsing with splitser := fusiePartij 1 .beslotenVennootschap [7, 8, 9] } } }.akteMag twee = false ∧
    { t with basis := { t.basis with splitsing := { t.basis.splitsing with beschrijving := splitsingLening (some 1) :: t.basis.splitsing.beschrijving } } }.akteMag twee = false ∧ { t with aandelen := { t.aandelen with verdeling := none }, overVerdeling := [] }.akteMag twee = true ∧ t.zonderAccountant.akteMag twee = false := by decide +kernel

/-- **Een beurs-nv die haar aandeelhouders niet kent, kan zich in tweeën splitsen.** Krijgt elk aandeel in beide nieuwe nv's één aandeel, dan is er geen accountant, toelichting of bericht over nieuws nodig, maar moeten de commissarissen wel tekenen. Krijgt men één aandeel voor elke twee oude, dan is alles wel nodig, ook een verklaring over de inbreng; de ruil mag
dan van de slotkoers afhangen. -/
theorem art2_334hh_lid2_beursNv : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let nv := Rechtsvorm.naamlozeVennootschap; let s : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 nv [], verkrijgers := [splitsingNieuw 2 nv .aanHouders, splitsingNieuw 3 nv .aanHouders] }
    let a (oud : Nat) (ks : List Titel7Koersafspraak) : Splitsingsaandelen := { ruil := [2, 3].map (·, { splitsingRuil 1000 [splitsingVerhouding .gewoon 1 oud] with koersen := ks }), verdeling := none }; let t (oud : Nat) := { splitsingVennootschapstraject s (a oud []) ⟨[], []⟩ with genoteerd := (.gereglementeerdeMarkt, .geen) }
    let kaal := (t 1).zonderAccountant; let zonder : SplitsingVennootschapstraject := { kaal with basis := { kaal.basis with toelichting := fun _ => {}, nieuws := [⟨1, een + 9, true, true, false, []⟩] } }; let inbreng (x : SplitsingVennootschapstraject) := { x with inbreng := fun _ => some (splitsingInbreng 1000 [1]) }
    let koers (d : Dag) := { inbreng (t 2) with aandelen := a 2 [⟨1, .aandelen, .gereglementeerdeMarkt, [d], true⟩] }
    zonder.akteMag twee = true ∧ { zonder with basis := { zonder.basis with plan := { zonder.basis.plan with ondertekening := [(1, ⟨[4], [(4, .gezet)], some (false, [6])⟩)] } } }.akteMag twee = false ∧ (t 2).akteMag twee = false ∧ (inbreng (t 2)).akteMag twee = true ∧ (inbreng (t 2).zonderAccountant).akteMag twee = false ∧
    (koers twee).akteMag twee = true ∧ (koers (twee + 1)).akteMag twee = false ∧ { koers twee with genoteerd := (.geen, .geen) }.akteMag twee = false := by decide +kernel

/-- **Ook zonder verse cijfers en zonder toelichting op kantoor kan een evenredige splitsing** (art. 2:334hh lid 2 met 2:334g): de cijfers van eind 2025 zijn op 1 september 2026 te oud, maar dat geeft niet. Bij een nieuwe dochter zijn nieuwe cijfers wel nodig. -/
theorem art2_334hh_lid2_cijfers : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let dec := some (Datum.nr ⟨2025, 12, 31⟩); let oud (s : Splitsing) : SplitsingVennootschapstraject := let t := (splitsingVennootschapstraject s splitsingGewoneAandelen ⟨[], []⟩).zonderAccountant; let r := splitsingRonde 1 een
      { t with basis := { t.basis with plan := { t.basis.plan with vermeldingen := s.vermeldingen { splitsingKaleFeiten with waardePer := dec } }, rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨dec, een, false⟩ }, neerlegging := { r.neerlegging with opKantoor := [.voorstel] } }]] } }
    (oud splitsingZuiver).akteMag twee = true ∧ (oud splitsingUitzakking).akteMag twee = false ∧ (oud { splitsingZuiver with splitser := fusiePartij 1 .beslotenVennootschap [8, 9] }).akteMag twee = false := by decide +kernel

/-- **Gaat een deel naar een bestaande bv, dan doet zij in alles mee.** Zonder haar accountant, zijn stukken, haar toelichting over de ruil of haar besluit is er geen akte. Ook een vergeten ruilverhouding, te veel bijbetaling en aandelen die nergens zijn toegekend, houden de akte tegen. Haar bestuur kan wel zelf besluiten; dat van de bv die zich splitst niet.
Een benadeelde groep moet goedkeuren, en het voorstel noemt haar. -/
theorem art2_334n_lid2_afdeling5 : let twee := Datum.nr ⟨2026, 10, 2⟩; let s := splitsingNaarBestaande; let t := splitsingVennootschapstraject s splitsingGewoneAandelen ⟨[], []⟩; let b := t.basis; let bestuur := Titel7Besluitweg.bestuur (splitsingBestuursbesluit twee); let groep (d : Option Dag) := Titel7Besluitweg.vergadering { fusieVergaderweg with groepen := [fusieSoortgroep d] }
    let a (r : Splitsingsruil) : SplitsingVennootschapstraject := let a : Splitsingsaandelen := { splitsingGewoneAandelen with ruil := [(2, r), (3, splitsingRuil 100 [])] }; { t with aandelen := a, overAandelen := s.aandelenvermeldingen b.concern a }; let bij (n : Nat) (w : Titel7Besluitweg) := { t with weg := fun m => if m == n then w else .vergadering fusieVergaderweg }
    let noemt (x : SplitsingVennootschapstraject) := { x with basis := { x.basis with plan := { x.basis.plan with vermeldingen := .goedkeurders :: x.basis.plan.vermeldingen } } }
    t.akteMag twee = true ∧ { t with onderzoek := splitsingOnderzoek [1] }.akteMag twee = false ∧ { t with basis := { b with rondes := (splitsingTraject s).rondes } }.akteMag twee = false ∧ { t with basis := { b with toelichting := fun n => if n == 2 then fusieGewoneToelichting else fusieToelichting } }.akteMag twee = false ∧
    { t with basis := { b with besluit := fun n => if n == 2 then none else b.besluit n } }.akteMag twee = false ∧ { t with overAandelen := t.overAandelen.drop 1 }.akteMag twee = false ∧ { t with aandelen := { t.aandelen with ruil := t.aandelen.ruil.take 1 } }.akteMag twee = false ∧
    (a { splitsingRuil 100 [] with geld := 10 }).akteMag twee = true ∧ (a { splitsingRuil 100 [] with geld := 11 }).akteMag twee = false ∧ (bij 2 bestuur).akteMag twee = true ∧ (bij 1 bestuur).akteMag twee = false ∧ (bij 1 (groep (some twee))).akteMag twee = false ∧ (noemt (bij 1 (groep (some twee)))).akteMag twee = true ∧ (noemt (bij 1 (groep none))).akteMag twee = false ∧
    (bij 1 (.vergadering { fusieVergaderweg with notulenNotarieel := false })).akteMag twee = false ∧ { t with basis := { b with plan := { b.plan with inhoud := [] } } }.akteMag twee = false := by decide +kernel

/-- **Wat afdeling 4 vraagt, blijft ook hier nodig.** Nieuws dat de andere bv niet weet, een advies van de ondernemingsraad dat nergens ligt, iemand met een winstrecht die niets krijgt, een voorstel waarin iets ontbreekt, stukken die niet op kantoor liggen en lopend verzet houden de akte tegen. Wijzigt het voorstel, dan moeten de verklaringen van de
accountants opnieuw worden neergelegd, maar hun verslagen niet. -/
theorem art2_334n_lid2_ookAfdeling4 : let een := Datum.nr ⟨2026, 9, 1⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let laat := Datum.nr ⟨2026, 10, 21⟩; let s := splitsingNaarBestaande; let t := splitsingVennootschapstraject s splitsingGewoneAandelen ⟨[], []⟩; let met (f : Splitsingstraject → Splitsingstraject) := { t with basis := f t.basis }
    let opnieuw (stukken : List Titel7Accountantsstuk) := met fun b => { b with besluit := fun n => (b.besluit n).map ({ · with op := laat }), rondes := b.rondes ++ [[1, 2].map fun n => let k : List Titel7Stuk := stukken.map .accountant; (splitsingRonde n twintig).metStukken k k] }
    t.akteMag twee = true ∧ (met ({ · with nieuws := [⟨2, een + 9, true, true, false, []⟩] })).akteMag twee = false ∧ (met ({ · with adviezen := [⟨2, .ondernemingsraad [2], true, een + 9, none⟩] })).akteMag twee = false ∧ (splitsingVennootschapstraject { s with splitser := { s.splitser with bijzonderGerechtigden := [5] } } splitsingGewoneAandelen ⟨[], []⟩).akteMag twee = false ∧
    (met fun b => { b with plan := { b.plan with vermeldingen := b.plan.vermeldingen.drop 1 } }).akteMag twee = false ∧ (met fun b => { b with rondes := b.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) => { r with neerlegging := { r.neerlegging with opKantoor := [] } } }).akteMag twee = false ∧
    (met ({ · with verzetten := [{ ingediend := een + 9, indiener := 20, schuldeiserVan := [2], wederpartijVan := [], bijRechtbank := true, gronden := [.waarborg true], stand := .loopt }] })).akteMag twee = false ∧
    (opnieuw [.verklaring 1, .verklaring 2]).akteMag laat = true ∧ (opnieuw [.verklaring 1]).akteMag laat = false ∧ (opnieuw []).akteMag laat = false := by decide +kernel

/-- **Ook een curator kan het bedrijf in een nieuwe dochter zetten, en bij surseance kan het bestuur dat met de bewindvoerder.** De curator heeft geen vergadering en geen bestuur nodig. Besluit het bestuur in surseance zelf, dan keurt de bewindvoerder dat goed, en noemt het voorstel hem. Gaat een deel naar de aandeelhouders, dan kan het in faillissement niet. -/
theorem art2_334ff_insolvent : let twee := Datum.nr ⟨2026, 10, 2⟩; let t (s : Splitsing) (i : Titel7Insolventie) := (splitsingVennootschapstraject (s.metInsolventie i) splitsingGewoneAandelen ⟨[], []⟩).zonderAccountant; let u := splitsingUitzakking; let goed := ["splitsing"]
    let curator (s : Splitsing) (i : Titel7Insolventie) : SplitsingVennootschapstraject := let t := t s i; { t with basis := { t.basis with besluit := fun _ => none, curatorbesluit := some ⟨twee, goed⟩ } }
    let sur (g : Option Splitsingsgoedkeuring) (genoemd : Bool) : SplitsingVennootschapstraject := let t := t u .surseance; { t with weg := fun _ => .bestuur (splitsingBestuursbesluit twee), basis := { t.basis with bewindvoerder := g, plan := { t.basis.plan with vermeldingen := if genoemd then .goedkeurders :: t.basis.plan.vermeldingen else t.basis.plan.vermeldingen } } }
    (curator u .faillissement).akteMag twee = true ∧ (curator u .geen).akteMag twee = false ∧ (curator splitsingZuiver .faillissement).akteMag twee = false ∧ { curator u .faillissement with basis := { (curator u .faillissement).basis with curatoren := [6] } }.akteMag twee = false ∧
    (sur (some ⟨twee, goed⟩) true).akteMag twee = true ∧ (sur none true).akteMag twee = false ∧ (sur (some ⟨twee, goed⟩) false).akteMag twee = false := by decide +kernel

/-- **Een nv die een deel afsplitst en blijft bestaan, moet haar kapitaal blijven dekken, ook volgens haar accountant.** Zij houdt een pand van 100. Is het op de dag van de akte te weinig, dan kan de akte niet, ook al verklaarde de accountant dat het op de dag van de cijfers genoeg was; en andersom ook niet. -/
theorem art2_334w_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let s (v : Rechtsvorm) (pand : Nat) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 v [9], verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders], beschrijving := [{ splitsingPand (some 1) with waarde := pand }, splitsingVoorraad (some 2)] }
    let t (v : Rechtsvorm) (pand : Nat) (bedrag : Int) : SplitsingVennootschapstraject := let t := splitsingVennootschapstraject (s v pand) splitsingGewoneAandelen ⟨[], []⟩; { t with kapitaal := some ⟨60, 40, 0⟩, onderzoek := { t.onderzoek with accountants := t.onderzoek.accountants.map ({ · with verklaartDekking := true }), vermogen := some ⟨1, bedrag, Datum.nr ⟨2026, 3, 31⟩, true⟩ } }
    let nv := Rechtsvorm.naamlozeVennootschap
    (t nv 100 100).akteMag twee = true ∧ (t nv 99 100).akteMag twee = false ∧ (t nv 100 99).akteMag twee = false ∧ { t nv 100 100 with kapitaal := none }.akteMag twee = false ∧ { t .beslotenVennootschap 99 0 with kapitaal := none }.akteMag twee = true := by decide +kernel

/-- Voor voorbeelden: het pand gaat naar bv 2, de dochter van moeder 5, en die geeft de aandelen; de voorraad gaat naar nieuwe bv 3. -/
def splitsingGroepstraject (moeder : Rechtsvorm) : SplitsingVennootschapstraject :=
  { splitsingVennootschapstraject { splitsingZuiver with verkrijgers := [splitsingViaMoeder moeder, splitsingNieuw 3 .beslotenVennootschap .aanHouders] } splitsingGewoneAandelen ⟨[], []⟩ with groepVan := fun _ => some 1 }

/-- **Geeft de moeder van de verkrijger de aandelen, dan kan de akte pas als ook zij alles heeft gedaan.** Zonder haar besluit, aankondiging, toelichting, accountant of handtekening kan het niet, en haar bestuur mag zelf besluiten. Zij moet alle aandelen in de verkrijger hebben. Een schuldeiser van haar kan niet in verzet komen, een schuldeiser van de verkrijger
wel (art. 2:334k en 2:334l gelden niet voor haar). Is zij een nv, dan hoort er een verklaring over de inbreng bij. -/
theorem art2_334ii_heleWeg : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let t := splitsingGroepstraject .beslotenVennootschap; let b := t.basis; let nv := splitsingGroepstraject .naamlozeVennootschap; let verzet (n : Nat) := { t with basis := { b with verzetten := [{ ingediend := een + 9, indiener := 20, schuldeiserVan := [n], wederpartijVan := [], bijRechtbank := true, gronden := [.waarborg true], stand := .loopt }] } }
    let ronde (f : Titel7Ronde → Option Titel7Ronde) := { t with basis := { b with rondes := b.rondes.map fun (ps : List Titel7Ronde) => ps.filterMap fun (r : Titel7Ronde) => if r.cijfers.partij == 5 then f r else some r } }
    t.akteMag twee = true ∧ { t with basis := { b with besluit := fun n => if n == 5 then none else b.besluit n } }.akteMag twee = false ∧ { t with basis := { b with besluit := fun n => if n == 5 then none else b.besluit n }, weg := fun n => if n == 5 then .bestuur (splitsingBestuursbesluit twee) else .vergadering fusieVergaderweg }.akteMag twee = true ∧
    (ronde fun _ => none).akteMag twee = false ∧ (ronde fun r => some { r with aankondiging := none }).akteMag twee = false ∧ { t with basis := { b with toelichting := fun n => if n == 5 then {} else fusieToelichting } }.akteMag twee = false ∧ { t with onderzoek := splitsingOnderzoek [1, 2] }.akteMag twee = false ∧
    { t with basis := { b with plan := { b.plan with ondertekening := b.plan.ondertekening.filter (·.1 != 5) } } }.akteMag twee = false ∧ { t with groepVan := fun _ => none }.akteMag twee = false ∧ (verzet 5).akteMag twee = true ∧ (verzet 2).akteMag twee = false ∧
    nv.akteMag twee = false ∧ { nv with inbreng := fun _ => some (splitsingInbreng 100 [1, 2, 5]) }.akteMag twee = true ∧ { nv with inbreng := fun _ => some (splitsingInbreng 100 [1, 2]) }.akteMag twee = false := by decide +kernel

/-- **De notaris wacht op het geld van wie eruit stapt.** Bv 1 splitst zich in een nv en een bv. Houder 9 van 10 stemloze aandelen vroeg op tijd om geld: 500 euro. Met 499 kan de akte niet; besluit bv 1 dat de nv het betaalt, dan wel. Het bericht van de deskundigen moet op kantoor liggen. Is hem niets verteld, dan kan de akte ook niet. -/
theorem art2_334ee1_heleWeg : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let st := Titel7Aandeelsoort.stemrechtloos; let nv := Rechtsvorm.naamlozeVennootschap; let bv := Rechtsvorm.beslotenVennootschap; let g := [splitsingVerhouding .gewoon 2 1, { splitsingVerhouding st 1 1 with waarde := some (fusieDeskundigen 50) }]
    let s : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [8, 9], verkrijgers := [splitsingNieuw 2 nv .aanHouders, splitsingNieuw 3 bv .aanHouders] }; let c : Concern := ⟨[], [splitsingAandelen 8 .gewoon 90, splitsingAandelen 9 st 10]⟩
    let t (bericht : Bool) (us : List Titel7Uittreder) (v : List (Nat × List Nat)) := let t := splitsingVennootschapstraject s { ruil := [(2, splitsingRuil 190 g), (3, splitsingRuil 190 g)], verdeling := none } c
      ({ t with basis := { t.basis with rondes := t.basis.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) => if bericht then r.metStukken [] [.deskundigenbericht 1 st ""] else r }, inbreng := fun _ => some (splitsingInbreng 190 [1]), uittreders := us, overVoldoen := v }).akteMag twee
    let u := splitsingUittreder st (some een) (some (een + 9))
    t true [{ u with betaald := 500 }] [] = true ∧ t true [{ u with betaald := 499 }] [] = false ∧ t true [u] [(1, [2])] = true ∧ t true [{ u with gevraagdOp := none }] [] = true ∧ t true [] [] = false ∧ t false [{ u with betaald := 500 }] [] = false := by decide +kernel

/-! ## Vernietiging na een besluit van het bestuur (art. 2:334u lid 1 met 2:334ff) -/

/-- Art. 2:334u lid 1: een partij van dit traject, met wie er moest besluiten: bij een nv of bv het bestuur als dat deze weg koos en zelf kon besluiten (`Titel7Besluitweg.beslisser`). Besloot de curator goed, dan hoefde geen ander het te doen. -/
@[artikel "2:334u" 1, artikel "2:334ff" 1, artikel "2:334ff" 4]
def SplitsingVennootschapstraject.gesplitste (t : SplitsingVennootschapstraject) (akteOp : Dag) (p : Fusiepartij) : Titel7Gefuseerde :=
  let x := t.basis.gesplitste akteOp p
  if p.vennootschap && !t.basis.curatorBesloot p akteOp then { x with beslisser := (t.weg p.nummer).beslisser x.beslisser (t.basis.splitsing.bestuursrol p) (t.stand p.nummer) } else x

/-- Art. 2:334u lid 1 onder c: de besluiten die in dit traject zijn genomen. Een gebrek dat daar niet uit blijkt, stelt de rechter vast. -/
@[artikel "2:334u" 1, artikel "2:334ff" 1]
def SplitsingVennootschapstraject.besluiten (t : SplitsingVennootschapstraject) : List Titel7BeoordeeldBesluit := t.basis.splitsing.deelnemers.filterMap fun p => match t.weg p.nummer, t.basis.besluit p.nummer with
  | .bestuur d, b => if p.vennootschap then some ((Titel7Besluitweg.bestuur d).beoordeeld p.nummer (b.getD titel7Ledenbesluit)) else b.map fun b => ⟨p.nummer, b.door, {}, false, b.op⟩
  | .vergadering _, b => b.map fun b => ⟨p.nummer, b.door, {}, false, b.op⟩

/-- Hoe deze splitsing met akte `a` tot stand kwam, voor de gronden van art. 2:334u lid 1. -/
@[artikel "2:334u" 1]
def SplitsingVennootschapstraject.totstandkoming (t : SplitsingVennootschapstraject) (a : Splitsingsaktestuk) : Titel7Totstandkoming :=
  { t.basis.totstandkoming a t.besluiten with partijen := t.basis.splitsing.deelnemers.map (t.gesplitste a.op) }

/-- **Besluit het bestuur volgens de regels zelf, dan is de splitsing niet te vernietigen omdat de vergadering niet besloot.** Vroeg een twintigste op tijd om een vergadering, dan kon het bestuur dat niet en is er wel een grond. Hetzelfde geldt als de bv zich in tweeën splitst en haar bestuur alleen besluit, en als een moeder die de aandelen geeft geen goed
besluit heeft. -/
theorem art2_334u_lid1_bestuursbesluit : let a := splitsingGaveAkte (Datum.nr ⟨2026, 10, 2⟩); let c : Concern := ⟨[⟨1, 100, 0, 0, 100⟩], [splitsingAandelen 9 .gewoon 100]⟩; let b := splitsingBestuursbesluit a.op; let na (t : SplitsingVennootschapstraject) := (t.totstandkoming a).gronden
    let t (s : Splitsing) (b : Titel7Bestuursbesluit) := { splitsingVennootschapstraject s splitsingGewoneAandelen c with weg := fun _ => .bestuur b }; let g := splitsingGroepstraject .beslotenVennootschap; let moeder (w : Titel7Besluitweg) := { g with weg := fun n => if n == 5 then w else .vergadering fusieVergaderweg }
    na (t splitsingUitzakking b) = [] ∧ na (t splitsingUitzakking { b with verzoeken := [⟨9, a.op - 5, true⟩] }) = [.besluitgebrek] ∧ na (t splitsingZuiver b) = [.besluitgebrek] ∧ na (splitsingVennootschapstraject splitsingZuiver splitsingGewoneAandelen c) = [] ∧
    na g = [] ∧ na (moeder (.bestuur b)) = [] ∧ na (moeder (.bestuur { b with voornemenVermeld := false })) = [.besluitgebrek] := by decide +kernel

/-- **Wie alle regels van afdeling 4 en 5 volgt, hoeft geen vernietiging te vrezen.** Mocht de akte worden verleden en is zij zelf in orde, dan is er geen grond van art. 2:334u lid 1 die uit die weg volgt, wie er ook besloot: de vergadering, het bestuur, de curator of een moeder die de aandelen geeft. Een gebrek in een besluit dat niet uit het traject
blijkt, staat niet in `SplitsingVennootschapstraject.besluiten`. -/
theorem art2_334u_lid1_naGeldigeWegAfdeling5 (t : SplitsingVennootschapstraject) (a : Splitsingsaktestuk) (hg : art2_334v_geldt t.basis.splitsing = true) (h : t.akteMag a.op = true) (ha : a.volledig = true) : (t.totstandkoming a).gronden = [] := by
  simp only [SplitsingVennootschapstraject.akteMag, hg, Bool.not_true, Bool.false_eq_true, ite_false, Splitsing.toegestaan, Splitsing.toestandMag, titel7AkteMag, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, _⟩, w, hta, ⟨_, hz⟩, _⟩ := h
  have hbew (n : Nat) : t.basis.bewindvoerderAkkoord n a.op = true := by
    by_cases hn : n = t.basis.splitsing.splitser.nummer
    · have := hb t.basis.splitsing.splitser (by simp [Splitsing.deelnemers, Splitsing.partijen])
      rw [hn]; simp only [SplitsingVennootschapstraject.besloten] at this
      split at this
      · simp only [Bool.and_eq_true] at this; exact this.2
      · simp only [Bool.and_eq_true, Splitsingstraject.besloten] at this; exact this.1.2
    · simp [Splitsingstraject.bewindvoerderAkkoord, hn]
  have hgaaf : ∀ b ∈ (t.totstandkoming a).besluiten, b.gebrekkig = false := by
    intro x hx
    simp only [SplitsingVennootschapstraject.totstandkoming, Splitsingstraject.totstandkoming, List.mem_map] at hx
    obtain ⟨b, hb', rfl⟩ := hx
    have h0 : b.gebrekkig = false := by
      simp only [SplitsingVennootschapstraject.besluiten, List.mem_filterMap] at hb'
      obtain ⟨p, _, hq⟩ := hb'
      split at hq
      · split at hq
        · cases hq; rfl
        · simp only [Option.map_eq_some_iff] at hq; obtain ⟨_, _, rfl⟩ := hq; rfl
      · simp only [Option.map_eq_some_iff] at hq; obtain ⟨_, _, rfl⟩ := hq; rfl
    simpa [Titel7BeoordeeldBesluit.gebrekkig, Splitsingstraject.beoordeeld, hbew] using h0
  have hx : ∀ x ∈ (t.totstandkoming a).partijen, x.toestand.uitgekeerdNaOntbinding = false ∧ x.toestand.insolvent = false ∧ x.besluitgebrek (t.totstandkoming a).besluiten a.op = false ∧
      (titel7RechtbankNodig x.vorm x.alleBepalingenWijzigbaar && !x.rechtbankGoedgekeurdOp.any (· ≤ a.op)) = false := by
    intro x hx
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hx
    have ht : (t.gesplitste a.op p).toestand = (t.basis.gesplitste a.op p).toestand := by simp only [SplitsingVennootschapstraject.gesplitste]; split <;> rfl
    have hvorm : (t.gesplitste a.op p).vorm = p.vorm := by simp only [SplitsingVennootschapstraject.gesplitste]; split <;> rfl
    have hnr : (t.gesplitste a.op p).nummer = p.nummer := by simp only [SplitsingVennootschapstraject.gesplitste]; split <;> rfl
    have h1 := (hp p hpm).1
    have h2 := (hp p hpm).2
    have hbp := hb p hpm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht]; simp only [Splitsingstraject.gesplitste]; split <;> simpa [Titel7Toestand.uitgekeerdNaOntbinding] using h1
    · rw [ht]; simp only [Splitsingstraject.gesplitste]; split
      · simp [Titel7Toestand.insolvent]
      · simp_all
    · by_cases hc : t.basis.curatorBesloot p a.op = true
      · simp [Titel7Gefuseerde.besluitgebrek, Titel7Gefuseerde.orgaanTelt, SplitsingVennootschapstraject.gesplitste, Splitsingstraject.gesplitste, hc]
      · simp only [Bool.not_eq_true] at hc
        cases hven : p.vennootschap with
        | true =>
          simp only [SplitsingVennootschapstraject.besloten, hven, ite_true, hc, Bool.or_false, Bool.and_eq_true, SplitsingVennootschapstraject.beslootVennootschap] at hbp
          obtain ⟨⟨hbes, hrest⟩, _⟩ := hbp
          obtain ⟨hd, ho⟩ := art2_331_besluitDoorBeslisser _ hven _ _ _ _ _ _ p.nummer (t.basis.magStatutenWijzigen p.nummer) hbes
          have hmem : t.basis.beoordeeld a.op ((t.weg p.nummer).beoordeeld p.nummer ((t.basis.besluit p.nummer).getD titel7Ledenbesluit)) ∈ (t.totstandkoming a).besluiten := by
            refine List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨p, hpm, ?_⟩, rfl⟩
            cases hw : t.weg p.nummer with
            | bestuur d => simp [hven]
            | vergadering w =>
              simp only [hw, Bool.and_eq_true] at hrest
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hrest.1
              simp [hy, Titel7Besluitweg.beoordeeld]
          refine art2_323_lid1_goedBesluit _ _ _ hgaaf _ hmem ?_ ?_ ho
          · rw [hnr]; cases t.weg p.nummer <;> rfl
          · simpa [SplitsingVennootschapstraject.gesplitste, Splitsingstraject.gesplitste, Splitsingstraject.beoordeeld, hven, hc] using hd
        | false =>
          simp only [SplitsingVennootschapstraject.besloten, hven, Bool.false_eq_true, ite_false, Bool.and_eq_true, Splitsingstraject.besloten, hc, Bool.or_false] at hbp
          have := hbp.1.1.1
          simp only [Splitsingstraject.beslootZelf, Option.any_eq_true, Bool.and_eq_true, Titel7Besluit.inOrde, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at this
          obtain ⟨y, hy, ⟨⟨⟨hyv, hmag⟩, hyo⟩, _⟩, ⟨⟨⟨hdoor, _⟩, _⟩, _⟩, _⟩ := this
          have hmem : t.basis.beoordeeld a.op ⟨p.nummer, y.door, {}, false, y.op⟩ ∈ (t.totstandkoming a).besluiten := by
            refine List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨p, hpm, ?_⟩, rfl⟩
            cases t.weg p.nummer <;> simp [hy, hven]
          refine art2_323_lid1_goedBesluit _ _ _ hgaaf _ hmem (by rw [hnr]; rfl) ?_ hyo
          simp only [Splitsingstraject.beoordeeld, SplitsingVennootschapstraject.gesplitste, Splitsingstraject.gesplitste, hven, hc, hdoor, hyv, titel7Beslisser, Bool.false_and, Bool.false_eq_true, ite_false]
          rcases hmag with hm | hm <;> simp [hm]
    · have hr : (t.gesplitste a.op p).rechtbankGoedgekeurdOp = t.basis.rechtbankGoedgekeurdOp p := by simp only [SplitsingVennootschapstraject.gesplitste]; split <;> rfl
      have hw : (t.gesplitste a.op p).alleBepalingenWijzigbaar = (t.basis.stichting p.nummer).alleBepalingenWijzigbaar := by simp only [SplitsingVennootschapstraject.gesplitste]; split <;> rfl
      rw [hvorm, hr, hw]
      cases hven : p.vennootschap with
      | true => revert hven; simp only [Fusiepartij.vennootschap, titel7RechtbankNodig]; cases p.vorm <;> simp +decide
      | false =>
        simp only [SplitsingVennootschapstraject.besloten, hven, Bool.false_eq_true, ite_false, Bool.and_eq_true, Splitsingstraject.besloten] at hbp
        have := hbp.1.1.2
        revert this
        cases titel7RechtbankNodig p.vorm (t.basis.stichting p.nummer).alleBepalingenWijzigbaar <;> simp
  have hop : (t.totstandkoming a).akteOp = a.op := rfl
  have h1 : (t.totstandkoming a).partijen.any (·.toestand.uitgekeerdNaOntbinding) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).1]
  have h2 : (t.totstandkoming a).partijen.any (·.toestand.insolvent) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).2.1]
  have h3 : (t.totstandkoming a).partijen.any (·.besluitgebrek (t.totstandkoming a).besluiten a.op) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).2.2.1]
  have h4 : ((t.totstandkoming a).partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ a.op)) = false := by
    rw [List.any_eq_false]; intro x h; rw [(hx x h).2.2.2]; decide
  have h5 : (titel7VerzetVoorbij (t.totstandkoming a).aangekondigd (t.totstandkoming a).verzetten (t.totstandkoming a).verzetmaanden).any (· ≤ a.op) = true := by
    show (titel7VerzetVoorbij t.basis.aangekondigd (t.basis.verzetten.map t.basis.alsVerzet) 1).any (· ≤ a.op) = true
    rw [hta]; simpa [Option.any_eq_true] using hz
  simp only [Splitsingsaktestuk.volledig, Splitsingsaktestuk.notarieel, Bool.and_eq_true, beq_iff_eq] at ha
  have h6 : (t.totstandkoming a).verklaring.volledig = true := ha.1.2
  have h7 : (t.totstandkoming a).akte.akte = some .authentiek := ha.1.1.2
  simp [Titel7Totstandkoming.gronden, h1, h2, h3, h4, h5, h6, h7, hop]

end Wetgeving.BurgerlijkWetboek
