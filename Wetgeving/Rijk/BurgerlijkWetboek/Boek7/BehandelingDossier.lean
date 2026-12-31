import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.BehandelingToestemming

/-!
# Burgerlijk Wetboek Boek 7: goede zorg, het dossier en het geheim (art. 7:452–7:459, 7:464 lid 2 onder a en 7:467)

Bron: BWBR0005290, toestand 9 december 2026. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>
Ook gebruikt: Wet kwaliteit, klachten en geschillen zorg (Wkkgz, BWBR0037173), art. 1 (nabestaande) en 2a lid 1 en 2, opgehaald op 30 december 2026. Die wet heeft in Lean geen eigen
map; wat 7:453 en 7:458a ervan gebruiken, staat hier.

**Lezingen.**
1. *Levenssfeer van een ander (7:457 lid 1, tweede zin).* Die grens geldt voor verstrekking aan "anderen dan de patiënt". Wie volgens lid 2 en 3 geen "ander" is, valt er niet onder. Andere lezing: zij geldt voor
   elke verstrekking.
2. *Wettelijke plicht.* De derde zin van 7:457 lid 1 zet alleen de twee zinnen ervoor opzij. Bij een vertegenwoordiger (lid 3) laten wij een wettelijke plicht ook voorgaan.
3. *Bezwaar (7:458 lid 2 onder c).* "voor zover": de gegevens van wie bezwaar maakte, blijven erbuiten, de andere niet. De regel geldt daarom per patiënt.
4. *Na de dood (7:458a).* Lid 3 en 4 gelden per gegeven: het moet over de grond van de inzage gaan, en de overledene of de levenssfeer van een ander mag zich niet verzetten.
5. *De standaard (7:453 lid 1).* Handelen "in overeenstemming met" de verantwoordelijkheid uit de standaard lezen wij als: elk onderdeel volgen dat voor deze patiënt geldt. Laat de standaard zelf een gemotiveerde afwijking toe,
   dan geldt dat onderdeel voor die patiënt niet en hoort het niet in de invoer.
6. *Bewaren (7:454 lid 3).* De twintig jaar lopen vanaf de laatste wijziging. De dag twintig jaar later telt nog mee, zoals bij verjaring (`termijnEinde`).
7. *Inlichten in plaats van de patiënt (7:448 lid 4).* Dat blijft binnen de grens van 7:457 lid 1, tweede zin: niet als het de levenssfeer van weer een ander schaadt. "Onverminderd" staat alleen in de eerste zin. Andere lezing: 7:448
   lid 4 is zelf een wettelijke plicht in de zin van de derde zin, en gaat voor.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Meewerken en goede zorg (art. 7:452 en 7:453) -/

/-- Art. 7:452: geeft de patiënt naar beste weten de inlichtingen en de medewerking die de hulpverlener redelijkerwijs nodig heeft? Wat hij niet redelijkerwijs nodig heeft, hoeft niet. -/
@[artikel "7:452"]
def art7_452_voldoet (inlichtingenNodig medewerkingNodig inlichtingenNaarBesteWeten medewerking : Bool) : Bool :=
  (!inlichtingenNodig || inlichtingenNaarBesteWeten) && (!medewerkingNodig || medewerking)

/-- **De patiënt moet eerlijk zijn en meewerken, maar alleen voor zover de arts dat nodig heeft.** -/
theorem art7_452_beide : art7_452_voldoet true true true true = true ∧ art7_452_voldoet true true true false = false ∧ art7_452_voldoet true true false true = false ∧
    art7_452_voldoet true false true false = true ∧ art7_452_voldoet false true false true = true ∧ art7_452_voldoet false false false false = true := by decide

/-- Een onderdeel van de professionele standaard (art. 2a Wkkgz). -/
@[artikel "7:453" 2]
structure Standaardonderdeel where
  /-- Het heeft mogelijk substantiële financiële gevolgen voor de collectieve zorguitgaven. -/
  substantieleGevolgen : Bool := false
  /-- Het is een kwaliteitsstandaard uit het openbaar register. -/
  kwaliteitsstandaard : Bool := false
  /-- De dag waarop het tot de professionele standaard ging behoren. -/
  sinds : Datum
  deriving DecidableEq, Repr

/-- Art. 7:453 lid 2 met art. 2a lid 1 en 2 Wkkgz: moet de hulpverlener zich aan dit onderdeel houden? Een duur onderdeel telt alleen als het een kwaliteitsstandaard is, of als het al vóór 5 juli 2018 tot de standaard behoorde. -/
@[artikel "7:453" 1, artikel "7:453" 2]
def Standaardonderdeel.bindt (s : Standaardonderdeel) : Bool := !s.substantieleGevolgen || s.kwaliteitsstandaard || decide (s.sinds.nr < (⟨2018, 7, 5⟩ : Datum).nr)

/-- Art. 7:453 lid 1: de zorg van een goed hulpverlener, in overeenstemming met elk bindend onderdeel van de standaard. `gevolgd`: de onderdelen die hij volgde. -/
@[artikel "7:453" 1]
def art7_453_goedeZorg (zorgGoedHulpverlener : Bool) (standaard gevolgd : List Standaardonderdeel) : Bool :=
  art7_401_zorg zorgGoedHulpverlener && standaard.all fun s => !s.bindt || gevolgd.contains s

/-- **Een arts moet de standaard volgen, behalve een duur nieuw onderdeel dat niet als kwaliteitsstandaard is geregistreerd.** De standaard volgen is niet genoeg als de zorg verder niet goed is. -/
theorem art7_453_standaard :
    let s : Standaardonderdeel := { sinds := ⟨2020, 1, 1⟩ }
    art7_453_goedeZorg true [s] [] = false ∧ art7_453_goedeZorg true [s] [s] = true ∧ art7_453_goedeZorg false [s] [s] = false ∧ art7_453_goedeZorg true [s, { s with kwaliteitsstandaard := true }] [s] = false ∧
    ({ s with substantieleGevolgen := true } : Standaardonderdeel).bindt = false ∧ ({ s with substantieleGevolgen := true, kwaliteitsstandaard := true } : Standaardonderdeel).bindt = true ∧
    ({ substantieleGevolgen := true, sinds := ⟨2018, 7, 4⟩ } : Standaardonderdeel).bindt = true ∧ ({ substantieleGevolgen := true, sinds := ⟨2018, 7, 5⟩ } : Standaardonderdeel).bindt = false := by decide

/-! ## Het dossier (art. 7:454 tot en met 7:456 en 7:464 lid 2 onder a) -/

/-- Wat in het dossier kan komen (art. 7:454 lid 1 en 2). -/
@[artikel "7:454" 1, artikel "7:454" 2]
inductive Dossierstuk where
  /-- Gegevens over de gezondheid, uitgevoerde verrichtingen en andere gegevens. `noodzakelijk`: nodig voor een goede hulpverlening. -/
  | gegeven (noodzakelijk : Bool)
  /-- Een verklaring van de patiënt. `gevraagd`: hij vraagt haar toe te voegen. -/
  | verklaringPatient (gevraagd : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:454 lid 1 en 2: moet dit in het dossier? -/
@[artikel "7:454" 1, artikel "7:454" 2]
def Dossierstuk.moetErin : Dossierstuk → Bool
  | .gegeven n => n
  | .verklaringPatient g => g

/-- Art. 7:454 lid 1 en 2: klopt het dossier? Het is ingericht, en alles wat erin moet, staat erin. -/
@[artikel "7:454" 1, artikel "7:454" 2]
def art7_454_dossierKlopt (ingericht : Bool) (moetErin : List Dossierstuk) (staatErin : Dossierstuk → Bool) : Bool := ingericht && moetErin.all fun s => !s.moetErin || staatErin s

/-- **Er moet een dossier zijn, ook als er weinig te noteren valt.** Wat voor goede hulpverlening nodig is, moet erin, en een verklaring van de patiënt ook als hij dat vraagt. -/
theorem art7_454_lid1_lid2 :
    art7_454_dossierKlopt false [] (fun _ => true) = false ∧ art7_454_dossierKlopt true [.gegeven true] (fun _ => false) = false ∧ art7_454_dossierKlopt true [.gegeven false] (fun _ => false) = true ∧
    art7_454_dossierKlopt true [.verklaringPatient true] (fun _ => false) = false ∧ art7_454_dossierKlopt true [.verklaringPatient false] (fun _ => false) = true ∧
    art7_454_dossierKlopt true [.gegeven true, .verklaringPatient true] (· == .gegeven true) = false ∧ art7_454_dossierKlopt true [.gegeven true, .verklaringPatient true] (fun _ => true) = true := by decide

/-- Eén gegeven uit een dossier, met wat de bewaring en de vernietiging bepaalt. -/
@[artikel "7:454" 3, artikel "7:455", artikel "7:464" 2]
structure Dossiergegeven where
  /-- De laatste wijziging in het dossier. -/
  laatsteWijziging : Dag
  /-- Lid 3: tot en met deze dag is langer bewaren nodig voor de zorg van een goed hulpverlener. -/
  langerTot : Option Dag := none
  /-- Art. 7:455 lid 1: de patiënt verzoekt om vernietiging, op deze dag. -/
  verzoek : Option Dag := none
  /-- Dat verzoek is schriftelijk of elektronisch. -/
  opSchrift : Bool := true
  /-- Art. 7:455 lid 2: bewaring is aannemelijk van aanmerkelijk belang voor een ander. -/
  belangAnder : Bool := false
  /-- Art. 7:455 lid 2 en 7:464 lid 2 onder a: een wettelijke bepaling verzet zich tegen vernietiging. -/
  wetVerzetZich : Bool := false
  /-- Art. 7:464 lid 2 onder a: de laatste dag waarop bewaren noodzakelijk is voor het doel van een keuring. Alleen van belang bij een keuring van art. 7:446 lid 4. `none`: het doel is nog niet bereikt. -/
  nodigVoorDoelTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:455: moet de hulpverlener dit gegeven op dag `op` vernietigen omdat de patiënt erom vroeg? -/
@[artikel "7:455" 1, artikel "7:455" 2]
def Dossiergegeven.vernietigenOpVerzoek (g : Dossiergegeven) (op : Dag) : Bool := g.verzoek.any (decide <| · ≤ op) && g.opSchrift && !g.belangAnder && !g.wetVerzetZich

/-- Art. 7:454 lid 3: de laatste dag van de gewone bewaartermijn: twintig jaar, of langer als goede zorg dat vraagt (lezing 6). -/
@[artikel "7:454" 3]
def Dossiergegeven.bewaartermijn (g : Dossiergegeven) : Dag := max (termijnEinde g.laatsteWijziging 20) (g.langerTot.getD 0)

/-- Art. 7:454 lid 3, 7:455 en 7:464 lid 2 onder a: moet het gegeven op dag `op` bewaard blijven? Een keuring heeft geen twintig jaar: dan telt alleen wat voor het doel nodig is. Verzet een wet zich tegen vernietiging, dan blijft het. -/
@[artikel "7:454" 3, artikel "7:455" 1, artikel "7:464" 2]
def Dossiergegeven.bewaren (g : Dossiergegeven) (op : Dag) (b : Behandeling := {}) : Bool :=
  g.wetVerzetZich || (!g.vernietigenOpVerzoek op && decide (op ≤ if art7_464_lid2_vraagOfHijWil b then g.nodigVoorDoelTot.getD op else g.bewaartermijn))

/-- Art. 7:455 lid 1 en 7:464 lid 2 onder a: moet het gegeven op dag `op` weg zijn? Op verzoek van de patiënt, en bij een keuring zodra het doel is bereikt ("slechts bewaard zolang"). Na de twintig jaar van art. 7:454 lid 3 zegt deze
afdeling dat niet. -/
@[artikel "7:455" 1, artikel "7:464" 2]
def Dossiergegeven.moetWeg (g : Dossiergegeven) (op : Dag) (b : Behandeling := {}) : Bool :=
  g.vernietigenOpVerzoek op || (art7_464_lid2_vraagOfHijWil b && !g.wetVerzetZich && g.nodigVoorDoelTot.any (decide <| · < op))

/-- **Een dossier blijft twintig jaar na de laatste wijziging, tenzij de patiënt om vernietiging vraagt.** Een ander met een groot belang of een wet houdt vernietiging tegen, en een mondeling verzoek is niet genoeg. -/
theorem art7_454_455_bewaren :
    let g : Dossiergegeven := { laatsteWijziging := Datum.nr ⟨2026, 5, 1⟩ }
    let op := Datum.nr ⟨2030, 1, 1⟩
    g.bewaren (Datum.nr ⟨2046, 5, 1⟩) = true ∧ g.bewaren (Datum.nr ⟨2046, 5, 2⟩) = false ∧
    { g with langerTot := some (Datum.nr ⟨2060, 1, 1⟩) }.bewaren (Datum.nr ⟨2059, 1, 1⟩) = true ∧ { g with langerTot := some op }.bewaren (Datum.nr ⟨2040, 1, 1⟩) = true ∧
    { g with verzoek := some op }.bewaren op = false ∧ { g with verzoek := some op }.bewaren (op - 1) = true ∧ { g with verzoek := some op, opSchrift := false }.bewaren op = true ∧
    { g with verzoek := some op, belangAnder := true }.bewaren op = true ∧ { g with verzoek := some op, wetVerzetZich := true }.vernietigenOpVerzoek op = false ∧
    { g with laatsteWijziging := Datum.nr ⟨2028, 2, 29⟩ }.bewaartermijn = Datum.nr ⟨2048, 2, 29⟩ ∧
    g.moetWeg (Datum.nr ⟨2050, 1, 1⟩) = false ∧ { g with verzoek := some op }.moetWeg op = true := by decide +kernel

/-- **Een keuringsarts moet de gegevens weggooien zodra het doel is bereikt**, ook ver voor de twintig jaar, tenzij een wet zich verzet. -/
theorem art7_464_lid2_a_keuring :
    let k : Behandeling := { keuring := some { verband := .verzekeringOfVoorziening } }
    let g : Dossiergegeven := { laatsteWijziging := Datum.nr ⟨2026, 5, 1⟩, nodigVoorDoelTot := some (Datum.nr ⟨2026, 8, 1⟩) }
    g.bewaren (Datum.nr ⟨2026, 8, 1⟩) k = true ∧ g.moetWeg (Datum.nr ⟨2026, 8, 1⟩) k = false ∧ g.bewaren (Datum.nr ⟨2026, 8, 2⟩) k = false ∧ g.moetWeg (Datum.nr ⟨2026, 8, 2⟩) k = true ∧
    g.bewaren (Datum.nr ⟨2026, 8, 2⟩) = true ∧ g.moetWeg (Datum.nr ⟨2026, 8, 2⟩) = false ∧
    { g with nodigVoorDoelTot := none }.bewaren (Datum.nr ⟨2050, 1, 1⟩) k = true ∧ { g with nodigVoorDoelTot := none }.moetWeg (Datum.nr ⟨2050, 1, 1⟩) k = false ∧
    g.moetWeg (Datum.nr ⟨2026, 8, 2⟩) { k with geneeskundigBeroep := false } = false ∧
    { g with wetVerzetZich := true }.bewaren (Datum.nr ⟨2027, 8, 2⟩) k = true ∧ { g with wetVerzetZich := true }.moetWeg (Datum.nr ⟨2027, 8, 2⟩) k = false := by decide +kernel

/-- Art. 7:456: krijgt de patiënt op zijn verzoek inzage in en afschrift van dit gegeven? Niet voor zover het achterhouden noodzakelijk is om de persoonlijke levenssfeer van een ander te beschermen. -/
@[artikel "7:456"]
def art7_456_inzage (gevraagd noodzakelijkVoorAnder : Bool) : Bool := gevraagd && !noodzakelijkVoorAnder

/-- **De patiënt mag zijn dossier zien als hij erom vraagt, behalve wat een ander te veel zou blootgeven.** -/
theorem art7_456_vragen : art7_456_inzage true false = true ∧ art7_456_inzage true true = false ∧ art7_456_inzage false false = false := by decide

/-! ## Het geheim (art. 7:457) -/

/-- Wie inlichtingen over de patiënt wil (art. 7:457). -/
@[artikel "7:457" 1, artikel "7:457" 2, artikel "7:457" 3]
inductive Inlichtingenvrager where
  | patient
  /-- Lid 2: rechtstreeks betrokken bij de uitvoering, of vervanger. `noodzakelijk`: hij heeft de gegevens nodig voor zijn werk daarin. -/
  | medebehandelaar (noodzakelijk : Bool)
  /-- Lid 3: een ouder, voogd of andere vertegenwoordiger. Of zíjn toestemming voor de behandeling nodig is, volgt uit de leeftijd en de toestand van de patiënt. `goedHulpverlener`: inlichten past bij de zorg van een goed hulpverlener. -/
  | vertegenwoordiger (wie : Zorgvertegenwoordiger) (goedHulpverlener : Bool)
  /-- Lid 1, "Onverminderd": aan deze ander moet worden verteld wat voor de patiënt wordt achtergehouden (art. 7:448 lid 4, tweede zin). -/
  | inPlaatsVanPatient (i : Inlichting) (belangPatientVereist : Bool)
  /-- Bijvoorbeeld de werkgever of de familie. -/
  | ander
  deriving DecidableEq, Repr

/-- De omstandigheden van een verstrekking (art. 7:457 lid 1). -/
@[artikel "7:457" 1]
structure Verstrekking where
  toestemming : Bool := false
  /-- De persoonlijke levenssfeer van een ander wordt erdoor geschaad. -/
  schaadtAnder : Bool := false
  /-- De verstrekking is bij of krachtens de wet verplicht. -/
  wettelijkVerplicht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:457 lid 1: mag het aan een ander: met toestemming en zonder schade voor een derde, of omdat de wet ertoe verplicht? -/
@[artikel "7:457" 1]
def Verstrekking.aanAnder (v : Verstrekking) : Bool := (v.toestemming && !v.schaadtAnder) || v.wettelijkVerplicht

/-- Art. 7:457: de hulpverlener mag deze persoon op dag `op` inlichten over patiënt `p`. -/
@[artikel "7:457" 1, artikel "7:457" 2, artikel "7:457" 3]
def Inlichtingenvrager.magInlichtingen (p : Patient) (op : Datum) (v : Verstrekking) : Inlichtingenvrager → Bool
  | .patient => true
  | .medebehandelaar n => n || v.aanAnder
  | .vertegenwoordiger w g => if p.toestemmingNodigVan op w then g || v.wettelijkVerplicht else v.aanAnder
  | .inPlaatsVanPatient i b => (i.aanAnder b && !v.schaadtAnder) || v.aanAnder
  | .ander => v.aanAnder

/-- **De werkgever krijgt niets te horen zonder toestemming of wet.** Toestemming helpt niet als het een ander schaadt, een wettelijke plicht wel. Een collega die niet meebehandelt of de gegevens niet nodig heeft, is ook een ander. -/
theorem art7_457_werkgever (p : Patient) (op : Datum) :
    Inlichtingenvrager.ander.magInlichtingen p op {} = false ∧ Inlichtingenvrager.ander.magInlichtingen p op { toestemming := true } = true ∧
    Inlichtingenvrager.ander.magInlichtingen p op { toestemming := true, schaadtAnder := true } = false ∧
    Inlichtingenvrager.ander.magInlichtingen p op { schaadtAnder := true, wettelijkVerplicht := true } = true ∧ Inlichtingenvrager.patient.magInlichtingen p op {} = true ∧
    (Inlichtingenvrager.medebehandelaar true).magInlichtingen p op {} = true ∧ (Inlichtingenvrager.medebehandelaar false).magInlichtingen p op {} = false ∧
    (Inlichtingenvrager.inPlaatsVanPatient { kennelijkErnstigNadeel := true, collegaGeraadpleegd := true } true).magInlichtingen p op {} = true ∧
    (Inlichtingenvrager.inPlaatsVanPatient { kennelijkErnstigNadeel := true, collegaGeraadpleegd := true } true).magInlichtingen p op { schaadtAnder := true } = false ∧
    (Inlichtingenvrager.inPlaatsVanPatient { kennelijkErnstigNadeel := true } true).magInlichtingen p op {} = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Tot zestien jaar mogen de ouders meeluisteren, daarna alleen als het kind dat goedvindt of zelf niet kan beslissen.** Ook voor die tijd zwijgt de arts als goede zorg dat vraagt. Heeft een
volwassene een curator, dan hoort de curator het, en zijn moeder niet. -/
theorem art7_457_lid3_ouders :
    let p : Patient := { geboren := ⟨2010, 6, 15⟩ }
    (Inlichtingenvrager.vertegenwoordiger .gezag true).magInlichtingen p ⟨2026, 6, 14⟩ {} = true ∧ (Inlichtingenvrager.vertegenwoordiger .gezag true).magInlichtingen p ⟨2026, 6, 15⟩ {} = false ∧
    (Inlichtingenvrager.vertegenwoordiger .gezag true).magInlichtingen p ⟨2026, 6, 15⟩ { toestemming := true } = true ∧
    (Inlichtingenvrager.vertegenwoordiger .gezag false).magInlichtingen p ⟨2026, 6, 14⟩ {} = false ∧ (Inlichtingenvrager.vertegenwoordiger .gezag false).magInlichtingen p ⟨2026, 6, 14⟩ { toestemming := true } = false ∧
    (Inlichtingenvrager.vertegenwoordiger .gezag true).magInlichtingen { p with kanWaarderen := false } ⟨2026, 6, 15⟩ {} = true ∧
    (let c : Patient := { geboren := ⟨1990, 1, 1⟩, kanWaarderen := false, curatelen := [{ uitgesproken := Datum.nr ⟨2020, 1, 1⟩ }] }
     (Inlichtingenvrager.vertegenwoordiger .curator true).magInlichtingen c ⟨2026, 6, 15⟩ {} = true ∧ (Inlichtingenvrager.vertegenwoordiger (.familie .ouder) true).magInlichtingen c ⟨2026, 6, 15⟩ {} = false ∧
     (Inlichtingenvrager.vertegenwoordiger (.familie .ouder) true).magInlichtingen { c with curatelen := [] } ⟨2026, 6, 15⟩ {} = false) := by decide +kernel

/-! ## Onderzoek (art. 7:458 en 7:467) -/

/-- Een verzoek om gegevens voor statistiek of wetenschappelijk onderzoek op het gebied van de volksgezondheid, voor één patiënt (art. 7:458). -/
@[artikel "7:458" 1, artikel "7:458" 2]
structure Onderzoeksverzoek where
  voorVolksgezondheid : Bool := true
  gevraagd : Bool := true
  /-- Lid 1 onder a: toestemming vragen is in redelijkheid niet mogelijk. -/
  vragenOnmogelijk : Bool := false
  /-- Lid 1 onder a: waarborgen dat de levenssfeer van de patiënt niet onevenredig wordt geschaad. -/
  waarborgen : Bool := false
  /-- Lid 1 onder b: toestemming vragen kan, gelet op de aard en het doel, in redelijkheid niet worden verlangd. -/
  vragenNietTeVerlangen : Bool := false
  /-- Lid 1 onder b: de hulpverlener zorgt dat herleiding tot personen redelijkerwijs wordt voorkomen. -/
  nietHerleidbaar : Bool := false
  /-- Lid 2 onder a. -/
  algemeenBelang : Bool := true
  /-- Lid 2 onder b: het onderzoek kan niet zonder deze gegevens. -/
  gegevensNodig : Bool := true
  /-- Lid 2 onder c: de patiënt heeft uitdrukkelijk bezwaar gemaakt. -/
  bezwaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:458 lid 1 en 2: mogen de gegevens zonder toestemming naar de onderzoeker? Onder a of onder b, en altijd alle drie de eisen van lid 2. -/
@[artikel "7:458" 1, artikel "7:458" 2]
def Onderzoeksverzoek.mag (o : Onderzoeksverzoek) : Bool :=
  o.voorVolksgezondheid && o.gevraagd && ((o.vragenOnmogelijk && o.waarborgen) || (o.vragenNietTeVerlangen && o.nietHerleidbaar)) && o.algemeenBelang && o.gegevensNodig && !o.bezwaar

/-- Art. 7:458 lid 3: klopt het dossier? Van een verstrekking volgens lid 1 wordt aantekening gehouden. -/
@[artikel "7:458" 3]
def Onderzoeksverzoek.dossierKlopt (o : Onderzoeksverzoek) (verstrekt aangetekend : Bool) : Bool := !(o.mag && verstrekt) || aangetekend

/-- **Medische gegevens mogen zonder toestemming naar onderzoek als vragen niet kan én er waarborgen zijn, of als vragen te veel gevraagd is én niemand herkenbaar is.** De voorwaarden kun je niet kruisen, en één bezwaar houdt het tegen. -/
theorem art7_458_onderzoek :
    let a : Onderzoeksverzoek := { vragenOnmogelijk := true, waarborgen := true }
    a.mag = true ∧ ({ vragenNietTeVerlangen := true, nietHerleidbaar := true } : Onderzoeksverzoek).mag = true ∧ ({ vragenOnmogelijk := true, nietHerleidbaar := true } : Onderzoeksverzoek).mag = false ∧
    ({ vragenNietTeVerlangen := true, waarborgen := true } : Onderzoeksverzoek).mag = false ∧ { a with bezwaar := true }.mag = false ∧ { a with algemeenBelang := false }.mag = false ∧
    { a with gegevensNodig := false }.mag = false ∧ { a with voorVolksgezondheid := false }.mag = false ∧ { a with gevraagd := false }.mag = false ∧
    a.dossierKlopt true false = false ∧ a.dossierKlopt true true = true ∧ a.dossierKlopt false false = true := by decide

/-- Art. 7:467: mag afgescheiden lichaamsmateriaal worden gebruikt voor medisch statistisch of ander medisch wetenschappelijk onderzoek? Alleen anoniem: het materiaal en de gegevens die eruit komen, zijn allebei gewaarborgd niet
herleidbaar (lid 2). Verder zonder bezwaar van de patiënt en met de vereiste zorgvuldigheid (lid 1). -/
@[artikel "7:467" 1, artikel "7:467" 2]
def art7_467_mag (medischOnderzoek materiaalNietHerleidbaar gegevensNietHerleidbaar bezwaar zorgvuldig : Bool) : Bool :=
  medischOnderzoek && materiaalNietHerleidbaar && gegevensNietHerleidbaar && !bezwaar && zorgvuldig

/-- **Restmateriaal mag anoniem naar onderzoek, tot de patiënt bezwaar maakt.** Zijn de uitkomsten wel te herleiden, dan geldt dit artikel niet. -/
theorem art7_467_anoniem : art7_467_mag true true true false true = true ∧ art7_467_mag true true true true true = false ∧ art7_467_mag true true false false true = false ∧
    art7_467_mag true false true false true = false ∧ art7_467_mag true true true false false = false ∧ art7_467_mag false true true false true = false := by decide

/-! ## Het dossier van een overleden patiënt (art. 7:458a en 7:458b) -/

/-- Een nabestaande in de zin van art. 1 lid 1 Wkkgz. -/
@[artikel "7:458a" 1]
inductive ZorgNabestaande where
  /-- a: de echtgenoot, niet van tafel en bed gescheiden, of de geregistreerde partner. -/
  | partner (vanTafelEnBedGescheiden : Bool)
  /-- b: een andere bloed- of aanverwant. `onderhouden`: de overledene voorzag toen al geheel of deels in zijn onderhoud, of was daartoe door de rechter verplicht. -/
  | verwant (onderhouden : Bool)
  /-- c: wie al samenwoonde in gezinsverband en geheel of grotendeels werd onderhouden. `zouDoorgaan`: aannemelijk is dat dit zonder het overlijden was voortgezet. -/
  | onderhoudenGezinslid (zouDoorgaan : Bool)
  /-- d: wie in gezinsverband samenwoonde en in wiens onderhoud de overledene bijdroeg door de gemeenschappelijke huishouding te doen. -/
  | huishouding
  /-- e: een bloedverwant. -/
  | bloedverwant (v : Verwantschap)
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 Wkkgz: is dit een nabestaande? Bloedverwanten in de eerste graad, en in de tweede graad alleen in de zijlijn: een broer of zus wel, een kleinkind niet. -/
@[artikel "7:458a" 1]
def ZorgNabestaande.telt : ZorgNabestaande → Bool
  | .partner gescheiden => !gescheiden
  | .verwant o => o
  | .onderhoudenGezinslid z => z
  | .huishouding => true
  | .bloedverwant v => v.graad == 1 || (v.graad == 2 && v.zijlijn)

/-- Op welke grond iemand het dossier van een overledene wil zien (art. 7:458a lid 1 en 2). -/
@[artikel "7:458a" 1, artikel "7:458a" 2]
inductive Inzagegrond where
  /-- Lid 1 onder a: de patiënt gaf bij leven toestemming voor deze persoon. `vastgelegd`: schriftelijk of elektronisch. -/
  | toestemming (vastgelegd : Bool)
  /-- Lid 1 onder b: een nabestaande die een mededeling over een incident kreeg (art. 10 lid 3 Wkkgz). -/
  | incidentNabestaande (n : ZorgNabestaande) (mededeling : Bool)
  /-- Lid 1 onder b: een persoon van art. 7:465 lid 3 die zo'n mededeling kreeg. -/
  | incidentVertegenwoordiger (v : Zorgvertegenwoordiger) (mededeling : Bool)
  /-- Lid 1 onder c: een zwaarwegend belang. `mogelijkGeschaad` en `inzageNoodzakelijk`: hij maakt aannemelijk dat het mogelijk wordt geschaad en dat inzage nodig is om het te behartigen. -/
  | zwaarwegendBelang (zwaarwegend mogelijkGeschaad inzageNoodzakelijk : Bool)
  /-- Lid 2: degene die, of de instelling die, het gezag had. `strijdGoedeZorg`: inzage is in strijd met de zorg van een goed hulpverlener. -/
  | gezag (geboren overleden : Datum) (strijdGoedeZorg : Bool)
  deriving DecidableEq, Repr

/-- Is dit iemand van art. 7:465 lid 3: de gemachtigde, de partner of de naaste familie? -/
@[artikel "7:465" 3, artikel "7:458a" 1]
def Zorgvertegenwoordiger.vanLid3 : Zorgvertegenwoordiger → Bool
  | .gemachtigde | .partner | .familie _ => true
  | .gezag | .curator | .mentor => false

/-- Art. 7:458a lid 1 en 2: geeft deze grond recht op inzage? Bij gezag alleen als de patiënt bij overlijden nog geen zestien was. -/
@[artikel "7:458a" 1, artikel "7:458a" 2]
def Inzagegrond.geeftRecht : Inzagegrond → Bool
  | .toestemming v => v
  | .incidentNabestaande n m => n.telt && m
  | .incidentVertegenwoordiger v m => v.vanLid3 && m
  | .zwaarwegendBelang z g n => z && g && n
  | .gezag geboren overleden strijd => !geboren.leeftijdBereikt overleden 16 && !strijd

/-- Eén gegeven uit het dossier van een overledene (art. 7:458a lid 3 en 4). -/
@[artikel "7:458a" 3, artikel "7:458a" 4]
structure Nalatenschapsgegeven where
  /-- Lid 3: het heeft betrekking op de grond waarvoor inzage wordt verleend. -/
  overDeGrond : Bool := true
  /-- Lid 4: schriftelijk of elektronisch is vastgelegd dat de patiënt deze inzage niet wenst. -/
  nietGewenst : Bool := false
  /-- Lid 4: hij had toen twaalf jaar bereikt. -/
  twaalfBereikt : Bool := true
  /-- Lid 4: hij was in staat tot een redelijke waardering van zijn belangen ter zake. -/
  konWaarderen : Bool := true
  /-- Lid 4: de persoonlijke levenssfeer van een ander wordt geschaad. -/
  schaadtAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:458a: verstrekt de hulpverlener dit gegeven op verzoek? -/
@[artikel "7:458a" 1, artikel "7:458a" 2, artikel "7:458a" 3, artikel "7:458a" 4]
def Inzagegrond.verstrekken (i : Inzagegrond) (gevraagd : Bool) (g : Nalatenschapsgegeven) : Bool :=
  gevraagd && i.geeftRecht && g.overDeGrond && !(g.nietGewenst && g.twaalfBereikt && g.konWaarderen) && !g.schaadtAnder

/-- **Wie een dossier van een overledene wil zien, moet alle eisen van een grond halen.** Elk van de drie eisen van een zwaarwegend belang telt, een incident telt alleen na een mededeling aan een nabestaande, en ouders houden recht op
inzage als hun kind voor zijn zestiende overleed. -/
theorem art7_458a_gronden :
    (Inzagegrond.toestemming true).geeftRecht = true ∧ (Inzagegrond.toestemming false).geeftRecht = false ∧
    (Inzagegrond.zwaarwegendBelang true true true).geeftRecht = true ∧ (Inzagegrond.zwaarwegendBelang false true true).geeftRecht = false ∧ (Inzagegrond.zwaarwegendBelang true false true).geeftRecht = false ∧
    (Inzagegrond.zwaarwegendBelang true true false).geeftRecht = false ∧
    (Inzagegrond.incidentNabestaande (.partner false) true).geeftRecht = true ∧ (Inzagegrond.incidentNabestaande (.partner false) false).geeftRecht = false ∧ (Inzagegrond.incidentNabestaande (.partner true) true).geeftRecht = false ∧
    (Inzagegrond.incidentVertegenwoordiger (.familie .kleinkind) true).geeftRecht = true ∧ (Inzagegrond.incidentVertegenwoordiger .mentor true).geeftRecht = false ∧
    (Inzagegrond.incidentVertegenwoordiger .gemachtigde false).geeftRecht = false ∧
    (Inzagegrond.gezag ⟨2010, 6, 15⟩ ⟨2026, 6, 14⟩ false).geeftRecht = true ∧ (Inzagegrond.gezag ⟨2010, 6, 15⟩ ⟨2026, 6, 15⟩ false).geeftRecht = false ∧
    (Inzagegrond.gezag ⟨2010, 6, 15⟩ ⟨2026, 6, 14⟩ true).geeftRecht = false := by decide

/-- **Een kleinkind is als bloedverwant geen nabestaande in de zin van de Wkkgz, een broer wel.** Als naaste familie van 7:465 lid 3 kan het kleinkind toch inzage krijgen. -/
theorem art7_458a_kleinkind : (ZorgNabestaande.bloedverwant ⟨2, 0⟩).telt = false ∧ (ZorgNabestaande.bloedverwant ⟨1, 1⟩).telt = true ∧ (ZorgNabestaande.bloedverwant ⟨1, 0⟩).telt = true ∧
    (ZorgNabestaande.bloedverwant ⟨0, 1⟩).telt = true ∧ (ZorgNabestaande.bloedverwant ⟨2, 1⟩).telt = false ∧ (ZorgNabestaande.verwant false).telt = false ∧ (ZorgNabestaande.verwant true).telt = true ∧
    (ZorgNabestaande.onderhoudenGezinslid true).telt = true ∧ (ZorgNabestaande.onderhoudenGezinslid false).telt = false ∧ ZorgNabestaande.huishouding.telt = true ∧
    (Inzagegrond.incidentVertegenwoordiger (.familie .kleinkind) true).geeftRecht = true := by decide

/-- **Heeft de overledene laten vastleggen dat hij het niet wilde, dan blijft het dossier dicht, ook voor zijn ouders.** Dat geldt niet als hij nog geen twaalf was of het niet kon overzien. Wat niet over de grond gaat of een ander schaadt, blijft altijd achter. -/
theorem art7_458a_lid3_lid4 (i : Inzagegrond) (h : i.geeftRecht = true) :
    i.verstrekken true {} = true ∧ i.verstrekken false {} = false ∧ i.verstrekken true { nietGewenst := true } = false ∧
    i.verstrekken true { nietGewenst := true, twaalfBereikt := false } = true ∧ i.verstrekken true { nietGewenst := true, konWaarderen := false } = true ∧
    i.verstrekken true { overDeGrond := false } = false ∧ i.verstrekken true { schaadtAnder := true } = false := by simp [Inzagegrond.verstrekken, h]

/-- Is dit de grond van art. 7:458a lid 1 onder c? -/
@[artikel "7:458b" 1]
def Inzagegrond.opBelang : Inzagegrond → Bool
  | .zwaarwegendBelang .. => true
  | _ => false

/-- Art. 7:458b lid 1: moet de hulpverlener de gegevens aan een onafhankelijke arts geven? Als inzage wegens een zwaarwegend belang is gevraagd vanwege een vermoeden van een medische fout, hij haar niet geeft, en de verzoeker een
onafhankelijke arts aanwijst en erom vraagt. Of het beroep op het belang terecht is, beoordeelt juist die arts. -/
@[artikel "7:458b" 1]
def art7_458b_lid1_naarArts (i : Inzagegrond) (vermoedenMedischeFout verstrekt verzoek onafhankelijkeArtsAangewezen : Bool) : Bool :=
  i.opBelang && vermoedenMedischeFout && !verstrekt && verzoek && onafhankelijkeArtsAangewezen

/-- Art. 7:458b lid 2: moet de hulpverlener de verzoeker alsnog inzage geven? Als de arts van lid 1 het achterhouden niet gerechtvaardigd vindt. -/
@[artikel "7:458b" 2]
def art7_458b_lid2_alsnog (naarArts gerechtvaardigd : Bool) : Bool := naarArts && !gerechtvaardigd

/-- **Weigert een ziekenhuis het dossier bij een vermoeden van een medische fout, dan kan een onafhankelijke arts meekijken, en diens oordeel is beslissend.** Bij een andere grond of zonder zo'n vermoeden bestaat die weg niet. -/
theorem art7_458b_artsBeslist (z g n : Bool) :
    art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false true true = true ∧ art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) false false true true = false ∧
    art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true true true true = false ∧ art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false false true = false ∧
    art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false true false = false ∧ art7_458b_lid1_naarArts (.toestemming z) true false true true = false ∧
    art7_458b_lid2_alsnog (art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false true true) false = true ∧ art7_458b_lid2_alsnog (art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false true true) true = false ∧
    art7_458b_lid2_alsnog (art7_458b_lid1_naarArts (.zwaarwegendBelang z g n) true false true false) false = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Meekijken bij een verrichting (art. 7:459) -/

/-- Wie een verrichting kan waarnemen (art. 7:459). -/
@[artikel "7:459" 1, artikel "7:459" 2, artikel "7:459" 3]
inductive Verrichtingswaarnemer where
  /-- Lid 2: zijn medewerking is beroepshalve nodig. -/
  | medewerker
  /-- Lid 3: een ouder, voogd of andere vertegenwoordiger. `goedHulpverlener`: laten meekijken past bij de zorg van een goed hulpverlener. -/
  | vertegenwoordiger (wie : Zorgvertegenwoordiger) (goedHulpverlener : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:459: mag deze persoon de verrichting waarnemen? `ingestemd`: de patiënt vindt het goed. `apotheker` en `alleenZien`: de hulpverlener is apotheker en het gaat om zien, niet om horen. -/
@[artikel "7:459" 1, artikel "7:459" 2, artikel "7:459" 3]
def Verrichtingswaarnemer.mag (p : Patient) (op : Datum) (ingestemd apotheker alleenZien : Bool) : Verrichtingswaarnemer → Bool
  | .medewerker => true
  | .vertegenwoordiger w g => if p.toestemmingNodigVan op w then g else ingestemd || (apotheker && alleenZien)
  | .ander => ingestemd || (apotheker && alleenZien)

/-- **Een coassistent mag alleen meekijken als de patiënt dat goedvindt, een verpleegkundige die nodig is altijd.** In de apotheek mogen andere klanten je zien, maar niet horen wat er wordt besproken. Een ouder mag bij een kind van
vijftien blijven, tenzij goede zorg anders vraagt, en bij een kind van zestien alleen als het kind dat wil. -/
theorem art7_459_meekijken :
    let p : Patient := { geboren := ⟨2010, 6, 15⟩ }
    let op : Datum := ⟨2026, 6, 14⟩
    Verrichtingswaarnemer.ander.mag p op false false true = false ∧ Verrichtingswaarnemer.ander.mag p op true false false = true ∧ Verrichtingswaarnemer.medewerker.mag p op false false false = true ∧
    Verrichtingswaarnemer.ander.mag p op false true true = true ∧ Verrichtingswaarnemer.ander.mag p op false true false = false ∧
    (Verrichtingswaarnemer.vertegenwoordiger .gezag true).mag p op false false false = true ∧ (Verrichtingswaarnemer.vertegenwoordiger .gezag false).mag p op true false false = false ∧
    (Verrichtingswaarnemer.vertegenwoordiger .gezag true).mag p ⟨2026, 6, 15⟩ false false false = false ∧ (Verrichtingswaarnemer.vertegenwoordiger .gezag true).mag p ⟨2026, 6, 15⟩ true false false = true ∧
    (Verrichtingswaarnemer.vertegenwoordiger .gezag true).mag p ⟨2026, 6, 15⟩ false true false = false ∧ (Verrichtingswaarnemer.vertegenwoordiger .gezag true).mag p ⟨2026, 6, 15⟩ false true true = true := by decide

end Wetgeving.BurgerlijkWetboek
