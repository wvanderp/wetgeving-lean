import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Levensonderhoud
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfopvolging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Wilsrechten

/-!
# Burgerlijk Wetboek Boek 4, titel 3, afdeling 2: andere wettelijke rechten (art. 4:28–4:41)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Rechten waar de erflater niets aan kan veranderen: blijven wonen, een verzorgingsvruchtgebruik, een som ineens voor kinderen en het
overnemen van een bedrijf. De inkorting op giften (art. 4:34) steunt op de regels van de legitieme portie in `LegitiemePortie.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Blijven wonen (art. 4:28) -/

/-- Wie in de woning van de erflater achterblijft (art. 4:28). -/
@[artikel "4:28" 1, artikel "4:28" 2]
inductive Achterblijver where
  | echtgenoot
  /-- Had tot het overlijden een duurzame gemeenschappelijke huishouding met de erflater. -/
  | huisgenoot
  | ander
  deriving DecidableEq, Repr

/-- Van wie de woning of de inboedel was (art. 4:28 lid 1). -/
@[artikel "4:28" 1]
inductive Woningtitel where
  /-- Van de nalatenschap of de ontbonden gemeenschap. -/
  | nalatenschapOfGemeenschap
  /-- De erflater had haar anders dan door huur in gebruik, bijvoorbeeld in bruikleen. -/
  | anderGebruik
  /-- Voor een huurwoning geldt Boek 7; gehuurde inboedel valt wel onder art. 4:28. -/
  | huur
  /-- De erflater had er geen recht op. -/
  | geen
  deriving DecidableEq, Repr

/-- Wat de achterblijver wil blijven gebruiken (art. 4:28 lid 1). -/
@[artikel "4:28" 1]
inductive Voortgezetgebruik where
  /-- De woning; `bewoond`: hij bewoonde haar bij het overlijden. -/
  | woning (titel : Woningtitel) (bewoond : Bool)
  /-- De inboedel; `gebruikt`: hij gebruikte haar bij het overlijden, want het gaat om "voortzetting van het gebruik". -/
  | inboedel (titel : Woningtitel) (gebruikt : Bool)
  deriving DecidableEq, Repr

/-- Als wat iemand achterblijft gezien zijn relatie met de erflater. In heel titel 3 telt een van tafel en bed gescheiden echtgenoot niet als echtgenoot (art. 4:13 lid 6). -/
@[artikel "4:13" 6, artikel "4:28" 1]
def Relatie.achterblijver (r : Relatie) (duurzameHuishouding : Bool) : Achterblijver := if r.echtgenootInTitel3 then .echtgenoot else if duurzameHuishouding then .huisgenoot else .ander

/-- Art. 4:28: tot en met welke dag mag hij de woning blijven bewonen of de inboedel blijven gebruiken? Een huisgenoot kan het alleen bij goederen van de nalatenschap of gemeenschap (lid 2). `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). -/
@[artikel "4:28" 1, artikel "4:28" 2, artikel "4:40"]
def Achterblijver.blijvenTot (a : Achterblijver) (g : Voortgezetgebruik) (begin' : Dag) : Option Dag :=
  let mag : Bool := match a, g with
    | .echtgenoot, .woning t bewoond => bewoond && (t == .nalatenschapOfGemeenschap || t == .anderGebruik)
    | .echtgenoot, .inboedel t gebruikt => gebruikt && t != .geen
    | .huisgenoot, .woning t bewoond => bewoond && t == .nalatenschapOfGemeenschap
    | .huisgenoot, .inboedel t gebruikt => gebruikt && t == .nalatenschapOfGemeenschap
    | .ander, _ => false
  if mag then some (maandenLater begin' 6) else none

/-- **Ook een samenwonende vriendin zonder testament mag nog zes maanden in het huis blijven.** Was het huis geleend, dan kan alleen de echtgenoot dat. -/
theorem art4_28_vriendin : Achterblijver.huisgenoot.blijvenTot (.woning .nalatenschapOfGemeenschap true) (Datum.nr ⟨2026, 8, 31⟩) = some (Datum.nr ⟨2027, 2, 28⟩) ∧
    (∀ d, Achterblijver.huisgenoot.blijvenTot (.woning .anderGebruik true) d = none ∧ (Achterblijver.echtgenoot.blijvenTot (.woning .anderGebruik true) d).isSome = true) ∧ ∀ d g, Achterblijver.ander.blijvenTot g d = none := by
  refine ⟨by decide +kernel, fun d => ⟨rfl, rfl⟩, fun d g => rfl⟩

/-- De huisgenoot mag ook de spullen blijven gebruiken, maar alleen die van de nalatenschap of de gemeenschap, en alleen als hij ze al gebruikte. -/
theorem art4_28_spullen (d : Dag) : (Achterblijver.huisgenoot.blijvenTot (.inboedel .nalatenschapOfGemeenschap true) d).isSome = true ∧ Achterblijver.huisgenoot.blijvenTot (.inboedel .nalatenschapOfGemeenschap false) d = none ∧
    Achterblijver.huisgenoot.blijvenTot (.inboedel .huur true) d = none ∧ Achterblijver.huisgenoot.blijvenTot (.woning .nalatenschapOfGemeenschap false) d = none ∧ (Achterblijver.echtgenoot.blijvenTot (.inboedel .anderGebruik true) d).isSome = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie al was verhuisd, kan niet terug, en in een huurhuis geldt art. 4:28 alleen voor de meubels.** Wie van tafel en bed gescheiden is, kan hoogstens als huisgenoot blijven. -/
theorem art4_28_meubels (d : Dag) (t : Woningtitel) (h : Bool) : Achterblijver.echtgenoot.blijvenTot (.woning t false) d = none ∧ Achterblijver.echtgenoot.blijvenTot (.woning .huur true) d = none ∧
    Achterblijver.echtgenoot.blijvenTot (.inboedel .huur true) d = some (maandenLater d 6) ∧ Achterblijver.echtgenoot.blijvenTot (.inboedel t false) d = none ∧ Achterblijver.echtgenoot.blijvenTot (.inboedel .geen true) d = none ∧
    Relatie.tafelEnBedGescheiden.achterblijver h ≠ .echtgenoot ∧ Relatie.gehuwd.achterblijver h = .echtgenoot := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by cases h <;> decide, by cases h <;> decide⟩

/-- Tegen wie het voortgezette gebruik wordt ingeroepen (art. 4:28). -/
@[artikel "4:28" 1, artikel "4:28" 2]
inductive Gebruikswederpartij where
  | erfgenaam
  | echtgenootVanErflater
  /-- Bijvoorbeeld de eigenaar die de woning uitleende. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:28: tegen wie werkt het? De echtgenoot heeft het "jegens de erfgenamen", een huisgenoot ook "jegens [...] de echtgenoot". -/
@[artikel "4:28" 1, artikel "4:28" 2]
def Achterblijver.werktTegen : Achterblijver → Gebruikswederpartij → Bool
  | .echtgenoot, .erfgenaam | .huisgenoot, .erfgenaam | .huisgenoot, .echtgenootVanErflater => true
  | _, _ => false

/-- Art. 4:28 lid 1: wat hij voor het gebruik betaalt: evenveel als tevoren, "onder gelijke voorwaarden". -/
@[artikel "4:28" 1, artikel "4:28" 2]
def art4_28_vergoeding (tevoren : Nat) : Nat := tevoren

/-- **De vriendin kan ook blijven als het huis naar de vrouw gaat met wie de erflater nog getrouwd was**, en woonde zij er gratis, dan blijft dat zo. De eigenaar die het huis uitleende, hoeft niets te dulden. -/
theorem art4_28_tegenEchtgenoot (a : Achterblijver) : Achterblijver.huisgenoot.werktTegen .echtgenootVanErflater = true ∧ Achterblijver.huisgenoot.werktTegen .erfgenaam = true ∧ Achterblijver.echtgenoot.werktTegen .erfgenaam = true ∧
    a.werktTegen .ander = false ∧ art4_28_vergoeding 0 = 0 := by cases a <;> decide

/-! ## Vruchtgebruik van woning en inboedel (art. 4:29) -/

/-- De woning of de inboedel bij het overlijden (art. 4:29 lid 1). De wet zegt drie keer "voor zover": beoordeel beide apart. -/
@[artikel "4:29" 1]
structure Woningvruchtgebruik where
  /-- Door uiterste wilsbeschikkingen is de echtgenoot geen of niet de enige rechthebbende. -/
  tekortDoorUitersteWil : Bool
  inNalatenschap : Bool := true
  /-- Beiden of de echtgenoot alleen woonde er bij het overlijden. -/
  bewoondDoorEchtgenoot : Bool := true
  /-- De echtgenoot verlangt het. -/
  verlangd : Bool := true
  /-- De kantonrechter hief de verplichting op (art. 4:33 lid 2 onder a). -/
  opgeheven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:29 lid 1: moeten de erfgenamen meewerken aan een vruchtgebruik op woning en inboedel? -/
@[artikel "4:29" 1]
def Woningvruchtgebruik.meewerken (w : Woningvruchtgebruik) : Bool := w.tekortDoorUitersteWil && w.inNalatenschap && w.bewoondDoorEchtgenoot && w.verlangd && !w.opgeheven

/-- **Een onterfde weduwe kan in het huis blijven wonen, en hoeft niet te bewijzen dat zij het nodig heeft**; de erfgenamen moeten bij de rechter het tegendeel aantonen. Verhuisde zij eerder, dan heeft zij dit recht niet. -/
theorem art4_29_onterfd : ({ tekortDoorUitersteWil := true } : Woningvruchtgebruik).meewerken = true ∧ ({ tekortDoorUitersteWil := true, opgeheven := true } : Woningvruchtgebruik).meewerken = false ∧
    ({ tekortDoorUitersteWil := true, bewoondDoorEchtgenoot := false } : Woningvruchtgebruik).meewerken = false := by decide

/-- **De weduwe kan ook alleen het huis vragen en de meubels laten gaan**, en de rechter kan de plicht voor een van beide opheffen. -/
theorem art4_29_alleenHuis (w : Woningvruchtgebruik) : [({ tekortDoorUitersteWil := true } : Woningvruchtgebruik), { tekortDoorUitersteWil := true, verlangd := false }].map (·.meewerken) = [true, false] ∧
    { w with verlangd := false }.meewerken = false ∧ { w with opgeheven := true }.meewerken = false ∧ { w with inNalatenschap := false }.meewerken = false := by simp [Woningvruchtgebruik.meewerken]

/-- Wie met goederen uit de nalatenschap moet meewerken (art. 4:29 lid 3, 4:30 lid 3 en 4:128). -/
@[artikel "4:29" 3, artikel "4:30" 3, artikel "4:128"]
inductive Medewerkingsplichtige where
  | erfgenaam
  | legataris
  /-- Bevoordeeld door een testamentaire last. -/
  | lastbevoordeelde
  /-- Bevoordeeld door een handeling die als legaat geldt (art. 4:126). -/
  | giftbevoordeelde
  /-- Kreeg het goed niet uit de nalatenschap. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Moet hij meewerken aan het vruchtgebruik van art. 4:29 of 4:30? -/
@[artikel "4:29" 3, artikel "4:30" 3, artikel "4:128"]
def Medewerkingsplichtige.gebonden : Medewerkingsplichtige → Bool
  | .buitenstaander => false
  | _ => true

/-- Art. 4:29 lid 2: mag iemand over woning en inboedel beschikken, of ze verhuren, zolang de echtgenoot nog een beroep op lid 1 kan doen? -/
@[artikel "4:29" 2, artikel "4:29" 3]
def art4_29_magBeschikken (m : Medewerkingsplichtige) (beroepNogMogelijk : Bool) : Bool := !(m.gebonden && beroepNogMogelijk)

/-- Art. 4:29 lid 2 en 4:31 lid 1: voor welke schulden kan het goed intussen worden uitgewonnen? Die van art. 4:7 lid 1 onder a tot en met f. -/
@[artikel "4:29" 2, artikel "4:31" 1]
def Nalatenschapsschuld.gaatVoorVerzorging : Nalatenschapsschuld → Bool
  | .legitieme | .legaat | .legaatNatuurlijk | .giftAlsLegaat | .giftHerroepbaar => false
  | _ => true

/-- **De neef aan wie het huis is vermaakt, mag het niet verkopen zolang de weduwe nog kan kiezen**, en een legitimaris kan het niet laten veilen; de bank wel. -/
theorem art4_29_neef : art4_29_magBeschikken .legataris true = false ∧ art4_29_magBeschikken .legataris false = true ∧ art4_29_magBeschikken .buitenstaander true = true ∧
    Nalatenschapsschuld.legitieme.gaatVoorVerzorging = false ∧ Nalatenschapsschuld.vanErflater.gaatVoorVerzorging = true := by decide

/-- Schulden die voor de verzorging gaan, staan ook in rang nooit onder de legitieme (art. 4:7 lid 2). -/
theorem art4_29_zelfdeRang (s : Nalatenschapsschuld) (h : s.gaatVoorVerzorging = true) (f : Bool) : s.rang f ≤ Nalatenschapsschuld.legitieme.rang f := by cases s <;> cases f <;> revert h <;> decide

/-! ## Vruchtgebruik voor de verzorging (art. 4:30) -/

/-- De behoefte van de echtgenoot (art. 4:30 lid 1 en 7), alles als kapitaal in hetzelfde bedrag. -/
@[artikel "4:30" 1, artikel "4:30" 7]
structure Verzorgingsbehoefte where
  /-- Wat hij nodig heeft, met wat hij aan kinderen moet betalen (art. 4:35 lid 2). -/
  nodig : Nat
  /-- Wat hij uit eigen middelen heeft (art. 4:33 lid 5 onder c). -/
  eigenMiddelen : Nat := 0
  /-- Wat hij erfrechtelijk uit de nalatenschap had kunnen krijgen, ook als hij verwierp; het vruchtgebruik van art. 4:29 telt niet. -/
  hadKunnenErven : Nat := 0
  /-- Wat hij uit een sommenverzekering bij het overlijden had kunnen krijgen. -/
  hadKunnenUitVerzekering : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:30 lid 1 en 7: voor hoeveel hij vruchtgebruik kan verlangen. -/
@[artikel "4:30" 1, artikel "4:30" 7]
def Verzorgingsbehoefte.aanspraak (v : Verzorgingsbehoefte) : Nat := v.nodig - v.eigenMiddelen - v.hadKunnenErven - v.hadKunnenUitVerzekering

/-- Art. 4:30 lid 1: aan hoeveel vruchtgebruik de erfgenamen moeten meewerken: zover de behoefte gaat en zover hij het van hen verlangt. -/
@[artikel "4:30" 1]
def Verzorgingsbehoefte.meewerkenTot (v : Verzorgingsbehoefte) (verlangd : Nat) : Nat := min verlangd v.aanspraak

/-- **Wie niets vraagt, krijgt niets, en wie te veel vraagt, krijgt wat hij nodig heeft.** -/
theorem art4_30_verlangd (v : Verzorgingsbehoefte) (n : Nat) : v.meewerkenTot 0 = 0 ∧ v.meewerkenTot n ≤ v.aanspraak ∧ ({ nodig := 500 } : Verzorgingsbehoefte).meewerkenTot 200 = 200 := ⟨Nat.zero_min _, Nat.min_le_right .., by decide⟩

/-- **Wie een legaat weigert om vruchtgebruik te kunnen eisen, schiet er niets mee op**: ook wat hij had kunnen krijgen gaat eraf. -/
theorem art4_30_weigeren (n k : Nat) (h : n ≤ k) : ({ nodig := n, hadKunnenErven := k } : Verzorgingsbehoefte).aanspraak = 0 ∧ ({ nodig := 500, eigenMiddelen := 100, hadKunnenUitVerzekering := 150 } : Verzorgingsbehoefte).aanspraak = 250 := by
  refine ⟨?_, by decide⟩
  simp only [Verzorgingsbehoefte.aanspraak]; omega

/-- Wat iemand uit een legaat, een last of een handeling van art. 4:126 kreeg (art. 4:30 lid 3). -/
@[artikel "4:30" 3]
inductive Vermaakt where
  | goed
  | geldsom
  /-- Een beperkt recht op een goed van de nalatenschap. -/
  | beperktRecht
  deriving DecidableEq, Repr

/-- Een goed waarop het vruchtgebruik kan rusten (art. 4:30 lid 2–5). -/
@[artikel "4:30" 1, artikel "4:30" 2, artikel "4:30" 3, artikel "4:30" 4, artikel "4:30" 5, artikel "4:128"]
inductive Verzorgingsgoed where
  /-- De woning en inboedel waarvoor art. 4:29 geldt; art. 4:30 gaat over "andere goederen". -/
  | woningOfInboedel
  /-- Een goed van de erfgenamen, of wat ervoor in de plaats kwam. -/
  | nalatenschap
  /-- Wat een erfgenaam kreeg door een erfstelling die voldoet aan een morele plicht van de erflater; ook een erfstelling is een making. -/
  | erfstellingUitMorelePlicht
  /-- De geldvordering van een kind (art. 4:13 lid 3); `gevallenUitgebreid`: het testament noemt meer gevallen van opeisbaarheid. -/
  | geldvorderingKind (gevallenUitgebreid : Bool)
  /-- Vermaakt bij legaat of last, of door een handeling van art. 4:126. `natuurlijkeVerbintenis`: ter voldoening aan een morele plicht. Is een making dat maar voor een deel, neem haar dan in twee delen. -/
  | vermaakt (wat : Vermaakt) (natuurlijkeVerbintenis : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:30 lid 2, 3 en 5: de volgorde, 0 eerst; `none`: hierop kan het vruchtgebruik van art. 4:30 niet rusten. De erflater kan zelf goederen eerder of later aanwijzen (lid 4). Leeskeuze: zo'n aanwijzing gaat ook voor de tweede zin van lid 5. -/
@[artikel "4:30" 1, artikel "4:30" 2, artikel "4:30" 3, artikel "4:30" 4, artikel "4:30" 5]
def Verzorgingsgoed.beurt (aangewezen : Option Nat := none) : Verzorgingsgoed → Option Nat
  | .geldvorderingKind false | .woningOfInboedel => none
  | .geldvorderingKind true | .nalatenschap => some (aangewezen.getD 0)
  | .erfstellingUitMorelePlicht => some (aangewezen.getD 2)
  | .vermaakt _ n => some (aangewezen.getD (if n then 2 else 1))

/-- **Eerst de spullen van de erfgenamen, dan de legaten, als laatste wat de erflater moreel verschuldigd was**, ook als hij die persoon tot erfgenaam benoemde, tenzij hij het zelf anders regelde. Een gelegateerd geldbedrag telt net zo goed als een schilderij. -/
theorem art4_30_volgorde (w : Vermaakt) : Verzorgingsgoed.nalatenschap.beurt = some 0 ∧ (Verzorgingsgoed.vermaakt w false).beurt = some 1 ∧ (Verzorgingsgoed.vermaakt w true).beurt = some 2 ∧
    Verzorgingsgoed.erfstellingUitMorelePlicht.beurt = some 2 ∧ (Verzorgingsgoed.vermaakt w true).beurt (some 0) = some 0 ∧ (Verzorgingsgoed.geldvorderingKind false).beurt = none ∧
    (Verzorgingsgoed.geldvorderingKind true).beurt = some 0 ∧ Verzorgingsgoed.woningOfInboedel.beurt = none := by cases w <;> decide

/-- Art. 4:30 lid 2: bestaat het vruchtgebruik op een geldvordering van een kind nog? Het eindigt bij faillissement en rust tijdens de schuldsanering; daarna herleeft het "voorzover deze onvoldaan is gebleven". `onvoldaan`: wat het kind nog te vorderen heeft. -/
@[artikel "4:30" 2]
def art4_30_vruchtgebruikOpVordering (l : Langstlevende) (op : Dag) (onvoldaan : Nat) : Bool := !l.failliet.any (· ≤ op) && !l.inSanering op && decide (0 < onvoldaan)

/-- **Opeisbaarheid door insolventie en dit vruchtgebruik sluiten elkaar uit**: gaat de langstlevende failliet of de sanering in, dan krijgt het kind zijn geld zonder vruchtgebruik. -/
theorem art4_30_insolventie (l : Langstlevende) (op : Dag) (n : Nat) (h : art4_30_vruchtgebruikOpVordering l op n = true) (hl : l.overleden = none) (ht : l.gevalUitTestament = none) : l.vorderingOpeisbaar op = false := by
  simp only [art4_30_vruchtgebruikOpVordering, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [Langstlevende.vorderingOpeisbaar, h.1.1, h.1.2, hl, ht]

/-- **Na de schuldsanering keert het vruchtgebruik terug op wat nog niet is betaald**; is alles betaald, dan is er niets om op te rusten. -/
theorem art4_30_herleeft (s e op : Dag) (h : e ≤ op) (n : Nat) (hn : 0 < n) : let l : Langstlevende := { schuldsanering := some s, saneringBeeindigd := some e }
    art4_30_vruchtgebruikOpVordering l op n = true ∧ art4_30_vruchtgebruikOpVordering l op 0 = false ∧ (s < e → art4_30_vruchtgebruikOpVordering l s n = false) := by
  refine ⟨by simp [art4_30_vruchtgebruikOpVordering, Langstlevende.inSanering, h, hn], by simp [art4_30_vruchtgebruikOpVordering], fun hs => ?_⟩
  simp [art4_30_vruchtgebruikOpVordering, Langstlevende.inSanering, Nat.not_le.2 hs]

/-- Art. 4:30 lid 6: worden zij het niet eens over de goederen, dan wijst de kantonrechter ze op verzoek aan of laat hij ze aanwijzen; hetzelfde als bij art. 4:25 lid 4. -/
@[artikel "4:30" 6]
def art4_30_aanwijzing (overeenstemming : Option String) (verzoekVanPartij : Bool) (kantonrechter : String) : Option String := art4_25_toewijzing overeenstemming verzoekVanPartij kantonrechter

/-- De rechter komt pas aan bod als zij het niet eens zijn en een van hen dat vraagt. -/
theorem art4_30_eensGaatVoor (a k : String) (v : Bool) : art4_30_aanwijzing (some a) v k = some a ∧ art4_30_aanwijzing none true k = some k ∧ art4_30_aanwijzing none false k = none := ⟨rfl, rfl, rfl⟩

/-! ## Regime, verval en verjaring (art. 4:31 en 4:32) -/

/-- Welk vruchtgebruik de echtgenoot vraagt. -/
@[artikel "4:31" 2]
inductive Verzorgingsrecht where
  /-- Art. 4:29. -/
  | woningEnInboedel
  /-- Art. 4:30. -/
  | verzorging
  deriving DecidableEq, Repr

/-- Art. 4:31 lid 2: uiterlijk zes maanden (art. 4:29) of een jaar (art. 4:30) na het begin moet hij hebben verklaard dat hij het wil. `gesteld`: een kortere redelijke termijn van een belanghebbende. -/
@[artikel "4:31" 2, artikel "4:40"]
def Verzorgingsrecht.verklarenTot (r : Verzorgingsrecht) (begin' : Dag) (gesteld : Option Dag := none) : Dag :=
  let uiterst := match r with
    | .woningEnInboedel => maandenLater begin' 6
    | .verzorging => jarenLater begin' 1
  gesteld.elim uiterst (min uiterst)

/-- Art. 4:31 lid 3: de rechtsvordering verjaart een jaar en drie maanden na het begin. -/
@[artikel "4:31" 3, artikel "4:40"]
def art4_31_verjaring (begin' : Dag) : Dag := maandenLater begin' 15

/-- Art. 4:31 lid 4: ontnam de erflater het voorbehoud van vruchtgebruik bij art. 4:19 en 4:21, dan telt de dag waarop op het goed aanspraak is gemaakt: drie maanden om te verklaren, een jaar en drie maanden voor de vordering. -/
@[artikel "4:31" 4]
def art4_31_lid4 (aanspraakOpOverdracht : Dag) : Option Dag × Dag := (AlgemeneTermijnenwet.einddag aanspraakOpOverdracht (.maanden 3), maandenLater aanspraakOpOverdracht 15)

/-- Art. 4:31 lid 2–4: de laatste dag om het vruchtgebruik op dit goed te vragen, en de laatste dag om daarvoor naar de rechter te gaan. `naOntzegging`: de erflater ontnam het voorbehoud, en op deze dag vroeg een kind het goed op; alleen voor dat goed geldt dan lid 4. -/
@[artikel "4:31" 2, artikel "4:31" 3, artikel "4:31" 4]
def Verzorgingsrecht.dagen (r : Verzorgingsrecht) (begin' : Dag) (gesteld naOntzegging : Option Dag) : Option Dag × Dag := match naOntzegging with
  | none => (some (r.verklarenTot begin' gesteld), art4_31_verjaring begin')
  | some a => art4_31_lid4 a

/-- **Ontnam vader zijn vrouw het vruchtgebruik bij een overdracht, dan kan zij het jaren later alsnog vragen**, binnen drie maanden nadat het kind de spullen opeist. Zonder die ontzegging is zij na een jaar te laat. -/
theorem art4_31_ontzegging (r : Verzorgingsrecht) : let b := Datum.nr ⟨2026, 1, 10⟩
    (r.dagen b none (some (Datum.nr ⟨2030, 1, 10⟩))).1 = some (Datum.nr ⟨2030, 4, 10⟩) ∧ (Verzorgingsrecht.verzorging.dagen b none none) = (some (Datum.nr ⟨2027, 1, 10⟩), Datum.nr ⟨2027, 4, 10⟩) := by cases r <;> decide +kernel

/-- **De weduwe moet binnen een half jaar zeggen dat zij in het huis wil blijven, en heeft een jaar voor de rest.** Een belanghebbende kan die tijd alleen korter maken. -/
theorem art4_31_termijnen (r : Verzorgingsrecht) (b t : Dag) : r.verklarenTot b (some t) ≤ r.verklarenTot b ∧ Verzorgingsrecht.woningEnInboedel.verklarenTot (Datum.nr ⟨2026, 1, 10⟩) = Datum.nr ⟨2026, 7, 10⟩ ∧
    Verzorgingsrecht.verzorging.verklarenTot (Datum.nr ⟨2026, 1, 10⟩) = Datum.nr ⟨2027, 1, 10⟩ ∧ art4_31_verjaring (Datum.nr ⟨2026, 1, 10⟩) = Datum.nr ⟨2027, 4, 10⟩ ∧
    art4_31_lid4 (Datum.nr ⟨2030, 1, 10⟩) = (some (Datum.nr ⟨2030, 4, 10⟩), Datum.nr ⟨2031, 4, 10⟩) :=
  ⟨by cases r <;> exact Nat.min_le_left _ _, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 4:31 lid 1: het regime van dit vruchtgebruik is dat van art. 4:23 lid 1, 2, 4 en 5. Lid 3 (de vordering bij vervreemding) ontbreekt; daarvoor gelden dus art. 3:213 en 3:215. -/
@[artikel "4:31" 1]
def art4_31_regime (artikel23Lid : Nat) : Bool := [1, 2, 4, 5].contains artikel23Lid

/-- Art. 4:31 lid 1: kan de schuldeiser dit goed uitwinnen zonder het vruchtgebruik te ontzien? Alleen voor schulden a tot en met f, en niet als de echtgenoot andere onbezwaarde goederen aanwijst die volstaan. "Niet" hoort bij "belaste"; zie `art4_31_niet`. -/
@[artikel "4:31" 1]
def art4_31_uitwinbaar (s : Nalatenschapsschuld) (wijstVoldoendeAan : Bool) : Bool := s.gaatVoorVerzorging && !wijstVoldoendeAan

/-- Wat er letterlijk staat: uitwinnen kan niet "indien de echtgenoot niet met vruchtgebruik belaste goederen der nalatenschap aanwijst die voldoende verhaal bieden". `nietBijBelaste`: "niet" hoort bij "belaste"; anders bij "aanwijst". -/
def art4_31_lezing (nietBijBelaste wijstVoldoendeAan : Bool) : Bool := if nietBijBelaste then !wijstVoldoendeAan else wijstVoldoendeAan

/-- **Eén woordje "niet" is op twee manieren te lezen, met tegengestelde uitkomst.** Hoort "niet" bij "belaste", dan beschermt aanwijzen de echtgenoot; hoort het bij "aanwijst", dan zou juist wie niets aanwijst beschermd zijn. De eerste lezing past bij art. 4:14 lid 3. -/
theorem art4_31_niet (s : Nalatenschapsschuld) (h : s.gaatVoorVerzorging = true) (w : Bool) : art4_31_uitwinbaar s w = art4_31_lezing true w ∧ art4_31_lezing false w = !art4_31_lezing true w := by
  cases w <;> simp [art4_31_uitwinbaar, art4_31_lezing, h]

/-- **Verkoopt de verzorgde weduwe een goed, dan is de opbrengst niet van haar**, anders dan bij de wettelijke verdeling: art. 4:23 lid 3 geldt hier niet. De vrijstellingen, de machtiging en het verbod om het over te dragen gelden wel. -/
theorem art4_31_opbrengst : (List.range 8).filter art4_31_regime = [1, 2, 4, 5] ∧ (Ontvangst.beschikking true).toekomt 0 = .hoofdgerechtigdeBelast := by decide

/-- Een scheidingsprocedure die door de dood niet is afgemaakt (art. 4:32). -/
@[artikel "4:32"]
structure LopendeScheiding where
  aangevangen : Dag
  /-- Dat de scheiding niet meer tot stand kwam, is in overwegende mate de echtgenoot aan te rekenen. -/
  aanEchtgenootTeWijten : Bool
  deriving DecidableEq, Repr

/-- Art. 4:32: verliest de echtgenoot het recht op vruchtgebruik? Alleen als de procedure meer dan een jaar voor het overlijden begon en de vertraging hem is aan te rekenen. -/
@[artikel "4:32"]
def LopendeScheiding.sluitUit (l : LopendeScheiding) (overleden : Dag) : Bool := decide (jarenLater l.aangevangen 1 < overleden) && l.aanEchtgenootTeWijten

/-- **Wie de echtscheiding zelf rekte, kan na de dood van de ander geen verzorging meer vragen; na precies een jaar nog wel.** -/
theorem art4_32_gerekt : (LopendeScheiding.mk (Datum.nr ⟨2025, 3, 1⟩) true).sluitUit (Datum.nr ⟨2026, 3, 2⟩) = true ∧ (LopendeScheiding.mk (Datum.nr ⟨2025, 3, 1⟩) true).sluitUit (Datum.nr ⟨2026, 3, 1⟩) = false ∧
    (LopendeScheiding.mk (Datum.nr ⟨2025, 3, 1⟩) false).sluitUit (Datum.nr ⟨2030, 1, 1⟩) = false := by decide +kernel

/-- Hoe het met het beroep van de echtgenoot op art. 4:29 of 4:30 staat. -/
@[artikel "4:29" 2, artikel "4:31" 2, artikel "4:31" 3, artikel "4:32"]
structure Verzorgingsberoep where
  recht : Verzorgingsrecht
  relatie : Relatie := .gehuwd
  scheiding : Option LopendeScheiding := none
  overleden : Dag
  /-- Bij een vermiste: wanneer de beschikking in kracht van gewijsde ging (art. 4:40). -/
  beschikkingGewijsde : Option Dag := none
  gesteld : Option Dag := none
  /-- Art. 4:31 lid 4: de erflater ontzegde het voorbehoud van vruchtgebruik, en op deze dag is dit goed door een kind opgevraagd. -/
  naOntzegging : Option Dag := none
  /-- Art. 4:31 lid 4: de erflater ontzegde dat voorbehoud, maar het goed is nog niet opgevraagd; dan loopt er nog geen termijn. -/
  ontzegdNogNietOpgevraagd : Bool := false
  /-- De kantonrechter hief de plicht om mee te werken op (art. 4:29 lid 1, tweede zin, en 4:33 lid 2 onder a). -/
  opgeheven : Bool := false
  /-- Wanneer hij verklaarde dat hij het vruchtgebruik wil. -/
  verklaardOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:29 lid 2: komt de echtgenoot op deze dag nog een beroep toe? Niet na scheiding van tafel en bed (art. 4:13 lid 6) of als art. 4:32 hem uitsluit; zolang de tijd om te verklaren loopt wel, en na een tijdige verklaring totdat zijn vordering verjaart. -/
@[artikel "4:29" 2, artikel "4:31" 2, artikel "4:31" 3, artikel "4:31" 4, artikel "4:32", artikel "4:40"]
def Verzorgingsberoep.mogelijk (v : Verzorgingsberoep) (op : Dag) : Bool :=
  let (uiterlijk, verjaard) := v.recht.dagen (erfrechtBegin v.overleden v.beschikkingGewijsde) v.gesteld v.naOntzegging
  v.relatie.echtgenootInTitel3 && !v.scheiding.any (·.sluitUit v.overleden) && !v.opgeheven &&
    (v.ontzegdNogNietOpgevraagd || match v.verklaardOp with
      | none => uiterlijk.any (op ≤ ·)
      | some d => uiterlijk.any (d ≤ ·) && decide (op ≤ verjaard))

/-- **De erfgenamen mogen het huis pas verkopen als de weduwe een half jaar heeft gezwegen**; vroeg zij het vruchtgebruik op tijd, dan moeten zij langer wachten. Rekte zij zelf de scheiding of is zij van tafel en bed gescheiden, dan hoeven zij niet te wachten. -/
theorem art4_29_wachten : let v : Verzorgingsberoep := { recht := .woningEnInboedel, overleden := Datum.nr ⟨2026, 1, 10⟩ }
    art4_29_magBeschikken .erfgenaam (v.mogelijk (Datum.nr ⟨2026, 7, 10⟩)) = false ∧ art4_29_magBeschikken .erfgenaam (v.mogelijk (Datum.nr ⟨2026, 7, 11⟩)) = true ∧
    { v with verklaardOp := some (Datum.nr ⟨2026, 7, 10⟩) }.mogelijk (Datum.nr ⟨2027, 4, 10⟩) = true ∧ { v with verklaardOp := some (Datum.nr ⟨2026, 7, 10⟩) }.mogelijk (Datum.nr ⟨2027, 4, 11⟩) = false ∧
    { v with verklaardOp := some (Datum.nr ⟨2026, 7, 11⟩) }.mogelijk (Datum.nr ⟨2026, 7, 11⟩) = false ∧
    { v with opgeheven := true }.mogelijk (Datum.nr ⟨2026, 2, 1⟩) = false ∧ { v with ontzegdNogNietOpgevraagd := true }.mogelijk (Datum.nr ⟨2028, 1, 10⟩) = true ∧ { v with naOntzegging := some (Datum.nr ⟨2030, 1, 10⟩) }.mogelijk (Datum.nr ⟨2030, 2, 1⟩) = true ∧
    { v with scheiding := some ⟨Datum.nr ⟨2023, 1, 10⟩, true⟩ }.mogelijk (Datum.nr ⟨2026, 2, 1⟩) = false ∧ { v with relatie := .tafelEnBedGescheiden }.mogelijk (Datum.nr ⟨2026, 2, 1⟩) = false := by decide +kernel

/-- **Bij een vermiste loopt de tijd voor de weduwe pas vanaf de beschikking** (art. 4:40), niet vanaf de dag waarop hij geacht wordt te zijn overleden. -/
theorem art4_40_vermiste : let v : Verzorgingsberoep := { recht := .verzorging, overleden := Datum.nr ⟨2020, 1, 10⟩, beschikkingGewijsde := some (Datum.nr ⟨2026, 3, 1⟩) }
    v.mogelijk (Datum.nr ⟨2027, 3, 1⟩) = true ∧ v.mogelijk (Datum.nr ⟨2027, 3, 2⟩) = false ∧ { v with beschikkingGewijsde := none }.mogelijk (Datum.nr ⟨2026, 3, 1⟩) = false ∧
    Achterblijver.echtgenoot.blijvenTot (.woning .nalatenschapOfGemeenschap true) (erfrechtBegin v.overleden v.beschikkingGewijsde) = some (Datum.nr ⟨2026, 9, 1⟩) := by decide +kernel

/-! ## Wat de kantonrechter kan (art. 4:33) -/

/-- De maatregelen van art. 4:33 lid 1 en 2. -/
@[artikel "4:33" 1, artikel "4:33" 2]
inductive Vruchtgebruikmaatregel where
  /-- Lid 1 onder a: het goed toedelen, met of zonder het vruchtgebruik. -/
  | toedelen
  /-- Lid 1 onder b. -/
  | beeindigenOmBelang
  /-- Lid 1 onder c. -/
  | bevoegdhedenBeperken
  /-- Lid 1 onder d. -/
  | bewind
  /-- Lid 2 onder a: vóór de vestiging. -/
  | medewerkingOpheffen
  /-- Lid 2 onder b. -/
  | beeindigenZonderBehoefte
  deriving DecidableEq, Repr

/-- Wie bij een geschil over het vruchtgebruik betrokken is (art. 4:33 lid 1–3). -/
@[artikel "4:33" 1, artikel "4:33" 2, artikel "4:33" 3]
inductive Vruchtgebruikpartij where
  /-- Van wie het bezwaarde goed is. -/
  | hoofdgerechtigde
  /-- Een ander die moet meewerken aan de vestiging. -/
  | andereRechthebbende
  | echtgenoot
  | buitenstaander
  deriving DecidableEq, Repr

/-- Een rechthebbende in de zin van lid 2 onder a, 3 en 4; een hoofdgerechtigde is dat ook. -/
@[artikel "4:33" 2, artikel "4:33" 3, artikel "4:33" 4]
def Vruchtgebruikpartij.isRechthebbende : Vruchtgebruikpartij → Bool
  | .hoofdgerechtigde | .andereRechthebbende => true
  | _ => false

/-- Wat de kantonrechter weegt. -/
@[artikel "4:33" 1, artikel "4:33" 2]
structure Vruchtgebruikgeschil where
  zwaarwegendBelangHoofdgerechtigde : Bool := false
  echtgenootErnstigGeschaad : Bool := false
  behoefte : Verzorgingsbehoefte
  /-- Hoeveel vruchtgebruik de echtgenoot heeft of vraagt, in dezelfde maat als de behoefte. -/
  omvang : Nat
  deriving DecidableEq, Repr

/-- Art. 4:33 lid 2: voor welk deel de echtgenoot het vruchtgebruik niet nodig heeft ("voor zover"). -/
@[artikel "4:33" 2]
def Vruchtgebruikgeschil.overbodig (g : Vruchtgebruikgeschil) : Nat := g.omvang - g.behoefte.aanspraak

/-- Art. 4:33 lid 1 en 2: is de maatregel op verzoek van deze partij mogelijk? Die van lid 2 alleen voor het overbodige deel. -/
@[artikel "4:33" 1, artikel "4:33" 2]
def Vruchtgebruikmaatregel.mogelijk (g : Vruchtgebruikgeschil) (verzoeker : Vruchtgebruikpartij) : Vruchtgebruikmaatregel → Bool
  | .medewerkingOpheffen => verzoeker.isRechthebbende && decide (0 < g.overbodig)
  | .beeindigenZonderBehoefte => verzoeker == .hoofdgerechtigde && decide (0 < g.overbodig)
  | _ => verzoeker == .hoofdgerechtigde && g.zwaarwegendBelangHoofdgerechtigde && !g.echtgenootErnstigGeschaad

/-- **Een rijke weduwnaar kan het vruchtgebruik kwijtraken zonder dat de kinderen een zwaarwegend belang hebben**; heeft hij het nodig, dan alleen als het hem niet ernstig schaadt. Heeft hij een vijfde nodig, dan raakt hij de rest kwijt. -/
theorem art4_33_rijk (z e : Bool) : Vruchtgebruikmaatregel.beeindigenZonderBehoefte.mogelijk { behoefte := { nodig := 300, eigenMiddelen := 900 }, omvang := 300 } .hoofdgerechtigde = true ∧
    Vruchtgebruikmaatregel.beeindigenZonderBehoefte.mogelijk ⟨z, e, { nodig := 300 }, 300⟩ .hoofdgerechtigde = false ∧ Vruchtgebruikmaatregel.beeindigenOmBelang.mogelijk ⟨z, true, { nodig := 300 }, 300⟩ .hoofdgerechtigde = false ∧
    Vruchtgebruikmaatregel.beeindigenOmBelang.mogelijk ⟨true, false, { nodig := 300 }, 300⟩ .hoofdgerechtigde = true ∧ (Vruchtgebruikgeschil.mk z e { nodig := 100 } 500).overbodig = 400 := by
  refine ⟨by decide, by cases z <;> cases e <;> decide, by simp [Vruchtgebruikmaatregel.mogelijk], by decide, by simp [Vruchtgebruikgeschil.overbodig, Verzorgingsbehoefte.aanspraak]⟩

/-- Zonder zwaarwegend belang van het kind houdt de weduwe het vruchtgebruik dat zij nodig heeft, ook als het haar niet zou schaden. -/
theorem art4_33_belang (e : Bool) (b : Verzorgingsbehoefte) (n : Nat) (p : Vruchtgebruikpartij) : [Vruchtgebruikmaatregel.toedelen, .beeindigenOmBelang, .bevoegdhedenBeperken, .bewind].any (·.mogelijk ⟨false, e, b, n⟩ p) = false := by
  simp [Vruchtgebruikmaatregel.mogelijk]

/-- **De rechter grijpt niet uit zichzelf in, en ook niet op verzoek van een buurman.** Alleen het opheffen van de plicht om mee te werken kan ook een ander vragen dan de eigenaar van het goed. -/
theorem art4_33_verzoeker (g : Vruchtgebruikgeschil) (m : Vruchtgebruikmaatregel) : m.mogelijk g .buitenstaander = false ∧ m.mogelijk g .echtgenoot = false ∧
    (m.mogelijk g .andereRechthebbende = true → m = .medewerkingOpheffen) := by cases m <;> simp [Vruchtgebruikmaatregel.mogelijk, Vruchtgebruikpartij.isRechthebbende]

/-- Art. 4:33 lid 3, eerste zin: wie de rechter in het geding roept: alle andere rechthebbenden dan de verzoeker. Een naam en de rol van die persoon. -/
@[artikel "4:33" 3]
def art4_33_oproepen (betrokkenen : List (String × Vruchtgebruikpartij)) (verzoeker : String) : List String := (betrokkenen.filter fun b => b.2.isRechthebbende && b.1 != verzoeker).map (·.1)

/-- Vraagt Anna de rechter iets, dan hoort hij ook haar broer Bram. -/
theorem art4_33_broer : art4_33_oproepen [("Anna", .hoofdgerechtigde), ("Bram", .andereRechthebbende), ("Cor", .buitenstaander)] "Anna" = ["Bram"] := by decide

/-- Art. 4:33 lid 3 en 4:38 lid 1, slot: welke nadere regelingen de kantonrechter treft: wat hij wil, maar alleen "bij zijn beschikking", dus niet los van een toegewezen maatregel. -/
@[artikel "4:33" 3, artikel "4:38" 1]
def nadereRegelingBijBeschikking (maatregelToegewezen : Bool) (regelingen : List String) : List String := if maatregelToegewezen then regelingen else []

/-- Wijst hij de maatregel af, dan is er ook geen regeling eromheen; anders is hij vrij. -/
theorem art4_33_regelingen (r : List String) : nadereRegelingBijBeschikking false r = [] ∧ nadereRegelingBijBeschikking true r = r := ⟨rfl, rfl⟩

/-- Art. 4:33 lid 4: slaagt het verweer van een rechthebbende tegen een vordering om mee te werken? Het kan "te allen tijde", dus zonder termijn en zonder eigen verzoek. -/
@[artikel "4:33" 4]
def art4_33_verweerSlaagt (partij : Vruchtgebruikpartij) (g : Vruchtgebruikgeschil) : Bool := partij.isRechthebbende && decide (0 < g.overbodig)

/-- Als verweer slaagt het beroep onder precies dezelfde voorwaarde als het verzoek van lid 2 onder a. -/
theorem art4_33_verweer (p : Vruchtgebruikpartij) (g : Vruchtgebruikgeschil) : art4_33_verweerSlaagt p g = Vruchtgebruikmaatregel.medewerkingOpheffen.mogelijk g p := rfl

/-- Waarmee de kantonrechter bij lid 2 "in ieder geval rekening" houdt (art. 4:33 lid 5 onder a–d). -/
@[artikel "4:33" 5]
inductive Behoeftefactor where
  | leeftijd
  | huishouding
  /-- c: arbeid, pensioen, eigen vermogen en andere middelen. -/
  | eigenMogelijkheden
  | passendNiveau
  /-- Iets anders; dat mag erbij, maar hoeft niet. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 4:33 lid 5: heeft de kantonrechter alle verplichte factoren meegewogen? -/
@[artikel "4:33" 5]
def art4_33_volledigGewogen (gewogen : List Behoeftefactor) : Bool := [Behoeftefactor.leeftijd, .huishouding, .eigenMogelijkheden, .passendNiveau].all gewogen.contains

/-- **Alleen naar het banksaldo van de weduwe kijken is niet genoeg.** -/
theorem art4_33_banksaldo : art4_33_volledigGewogen [.eigenMogelijkheden] = false ∧ art4_33_volledigGewogen [.leeftijd, .huishouding, .eigenMogelijkheden] = false ∧
    art4_33_volledigGewogen [.overig, .passendNiveau, .leeftijd, .huishouding, .eigenMogelijkheden] = true := by decide

/-! ## Een som ineens (art. 4:35–4:37) -/

/-- Wie een som ineens voor opvoeding of studie vraagt (art. 4:35 lid 1). -/
@[artikel "4:35" 1]
inductive Somaanvrager where
  /-- Een kind dat in familierechtelijke betrekking tot de erflater staat. -/
  | kind
  /-- Een kind waarvan de erflater alleen de verwekker is, of daarmee gelijkstaat (art. 1:394). -/
  | kindVanVerwekker
  /-- Een ander, ook een stiefkind. -/
  | ander
  deriving DecidableEq, Repr

/-- Een kind dat geld voor opvoeding of studie vraagt (art. 4:35). -/
@[artikel "4:35" 1, artikel "4:35" 2, artikel "4:35" 3]
structure Kindersom where
  aanvrager : Somaanvrager := .kind
  /-- Nodig tot 18 jaar, voor verzorging en opvoeding. -/
  totAchttien : Nat
  /-- Nodig van 18 tot 21 jaar, voor levensonderhoud en studie. -/
  totEenentwintig : Nat
  /-- De echtgenoot of een erfgenaam moet de kosten tot 18 jaar al betalen, uit de wet of een overeenkomst. -/
  totAchttienGedekt : Nat := 0
  /-- De echtgenoot van de erflater moet de kosten van 18 tot 21 jaar betalen (art. 1:395a). -/
  daarnaGedekt : Nat := 0
  /-- Wat het kind had kunnen erven of uit een sommenverzekering krijgen. -/
  hadKunnenKrijgen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:35: de som ineens. -/
@[artikel "4:35" 1, artikel "4:35" 2, artikel "4:35" 3]
def Kindersom.som (k : Kindersom) : Nat := if k.aanvrager == .ander then 0 else (k.totAchttien - k.totAchttienGedekt) + (k.totEenentwintig - k.daarnaGedekt) - k.hadKunnenKrijgen

/-- **Een niet-erkend kind erft niets, maar kan wel geld voor zijn opvoeding vragen** (art. 1:394 en 4:10 lid 3); een stiefkind kan dat niet. Moet een erfgenaam de opvoeding al betalen, dan blijft alleen de studietijd over. -/
theorem art4_35_nietErkend (n m : Nat) : ({ band := .kind, familierechtelijk := false } : Erfkandidaat).komtInAanmerking = false ∧ ({ aanvrager := .kindVanVerwekker, totAchttien := 20000, totEenentwintig := 15000 } : Kindersom).som = 35000 ∧
    ({ totAchttien := 20000, totEenentwintig := 15000, totAchttienGedekt := 20000 } : Kindersom).som = 15000 ∧ ({ aanvrager := .ander, totAchttien := n, totEenentwintig := m } : Kindersom).som = 0 := ⟨by decide, by decide, by decide, rfl⟩

/-- Art. 4:35 lid 2, tweede zin: moet de echtgenoot van de erflater de kosten van deze leeftijd al dragen op grond van art. 1:395a? `o`: zijn band met het kind. -/
@[artikel "4:35" 2]
def art4_35_studieGedekt (o : Onderhoudsband) (leeftijd : Nat) : Bool := decide (18 ≤ leeftijd) && decide (leeftijd < 21) && o.plichtig leeftijd false

/-- **De eigen moeder moet de studie betalen en dan is er geen som; een stiefmoeder hoeft het na vaders dood niet meer**, want haar plicht geldt alleen tijdens het huwelijk (art. 1:395a lid 2). De som ineens vult dat gat. -/
theorem art4_35_stiefmoeder (l n : Nat) (g : Bool) : let som (o : Onderhoudsband) := ({ totAchttien := 0, totEenentwintig := n, daarnaGedekt := if art4_35_studieGedekt o 19 then n else 0 } : Kindersom).som
    som .ouder = 0 ∧ som (.stiefouder false g) = n ∧ art4_35_studieGedekt (.stiefouder false g) l = false ∧ art4_35_studieGedekt .ouder 21 = false := by
  have h (k : Nat) : art4_35_studieGedekt (.stiefouder false g) k = false := by simp [art4_35_studieGedekt, Onderhoudsband.plichtig]
  have h' : art4_35_studieGedekt .ouder 19 = true := by decide
  refine ⟨by simp [Kindersom.som, h'], by simp [Kindersom.som, h], h l, by decide⟩

/-- De studietijd waarvoor de eigen ouder moet betalen, begint op de achttiende verjaardag; daarvoor gaat het om verzorging en opvoeding (art. 4:35 lid 2). -/
theorem art4_35_vanafAchttien : art4_35_studieGedekt .ouder 17 = false ∧ art4_35_studieGedekt .ouder 18 = true ∧ art4_35_studieGedekt .ouder 20 = true := by decide

/-- Wie voor te weinig loon meewerkte (art. 4:36 lid 1). -/
@[artikel "4:36" 1]
inductive Meewerker where
  | kind | stiefkind | pleegkind | behuwdkind | kleinkind
  | ander
  deriving DecidableEq, Repr

/-- Het werk waarvoor iemand een vergoeding vraagt (art. 4:36). -/
@[artikel "4:36" 1, artikel "4:36" 2]
structure Meewerkarbeid where
  tijdensMeerderjarigheid : Bool := true
  /-- In de huishouding van de erflater of in het beroep of bedrijf dat hij uitoefende. -/
  bijErflater : Bool := true
  /-- Hij kreeg voor het werk een passende beloning. -/
  passendBeloond : Bool := false
  /-- Een billijke vergoeding. -/
  billijk : Nat
  /-- Lid 2: wat hij van de erflater kreeg, of door een making of sommenverzekering krijgt of had kunnen krijgen, voor zover dat een beloning voor het werk is. -/
  alsBeloning : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:36: de som ineens voor wie meewerkte. -/
@[artikel "4:36" 1, artikel "4:36" 2]
def Meewerker.som (m : Meewerker) (a : Meewerkarbeid) : Nat := if m != .ander && a.tijdensMeerderjarigheid && a.bijErflater && !a.passendBeloond then a.billijk - a.alsBeloning else 0

/-- **De schoondochter die jaren op de boerderij werkte, kan een vergoeding vragen; een broer van de boer niet.** Werk als kind telt niet, werk op een andere boerderij of tegen een gewoon loon ook niet, en een legaat als beloning gaat eraf. -/
theorem art4_36_schoondochter : let a : Meewerkarbeid := { billijk := 50000 }
    Meewerker.behuwdkind.som { a with alsBeloning := 20000 } = 30000 ∧ Meewerker.ander.som a = 0 ∧ Meewerker.kind.som { a with tijdensMeerderjarigheid := false } = 0 ∧ Meewerker.kind.som { a with bijErflater := false } = 0 ∧
    Meewerker.kind.som { a with passendBeloond := true } = 0 := by decide

/-- Art. 4:37 lid 1, eerste zin: op wie de vordering rust: de gezamenlijke erfgenamen, ieder verbonden naar zijn erfdeel (art. 4:182 lid 2). -/
@[artikel "4:37" 1]
def art4_37_verbonden (som : Nat) (erfdelen : List Nat) : List Nat := evenredig som erfdelen

/-- Twee erfgenamen, van wie de een twee derde erft, dragen een som van € 9.000 voor € 6.000 en € 3.000; meer dan de som halen zij samen nooit uit hun zak. -/
theorem art4_37_erfgenamen (s : Nat) (e : List Nat) : art4_37_verbonden 9000 [2, 1] = [6000, 3000] ∧ (art4_37_verbonden s e).sum ≤ s := ⟨by decide, evenredig_nietMeer _ _⟩

/-- Art. 4:37 lid 1, 2 en 3: de dagen bij een som ineens: uiterlijk verklaren (negen maanden, of eerder bij een gestelde termijn), opeisbaar zodra zes maanden zijn verstreken, en verjaard na een jaar. `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). `echtgenootOverleden`: bij art. 4:36 en een achtergebleven echtgenoot wordt de verjaring "verlengd"
tot een jaar na diens overlijden, en dus nooit korter; `some none` zolang die leeft. -/
@[artikel "4:37" 1, artikel "4:37" 2, artikel "4:37" 3, artikel "4:40"]
def art4_37_dagen (begin' : Dag) (gesteld : Option Dag) (echtgenootOverleden : Option (Option Dag)) : Dag × Dag × Option Dag :=
  (gesteld.elim (maandenLater begin' 9) (min (maandenLater begin' 9)), maandenLater begin' 6 + 1,
    match echtgenootOverleden with
    | none => some (jarenLater begin' 1)
    | some e => e.map fun d => max (jarenLater begin' 1) (jarenLater d 1))

/-- **Tussen opeisbaar worden en verjaren zit voor een kind maar een half jaar.** Voor wie meewerkte wacht de verjaring op het overlijden van de weduwe. Was de boer vermist en stierf zijn vrouw al vóór de beschikking, dan houdt hij toch het gewone jaar. -/
theorem art4_37_halfJaar : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_37_dagen d none none = (Datum.nr ⟨2026, 10, 10⟩, Datum.nr ⟨2026, 7, 11⟩, some (Datum.nr ⟨2027, 1, 10⟩)) ∧ (art4_37_dagen d none (some none)).2.2 = none ∧
    (art4_37_dagen d none (some (some (Datum.nr ⟨2030, 5, 1⟩)))).2.2 = some (Datum.nr ⟨2031, 5, 1⟩) ∧ (art4_37_dagen d none (some (some (Datum.nr ⟨2023, 5, 1⟩)))).2.2 = some (Datum.nr ⟨2027, 1, 10⟩) := by decide +kernel

/-- **De erfgenamen kunnen het kind sneller laten kiezen, maar niet meer tijd geven dan negen maanden**: "en uiterlijk negen maanden na het overlijden" (art. 4:37 lid 1). -/
theorem art4_37_gesteldeTermijn : let d := Datum.nr ⟨2026, 1, 10⟩
    (art4_37_dagen d (some (Datum.nr ⟨2026, 5, 1⟩)) none).1 = Datum.nr ⟨2026, 5, 1⟩ ∧ (art4_37_dagen d (some (Datum.nr ⟨2026, 12, 1⟩)) none).1 = Datum.nr ⟨2026, 10, 10⟩ := by decide +kernel

/-- Art. 4:37 lid 4: de waarde waaraan de sommen worden getoetst: de goederen min de schulden a tot en met e. -/
@[artikel "4:37" 4]
def Boedel.waardeVoorSommen (b : Boedel) : Nat := b.na [.vanErflater, .lijkbezorging, .vereffening, .executele, .belasting]

/-- Art. 4:37 lid 4: de sommen, zo nodig naar evenredigheid verminderd tot samen de helft. -/
@[artikel "4:37" 4]
def Boedel.sommenIneens (b : Boedel) (sommen : List Nat) : List Nat := verdeelGroep (b.waardeVoorSommen / 2) sommen

/-- **Kinderen die geld voor hun opvoeding vragen, krijgen samen nooit meer dan de helft van de nalatenschap.** -/
theorem art4_37_helft (b : Boedel) (s : List Nat) : (b.sommenIneens s).sum ≤ b.waardeVoorSommen / 2 := verdeelGroep_nietMeer _ _

theorem art4_37_voorbeeld : ({ goederen := 100000, schulden := [(.vanErflater, 20000), (.legitieme, 30000)] } : Boedel).sommenIneens [30000, 50000] = [15000, 25000] := by decide

/-- Art. 4:37 lid 5: wie de sommen betaalt: eerst het deel waarover niet bij testament is beschikt, dan de makingen. Daarvoor geldt art. 4:87 lid 2, tweede zin: ieder naar evenredigheid, en een making ter voldoening aan een natuurlijke verbintenis pas na de andere (`moreel`).
Wees het testament een andere volgorde aan, geef dan die groepen in `volgensTestament`. `giften`: die als legaat gelden en als allerlaatste worden ingekort (art. 4:126 lid 1). -/
@[artikel "4:37" 5, artikel "4:126" 1]
def art4_37_tenLaste (sommen onbeschikt : Nat) (gewoon moreel : List Nat) (giften : List Nat := []) (volgensTestament : Option (List (List Nat)) := none) : Nat × List (List Nat) :=
  (min sommen onbeschikt, verdeelOpbrengst (sommen - onbeschikt) (volgensTestament.getD [gewoon, moreel] ++ [giften]))

/-- **Een legaat betaalt pas mee als het niet-verdeelde deel op is**, en wat de erflater moreel verschuldigd was, betaalt als laatste mee. -/
theorem art4_37_eerstOnbeschikt : art4_37_tenLaste 100 150 [80, 80] [] = (100, [[0, 0], [], []]) ∧ art4_37_tenLaste 230 150 [80, 80] [] = (150, [[40, 40], [], []]) ∧ art4_37_tenLaste 80 0 [80] [80] = (0, [[80], [0], []]) ∧
    art4_37_tenLaste 100 0 [80] [80] = (0, [[80], [20], []]) ∧ art4_37_tenLaste 80 0 [] [80] [80] = (0, [[], [80], [0]]) ∧ art4_37_tenLaste 80 0 [80] [80] [] (some [[80, 80]]) = (0, [[40, 40], []]) := by decide

/-! ## Het bedrijf voortzetten (art. 4:38) -/

/-- Wat iemand uit het bedrijf van de erflater wil overnemen (art. 4:38 lid 1–3). -/
@[artikel "4:38" 1, artikel "4:38" 2, artikel "4:38" 3]
inductive Bedrijfsovername where
  /-- Lid 1: goederen; `uitBoedel`: van de nalatenschap of de ontbonden huwelijksgemeenschap; `dienstbaar`: zij dienden het beroep of bedrijf dat de erflater uitoefende; `voortgezet`: de verzoeker of zijn echtgenoot zet het voort. -/
  | goederen (uitBoedel dienstbaar voortgezet : Bool)
  /-- Lid 2 en 3: aandelen in de nv of bv uit die boedel. `erflaterBestuurderMetMeerderheid`: de erflater was bestuurder en had, alleen of met medebestuurders, de meerderheid; `wordtBestuurder`: de verzoeker of zijn echtgenoot was bij het overlijden al bestuurder of volgt de erflater op.
  De statuten gelden "voor zover": treffen zij een deel van de aandelen, beoordeel dat deel dan apart. -/
  | aandelen (uitBoedel erflaterBestuurderMetMeerderheid wordtBestuurder statutenVerzettenZich : Bool)
  deriving DecidableEq, Repr

/-- Wie het verzoek doet (art. 4:38 lid 1 en 5). -/
@[artikel "4:38" 1, artikel "4:38" 5]
inductive Bedrijfsopvolger where
  | kind | stiefkind
  /-- Lid 5: ook als hij al vruchtgebruik van de goederen heeft of kan krijgen. -/
  | echtgenoot
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:38: kan de kantonrechter overdracht tegen een redelijke prijs opleggen, aan de verzoeker of zijn echtgenoot? Hij kan er nadere regelingen bij treffen (`nadereRegelingBijBeschikking`). `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). -/
@[artikel "4:38" 1, artikel "4:38" 2, artikel "4:38" 3, artikel "4:38" 4, artikel "4:38" 5, artikel "4:40"]
def Bedrijfsovername.toewijsbaar (b : Bedrijfsovername) (wie : Bedrijfsopvolger) (zwaarwegendBelang rechthebbendeErnstigGeschaad : Bool) (begin' verzoek : Dag) : Bool :=
  wie != .ander && zwaarwegendBelang && !rechthebbendeErnstigGeschaad && decide (verzoek ≤ jarenLater begin' 1) && match b with
    | .goederen u d v => u && d && v
    | .aandelen u m w s => u && m && w && !s

/-- **De dochter die de bakkerij voortzet, kan de oven uit de erfenis van haar broers overnemen, maar moet dat binnen een jaar vragen.** Een oven die al van haar broer was, of vaders zeilboot, valt erbuiten. Staat er een blokkering in de statuten, dan krijgt zij de aandelen van een bv niet. -/
theorem art4_38_bakkerij : let d := Datum.nr ⟨2026, 1, 10⟩
    let oven : Bedrijfsovername := .goederen true true true
    oven.toewijsbaar .kind true false d (Datum.nr ⟨2027, 1, 10⟩) = true ∧ oven.toewijsbaar .kind true false d (Datum.nr ⟨2027, 1, 11⟩) = false ∧ oven.toewijsbaar .ander true false d d = false ∧ oven.toewijsbaar .echtgenoot true true d d = false ∧
    (Bedrijfsovername.goederen false true true).toewijsbaar .kind true false d d = false ∧ (Bedrijfsovername.goederen true false true).toewijsbaar .kind true false d d = false ∧
    (Bedrijfsovername.aandelen true true true true).toewijsbaar .kind true false d d = false ∧ (Bedrijfsovername.aandelen true true true false).toewijsbaar .kind true false d d = true := by decide +kernel

/-! ## Slot (art. 4:39–4:41) -/

/-- De wettelijke rechten van titel 3, met de afdeling waarin zij staan. -/
@[artikel "4:41"]
inductive WettelijkRecht where
  /-- Afdeling 1: art. 4:13–4:27. -/
  | wettelijkeVerdeling
  /-- Afdeling 2. -/
  | blijvenWonen | vruchtgebruik | somIneens | bedrijfsovername
  deriving DecidableEq, Repr

/-- Art. 4:41 en 4:13 lid 1: kan de erflater bij testament van het recht afwijken, door het weg te nemen of te beperken? In afdeling 2 niet. -/
@[artikel "4:41"]
def WettelijkRecht.uitTeSluiten : WettelijkRecht → Bool
  | .wettelijkeVerdeling => true
  | _ => false

/-- Art. 4:39: heeft de rechthebbende die geen erfgenaam is, "dezelfde bevoegdheden als in artikel 78" een legitimaris heeft: inzage, inlichtingen en een beëdigde boedelbeschrijving? Wie alleen mag blijven wonen (art. 4:28) wordt niet genoemd. -/
@[artikel "4:39"]
def WettelijkRecht.inzageAlsLegitimaris (r : WettelijkRecht) (isErfgenaam : Bool) : Bool := !isErfgenaam && match r with
  | .vruchtgebruik | .somIneens | .bedrijfsovername => true
  | .wettelijkeVerdeling | .blijvenWonen => false

/-- **Elk recht met inzage is ook dwingend**: de erflater kan er niet van afwijken. Het blijven wonen is wel dwingend, maar geeft geen recht op stukken. -/
theorem art4_41_dwingend (r : WettelijkRecht) (h : r.inzageAlsLegitimaris false = true) : r.uitTeSluiten = false ∧ WettelijkRecht.wettelijkeVerdeling.uitTeSluiten = true ∧
    WettelijkRecht.blijvenWonen.uitTeSluiten = false ∧ WettelijkRecht.blijvenWonen.inzageAlsLegitimaris false = false := by cases r <;> revert h <;> decide

/-- Ook als de weduwe maar € 1 te veel vruchtgebruik heeft, kan het voor dat deel eindigen. -/
theorem art4_33_eenEuro : Vruchtgebruikmaatregel.beeindigenZonderBehoefte.mogelijk ⟨false, false, { nodig := 100 }, 101⟩ .hoofdgerechtigde = true := by decide

end Wetgeving.BurgerlijkWetboek
