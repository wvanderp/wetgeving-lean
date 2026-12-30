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

/-- Van wie de woning was (art. 4:28 lid 1). -/
@[artikel "4:28" 1]
inductive Woningtitel where
  /-- Van de nalatenschap of de ontbonden gemeenschap. -/
  | nalatenschapOfGemeenschap
  /-- De erflater had haar anders dan door huur in gebruik, bijvoorbeeld in bruikleen. -/
  | anderGebruik
  /-- Voor huur geldt Boek 7. -/
  | huur
  deriving DecidableEq, Repr

/-- Art. 4:28: tot en met welke dag mag hij onder dezelfde voorwaarden in de woning blijven en de inboedel gebruiken? Een huisgenoot kan het alleen bij goederen van de nalatenschap of gemeenschap (lid 2). `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). -/
@[artikel "4:28" 1, artikel "4:28" 2, artikel "4:40"]
def Achterblijver.blijvenTot (a : Achterblijver) (t : Woningtitel) (begin' : Dag) : Option Dag := match a, t with
  | .echtgenoot, .nalatenschapOfGemeenschap | .echtgenoot, .anderGebruik | .huisgenoot, .nalatenschapOfGemeenschap => some (maandenLater begin' 6)
  | _, _ => none

/-- **Ook een samenwonende vriendin zonder testament mag nog zes maanden in het huis blijven.** Was het huis geleend, dan kan alleen de echtgenoot dat. -/
theorem art4_28_vriendin : Achterblijver.huisgenoot.blijvenTot .nalatenschapOfGemeenschap (Datum.nr ⟨2026, 8, 31⟩) = some (Datum.nr ⟨2027, 2, 28⟩) ∧
    (∀ d, Achterblijver.huisgenoot.blijvenTot .anderGebruik d = none ∧ (Achterblijver.echtgenoot.blijvenTot .anderGebruik d).isSome = true) ∧ ∀ d t, Achterblijver.ander.blijvenTot t d = none := by
  refine ⟨by decide +kernel, fun d => ⟨rfl, rfl⟩, fun d t => by cases t <;> rfl⟩

/-! ## Vruchtgebruik van woning en inboedel (art. 4:29) -/

/-- De woning bij het overlijden (art. 4:29 lid 1). -/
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
  | .legitieme | .legaat | .giftAlsLegaat => false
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

/-- **Wie een legaat weigert om vruchtgebruik te kunnen eisen, schiet er niets mee op**: ook wat hij had kunnen krijgen gaat eraf. -/
theorem art4_30_weigeren (n k : Nat) (h : n ≤ k) : ({ nodig := n, hadKunnenErven := k } : Verzorgingsbehoefte).aanspraak = 0 ∧ ({ nodig := 500, eigenMiddelen := 100, hadKunnenUitVerzekering := 150 } : Verzorgingsbehoefte).aanspraak = 250 := by
  refine ⟨?_, by decide⟩
  simp only [Verzorgingsbehoefte.aanspraak]; omega

/-- Een goed waarop het vruchtgebruik kan rusten (art. 4:30 lid 2–5). -/
@[artikel "4:30" 2, artikel "4:30" 3, artikel "4:30" 4, artikel "4:30" 5, artikel "4:128"]
inductive Verzorgingsgoed where
  /-- Een goed van de erfgenamen, of wat ervoor in de plaats kwam. -/
  | nalatenschap
  /-- De geldvordering van een kind (art. 4:13 lid 3); `gevallenUitgebreid`: het testament noemt meer gevallen van opeisbaarheid. -/
  | geldvorderingKind (gevallenUitgebreid : Bool)
  /-- Vermaakt bij legaat of last, of door een handeling van art. 4:126. `natuurlijkeVerbintenis`: ter voldoening aan een morele plicht. -/
  | vermaakt (natuurlijkeVerbintenis : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:30 lid 2 en 5: de volgorde, 0 eerst; `none`: hierop kan het vruchtgebruik niet rusten. De erflater kan zelf goederen eerder of later aanwijzen (lid 4). -/
@[artikel "4:30" 2, artikel "4:30" 4, artikel "4:30" 5]
def Verzorgingsgoed.beurt (aangewezen : Option Nat := none) : Verzorgingsgoed → Option Nat
  | .geldvorderingKind false => none
  | .geldvorderingKind true | .nalatenschap => some (aangewezen.getD 0)
  | .vermaakt n => some (aangewezen.getD (if n then 2 else 1))

/-- **Eerst de spullen van de erfgenamen, dan de legaten, als laatste wat de erflater moreel verschuldigd was**, tenzij hij het zelf anders regelde. -/
theorem art4_30_volgorde : Verzorgingsgoed.nalatenschap.beurt = some 0 ∧ (Verzorgingsgoed.vermaakt false).beurt = some 1 ∧ (Verzorgingsgoed.vermaakt true).beurt = some 2 ∧
    (Verzorgingsgoed.vermaakt true).beurt (some 0) = some 0 ∧ (Verzorgingsgoed.geldvorderingKind false).beurt = none := by decide

/-- Art. 4:30 lid 2: bestaat het vruchtgebruik op een geldvordering van een kind nog? Het eindigt bij faillissement en rust tijdens de schuldsanering; daarna herleeft het op wat nog openstaat. -/
@[artikel "4:30" 2]
def art4_30_vruchtgebruikOpVordering (l : Langstlevende) (op : Dag) : Bool := !l.failliet.any (· ≤ op) && !l.inSanering op

/-- **Opeisbaarheid door insolventie en dit vruchtgebruik sluiten elkaar uit**: gaat de langstlevende failliet of de sanering in, dan krijgt het kind zijn geld zonder vruchtgebruik. -/
theorem art4_30_insolventie (l : Langstlevende) (op : Dag) (h : art4_30_vruchtgebruikOpVordering l op = true) (hl : l.overleden = none) (ht : l.gevalUitTestament = none) : l.vorderingOpeisbaar op = false := by
  simp only [art4_30_vruchtgebruikOpVordering, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [Langstlevende.vorderingOpeisbaar, h.1, h.2, hl, ht]

/-- Art. 4:30 lid 6: worden zij het niet eens over de goederen, dan wijst de kantonrechter ze op verzoek aan of laat hij ze aanwijzen; hetzelfde als bij art. 4:25 lid 4. -/
@[artikel "4:30" 6]
def art4_30_aanwijzing (overeenstemming kantonrechter : Option String) : Option String := art4_25_toewijzing overeenstemming kantonrechter

/-- De rechter komt pas aan bod als zij het niet eens zijn. -/
theorem art4_30_eensGaatVoor (a : String) (k : Option String) : art4_30_aanwijzing (some a) k = some a ∧ art4_30_aanwijzing none k = k := ⟨rfl, by cases k <;> rfl⟩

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

/-- **Verkoopt de verzorgde weduwe een goed, dan is de opbrengst niet van haar**, anders dan bij de wettelijke verdeling: art. 4:23 lid 3 geldt hier niet. -/
theorem art4_31_opbrengst : art4_31_regime 3 = false ∧ art4_31_regime 5 = true ∧ Ontvangst.inDePlaats.vanVruchtgebruiker = false := by decide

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

/-- Wat de kantonrechter weegt. -/
@[artikel "4:33" 1, artikel "4:33" 2]
structure Vruchtgebruikgeschil where
  zwaarwegendBelangHoofdgerechtigde : Bool := false
  echtgenootErnstigGeschaad : Bool := false
  /-- De behoefte, met leeftijd, huishouding, eigen middelen en een passend niveau (lid 5). -/
  behoefte : Verzorgingsbehoefte
  deriving DecidableEq, Repr

/-- Art. 4:33 lid 1, 2 en 5: is de maatregel mogelijk? -/
@[artikel "4:33" 1, artikel "4:33" 2, artikel "4:33" 5]
def Vruchtgebruikmaatregel.mogelijk (g : Vruchtgebruikgeschil) : Vruchtgebruikmaatregel → Bool
  | .medewerkingOpheffen | .beeindigenZonderBehoefte => decide (g.behoefte.aanspraak = 0)
  | _ => g.zwaarwegendBelangHoofdgerechtigde && !g.echtgenootErnstigGeschaad

/-- **Een rijke weduwnaar kan het vruchtgebruik kwijtraken zonder dat de kinderen een zwaarwegend belang hebben**; heeft hij het nodig, dan alleen als het hem niet ernstig schaadt. -/
theorem art4_33_rijk (z e : Bool) : Vruchtgebruikmaatregel.beeindigenZonderBehoefte.mogelijk { behoefte := { nodig := 300, eigenMiddelen := 900 } } = true ∧
    Vruchtgebruikmaatregel.beeindigenZonderBehoefte.mogelijk ⟨z, e, { nodig := 300 }⟩ = false ∧ Vruchtgebruikmaatregel.beeindigenOmBelang.mogelijk ⟨z, true, { nodig := 300 }⟩ = false := by
  refine ⟨by decide, by cases z <;> cases e <;> decide, by simp [Vruchtgebruikmaatregel.mogelijk]⟩

/-- Art. 4:33 lid 3 en 4: het gebrek aan behoefte als verweer. Een verzoek vraagt oproeping van de andere rechthebbenden; als verweer tegen een vordering kan het altijd, ook als het verzoek zelf al te laat zou zijn. -/
@[artikel "4:33" 3, artikel "4:33" 4]
def art4_33_kanBeroepDoen (alsVerweer anderenOpgeroepen : Bool) (g : Vruchtgebruikgeschil) : Bool := (alsVerweer || anderenOpgeroepen) && Vruchtgebruikmaatregel.medewerkingOpheffen.mogelijk g

/-- Als verweer slaagt het beroep onder precies dezelfde voorwaarde als het verzoek van lid 2 onder a. -/
theorem art4_33_verweer (o : Bool) (g : Vruchtgebruikgeschil) : art4_33_kanBeroepDoen true o g = Vruchtgebruikmaatregel.medewerkingOpheffen.mogelijk g ∧ art4_33_kanBeroepDoen false false g = false := ⟨rfl, rfl⟩

/-! ## Een som ineens (art. 4:35–4:37) -/

/-- Een kind dat geld voor opvoeding of studie vraagt (art. 4:35). -/
@[artikel "4:35" 1, artikel "4:35" 2, artikel "4:35" 3]
structure Kindersom where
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
def Kindersom.som (k : Kindersom) : Nat := (k.totAchttien - k.totAchttienGedekt) + (k.totEenentwintig - k.daarnaGedekt) - k.hadKunnenKrijgen

/-- **Een niet-erkend kind erft niets, maar kan wel geld voor zijn opvoeding vragen** (art. 1:394 en 4:10 lid 3). Leeft de andere ouder die betaalt nog en erft die mee, dan blijft alleen de studietijd over. -/
theorem art4_35_nietErkend : ({ band := .kind, familierechtelijk := false } : Erfkandidaat).komtInAanmerking = false ∧ ({ totAchttien := 20000, totEenentwintig := 15000 } : Kindersom).som = 35000 ∧
    ({ totAchttien := 20000, totEenentwintig := 15000, totAchttienGedekt := 20000 } : Kindersom).som = 15000 := by decide

/-- Art. 4:35 lid 2, tweede zin: moet de echtgenoot van de erflater de kosten van deze leeftijd al dragen op grond van art. 1:395a? `o`: zijn band met het kind. -/
@[artikel "4:35" 2]
def art4_35_studieGedekt (o : Onderhoudsband) (leeftijd : Nat) : Bool := decide (18 ≤ leeftijd) && decide (leeftijd < 21) && o.plichtig leeftijd false

/-- **De eigen moeder moet de studie betalen en dan is er geen som; een stiefmoeder hoeft het na vaders dood niet meer**, want haar plicht geldt alleen tijdens het huwelijk (art. 1:395a lid 2). De som ineens vult dat gat. -/
theorem art4_35_stiefmoeder (l : Nat) (g : Bool) : art4_35_studieGedekt .ouder 19 = true ∧ art4_35_studieGedekt (.stiefouder false g) l = false ∧ art4_35_studieGedekt .ouder 21 = false := by
  refine ⟨by decide, by simp [art4_35_studieGedekt, Onderhoudsband.plichtig], by decide⟩

/-- Wie voor te weinig loon meewerkte (art. 4:36 lid 1). -/
@[artikel "4:36" 1]
inductive Meewerker where
  | kind | stiefkind | pleegkind | behuwdkind | kleinkind
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:36: de vergoeding voor arbeid tijdens de meerderjarigheid in huishouding, beroep of bedrijf: wat billijk is, min wat hij als beloning kreeg of kon krijgen. -/
@[artikel "4:36" 1, artikel "4:36" 2]
def Meewerker.som (m : Meewerker) (tijdensMeerderjarigheid : Bool) (billijk alsBeloningGekregen : Nat) : Nat := if m == .ander || !tijdensMeerderjarigheid then 0 else billijk - alsBeloningGekregen

/-- **De schoondochter die jaren op de boerderij werkte, kan een vergoeding vragen; een broer van de boer niet.** Werk als kind telt niet, en een legaat als beloning gaat eraf. -/
theorem art4_36_schoondochter : Meewerker.behuwdkind.som true 50000 20000 = 30000 ∧ Meewerker.ander.som true 50000 0 = 0 ∧ Meewerker.kind.som false 50000 0 = 0 := by decide

/-- Art. 4:37 lid 1, 2 en 3: de dagen bij een som ineens: uiterlijk verklaren (negen maanden, of eerder bij een gestelde termijn), opeisbaar zodra zes maanden zijn verstreken, en verjaard na een jaar. `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). `echtgenootOverleden`: bij art. 4:36 en een achtergebleven echtgenoot loopt de verjaring tot een jaar na diens overlijden; `some none` zolang die leeft. -/
@[artikel "4:37" 1, artikel "4:37" 2, artikel "4:37" 3, artikel "4:40"]
def art4_37_dagen (begin' : Dag) (gesteld : Option Dag) (echtgenootOverleden : Option (Option Dag)) : Dag × Dag × Option Dag :=
  (gesteld.elim (maandenLater begin' 9) (min (maandenLater begin' 9)), maandenLater begin' 6 + 1,
    match echtgenootOverleden with
    | none => some (jarenLater begin' 1)
    | some e => e.map (jarenLater · 1))

/-- **Tussen opeisbaar worden en verjaren zit voor een kind maar een half jaar.** Voor wie meewerkte wacht de verjaring op het overlijden van de weduwe. -/
theorem art4_37_halfJaar : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_37_dagen d none none = (Datum.nr ⟨2026, 10, 10⟩, Datum.nr ⟨2026, 7, 11⟩, some (Datum.nr ⟨2027, 1, 10⟩)) ∧ (art4_37_dagen d none (some none)).2.2 = none := by decide +kernel

/-- Art. 4:37 lid 4: de waarde waaraan de sommen worden getoetst: de goederen min de schulden a tot en met e. -/
@[artikel "4:37" 4]
def Boedel.waardeVoorSommen (b : Boedel) : Nat := b.na [.vanErflater, .lijkbezorging, .vereffening, .executele, .belasting]

/-- Art. 4:37 lid 4: de sommen, zo nodig naar evenredigheid verminderd tot samen de helft. -/
@[artikel "4:37" 4]
def Boedel.sommenIneens (b : Boedel) (sommen : List Nat) : List Nat := verdeelGroep (b.waardeVoorSommen / 2) sommen

/-- **Kinderen die geld voor hun opvoeding vragen, krijgen samen nooit meer dan de helft van de nalatenschap.** -/
theorem art4_37_helft (b : Boedel) (s : List Nat) : (b.sommenIneens s).sum ≤ b.waardeVoorSommen / 2 := verdeelGroep_nietMeer _ _

theorem art4_37_voorbeeld : ({ goederen := 100000, schulden := [(.vanErflater, 20000), (.legitieme, 30000)] } : Boedel).sommenIneens [30000, 50000] = [15000, 25000] := by decide

/-- Art. 4:37 lid 5: wie de sommen betaalt: eerst het deel waarover niet bij testament is beschikt, dan de makingen, ieder naar evenredigheid (art. 4:87 lid 2). Het tweede bedrag is voor de makingen samen. -/
@[artikel "4:37" 5]
def art4_37_tenLaste (sommen onbeschikt : Nat) (makingen : List Nat) : Nat × List Nat := (min sommen onbeschikt, verdeelGroep (sommen - onbeschikt) makingen)

/-- **Een legaat betaalt pas mee als het niet-verdeelde deel op is.** -/
theorem art4_37_eerstOnbeschikt : art4_37_tenLaste 100 150 [80, 80] = (100, [0, 0]) ∧ art4_37_tenLaste 230 150 [80, 80] = (150, [40, 40]) := by decide

/-! ## Het bedrijf voortzetten (art. 4:38) -/

/-- Wat iemand uit het bedrijf van de erflater wil overnemen (art. 4:38 lid 1–3). -/
@[artikel "4:38" 1, artikel "4:38" 2, artikel "4:38" 3]
inductive Bedrijfsovername where
  /-- Lid 1: goederen die dienden voor het beroep of bedrijf; `voortgezet`: hij of zijn echtgenoot zet het voort. -/
  | goederen (voortgezet : Bool)
  /-- Lid 2 en 3: aandelen in de nv of bv. `erflaterBestuurderMetMeerderheid`: de erflater was bestuurder en had, alleen of met medebestuurders, de meerderheid; `wordtBestuurder`: hij of zijn echtgenoot was of wordt bestuurder. -/
  | aandelen (erflaterBestuurderMetMeerderheid wordtBestuurder statutenVerzettenZich : Bool)
  deriving DecidableEq, Repr

/-- Wie het verzoek doet (art. 4:38 lid 1 en 5). -/
@[artikel "4:38" 1, artikel "4:38" 5]
inductive Bedrijfsopvolger where
  | kind | stiefkind
  /-- Lid 5: ook als hij al vruchtgebruik van de goederen heeft of kan krijgen. -/
  | echtgenoot
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:38: kan de kantonrechter overdracht tegen een redelijke prijs opleggen? `begin'`: het overlijden, of bij een vermiste de beschikking (art. 4:40). -/
@[artikel "4:38" 1, artikel "4:38" 2, artikel "4:38" 3, artikel "4:38" 4, artikel "4:38" 5, artikel "4:40"]
def Bedrijfsovername.toewijsbaar (b : Bedrijfsovername) (wie : Bedrijfsopvolger) (zwaarwegendBelang rechthebbendeErnstigGeschaad : Bool) (begin' verzoek : Dag) : Bool :=
  wie != .ander && zwaarwegendBelang && !rechthebbendeErnstigGeschaad && decide (verzoek ≤ jarenLater begin' 1) && match b with
    | .goederen v => v
    | .aandelen m w s => m && w && !s

/-- **De dochter die de bakkerij voortzet, kan de oven van haar broers overnemen, maar moet dat binnen een jaar vragen.** Staat er een blokkering in de statuten, dan krijgt zij de aandelen van een bv niet. -/
theorem art4_38_bakkerij : let d := Datum.nr ⟨2026, 1, 10⟩
    (Bedrijfsovername.goederen true).toewijsbaar .kind true false d (Datum.nr ⟨2027, 1, 10⟩) = true ∧ (Bedrijfsovername.goederen true).toewijsbaar .kind true false d (Datum.nr ⟨2027, 1, 11⟩) = false ∧
    (Bedrijfsovername.aandelen true true true).toewijsbaar .kind true false d d = false ∧ (Bedrijfsovername.goederen true).toewijsbaar .ander true false d d = false := by decide +kernel

/-! ## Slot (art. 4:39–4:41) -/

/-- De wettelijke rechten van titel 3, met de afdeling waarin zij staan. -/
@[artikel "4:41"]
inductive WettelijkRecht where
  /-- Afdeling 1: art. 4:13–4:27. -/
  | wettelijkeVerdeling
  /-- Afdeling 2. -/
  | blijvenWonen | vruchtgebruik | somIneens | bedrijfsovername
  deriving DecidableEq, Repr

/-- Art. 4:41 en 4:13 lid 1: kan de erflater het recht bij testament wegnemen? In afdeling 2 niet. -/
@[artikel "4:41"]
def WettelijkRecht.uitTeSluiten : WettelijkRecht → Bool
  | .wettelijkeVerdeling => true
  | _ => false

/-- Art. 4:39: heeft de rechthebbende die geen erfgenaam is, recht op inzage en inlichtingen zoals een legitimaris (art. 4:78)? Wie alleen mag blijven wonen (art. 4:28) wordt niet genoemd. -/
@[artikel "4:39"]
def WettelijkRecht.inzageAlsLegitimaris (r : WettelijkRecht) (isErfgenaam : Bool) : Bool := !isErfgenaam && match r with
  | .vruchtgebruik | .somIneens | .bedrijfsovername => true
  | .wettelijkeVerdeling | .blijvenWonen => false

/-- **Wat een testament niet kan afnemen, is wel zonder de erfgenamen te controleren**: elk recht met inzage is ook dwingend. Alleen het blijven wonen is dwingend zonder recht op stukken. -/
theorem art4_41_dwingend (r : WettelijkRecht) (h : r.inzageAlsLegitimaris false = true) : r.uitTeSluiten = false ∧ WettelijkRecht.wettelijkeVerdeling.uitTeSluiten = true ∧
    WettelijkRecht.blijvenWonen.uitTeSluiten = false ∧ WettelijkRecht.blijvenWonen.inzageAlsLegitimaris false = false := by cases r <;> revert h <;> decide

end Wetgeving.BurgerlijkWetboek
