import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.BouwenEnToegang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Erfpacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Verhuurobject

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 3: de verplichtingen van de huurder (art. 7:212–7:225 en 7:244)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De huur is een gewone verbintenis: te laat betalen is een `Tekortkoming` van Boek 6. "Goed huurder", "redelijke bezwaren" en "onverwijld" zijn open normen en dus invoer. Bedragen in centen.
Wat partijen anders mogen afspreken, staat in `HuurAfwijken.lean`; de gebreken in `HuurGebreken.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-- De laatste dag van een termijn uit titel 4 die na dag `d` begint. Een termijn van hoogstens drie maanden die op een zaterdag, zondag of feestdag afloopt, loopt door tot de eerstvolgende gewone dag (Algemene termijnenwet, art. 1 en 4). -/
@[artikel "7:215" 2, artikel "7:220" 3, artikel "7:230a" 1]
def huurtermijnEinde (d : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) : Dag := (AlgemeneTermijnenwet.einddag d duur).getD d

/-! ## Betalen en gebruiken (art. 7:212–7:214) -/

/-- Art. 7:212: een huurtermijn die uiterlijk op `dag` betaald moet zijn. Geldgebrek is geen overmacht; daarom toerekenbaar naar verkeersopvatting (art. 6:75). -/
@[artikel "7:212"]
def huurtermijn (dag : Dag) (betaald : Option Dag := none) : Tekortkoming :=
  { opeisbaar := dag, nagekomen := betaald, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn dag] }

/-- **Wie de huur een dag te laat betaalt, is meteen in verzuim**, zonder aanmaning. Op de betaaldag zelf nog niet. -/
theorem art7_212_verzuim (d : Dag) : (huurtermijn d).inVerzuim d = false ∧ (huurtermijn d).inVerzuim (d + 1) = true ∧ (huurtermijn d (some d)).inVerzuim (d + 1) = false := by
  simp [huurtermijn, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.isOnmogelijk, Tekortkoming.openstaand, Tekortkoming.begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar, Nat.not_succ_le_self]

/-- Hoe een huurder zich gedraagt (art. 7:212–7:214). -/
@[artikel "7:212", artikel "7:213", artikel "7:214"]
structure Huurdersgedrag where
  termijnen : List Tekortkoming := []
  /-- Valt dit gebruik onder wat is afgesproken? `none`: over het gebruik is niets afgesproken. -/
  volgensAfspraak : Option Bool := none
  /-- Is de zaak naar haar aard hiervoor bestemd? -/
  volgensAard : Bool := true
  /-- Art. 7:213: hij gedraagt zich bij het gebruik als een goed huurder. -/
  goedHuurder : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:214: mag de huurder de zaak zo gebruiken? De afspraak gaat voor de aard van de zaak. -/
@[artikel "7:214"]
def Huurdersgedrag.gebruikToegestaan (h : Huurdersgedrag) : Bool := h.volgensAfspraak.getD h.volgensAard

/-- Komt de huurder op dag `d` zijn verplichtingen niet na? -/
@[artikel "7:212", artikel "7:213", artikel "7:214"]
def Huurdersgedrag.tekort (h : Huurdersgedrag) (d : Dag) : Bool := h.termijnen.any (·.inVerzuim d) || !h.gebruikToegestaan || !h.goedHuurder

/-- **Een woning is geen kantoor, tenzij dat is afgesproken; en een pakhuis dat als woning is verhuurd, mag worden bewoond.** Netjes betalen en netjes wonen helpt niet als het gebruik zelf niet mag. -/
theorem art7_214_gebruik (d : Dag) (g : Bool) : ({ volgensAard := false } : Huurdersgedrag).tekort d = true ∧ ({ volgensAard := false, volgensAfspraak := some true } : Huurdersgedrag).tekort d = false ∧
    ({ volgensAfspraak := some false, goedHuurder := g } : Huurdersgedrag).tekort d = true ∧ ({ goedHuurder := false } : Huurdersgedrag).tekort d = true := by
  simp [Huurdersgedrag.tekort, Huurdersgedrag.gebruikToegestaan]

/-- **Eén gemiste huurbetaling is al een tekortkoming.** -/
theorem art7_212_eenTermijn (d : Dag) : ({ termijnen := [huurtermijn d] } : Huurdersgedrag).tekort (d + 1) = true ∧ ({ termijnen := [huurtermijn d] } : Huurdersgedrag).tekort d = false := by
  simp [Huurdersgedrag.tekort, Huurdersgedrag.gebruikToegestaan, (art7_212_verzuim d).1, (art7_212_verzuim d).2.1]

/-! ## Veranderingen (art. 7:215 en 7:216) -/

/-- Een verandering of toevoeging die de huurder wil aanbrengen of aanbracht (art. 7:215 en 7:216). -/
@[artikel "7:215" 1, artikel "7:215" 2, artikel "7:215" 4]
structure Huurverandering where
  /-- Bij het einde van de huur "zonder noemenswaardige kosten" ongedaan te maken. -/
  makkelijkOngedaan : Bool := false
  woonruimte : Bool := true
  /-- De toestemming van de verhuurder; `none`: niet gegeven. -/
  toestemming : Option Verklaringsvorm := none
  /-- Lid 3: de rechter heeft de huurder gemachtigd. -/
  machtiging : Bool := false
  /-- Lid 5: aan de voorwaarden die de rechter aan de machtiging verbond, is voldaan. -/
  voorwaardenVervuld : Bool := true
  schaadtVerhuurbaarheid : Bool := false
  waardedaling : Bool := false
  noodzakelijkVoorDoelmatigGebruik : Bool := false
  verhoogtWoongenot : Bool := false
  zwaarwichtigBezwaarVerhuurder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:215 lid 2: moet de verhuurder toestemming geven? Alleen bij woonruimte. De tekst verbindt de twee eisen met "dan wel": één ervan is genoeg. -/
@[artikel "7:215" 2]
def Huurverandering.toestemmingVerplicht (v : Huurverandering) : Bool := v.woonruimte && (!v.schaadtVerhuurbaarheid || !v.waardedaling)

/-- Art. 7:215 lid 2: de laatste dag waarop de verhuurder die toestemming moet geven, acht weken na het verzoek. -/
@[artikel "7:215" 2]
def toestemmingUiterlijk (gevraagd : Dag) : Dag := huurtermijnEinde gevraagd (.weken 8)

/-- Art. 7:215 lid 3 en 4: machtigt de rechter de huurder? Altijd als de verhuurder had moeten toestemmen, en anders als de verandering nodig is of het woongenot verhoogt en er geen zwaarwichtig bezwaar is. -/
@[artikel "7:215" 3, artikel "7:215" 4]
def Huurverandering.rechterMachtigt (v : Huurverandering) : Bool :=
  v.toestemmingVerplicht || ((v.noodzakelijkVoorDoelmatigGebruik || v.verhoogtWoongenot) && !v.zwaarwichtigBezwaarVerhuurder)

/-- Art. 7:215 lid 1, 3 en 5: is de verandering geoorloofd? Toestemming moet schriftelijk zijn, en een machtiging onder voorwaarden helpt alleen als die zijn vervuld. -/
@[artikel "7:215" 1, artikel "7:215" 3, artikel "7:215" 5]
def Huurverandering.geoorloofd (v : Huurverandering) : Bool := v.makkelijkOngedaan || v.toestemming.any (·.voldoet true) || (v.machtiging && v.voorwaardenVervuld)

/-- **"Doe maar" aan de telefoon is geen toestemming voor een nieuwe keuken.** Een likje verf of een ophangrek mag altijd. -/
theorem art7_215_keuken : ({ toestemming := some .mondeling } : Huurverandering).geoorloofd = false ∧ ({ toestemming := some .schriftelijk } : Huurverandering).geoorloofd = true ∧
    ({ makkelijkOngedaan := true } : Huurverandering).geoorloofd = true ∧ ({ machtiging := true } : Huurverandering).geoorloofd = true := by decide

/-- **De huurder van een woning krijgt zijn verandering ook als zij de waarde drukt, zolang het huis maar verhuurbaar blijft.** Alleen als beide tegenzitten, telt het bezwaar van de verhuurder. Dat volgt uit "dan wel"; wie "en" leest, weigert hier vaker. -/
theorem art7_215_danWel (v : Huurverandering) (hw : v.woonruimte = true) : (v.schaadtVerhuurbaarheid = false → v.rechterMachtigt = true) ∧ (v.waardedaling = false → v.rechterMachtigt = true) ∧
    (v.schaadtVerhuurbaarheid = true → v.waardedaling = true → v.zwaarwichtigBezwaarVerhuurder = true → v.rechterMachtigt = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [Huurverandering.rechterMachtigt, Huurverandering.toestemmingVerplicht]

/-- **Een winkelier moet een reden hebben, een bewoner niet.** Een onschuldige verandering zonder nut staat de rechter alleen bij woonruimte toe. -/
theorem art7_215_winkelier : ({ woonruimte := false } : Huurverandering).rechterMachtigt = false ∧ ({} : Huurverandering).rechterMachtigt = true ∧
    ({ woonruimte := false, noodzakelijkVoorDoelmatigGebruik := true } : Huurverandering).rechterMachtigt = true ∧ ({ woonruimte := false, verhoogtWoongenot := true, zwaarwichtigBezwaarVerhuurder := true } : Huurverandering).rechterMachtigt = false := by decide

/-- **Gevraagd op 2 maart 2026: antwoord uiterlijk op 28 april**, want acht weken later is het Koningsdag. Een dag eerder of later vragen geeft dezelfde dag. -/
theorem art7_215_achtWeken : toestemmingUiterlijk (Datum.nr ⟨2026, 3, 2⟩) = Datum.nr ⟨2026, 4, 28⟩ ∧ toestemmingUiterlijk (Datum.nr ⟨2026, 3, 1⟩) = Datum.nr ⟨2026, 4, 28⟩ ∧ toestemmingUiterlijk (Datum.nr ⟨2026, 3, 3⟩) = Datum.nr ⟨2026, 4, 28⟩ := by decide +kernel

/-- Art. 7:215 lid 3: wie de verhuurder in het geding moet laten roepen. `verhuurder`: het recht dat hij zelf op de zaak heeft. De hypotheekhouder altijd als er hypotheek rust; naar de letter kan "deze verplichting" ook alleen het geval van de zin ervoor
bedoelen, dat de verhuurder zelf geen eigenaar, vruchtgebruiker of erfpachter is. -/
@[artikel "7:215" 3]
def art7_215_oproepen (verhuurder : Recht) (rechtenOpZaak : List Recht) : List Recht :=
  rechtenOpZaak.filter fun r => r == .hypotheek || (!zakelijkGenot verhuurder && zakelijkGenot r)
where
  /-- Eigenaar, vruchtgebruiker of erfpachter. -/
  zakelijkGenot (r : Recht) : Bool := r == .eigendom || r == .vruchtgebruik || r == .erfpacht

/-- **Wie van een huurder huurt, moet ook langs de eigenaar.** Is de verhuurder zelf eigenaar, dan hoeft alleen zijn bank erbij te komen. -/
theorem art7_215_onderverhuurder : art7_215_oproepen .huur [.eigendom, .hypotheek, .huur] = [.eigendom, .hypotheek] ∧ art7_215_oproepen .eigendom [.eigendom, .hypotheek] = [.hypotheek] ∧
    art7_215_oproepen .erfpacht [.eigendom, .erfpacht] = [] := by decide

/-- Wat de rechter bij de machtiging bepaalt (art. 7:215 lid 5). Voorwaarden staan bij `Huurverandering.voorwaardenVervuld`; een andere last dan ongedaan maken verandert niets aan wat hier wordt berekend. -/
@[artikel "7:215" 5]
structure Machtigingsvoorwaarden where
  /-- Een last om de verandering vóór de ontruiming ongedaan te maken (art. 7:216 lid 2). -/
  ongedaanmaken : Bool := false
  /-- De verhuurder vordert een hogere huur. -/
  verhogingGevorderd : Option Nat := none
  /-- De veranderingen geven daartoe aanleiding. -/
  aanleiding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:215 lid 5: de huurprijs na de machtiging. Zonder vordering van de verhuurder verandert er niets. -/
@[artikel "7:215" 5]
def Machtigingsvoorwaarden.huurprijs (m : Machtigingsvoorwaarden) (oud : Nat) : Nat := oud + (if m.aanleiding then m.verhogingGevorderd.getD 0 else 0)

/-- Art. 7:216 lid 1: mag de huurder weghalen wat hij aanbracht? Tot de ontruiming, en met herstel van een toestand die redelijkerwijs met de oorspronkelijke overeenkomt. -/
@[artikel "7:216" 1]
def art7_216_magWegnemen (zelfAangebracht ontruimd toestandHersteld : Bool) : Bool := zelfAangebracht && !ontruimd && toestandHersteld

/-- Art. 7:216 lid 2: moet de huurder de verandering ongedaan maken? Een geoorloofde niet, behalve als de rechter dat bij zijn machtiging oplegde. -/
@[artikel "7:216" 2]
def Huurverandering.moetOngedaan (v : Huurverandering) (m : Machtigingsvoorwaarden := {}) : Bool := !v.geoorloofd || (v.machtiging && m.ongedaanmaken)

/-- Art. 7:216 lid 3: de vergoeding voor een geoorloofde verandering die blijft zitten, volgens art. 6:212. -/
@[artikel "7:216" 3]
def Huurverandering.vergoeding (v : Huurverandering) (blijft : Bool) (kosten verrijking : Nat) (redelijk : Option Nat := none) : Nat := if v.geoorloofd && blijft then art6_212_vergoeding kosten verrijking redelijk else 0

/-- **Zelf een badkamer bouwen loont alleen met een brief van de verhuurder.** Dan mag zij blijven en betaalt hij wat zij hem oplevert, nooit meer dan zij kostte. Zonder brief moet zij eruit en krijgt de huurder niets. -/
theorem art7_216_badkamer (k v : Nat) (r : Option Nat) : let met : Huurverandering := { toestemming := some .schriftelijk }
    met.moetOngedaan = false ∧ met.vergoeding true k v = min k v ∧ met.vergoeding false k v = 0 ∧ ({} : Huurverandering).moetOngedaan = true ∧ ({} : Huurverandering).vergoeding true k v r = 0 := by
  simp [Huurverandering.moetOngedaan, Huurverandering.vergoeding, Huurverandering.geoorloofd, Verklaringsvorm.voldoet, art6_212_vergoeding]

/-- **De rechter kan de huurder machtigen en hem toch laten opruimen, en een hogere huur komt er alleen als de verhuurder erom vraagt.** -/
theorem art7_215_lid5_last (h : Nat) (a : Bool) : ({ machtiging := true } : Huurverandering).moetOngedaan { ongedaanmaken := true } = true ∧ ({ machtiging := true } : Huurverandering).moetOngedaan {} = false ∧
    ({ toestemming := some .schriftelijk } : Huurverandering).moetOngedaan { ongedaanmaken := true } = false ∧
    ({ aanleiding := a } : Machtigingsvoorwaarden).huurprijs h = h ∧ ({ aanleiding := true, verhogingGevorderd := some 2500 } : Machtigingsvoorwaarden).huurprijs h = h + 2500 := by
  cases a <;> refine ⟨by decide, by decide, by decide, ?_, rfl⟩ <;> rfl

/-- **Mag de serre er van de rechter komen als een aannemer haar bouwt, dan is een zelfgebouwde serre niet geoorloofd**: zij moet weg en levert geen vergoeding op. Wie een brief van de verhuurder heeft, heeft met die voorwaarde niets te maken. -/
theorem art7_215_lid5_voorwaarde (k v : Nat) (r : Option Nat) : let serre : Huurverandering := { machtiging := true, voorwaardenVervuld := false }
    serre.geoorloofd = false ∧ serre.moetOngedaan = true ∧ serre.vergoeding true k v r = 0 ∧ { serre with voorwaardenVervuld := true }.geoorloofd = true ∧ { serre with toestemming := some .schriftelijk }.geoorloofd = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **De huurder moet zijn spullen vóór de ontruiming meenemen; de erfpachter kan dat ook daarna nog** (art. 5:89 lid 3 zegt "zowel tijdens de duur van de erfpacht als bij het einde daarvan"). -/
theorem art7_216_opTijd : art7_216_magWegnemen true true true = false ∧ art7_216_magWegnemen true false true = true ∧ art7_216_magWegnemen true false false = false ∧ art7_216_magWegnemen false false true = false ∧
    magWegnemen none true false true = true := by decide

/-! ## Kleine herstellingen en schade (art. 7:217–7:219) -/

/-- Art. 7:217 en 7:240: moet de huurder dit op eigen kosten herstellen? `aangewezen`: bij woonruimte wijst een algemene maatregel van bestuur kleine herstellingen aan (nog niet in Lean); anders beslist wat "klein" is (`klein`). Niet als de herstelling nodig werd doordat
de verhuurder een gebrek liet zitten. -/
@[artikel "7:217", artikel "7:240"]
def art7_217_voorHuurder (klein aangewezen doorNalatenVerhuurder : Bool) : Bool := (klein || aangewezen) && !doorNalatenVerhuurder

/-- **Een kraanleertje is voor de huurder, maar niet als de leiding al maanden lekte en de verhuurder niets deed.** Ook een besluit dat iets als klein aanwijst, verandert dat niet. -/
theorem art7_217_lek (k a : Bool) : art7_217_voorHuurder k a true = false ∧ art7_217_voorHuurder true false false = true ∧ art7_217_voorHuurder false true false = true ∧ art7_217_voorHuurder false false false = false := by
  simp [art7_217_voorHuurder]

/-- Wie de schade maakte (art. 7:219). -/
@[artikel "7:219"]
inductive Huurschademaker where
  | huurder
  /-- Iemand die het gehuurde met zijn goedvinden gebruikt of er met zijn goedvinden is, zoals een gast. -/
  | metGoedvinden
  /-- Bijvoorbeeld een inbreker. -/
  | zonderGoedvinden
  deriving DecidableEq, Repr

/-- Schade aan de verhuurde zaak (art. 7:218 en 7:219). -/
@[artikel "7:218" 1, artikel "7:218" 2, artikel "7:219"]
structure Huurschade where
  zaak : Object := voorbeeldWoning
  /-- Wat over de toedracht vaststaat: wie, en of dat gedrag een toerekenbare tekortkoming is als de huurder het zelf had gedaan. `none`: de oorzaak is niet opgehelderd. -/
  toedracht : Option (Huurschademaker × Bool) := none
  brand : Bool := false
  buitenzijde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:218 lid 2: wordt vermoed dat de schade door een toerekenbaar tekortschieten van de huurder ontstond? Niet bij brand, en bij een gebouw niet aan de buitenzijde. -/
@[artikel "7:218" 2]
def Huurschade.vermoed (s : Huurschade) : Bool := !s.brand && !(s.buitenzijde && art3_3_onroerend s.zaak && s.zaak.gebouwOfWerk)

/-- Art. 7:218 lid 1 en 2 en 7:219: is de huurder aansprakelijk? Staat de toedracht vast, dan beslist die; anders het vermoeden. -/
@[artikel "7:218" 1, artikel "7:218" 2, artikel "7:219"]
def Huurschade.aansprakelijk (s : Huurschade) : Bool := s.toedracht.elim s.vermoed fun (wie, tekort) => wie != .zonderGoedvinden && tekort

/-- **Een gat in de binnendeur is voor de huurder zolang niemand weet hoe het er kwam; een ingegooide ruit en een afgebrande keuken niet.** Bij een gehuurde bestelauto telt ook de buitenkant. -/
theorem art7_218_vermoeden : ({} : Huurschade).aansprakelijk = true ∧ ({ buitenzijde := true } : Huurschade).aansprakelijk = false ∧ ({ brand := true } : Huurschade).aansprakelijk = false ∧
    ({ buitenzijde := true, zaak := {} } : Huurschade).aansprakelijk = true := by decide

/-- **De huurder betaalt voor zijn gasten als voor zichzelf, ook bij brand; voor een inbreker nooit.** -/
theorem art7_219_gast (s : Huurschade) (t : Bool) : ({ s with toedracht := some (.metGoedvinden, t) } : Huurschade).aansprakelijk = ({ s with toedracht := some (.huurder, t) } : Huurschade).aansprakelijk ∧
    ({ s with toedracht := some (.huurder, t) } : Huurschade).aansprakelijk = t ∧ ({ s with toedracht := some (.zonderGoedvinden, t) } : Huurschade).aansprakelijk = false := by
  cases t <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Werkzaamheden en renovatie (art. 7:220) -/

/-- Wat de verhuurder aan het gehuurde wil doen (art. 7:220 lid 1). -/
@[artikel "7:220" 1]
inductive Huurwerk where
  /-- Werk dat niet kan wachten tot na de huur. -/
  | dringend
  /-- De buurman moet er even bij (art. 5:56). -/
  | naburigErf (w : Werkgebruik)
  /-- Werk dat best kan wachten. -/
  | uitstelbaar
  deriving DecidableEq, Repr

/-- Art. 7:220 lid 1: moet de huurder er gelegenheid voor geven? Zijn recht op huurvermindering, ontbinding en schadevergoeding houdt hij (`art7_220_onverminderd`). -/
@[artikel "7:220" 1]
def Huurwerk.gedogen : Huurwerk → Bool
  | .dringend => true
  | .naburigErf w => w.moetToestaan
  | .uitstelbaar => false

/-- **De huurder hoeft de ladder van de buren niet eerder te dulden dan de eigenaar zelf**, en hoeft niet mee te werken aan werk dat kan wachten. -/
theorem art7_220_ladder (w : Werkgebruik) (h : w.behoorlijkeKennisgeving = false) : (Huurwerk.naburigErf w).gedogen = false ∧ (Huurwerk.naburigErf ⟨true, true, true, false⟩).gedogen = true ∧ Huurwerk.dringend.gedogen = true ∧
    Huurwerk.uitstelbaar.gedogen = false := by simp [Huurwerk.gedogen, Werkgebruik.moetToestaan, h]

/-- Wat er met het gebouw gebeurt (art. 7:220 lid 2, laatste zin). -/
@[artikel "7:220" 2]
inductive Renovatiewerk where
  | sloopMetNieuwbouw
  /-- "Gedeeltelijke vernieuwing door verandering of toevoeging". -/
  | gedeeltelijkeVernieuwing
  /-- Bijvoorbeeld sloop zonder nieuwbouw, of onderhoud dat niets vernieuwt. -/
  | anders
  deriving DecidableEq, Repr

/-- Een voorstel tot renovatie (art. 7:220 lid 2 en 3). -/
@[artikel "7:220" 2, artikel "7:220" 3]
structure Renovatievoorstel where
  zaak : Object := voorbeeldWoning
  werk : Renovatiewerk := .gedeeltelijkeVernieuwing
  /-- De verhuurder wil de huur laten doorlopen. -/
  metVoortzetting : Bool := true
  schriftelijk : Bool := true
  /-- Het oordeel over de redelijkheid, gelet op de belangen van verhuurder, huurder en onderhuurders. -/
  redelijk : Bool
  /-- Het aantal woningen of bedrijfsruimten in één bouwkundige eenheid. -/
  eenheden : Nat := 1
  huurders : Nat := 1
  ingestemd : Nat := 0
  /-- De dag waarop de verhuurder deze huurder schriftelijk liet weten dat 70% of meer instemde. -/
  kennisgegeven : Option Dag := none
  /-- De dag waarop deze huurder een beslissing van de rechter vorderde. -/
  gevorderd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:220 lid 3: wordt het voorstel vermoed redelijk te zijn? Vanaf tien woningen of bedrijfsruimten, met de instemming van 70% van de huurders. -/
@[artikel "7:220" 3]
def Renovatievoorstel.vermoedRedelijk (r : Renovatievoorstel) : Bool := decide (10 ≤ r.eenheden) && decide (70 * r.huurders ≤ 100 * r.ingestemd)

/-- Art. 7:220 lid 3: kwam deze huurder op tijd naar de rechter, binnen acht weken na de kennisgeving? Zonder kennisgeving loopt er geen termijn. -/
@[artikel "7:220" 3]
def Renovatievoorstel.opTijd (r : Renovatievoorstel) : Bool := r.gevorderd.any fun g => r.kennisgegeven.all fun k => decide (g ≤ huurtermijnEinde k (.weken 8))

/-- Art. 7:220 lid 2: is dit een renovatie van een gebouwde onroerende zaak, met voortzetting van de huur? -/
@[artikel "7:220" 2]
def Renovatievoorstel.onderLid2 (r : Renovatievoorstel) : Bool := art3_3_onroerend r.zaak && r.zaak.gebouwOfWerk && r.metVoortzetting && r.werk != .anders

/-- Art. 7:220 lid 2 en 3: moet een huurder die niet instemde, de renovatie dulden? Bij 70% instemming wel, tenzij hij op tijd naar de rechter gaat en die het voorstel onredelijk vindt. -/
@[artikel "7:220" 2, artikel "7:220" 3]
def Renovatievoorstel.gedogen (r : Renovatievoorstel) : Bool :=
  r.onderLid2 && r.schriftelijk && (r.redelijk || (r.vermoedRedelijk && r.kennisgegeven.isSome && !r.opTijd))

/-- **Zeven van de tien buren stemmen in: wie dan acht weken zwijgt, moet een onredelijke renovatie dulden.** Gaat hij op de laatste dag naar de rechter, dan niet. Zes van de tien is te weinig, en bij negen woningen telt geen meerderheid. -/
theorem art7_220_zeventig : let k := Datum.nr ⟨2026, 3, 12⟩; let r : Renovatievoorstel := { redelijk := false, eenheden := 10, huurders := 10, ingestemd := 7, kennisgegeven := some k }
    r.gedogen = true ∧ Renovatievoorstel.gedogen { r with gevorderd := some (k + 56) } = false ∧ Renovatievoorstel.gedogen { r with gevorderd := some (k + 57) } = true ∧
    Renovatievoorstel.gedogen { r with ingestemd := 6 } = false ∧ Renovatievoorstel.gedogen { r with eenheden := 9, huurders := 9, ingestemd := 8 } = false ∧ Renovatievoorstel.gedogen { r with kennisgegeven := none } = false := by decide +kernel

/-- **Een voorstel dat niet op papier staat, bindt niemand**, hoe redelijk ook en hoeveel buren ook instemden. -/
theorem art7_220_schriftelijk (r : Renovatievoorstel) (h : r.schriftelijk = false) : r.gedogen = false := by simp [Renovatievoorstel.gedogen, h]

/-- **Ook sloop met nieuwbouw is renovatie; slopen zonder iets terug te bouwen niet.** Wil de verhuurder van de huurder af, dan helpt een redelijk voorstel hem niet, en bij een stuk grond, een auto of een kraam die niet vaststaat, bestaat deze regel niet. -/
theorem art7_220_watRenovatieIs (r : Renovatievoorstel) : let v : Renovatievoorstel := { redelijk := true }
    v.gedogen = true ∧ { v with werk := .sloopMetNieuwbouw }.gedogen = true ∧ { v with werk := .anders }.gedogen = false ∧ { r with metVoortzetting := false }.gedogen = false ∧ { v with zaak := voorbeeldPerceel }.gedogen = false ∧ { v with zaak := {} }.gedogen = false ∧ { v with zaak := voorbeeldKraam }.gedogen = false := by
  refine ⟨by decide, by decide, by decide, by simp [Renovatievoorstel.gedogen, Renovatievoorstel.onderLid2], by decide, by decide, by decide⟩

/-- Art. 7:220 lid 5: draagt de verhuurder bij in de verhuiskosten? Alleen bij woonruimte en als verhuizen voor de renovatie nodig is. -/
@[artikel "7:220" 5]
def art7_220_bijdrage (v : Verhuurobject) (verhuizingNodig : Bool) : Bool := v.woonruimte && verhuizingNodig

/-- Art. 7:220 lid 6: geldt hier een vaste minimumbijdrage? Voor een zelfstandige woning, een woonwagen en een standplaats. De ligplaats ontbreekt. Het bedrag staat in een ministeriële regeling (nog niet in Lean). -/
@[artikel "7:220" 6]
def Verhuurobject.minimumBijRenovatie : Verhuurobject → Bool
  | .zaak o (.wonen w) _ => art3_3_onroerend o && o.gebouwOfWerk && w.zelfstandig
  | .woonwagen | .standplaats => true
  | _ => false

/-- Art. 7:220 lid 6: een bedrag in centen, afgerond op hele euro's. -/
@[artikel "7:220" 6, artikel "7:275" 4]
def heleEuros (centen : Nat) : Nat := (centen + 50) / 100

/-- Art. 7:220 lid 6: het nieuwe minimumbedrag in hele euro's, na de jaarlijkse wijziging "voor zover de consumentenprijsindex daartoe aanleiding geeft". `vorig`: het vorige bedrag in centen. Leeskeuze: het bedrag volgt de index evenredig; welke twee indexcijfers tellen, zegt het lid niet. -/
@[artikel "7:220" 6]
def art7_220_lid6_gewijzigd (vorig indexOud indexNieuw : Nat) : Nat := heleEuros (vorig * indexNieuw / indexOud)

/-- Art. 7:220 lid 6: is de wijziging voor jaar `jaar` op tijd? "Jaarlijks voor 1 maart". Leeskeuze: "jaarlijks" vraagt een wijziging in het jaar zelf, dus vanaf 1 januari. Andere lezing: het lid noemt alleen een laatste dag, dus een wijziging van december ervoor is ook op tijd. -/
@[artikel "7:220" 6]
def art7_220_lid6_opTijd (jaar : Nat) (gewijzigd : Dag) : Bool := decide (Datum.nr ⟨jaar, 1, 1⟩ ≤ gewijzigd) && decide (gewijzigd < Datum.nr ⟨jaar, 3, 1⟩)

/-- **Stijgen de prijzen 3,3%, dan stijgt de bijdrage mee, op hele euro's**; blijven zij gelijk, dan verandert er niets. De minister moet dat voor 1 maart regelen: 28 februari is op tijd, 1 maart niet. Vanaf nieuwjaarsdag kan het (gekozen lezing). -/
theorem art7_220_lid6_index (e : Nat) : art7_220_lid6_gewijzigd 750000 1000 1033 = 7748 ∧ art7_220_lid6_gewijzigd 750000 1000 990 = 7425 ∧ art7_220_lid6_gewijzigd (100 * e) 1000 1000 = e ∧
    art7_220_lid6_opTijd 2026 (Datum.nr ⟨2026, 2, 28⟩) = true ∧ art7_220_lid6_opTijd 2026 (Datum.nr ⟨2026, 3, 1⟩) = false ∧ art7_220_lid6_opTijd 2026 (Datum.nr ⟨2025, 12, 31⟩) = false ∧ art7_220_lid6_opTijd 2026 (Datum.nr ⟨2026, 1, 1⟩) = true := by
  refine ⟨by decide, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [art7_220_lid6_gewijzigd, heleEuros]; omega

/-- Art. 7:220 lid 5–7: wat de verhuurder ten minste betaalt, in hele euro's. `minimum`: het bedrag uit de ministeriële regeling, in centen vóór afronding. `gemeente`: wat de gemeente aan de huurder geeft, in hele euro's; dat gaat eraf. -/
@[artikel "7:220" 5, artikel "7:220" 6, artikel "7:220" 7]
def art7_220_minimum (v : Verhuurobject) (verhuizingNodig : Bool) (minimum gemeente : Nat) : Nat :=
  if art7_220_bijdrage v verhuizingNodig && v.minimumBijRenovatie then heleEuros minimum - gemeente else 0

/-- **De kamerhuurder krijgt geen vast bedrag, de bewoner van een woonwagen wel.** Een kamer is geen zelfstandige woning; de verhuurder moet wel iets bijdragen, maar de wet noemt geen minimum. -/
theorem art7_220_kamer (m g : Nat) : let kamer : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨false, true⟩) false
    art7_220_bijdrage kamer true = true ∧ art7_220_minimum kamer true m g = 0 ∧ art7_220_minimum .woonwagen true 750049 1000 = 6500 ∧ art7_220_minimum .woonwagen true 750050 0 = 7501 ∧ art7_220_minimum .woonwagen false m g = 0 ∧
    art7_220_bijdrage (.zaak voorbeeldWoning .kleinhandel true) true = false := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide⟩ <;> simp [art7_220_minimum, art7_220_bijdrage, Verhuurobject.minimumBijRenovatie, Woning.zelfstandig]

/-! ## In gebruik geven aan een ander (art. 7:221 en 7:244) -/

/-- De huurder geeft het gehuurde aan een ander in gebruik (art. 7:221 en 7:244). -/
@[artikel "7:221", artikel "7:244"]
structure Ingebruikgeving where
  object : Verhuurobject
  /-- Alleen een deel van het gehuurde. -/
  deel : Bool := false
  /-- De huurder heeft in de woning zijn hoofdverblijf. -/
  hoofdverblijf : Bool := false
  /-- Hij moest aannemen dat de verhuurder tegen deze persoon redelijke bezwaren zal hebben. -/
  redelijkeBezwarenVerwacht : Bool := false
  deriving DecidableEq, Repr

/-- Een zelfstandige woning (art. 7:234). -/
@[artikel "7:234"]
def Verhuurobject.zelfstandigeWoning : Verhuurobject → Bool
  | v@(.zaak _ (.wonen w) _) => v.woonruimte && w.zelfstandig
  | _ => false

/-- Art. 7:221 en 7:244: mag de huurder dit zonder toestemming? Bij woonruimte alleen een deel van de zelfstandige woning waar hij zelf woont; art. 7:244 noemt de redelijke bezwaren dan niet. Daarbuiten altijd, tenzij hij die bezwaren moest verwachten. -/
@[artikel "7:221", artikel "7:244"]
def Ingebruikgeving.bevoegd (i : Ingebruikgeving) : Bool :=
  if i.object.woonruimte then i.object.zelfstandigeWoning && i.hoofdverblijf && i.deel else !i.redelijkeBezwarenVerwacht

/-- Art. 7:221, 7:232 lid 2 en 7:244: dezelfde vraag als het gehuurde naar zijn aard maar kort als woning wordt gebruikt (`naarAardKort`), zoals een vakantiehuis. Afdeling 5, en dus art. 7:244, geldt dan niet, en art. 7:221 beslist. -/
@[artikel "7:221", artikel "7:232" 2, artikel "7:244"]
def Ingebruikgeving.bevoegdBij (i : Ingebruikgeving) (naarAardKort : Bool) : Bool := if naarAardKort then !i.redelijkeBezwarenVerwacht else i.bevoegd

/-- **Een kamer verhuren mag, je hele huis niet; en wie een kantoor huurt, mag het wél helemaal doorverhuren.** Een kamerhuurder mag zijn kamer niet delen tegen huur. -/
theorem art7_244_onderverhuur (b : Bool) : let huis : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false; let kamer : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨false, true⟩) false
    Ingebruikgeving.bevoegd ⟨huis, true, true, b⟩ = true ∧ Ingebruikgeving.bevoegd ⟨huis, false, true, false⟩ = false ∧ Ingebruikgeving.bevoegd ⟨huis, true, false, false⟩ = false ∧ Ingebruikgeving.bevoegd ⟨kamer, true, true, false⟩ = false ∧
    Ingebruikgeving.bevoegd ⟨.zaak voorbeeldWoning .anders false, false, false, false⟩ = true ∧ Ingebruikgeving.bevoegd ⟨.zaak voorbeeldWoning .anders false, false, false, true⟩ = false := by cases b <;> decide

/-! ## Melden en dulden (art. 7:222 en 7:223) -/

/-- Art. 7:222: wat de huurder betaalt omdat hij een gebrek, een stoornis of een aanspraak van een derde niet onverwijld meldde: de schade door dat zwijgen. -/
@[artikel "7:222"]
def art7_222_vergoeding (onverwijldGemeld : Bool) (schadeDoorZwijgen : Nat) : Nat := if onverwijldGemeld then 0 else schadeDoorZwijgen

/-- Waarvoor de verhuurder het gehuurde wil laten zien (art. 7:223). -/
@[artikel "7:223"]
inductive Bezichtigingsdoel where
  | verhuurNaAfloop | verkoop | anders
  deriving DecidableEq, Repr

/-- Art. 7:223: moet de huurder het bord aan de gevel en de bezichtiging dulden? Alleen bij een onroerende zaak. -/
@[artikel "7:223"]
def Bezichtigingsdoel.dulden (b : Bezichtigingsdoel) (zaak : Object) : Bool := art3_3_onroerend zaak && b != .anders

/-- **Kijkers voor de verkoop moet je binnenlaten, een verhuurder die zomaar komt kijken niet.** Wie een aanhanger huurt, hoeft zelfs geen kopers te ontvangen. -/
theorem art7_223_kijkers (o : Object) : Bezichtigingsdoel.verkoop.dulden voorbeeldWoning = true ∧ Bezichtigingsdoel.verhuurNaAfloop.dulden voorbeeldWoning = true ∧ Bezichtigingsdoel.anders.dulden o = false ∧ Bezichtigingsdoel.verkoop.dulden {} = false := by
  refine ⟨by decide, by decide, by simp [Bezichtigingsdoel.dulden], by decide⟩

/-! ## Teruggeven (art. 7:224 en 7:225) -/

/-- Wat over de staat bij het begin bekend is, voor één beschadiging die er bij het einde is (art. 7:224 lid 2 en 7:218 lid 3). -/
@[artikel "7:218" 3, artikel "7:224" 2]
inductive Beginstaat where
  /-- Er is een beschrijving opgemaakt; `beschadigd`: daar staat de beschadiging al in. -/
  | beschreven (beschadigd : Bool)
  /-- Geen beschrijving; `bewezenGaaf`: de verhuurder bewees dat het toen nog heel was. -/
  | nietBeschreven (bewezenGaaf : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:224 lid 2: moet de huurder dit bij het einde herstellen? Geoorloofde veranderingen en slijtage door ouderdom niet. Zonder beschrijving wordt aangenomen dat het al zo was. -/
@[artikel "7:224" 2]
def Beginstaat.herstellen (b : Beginstaat) (geoorloofdeVerandering ouderdom : Bool) : Bool :=
  !geoorloofdeVerandering && !ouderdom && match b with
    | .beschreven beschadigd => !beschadigd
    | .nietBeschreven bewezenGaaf => bewezenGaaf

/-- Art. 7:218 lid 3: het vermoeden tijdens de huur: gaaf ontvangen, tenzij een beschrijving of bewijs iets anders zegt. Bij het einde gaat art. 7:224 lid 2 voor ("onverminderd"). -/
@[artikel "7:218" 3]
def Beginstaat.gaafOntvangen (b : Beginstaat) (tegenbewijs eindeVanDeHuur : Bool) : Bool := match b with
  | .beschreven beschadigd => !beschadigd
  | .nietBeschreven bewezenGaaf => bewezenGaaf || (!eindeVanDeHuur && !tegenbewijs)

/-- **Zonder opnamestaat draait het vermoeden op de laatste dag om.** Tijdens de huur wordt aangenomen dat de huurder de woning gaaf kreeg, bij het einde juist dat zij al zo was. Een verhuurder zonder beschrijving kan dan bijna niets verhalen. -/
theorem art7_224_opnamestaat : (Beginstaat.nietBeschreven false).gaafOntvangen false false = true ∧ (Beginstaat.nietBeschreven false).gaafOntvangen false true = false ∧ (Beginstaat.nietBeschreven false).herstellen false false = false ∧
    (Beginstaat.beschreven false).herstellen false false = true ∧ (Beginstaat.beschreven true).herstellen false false = false ∧ (Beginstaat.nietBeschreven true).herstellen false false = true ∧ (Beginstaat.nietBeschreven false).gaafOntvangen true false = false := by decide

/-- **Op beide manieren gemeten hetzelfde**: bij het einde moet de huurder precies herstellen wat hij volgens het vermoeden gaaf kreeg, behalve slijtage en geoorloofde veranderingen. -/
theorem art7_224_gelijk (b : Beginstaat) (t : Bool) : b.herstellen false false = b.gaafOntvangen t true ∧ b.herstellen true t = false ∧ b.herstellen t true = false := by
  cases b with
  | beschreven x => cases x <;> cases t <;> decide
  | nietBeschreven x => cases x <;> cases t <;> decide

/-- Art. 7:224 lid 1: heeft de huurder na het einde nog een titel om de zaak te houden? Nee: hij moet haar teruggeven. -/
@[artikel "7:224" 1]
def huurderstitel (huurGeeindigd : Bool) : Houdtitel := if huurGeeindigd then .geen else .gebruiksrecht .huur true

/-- Art. 7:225: wat de huurder betaalt die het gehuurde na het einde onrechtmatig houdt: de huurprijs over die tijd, of de schade als die hoger is. -/
@[artikel "7:225"]
def art7_225_vergoeding (onrechtmatig : Bool) (huurOverDieTijd schade : Nat) : Nat := if onrechtmatig then huurOverDieTijd + (schade - huurOverDieTijd) else 0

/-- **Blijven zitten kost ten minste de huur, ook als de verhuurder geen schade lijdt**, en de eigenaar kan de zaak opeisen (art. 5:2). Tijdens de huur kan hij dat niet. -/
theorem art7_225_blijvenZitten (h s : Nat) : art7_225_vergoeding true h s = max h s ∧ art7_225_vergoeding true h 0 = h ∧ art5_2_kanOpeisen true (huurderstitel true) = true ∧ art5_2_kanOpeisen true (huurderstitel false) = false := by
  refine ⟨?_, by simp [art7_225_vergoeding], rfl, rfl⟩
  simp only [art7_225_vergoeding, ite_true]; omega

/-- **Zeventig procent is zeventig procent**: 699 van de 1000 huurders is te weinig, 700 genoeg. Wie al voor de kennisgeving naar de rechter ging, is nooit te laat. -/
theorem art7_220_grens (d : Dag) : ({ redelijk := false, eenheden := 1000, huurders := 1000, ingestemd := 699 } : Renovatievoorstel).vermoedRedelijk = false ∧ ({ redelijk := false, eenheden := 1000, huurders := 1000, ingestemd := 700 } : Renovatievoorstel).vermoedRedelijk = true ∧
    ({ redelijk := false, gevorderd := some d } : Renovatievoorstel).opTijd = true := ⟨by decide, by decide, rfl⟩

/-- Wie rechtmatig blijft, betaalt geen vergoeding van art. 7:225. -/
theorem art7_225_rechtmatig (h s : Nat) : art7_225_vergoeding false h s = 0 := rfl

end Wetgeving.BurgerlijkWetboek
