import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 9: bewaarneming (art. 7:600 tot en met 7:609)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bewaarneming is een soort werk dat 7:400 lid 1 buiten de opdracht houdt. De zorg van een goed bewaarder (7:602) wordt een
schuld in de zin van 6:75, en de aansprakelijkheid van de bewaarnemer als wederpartij is `Tekortkoming.schadeplichtig` uit Boek 6.
Het retentierecht van de hotelhouder (7:609 lid 3) is het `Retentie` van Boek 3, titel 10. Zie de README voor de gekozen lezingen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bewaarneming (art. 7:600 tot en met 7:609) -/

/-- Een bewaring om niet, door iemand die niet in zijn beroep handelt: het uitgangspunt van de voorbeelden. -/
def bewaringVoorbeeldOmNiet : Contract := { prestatie := .werk .bewaren false .geen, tegenprestatie := .geen }

/-- Een tekortkoming in de teruggave: opeisbaar op dag 0, in verzuim vanaf dag 1 (termijn tot en met dag 0), met de gegeven oorzaak. -/
def bewaringVoorbeeldTekortkoming (o : Oorzaak) : Tekortkoming :=
  { opeisbaar := 0, gronden := [.termijn 0], oorzaak := o }

/-- Een bewaarnemer die een fout maakt die aan hem is toe te rekenen: de gedraging is onrechtmatig en niet gerechtvaardigd. -/
def bewaringVoorbeeldGedrag : Gedraging := { inbreukOpRecht := true }

/-- Art. 7:600: bewaarneming is de overeenkomst waarbij de bewaarnemer zich verbindt een zaak die de bewaargever hem toevertrouwt
of zal toevertrouwen, te bewaren en terug te geven. Bewaren is een soort werk dat 7:400 lid 1 uit de opdracht houdt. Het object is een
zaak in de zin van 3:2a lid 2, dus ook een dier. Wie in dienst tegen loon voor bepaalde of onbepaalde tijd bewaart, voldoet ook aan de omschrijving van
7:610 lid 1. Volgens 7:610 lid 2 gelden de bepalingen van beide soorten dan naast elkaar, en bij strijd gaat titel 10 voor:
`art7_610_lid2_bepalingen` in `ArbeidAlgemeen.lean`. De teruggave zelf is 7:605 lid 1. -/
@[artikel "7:600", artikel "7:400" 1]
def art7_600_bewaarneming (c : Contract) (zaak : Object) : Bool :=
  match c.prestatie with
  | .werk .bewaren _ _ => art3_2a_zaakbepalingenGelden zaak
  | _ => false

/-- Art. 7:600 met 3:2a lid 2: een hond die iemand in bewaring geeft, is een bewaarneming, ook al is een dier geen zaak in de zin van
art. 3:2. Zonder 3:2a zou de bewaring van een dier niet onder 7:600 vallen. -/
theorem art7_600_dier :
    art7_600_bewaarneming bewaringVoorbeeldOmNiet { dier := true } = true ∧
      art3_2_zaak { dier := true } = false := by decide

/-- Art. 7:600 en 7:610 lid 2: bewaren in dienst tegen loon voor onbepaalde tijd voldoet aan beide omschrijvingen. Beide bepalingen gelden
naast elkaar, dus is het ook een bewaarneming. Een werk dat geen bewaren is, is geen bewaarneming. -/
theorem art7_600_onderscheid :
    art7_600_bewaarneming { prestatie := .werk .bewaren true .onbepaald, tegenprestatie := .geld } {} = true ∧
      art7_610_arbeidsovereenkomst { prestatie := .werk .bewaren true .onbepaald, tegenprestatie := .geld } = true ∧
      art7_600_bewaarneming { prestatie := .werk .bewaren true .geen, tegenprestatie := .geld } {} = true ∧
      art7_600_bewaarneming { prestatie := .werk .stoffelijkWerk false .geen, tegenprestatie := .geen } {} = false := by decide

/-- Art. 7:601 lid 1: loon is verschuldigd als de bewaarnemer de overeenkomst in de uitoefening van zijn beroep of bedrijf is aangegaan.
Alleen het beroep noemt lid 1. -/
@[artikel "7:601" 1]
def art7_601_lid1_loon (beroepOfBedrijf : Bool) : Bool := beroepOfBedrijf

/-- Lezing, niet uit de tekst: de tegenprestatie die niet `geen` is, is bewaarloon, geld of iets anders. Doel: 7:603 lid 3 onderscheidt
een bewaring om niet van een bewaring tegen bewaarloon, en een tegenprestatie in natura maakt een bewaring ook tegen vergoeding. Dit
komt niet uit 7:601 lid 1. 7:617 regelt alleen de vorm van loon in de arbeidsovereenkomst van titel 10 en is hier niet van toepassing.
Andere lezing: alleen een tegenprestatie in geld is bewaarloon (`bewaarloonGeldLezing`). Die lezing verschilt alleen bij `.anders`. -/
def bewaarloonBedongen (c : Contract) : Bool := c.tegenprestatie != .geen

/-- De andere lezing van `bewaarloonBedongen`: alleen geld is bewaarloon. Zie daar. -/
def bewaarloonGeldLezing (c : Contract) : Bool := c.tegenprestatie == .geld

/-- Loon verschuldigd: het beroep (7:601 lid 1) of, buiten 7:601, een bedongen tegenprestatie (`bewaarloonBedongen`, een lezing). -/
def art7_601_loonVerschuldigd (c : Contract) (beroepOfBedrijf : Bool) : Bool :=
  art7_601_lid1_loon beroepOfBedrijf || bewaarloonBedongen c

/-- Art. 7:601 lid 2: is loon verschuldigd en is de hoogte niet door partijen bepaald, dan is het gebruikelijke loon verschuldigd, of bij
gebreke daarvan een redelijk loon. `gebruikelijk`: het loon op de gebruikelijke wijze berekend, als dat bestaat (feit). `redelijk`: het
redelijke loon (open norm, invoer). Bedragen in centen; `none` als lid 2 niet geldt. -/
@[artikel "7:601" 2]
def art7_601_lid2_hoogte (loonVerschuldigd hoogteDoorPartijen : Bool) (gebruikelijk : Option Nat) (redelijk : Nat) : Option Nat :=
  if loonVerschuldigd && !hoogteDoorPartijen then some (gebruikelijk.getD redelijk) else none

/-- Art. 7:601 lid 3: de bewaargever vergoedt de onkosten van de bewaring, voor zover die niet in het loon zijn begrepen
(`inLoonBegrepen`: het deel dat daarin zit), en de schade die de bewaarnemer door de bewaring heeft geleden. Bedragen in centen. -/
@[artikel "7:601" 3]
def art7_601_lid3_vergoeding (onkosten inLoonBegrepen schade : Nat) : Nat := onkosten - inLoonBegrepen + schade

/-- Art. 7:601 lid 1 en 2, met de lezing van `bewaarloonBedongen`: een bewaarnemer die in zijn beroep bewaart, heeft loon, ook zonder
afspraak. Een bedongen tegenprestatie anders dan `geen` is ook loon (de lezing). Zonder beroep en zonder bedongen prijs is er geen loon.
Heeft hij loon, dan is zonder afspraak over de hoogte het gebruikelijke loon de uitkomst, en anders het redelijke. -/
theorem art7_601_loon :
    art7_601_lid1_loon true = true ∧ art7_601_lid1_loon false = false ∧
      art7_601_loonVerschuldigd { bewaringVoorbeeldOmNiet with tegenprestatie := .geld } false = true ∧
      art7_601_loonVerschuldigd { bewaringVoorbeeldOmNiet with tegenprestatie := .anders } false = true ∧
      art7_601_loonVerschuldigd bewaringVoorbeeldOmNiet false = false ∧
      art7_601_lid2_hoogte true false (some 900) 1000 = some 900 ∧
      art7_601_lid2_hoogte true false none 1000 = some 1000 ∧
      art7_601_lid2_hoogte true true (some 900) 1000 = none ∧
      art7_601_lid2_hoogte false false (some 900) 1000 = none := by decide

/-- De twee lezingen van bewaarloon geven voor `.geld` en `.geen` hetzelfde antwoord. Bij `.anders` is de breed-lezing waar en de
geld-lezing onwaar. -/
theorem art7_601_lezingen_verschil_alleen_anders :
    (∀ t : Tegenprestatie, t ≠ .anders →
      bewaarloonGeldLezing { bewaringVoorbeeldOmNiet with tegenprestatie := t } =
        bewaarloonBedongen { bewaringVoorbeeldOmNiet with tegenprestatie := t }) ∧
    bewaarloonBedongen { bewaringVoorbeeldOmNiet with tegenprestatie := .anders } = true ∧
    bewaarloonGeldLezing { bewaringVoorbeeldOmNiet with tegenprestatie := .anders } = false := by
  refine ⟨?_, by decide, by decide⟩
  intro t
  cases t <;> decide

/-- Art. 7:601 lid 1: zonder beroep en zonder bedongen prijs is de bewaring om niet, en ontstaat er geen loon. -/
theorem art7_601_lid1_om_niet : ∀ b : Bool, art7_601_loonVerschuldigd bewaringVoorbeeldOmNiet b = b := by decide

/-- Art. 7:601 lid 3: het deel van de onkosten dat in het loon zit, wordt niet vergoed; de schade komt er altijd bij. -/
theorem art7_601_lid3_grenzen :
    art7_601_lid3_vergoeding 100 30 50 = 120 ∧ art7_601_lid3_vergoeding 100 100 0 = 0 ∧
      art7_601_lid3_vergoeding 0 0 75 = 75 := by decide

/-- Art. 7:602: de bewaarnemer neemt de zorg van een goed bewaarder in acht. Of die zorg is genomen, is invoer (open norm). Wordt zij niet
genomen, dan is dat schuld in de zin van art. 6:75, en is de oorzaak in Boek 6 toerekenbaar. Lezing: het ontbreken van de zorg telt als
schuld; zie de README. -/
@[artikel "7:602"]
def art7_602_oorzaak (zorgVanGoedBewaarder : Bool) : Oorzaak := { schuld := !zorgVanGoedBewaarder }

/-- Art. 7:602 met 6:75: wie de zorg niet neemt, heeft een toerekenbare oorzaak; wie haar neemt, niet door schuld. -/
theorem art7_602_zorg :
    (art7_602_oorzaak false).toerekenbaar = true ∧ (art7_602_oorzaak true).toerekenbaar = false := by decide

/-- Art. 7:603 lid 1: de bewaarnemer mag de zaak gebruiken voor zover de bewaargever daarvoor toestemming heeft gegeven, of het gebruik
nodig is om de zaak in goede staat te houden of te brengen. `nodigVoorBehoud`: invoer (open norm "nodig"). -/
@[artikel "7:603" 1]
def art7_603_lid1_gebruik (toestemming nodigVoorBehoud : Bool) : Bool := toestemming || nodigVoorBehoud

/-- Art. 7:603 lid 2: zonder toestemming mag de bewaarnemer de zaak niet aan een derde in bewaring geven, tenzij dit in het belang van de
bewaargever noodzakelijk is. -/
@[artikel "7:603" 2]
def art7_603_lid2_onderbewaring (toestemming inBelangBewaargeverNoodzakelijk : Bool) : Bool :=
  toestemming || inBelangBewaargeverNoodzakelijk

/-- Art. 7:603 lid 3: staat de bewaarnemer in voor een onderbewaarnemer? Ja, tenzij de
bewaring niet tegen loon geschiedt en hij tot onderbewaring genoodzaakt was door omstandigheden die hem niet zijn toe te rekenen. Of de
bewaring tegen loon is, volgt uit 7:601 en de lezing van `bewaarloonBedongen`. -/
@[artikel "7:603" 3]
def art7_603_lid3_staatIn (c : Contract) (beroepOfBedrijf genoodzaaktDoorNietToerekenbareOmstandigheden : Bool) : Bool :=
  art7_601_loonVerschuldigd c beroepOfBedrijf || !genoodzaaktDoorNietToerekenbareOmstandigheden

/-- Art. 7:603 lid 3: voor gedragingen van een onderbewaarnemer is de bewaarnemer "op gelijke wijze aansprakelijk als voor eigen gedragingen". `zorgVanOnderbewaarnemer`: nam die de zorg van een goed bewaarder (7:602)
in acht? Zo niet, dan is dat zijn schuld als hulppersoon (art. 6:76), als de bewaarnemer voor hem instaat. -/
@[artikel "7:603" 3, artikel "6:76"]
def art7_603_lid3_oorzaak (staatIn zorgVanOnderbewaarnemer : Bool) : Oorzaak := { schuldHulppersoon := staatIn && !zorgVanOnderbewaarnemer }

/-- **Een fout van de onderbewaarnemer telt als een eigen fout; heeft die goed opgepast, dan is er voor hem niets te verwijten.** -/
theorem art7_603_lid3_alsEigen (s z : Bool) : (art7_603_lid3_oorzaak true z).toerekenbaar = (art7_602_oorzaak z).toerekenbaar ∧
    (art7_603_lid3_oorzaak s z).toerekenbaar = (s && !z) := by cases s <;> cases z <;> decide

/-- Art. 7:603 lid 1 en 2: gebruik en onderbewaring kunnen alleen met toestemming of op de genoemde gronden. -/
theorem art7_603_gebruik_en_onderbewaring :
    art7_603_lid1_gebruik false false = false ∧ art7_603_lid1_gebruik true false = true ∧
      art7_603_lid1_gebruik false true = true ∧
      art7_603_lid2_onderbewaring false false = false ∧ art7_603_lid2_onderbewaring false true = true ∧
      art7_603_lid2_onderbewaring true false = true := by decide

/-- Art. 7:603 lid 1 en 2: gebruik of onderbewaring is alleen geoorloofd met toestemming of op een van de andere gronden. -/
theorem art7_603_alleenAls : ∀ t n : Bool, (art7_603_lid1_gebruik t n = true → t = true ∨ n = true) ∧
    (art7_603_lid2_onderbewaring t n = true → t = true ∨ n = true) := by decide

/-- Art. 7:603 lid 3: een gratis bewaarnemer die door niet-toerekenbare omstandigheden moest onderbewaren, staat niet in voor de onderbewaarnemer. Tegen
loon, ook met een tegenprestatie anders dan geld (de lezing van `bewaarloonBedongen`), of zonder die noodzaak, staat hij wel voor hem in.
Een beroepsbewaarnemer heeft loon en staat dus ook voor hem in. -/
theorem art7_603_lid3_uitzondering :
    art7_603_lid3_staatIn bewaringVoorbeeldOmNiet false true = false ∧
      art7_603_lid3_staatIn { bewaringVoorbeeldOmNiet with tegenprestatie := .geld } false true = true ∧
      art7_603_lid3_staatIn { bewaringVoorbeeldOmNiet with tegenprestatie := .anders } false true = true ∧
      art7_603_lid3_staatIn bewaringVoorbeeldOmNiet false false = true ∧
      art7_603_lid3_staatIn bewaringVoorbeeldOmNiet true true = true := by decide

/-- Art. 7:603 lid 3, met noodzaak (`genoodzaakt` is waar), voor een tegenprestatie anders dan geld, zonder beroep. Onder de breed-lezing
van `bewaarloonBedongen` is de bewaring tegen loon en staat de bewaarnemer in voor de ander. Onder de andere lezing, alleen geld is
bewaarloon, is hij bevrijd. -/
theorem art7_603_lid3_lezingGeld :
    art7_603_lid3_staatIn { bewaringVoorbeeldOmNiet with tegenprestatie := .anders } false true = true ∧
      ((art7_601_lid1_loon false || bewaarloonGeldLezing { bewaringVoorbeeldOmNiet with tegenprestatie := .anders }) || !true) = false ∧
      ((art7_601_lid1_loon false || bewaarloonBedongen { bewaringVoorbeeldOmNiet with tegenprestatie := .anders }) || !true) = true ∧
      art7_603_lid3_staatIn bewaringVoorbeeldOmNiet false false = true := by
  decide

/-- Art. 7:603 lid 3: over alle contracten en alle Bools geldt: niet instaan voor de onderbewaarnemer vraagt een tegenprestatie `geen`, geen
beroep, en een noodzaak. Voorbehoud: dit geldt met de lezing van `bewaarloonBedongen` (een tegenprestatie die niet `geen` is, is
bewaarloon). Met `bewaarloonGeldLezing` is ook een tegenprestatie anders bevrijd, en de stelling zegt dan `tegenprestatie ≠ .geld`. -/
theorem art7_603_lid3_alleenBevrijd :
    ∀ (c : Contract) (b g : Bool), art7_603_lid3_staatIn c b g = false →
      c.tegenprestatie = .geen ∧ b = false ∧ g = true := by
  intro c b g h
  rcases c with ⟨p, t⟩
  cases t <;> cases b <;> cases g <;> simp_all [art7_603_lid3_staatIn, art7_601_loonVerschuldigd,
    art7_601_lid1_loon, bewaarloonBedongen]

/-- Art. 7:604: de vruchten die de zaak oplevert in het tijdvak tussen ontvangst en teruggave, draagt de bewaarnemer af. `vruchten`: per
vrucht de dag en het bedrag in centen. Lezing: de dag van ontvangst en de dag van teruggave tellen mee; zie de README. -/
@[artikel "7:604"]
def art7_604_afdracht (ontvangst teruggave : Dag) (vruchten : List (Dag × Nat)) : Nat :=
  vruchten.foldl (fun acc p => if ontvangst ≤ p.1 ∧ p.1 ≤ teruggave then acc + p.2 else acc) 0

/-- Art. 7:604: alleen de vruchten van het tijdvak worden afgedragen; die van vóór de ontvangst en na de teruggave niet. -/
theorem art7_604_tijdvak :
    art7_604_afdracht 10 20 [(5, 100), (10, 1), (15, 200), (20, 2), (25, 400)] = 203 := by decide

/-- Art. 7:605 lid 1: "De bewaargever kan onverwijlde teruggave en de bewaarnemer onverwijlde terugneming van de zaak vorderen." De dag is dus die van de vordering, wie van beiden ook vordert. Noemt de overeenkomst een
later tijdstip, dan geldt dat (lezing: lid 2 gaat van zo'n tijdstip uit; zie de README); een eerder tijdstip haalt de vordering niet naar voren. -/
@[artikel "7:605" 1]
def art7_605_lid1_dag (vordering : Dag) (overeengekomen : Option Dag) : Dag := max vordering (overeengekomen.getD vordering)

/-- Art. 7:605 lid 2: wegens gewichtige redenen kan de kantonrechter op verzoek van een van de partijen een van lid 1 of van de
overeenkomst afwijkend tijdstip voor de teruggave of terugneming bepalen. Niet in geval van gerechtelijke bewaring. `rechterlijk`: het tijdstip van de kantonrechter, als
hij dat heeft bepaald. `gewichtigeRedenen`: open norm (invoer). -/
@[artikel "7:605" 2]
def art7_605_lid2_tijdstip (vordering : Dag) (overeengekomen rechterlijk : Option Dag)
    (gewichtigeRedenen verzoekVanPartij gerechtelijkeBewaring : Bool) : Dag :=
  (if gewichtigeRedenen && verzoekVanPartij && !gerechtelijkeBewaring then rechterlijk else none).getD
    (art7_605_lid1_dag vordering overeengekomen)

/-- Art. 7:605 lid 2: een tijdstip van de kantonrechter wint van de overeenkomst en van lid 1, maar alleen met gewichtige redenen, op
verzoek, en niet in gerechtelijke bewaring. -/
theorem art7_605_lid2_grenzen (v r : Dag) (o : Option Dag) (g p gb : Bool) :
    art7_605_lid2_tijdstip v o none g p gb = art7_605_lid1_dag v o ∧
      art7_605_lid2_tijdstip v o (some r) g p gb = (if g = true ∧ p = true ∧ gb = false then r else art7_605_lid1_dag v o) := by
  cases g <;> cases p <;> cases gb <;> simp [art7_605_lid2_tijdstip]

/-- Art. 7:605 lid 1: zonder afspraak telt de dag van de vordering, met een latere afspraak die dag. Een afspraak die al voorbij is, verandert niets. -/
theorem art7_605_lid1_onverwijld (v : Dag) :
    art7_605_lid1_dag v none = v ∧ art7_605_lid1_dag 50 (some 100) = 100 ∧ art7_605_lid1_dag 50 (some 40) = 50 :=
  ⟨by simp [art7_605_lid1_dag], by decide, by decide⟩

/-- Art. 7:605 lid 3: de teruggave is op de plaats waar de zaak volgens de overeenkomst moet worden bewaard, tenzij de overeenkomst een
andere plaats aanwijst. -/
@[artikel "7:605" 3]
def art7_605_lid3_plaats {Plaats : Type} (bewaarplaats : Plaats) (anderePlaats : Option Plaats) : Plaats :=
  anderePlaats.getD bewaarplaats

/-- Art. 7:605 lid 3: de aangewezen plaats wint van de bewaarplaats; zonder aanwijzing geldt de bewaarplaats. -/
theorem art7_605_lid3_voorbeeld :
    art7_605_lid3_plaats (Plaats := Nat) 3 (some 7) = 7 ∧ art7_605_lid3_plaats (Plaats := Nat) 3 none = 3 := by decide

/-- Art. 7:605 lid 4: de bewaarnemer geeft de zaak terug in de staat waarin hij haar heeft ontvangen. Is de zaak zo teruggegeven
(`gelijkAanOntvangst`, een feit), dan is de prestatie op de teruggavedag nagekomen (`Tekortkoming.nagekomen`). Zo niet, dan blijft zij
openstaand. Strikt gelezen is elke andere staat niet nagekomen; zie de README. -/
@[artikel "7:605" 4]
def art7_605_lid4_nagekomen (gelijkAanOntvangst : Bool) (teruggaveDag : Dag) : Option Dag :=
  if gelijkAanOntvangst then some teruggaveDag else none

/-- Art. 7:605 lid 4 met 6:74 en 6:75: een teruggave in een andere staat laat de prestatie openstaand. Met schuld (7:602) is dat
schadeplichtig; zonder schuld niet. Is de zaak in de ontvangen staat teruggegeven, dan is er geen schadeplicht meer. -/
theorem art7_605_lid4_openstaand :
    ({ bewaringVoorbeeldTekortkoming (art7_602_oorzaak false) with nagekomen := art7_605_lid4_nagekomen false 3 }).openstaand 5 = true ∧
      ({ bewaringVoorbeeldTekortkoming (art7_602_oorzaak false) with nagekomen := art7_605_lid4_nagekomen true 3 }).openstaand 5 = false ∧
      ({ bewaringVoorbeeldTekortkoming (art7_602_oorzaak false) with nagekomen := art7_605_lid4_nagekomen false 3 }).schadeplichtig 5 = true ∧
      ({ bewaringVoorbeeldTekortkoming {} with nagekomen := art7_605_lid4_nagekomen false 3 }).schadeplichtig 5 = false ∧
      ({ bewaringVoorbeeldTekortkoming (art7_602_oorzaak false) with nagekomen := art7_605_lid4_nagekomen true 3 }).schadeplichtig 5 = false := by
  decide

/-- Art. 7:606 en 6:6 lid 2: de teruggave is ondeelbaar, dus ieder van de bewaarnemers is voor het geheel verbonden. De uitkomst is
hoofdelijk, ongeacht het aantal bewaarnemers en de toerekening. Bij één bewaarnemer is dat zonder betekenis; de aanroeper rekent met
twee of meer. Lezing: de "tenzij" van 7:606 geldt alleen voor de schadevergoeding, omdat de ondeelbaarheid de teruggave al hoofdelijk
maakt; zie de README. -/
@[artikel "7:606", artikel "6:6" 2]
def art7_606_teruggave : VerdelingAansprakelijkheid := art6_6_verdeling true none none false

/-- Art. 7:606: hoe zijn twee of meer bewaarnemers verbonden voor de schade door een tekortschieten? Hoofdelijk, "tenzij de tekortkoming aan geen van hen kan worden toegerekend"; dan is er geen schadeplicht (6:74 lid 1) en is de
uitkomst `none`. `oorzaken`: per bewaarnemer de oorzaak bij hem (6:75). -/
@[artikel "7:606", artikel "6:6" 2]
def art7_606_schade (oorzaken : List Oorzaak) : Option VerdelingAansprakelijkheid :=
  if oorzaken.any Oorzaak.toerekenbaar then
    some (art6_6_verdeling false (if 2 ≤ oorzaken.length then some .hoofdelijk else none) none false)
  else none

/-- Art. 7:606: de teruggave is hoofdelijk, en de schade ook zodra bij één van de bewaarnemers de oorzaak hem kan worden toegerekend, wie van hen dat ook is: dan staat ook de ander voor het geheel in. Bij één bewaarnemer is er niets te verdelen. -/
theorem art7_606_hoofdelijk (oorzaken : List Oorzaak) (h : 2 ≤ oorzaken.length) (ht : oorzaken.any Oorzaak.toerekenbaar = true) :
    art7_606_teruggave = .hoofdelijk ∧
      art7_606_schade oorzaken = some .hoofdelijk ∧
      art7_606_schade [art7_602_oorzaak false] = some .gelijk := ⟨rfl, by simp [art7_606_schade, ht, h, art6_6_verdeling], rfl⟩

/-- **Gaat de zaak door overmacht verloren, dan betaalt geen van de bewaarnemers iets, ook niet ieder een deel.** -/
theorem art7_606_overmacht (oorzaken : List Oorzaak) (h : ∀ o ∈ oorzaken, o.toerekenbaar = false) : art7_606_schade oorzaken = none := by
  have : oorzaken.any Oorzaak.toerekenbaar = false := by simpa using h
  simp [art7_606_schade, this]

/-- Art. 7:607 lid 2: lid 1 is niet van toepassing op registergoederen. Wat een registergoed is, volgt uit Boek 3 (art. 3:10, `Goed.registergoed`).
-/
@[artikel "7:607" 2]
def art7_607_lid2_registergoed (zaak : Object) (teboekgesteld : Bool) : Bool :=
  (Goed.zaak zaak teboekgesteld).registergoed

/-- Art. 7:607 lid 1: is een ceel of een ander stuk aan toonder of order afgegeven ter zake van een bewaarneming, dan geldt levering daarvan
vóór de aflevering van de zaken als levering van die zaken. Lid 2 sluit registergoederen uit. -/
@[artikel "7:607" 1, artikel "7:607" 2]
def art7_607_lid1_leveringZaken (c : Contract) (zaak : Object) (teboekgesteld aanToonderOfOrder leverdVoorAflevering : Bool) : Bool :=
  art7_600_bewaarneming c zaak && aanToonderOfOrder && leverdVoorAflevering && !art7_607_lid2_registergoed zaak teboekgesteld

/-- Art. 7:607: een stuk aan toonder dat vóór de aflevering is geleverd, geldt als levering van een roerende zaak in bewaring, niet van
een registergoed. -/
theorem art7_607_voorbeelden :
    art7_607_lid1_leveringZaken bewaringVoorbeeldOmNiet {} false true true = true ∧
      art7_607_lid1_leveringZaken bewaringVoorbeeldOmNiet {} true true true = false ∧
      art7_607_lid1_leveringZaken bewaringVoorbeeldOmNiet { grond := true } false true true = false ∧
      art7_607_lid1_leveringZaken bewaringVoorbeeldOmNiet {} false false true = false ∧
      art7_607_lid1_leveringZaken bewaringVoorbeeldOmNiet {} false true false = false := by decide

/-- Art. 7:608 lid 4: de grens van de leden 1 tot en met 3 kan niet worden ingeroepen door wie bij het sluiten van de overeenkomst waardoor hij de zaak ontving, wist of had
behoren te weten dat zijn wederpartij "jegens degene door wie hij werd aangesproken" niet bevoegd was de zaak aan hem in bewaring te geven. Het gaat dus om de bevoegdheid tegenover deze eiser. -/
@[artikel "7:608" 4]
def art7_608_lid4_inroepbaar (wistOfBehoordeTeWeten : Bool) : Bool := !wistOfBehoordeTeWeten

/-- De grens van 7:608 lid 1 tot en met 3: de aansprakelijkheid buiten overeenkomst (art. 6:162, hier gerekend met de gedraging, de schuld,
de toerekening en de schade) gaat niet verder dan die als wederpartij uit de overeenkomst (`schadeplichtig`, art. 6:74). `wistOfBehoorde`: de kennis van
lid 4 (`art7_608_lid4_inroepbaar`); dan geldt alleen de aansprakelijkheid buiten overeenkomst. -/
def art7_608_grens (g : Gedraging) (schuld voorZijnRekening schade : Bool) (wistOfBehoorde : Bool)
    (t : Tekortkoming) (d : Dag) : Bool :=
  art6_162_lid1_schadevergoeding g (art6_162_lid3_toerekenbaar schuld voorZijnRekening) schade &&
    (!art7_608_lid4_inroepbaar wistOfBehoorde || t.schadeplichtig d)

/-- Art. 7:608 lid 1: een onderbewaarnemer die door een bewaargever buiten overeenkomst voor de geleden schade wordt aangesproken, is
niet verder aansprakelijk dan als wederpartij bij de overeenkomst waarbij de bewaargever de zaak in bewaring gaf. `t`: de tekortkoming van
de onderbewaarnemer, gerekend als was hij bewaarnemer. -/
@[artikel "7:608" 1]
def art7_608_lid1_onderbewaarnemerTegenBewaargever (g : Gedraging) (schuld voorZijnRekening schade : Bool) (wistOfBehoorde : Bool)
    (t : Tekortkoming) (d : Dag) : Bool :=
  art7_608_grens g schuld voorZijnRekening schade wistOfBehoorde t d

/-- Art. 7:608 lid 2: een bewaarnemer die buiten overeenkomst door een derde wordt aangesproken, wanneer die derde geen bewaargever is.
Die derde is hier de eiser. De bewaarnemer is niet verder aansprakelijk dan als wederpartij van de bewaargever uit de met deze gesloten
overeenkomst. -/
@[artikel "7:608" 2]
def art7_608_lid2_derde (g : Gedraging) (schuld voorZijnRekening schade : Bool) (wistOfBehoorde : Bool)
    (t : Tekortkoming) (d : Dag) : Bool :=
  art7_608_grens g schuld voorZijnRekening schade wistOfBehoorde t d

/-- Art. 7:608 lid 3: een onderbewaarnemer die door zo'n derde, de eiser van lid 2, wordt aangesproken, is niet verder aansprakelijk dan
als bewaarnemer op grond van lid 2. -/
@[artikel "7:608" 3]
def art7_608_lid3_onderbewaarnemer (g : Gedraging) (schuld voorZijnRekening schade : Bool) (wistOfBehoorde : Bool)
    (t : Tekortkoming) (d : Dag) : Bool :=
  art7_608_lid2_derde g schuld voorZijnRekening schade wistOfBehoorde t d

/-- Art. 7:608 lid 1 en 4: de grens van de overeenkomst geldt alleen als zij inroepbaar is. Een onderbewaarnemer die de zorg in acht nam
(7:602) is als wederpartij niet aansprakelijk, dus valt een gegronde vordering buiten overeenkomst bij hem weg, tenzij hij de grens niet
kan inroepen. -/
theorem art7_608_grens_voorbeelden :
    art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = true ∧
      art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak true)) 5 = false ∧
      art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true true (bewaringVoorbeeldTekortkoming (art7_602_oorzaak true)) 5 = true ∧
      art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag false false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = false ∧
      art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false false false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = false ∧
      art7_608_lid4_inroepbaar true = false ∧ art7_608_lid4_inroepbaar false = true := by decide

/-- Art. 7:608 lid 1 met 6:74 en 6:83, voor de voorbeeldtekortkoming: op dag 0 is de termijn nog niet verstreken, dus is er geen verzuim, geen
schadeplicht als wederpartij en geen aansprakelijkheid buiten overeenkomst. Vanaf dag 1 wel. Het algemene geval staat in
`schadeplichtig_zonder_verzuim`. -/
theorem art7_608_pas_na_verzuim :
    art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 0 = false ∧
      art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 1 = true := by
  decide

/-- Art. 6:74 lid 2 en 6:80 lid 1 in het model van `Tekortkoming.schadeplichtig`: zonder blijvende onmogelijkheid en zonder vervroeging is
een tekortkoming pas schadeplichtig als zij in verzuim is. -/
theorem schadeplichtig_zonder_verzuim :
    ∀ (t : Tekortkoming) (d : Dag), t.onmogelijk = none → t.vervroeging = none → t.inVerzuim d = false →
      t.schadeplichtig d = false := by
  intro t d h1 h2 h3
  simp [Tekortkoming.schadeplichtig, Tekortkoming.vervroegd, h1, h2, h3]

/-- Art. 7:608 lid 3: de onderbewaarnemer krijgt dezelfde grens als lid 2: met een zorgvuldige bewaarder niet aansprakelijk, met een fout wel. -/
theorem art7_608_lid3_voorbeeld :
    art7_608_lid3_onderbewaarnemer bewaringVoorbeeldGedrag true false true false
        (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = true ∧
      art7_608_lid3_onderbewaarnemer bewaringVoorbeeldGedrag true false true false
        (bewaringVoorbeeldTekortkoming (art7_602_oorzaak true)) 5 = false := by decide

/-- Art. 7:608 lid 4: is de grens niet inroepbaar, dan telt de vordering buiten overeenkomst onverkort, ook als de onderbewaarnemer de zorg
wel in acht nam (de stelling geldt voor elke tekortkoming `t`). -/
theorem art7_608_niet_inroepbaar :
    ∀ (t : Tekortkoming) (d : Dag), art7_608_lid1_onderbewaarnemerTegenBewaargever bewaringVoorbeeldGedrag true false true true t d = true ∧
      art7_608_lid2_derde bewaringVoorbeeldGedrag true false true true t d = true ∧
      art7_608_lid3_onderbewaarnemer bewaringVoorbeeldGedrag true false true true t d = true := by
  intro t d
  simp [art7_608_lid1_onderbewaarnemerTegenBewaargever, art7_608_lid2_derde, art7_608_lid3_onderbewaarnemer, art7_608_grens, art7_608_lid4_inroepbaar, art6_162_lid1_schadevergoeding, art6_162_lid2_onrechtmatig,
    art6_162_lid3_toerekenbaar, bewaringVoorbeeldGedrag]

/-- Art. 7:609 lid 1: de hotelhouder is als bewaarnemer aansprakelijk voor beschadiging of verlies van zaken die een gast met intrek in het
hotel heeft meegebracht. Zonder gast met intrek, of zaken die niet zijn meegebracht, geldt het niet. -/
@[artikel "7:609" 1]
def art7_609_lid1_zaak (gastMetIntrek zaakMeegebracht : Bool) : Bool := gastMetIntrek && zaakMeegebracht

/-- Art. 7:609 lid 2: de hotelhouder is niet aansprakelijk voor gedragingen van personen die de gast zelf in het hotel heeft meegebracht of
uitgenodigd, en voor schade door zaken die de gast zelf heeft meegebracht. -/
@[artikel "7:609" 2]
def art7_609_lid2_uitgesloten (gedragVanMeegebrachteOfUitgenodigde schadeDoorZakenVanGast : Bool) : Bool :=
  gedragVanMeegebrachteOfUitgenodigde || schadeDoorZakenVanGast

/-- Art. 7:609 lid 1 en 2: aansprakelijk als bewaarnemer voor zaken van lid 1, als de tekortkoming in de teruggave schadeplichtig is
(art. 6:74, zie `Tekortkoming.schadeplichtig`) en lid 2 de hotelhouder niet bevrijdt (`uitgesloten`). -/
@[artikel "7:609" 1, artikel "7:609" 2]
def art7_609_aansprakelijk (gastMetIntrek zaakMeegebracht uitgesloten : Bool) (t : Tekortkoming) (d : Dag) : Bool :=
  art7_609_lid1_zaak gastMetIntrek zaakMeegebracht && t.schadeplichtig d && !uitgesloten

/-- **Een hotel staat in voor de koffer van een gast, maar niet als diens eigen bezoeker hem vernielt of zijn eigen spullen de schade doen.** -/
theorem art7_609_aansprakelijkheid (v z : Bool) :
    art7_609_aansprakelijk true true (art7_609_lid2_uitgesloten v z) (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = (!v && !z) ∧
      art7_609_aansprakelijk false true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = false ∧
      art7_609_aansprakelijk true false false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)) 5 = false ∧
      art7_609_aansprakelijk true true false (bewaringVoorbeeldTekortkoming (art7_602_oorzaak true)) 5 = false := by
  cases v <;> cases z <;> decide

/-- Art. 7:609 lid 3: de hotelhouder heeft op de zaken van lid 1 een retentierecht voor logies, kost, consumpties en diensten. Het model is
`Retentie` (art. 3:290 en 3:293): de zaken van lid 1 zijn het wettelijk geval, de vordering is het openstaande bedrag. `zorgkosten`: noodzakelijke kosten van de zorg voor de zaak, waarvoor art. 3:293 elk retentierecht ook geeft. `grondslag`: of de overeenkomst met de gast een overeenkomst met betrekking tot deze zaak is, en of hij die mocht sluiten; dat telt alleen tegen een ouder recht van een ander (art. 3:291 lid 2). Bedragen in centen. -/
@[artikel "7:609" 3]
def art7_609_lid3_retentie (gastMetIntrek zaakMeegebracht inMacht : Bool) (logies kost consumpties diensten : Nat)
    (vorderingOntstaan inMachtSinds : Dag) (zorgkosten : Nat := 0) (grondslag : Retentiegrondslag := .anders) : Retentie :=
  { wettelijkGeval := art7_609_lid1_zaak gastMetIntrek zaakMeegebracht, inMacht := inMacht,
    openstaand := logies + kost + consumpties + diensten, zorgkosten := zorgkosten,
    vorderingOntstaan := vorderingOntstaan, inMachtSinds := inMachtSinds, grondslag := grondslag }

/-- Art. 7:609 lid 3: het retentierecht van de hotelhouder bestaat alleen voor zaken van de gast met intrek, die hij in zijn macht heeft,
en alleen zolang er iets openstaat of er noodzakelijke zorgkosten zijn (3:293). Het openstaande bedrag is de som van de vier posten. De gast zelf moet dus wachten, maar de eigenaar van een geleende koffer alleen als art. 3:291 lid 2 hem bindt. -/
theorem art7_609_lid3_retentie_voorbeelden :
    (art7_609_lid3_retentie true true true 100 0 0 0 1 1).magOpschorten = true ∧
      (art7_609_lid3_retentie false true true 100 0 0 0 1 1).magOpschorten = false ∧
      (art7_609_lid3_retentie true false true 100 0 0 0 1 1).magOpschorten = false ∧
      (art7_609_lid3_retentie true true false 100 0 0 0 1 1).magOpschorten = false ∧
      (art7_609_lid3_retentie true true true 0 0 0 0 1 1).magOpschorten = false ∧
      (art7_609_lid3_retentie true true true 0 0 0 40 1 1).magOpschorten = true ∧
      (art7_609_lid3_retentie true true true 0 0 0 0 1 1 15).magOpschorten = true ∧
      (art7_609_lid3_retentie true true true 10 20 30 40 1 1).openstaand = 100 ∧
      (art7_609_lid3_retentie true true true 100 0 0 0 5 5).werktTegen .schuldenaar = true ∧
      (art7_609_lid3_retentie true true true 100 0 0 0 5 5).werktTegen (.rechthebbende 1) = false ∧
      (art7_609_lid3_retentie true true true 100 0 0 0 5 5 0 (.overeenkomst false true)).werktTegen (.rechthebbende 1) = true := by decide

end Wetgeving.BurgerlijkWetboek
