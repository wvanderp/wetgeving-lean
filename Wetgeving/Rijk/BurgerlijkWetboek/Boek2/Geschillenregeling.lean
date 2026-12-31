import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.EigenAandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Vaststelling

/-!
# Burgerlijk Wetboek Boek 2, titel 8 afdeling 1: de geschillenregeling (art. 2:336–2:343c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:342a is vervallen; er is geen regel voor. De ondernemingskamer van het gerechtshof Amsterdam is hier geen type. Haar oordelen
(over open normen, over de noodzaak van een maatregel, over de billijkheid) zijn invoer: de regel zegt wat volgt als zij er één heeft gegeven.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:336a lid 2 ("voor zover certificaten door anderen worden gehouden"): het verzoek mag voor het deel van de aandelen waarvoor de
  voorwaarde geldt. `Verzoeker.mag` geeft dat aantal. Een beheerder vraagt het voor de beheerde aandelen waarvoor is ingestemd.
  Alleen die aandelen tellen mee voor het derde deel van lid 1, want alleen daarvoor is er een verzoek.
- Art. 2:337 lid 1 ("voorzover"): de afwijking wordt als geheel getoetst. Open punt: een deel dat wel kan, is niet uitgewerkt; de regels kennen
  geen onderdelen van een afwijking.
- Art. 2:340 lid 3 ("voorzover ... tot een kennelijk onredelijke prijs"): open punt. De tekst geeft geen maat voor het onredelijke deel van de
  prijs; het beding telt geheel of niet.
- Art. 2:343 lid 1, derde zin ("voorzover artikel 98 of 207 ... in de weg staat"): "voorzover" gaat over het aantal aandelen: toegewezen wordt het
  grootste aantal dat de vennootschap voor de vastgestelde prijs per aandeel mag verkrijgen (`grootsteAantal`). Andere lezing: alles of niets.
  De grens van de helft (art. 2:98 lid 2, tweede zin) geldt alleen voor genoteerde nv's, en die vallen buiten deze afdeling (art. 2:336).
  Bij de bv telt ook art. 2:207a mee, dat het verkrijgen van het laatste stemgerechtigde aandeel nietig maakt; dit lid noemt het niet.
- Art. 2:336a lid 7: splitsen kan alleen als er een vordering van lid 6 is; het verzoek alleen is niet te splitsen.
- Art. 2:338 lid 1 ("tot de dag waarop de beschikking onherroepelijk is"): het verbod geldt tot die dag, niet tot en met.
  De betekening telt mee op de dag zelf.
- Art. 2:339 lid 3 ("indien ... alsmede indien"): de twee gronden zijn alternatieven. Lezing met "en": beide moeten gelden.
- Art. 2:340 lid 1: de tekst zegt niets over een hogere voorziening tegen de prijsbeschikking. Art. 2:341a lid 1 gaat ervan uit dat
  er een is; daarom is die hier open.
- Art. 2:341a en 2:343b: de "beschikking als bedoeld in art. 2:343a lid 1" is de prijsbeschikking.
- Art. 2:341 lid 1 en 2:341a lid 1 noemen alleen de beschikking van art. 2:340 lid 1. Zonder deskundigen staat de prijs in de beschikking van lid 2; die
  telt hier net zo. Naar de letter was er dan geen termijn om te leveren (zie BEVINDINGEN.md).
- Art. 2:343c lid 3, "lid 6": lid 6 van art. 2:343, niet van art. 2:343c (dat geen lid 6 heeft).
- Art. 2:341 lid 2 en 2:343a lid 2: "onverwijld" is geen termijn en niet als termijn uitgewerkt.
- Art. 2:343 lid 1 ("verkrijging in de weg staat"), nv en bv: de machtiging van art. 2:98 lid 4, en "een daarmee vergelijkbaar statutair voorschrift", worden
  als vervuld gedacht. Een grens in de statuten telt alleen voor zover zij op de dag van het verzoek gold én nog geldt, en een
  verhoging van de statutaire reserves na het verzoek telt niet. Een wijziging na het verzoek ten nadele van de verzoeker telt dus niet mee; een die hem ten goede komt, wel.
- Art. 2:341 lid 1 ("geschiedt nadat"): een verklaring of onherroepelijkheid op de dag van betekening telt mee (`≤`). De strikte lezing
  (alleen op een eerdere dag) zou `≤` vervangen door `<`; op dagniveau beslist de tekst dat niet.
- Art. 2:341 lid 1 ("tenzij anders wordt overeengekomen"): de verdeling naar evenredigheid geldt zonder die afspraak. Met een afspraak geeft de
  wet geen verdeling (`none`).
- Art. 2:339 lid 2 en 3: een waardebeding of maatstaf waarop volgens art. 2:337 lid 1 geen beroep kan worden gedaan, telt ook hier niet. De leden noemen
  die toets niet zelf.
- Art. 2:341 lid 3 en 2:343a lid 3: vallen aandelen terug onder lid 1, dan zegt de wet niet vanaf wanneer de twee weken lopen; de betekening is dan al
  meer dan een maand geleden. Wij rekenen vanaf de dag waarop de terugval vaststaat, zoals lid 5 dat doet.
- "Tegen gelijktijdige betaling": wie moet leveren, hoeft dat alleen als hem betaling wordt aangeboden, en omgekeerd.
- "Zoveel mogelijk naar evenredigheid" (art. 2:341 en 2:343a): hele aandelen, naar beneden afgerond. Over de rest zegt de wet niets.
- Art. 2:338 lid 1 en 2: na de toewijzing beslist alleen lid 2, zodat de levering volgens art. 2:341 niet op het verbod van lid 1 stuit.
- Art. 2:343c lid 2 ("voorzover partijen niet eenstemmig zijn"): per aanwijzing afzonderlijk (waarderingsmaatstaf, datum, overige
  omstandigheden); `art2_343c_lid2_beslist` geeft per aanwijzing wie beslist.

De regels van art. 2:343 lid 2 en 2:343c lid 3 zijn met `attribute` aan de bestaande regels gehangen; de tekst noemt die regels
daar, niet opnieuw.

Zonder eigen regel, want het zijn aanwijzingen voor de rechter zonder uitkomst om mee te rekenen: gesplitste zaken gaan verder "in de stand waarin zij
zich bevinden" (art. 2:336a lid 7, tweede zin) en een verzoek om een voorlopige voorziening krijgt "de meeste spoed" (art. 2:338 lid 3, derde zin).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gedeeld -/

/-- Of tegen een beschikking van de ondernemingskamer nog een hogere voorziening openstaat. -/
inductive HogereVoorziening where
  | mogelijk
  | uitgesloten
  deriving DecidableEq, Repr

/-- Wie een verzoek doet of wie wordt bevolen: een aandeelhouder of een certificaathouder (art. 2:343 lid 6 en 2:343a lid 8). -/
inductive Houder where
  | aandeelhouder
  | certificaathouder
  deriving DecidableEq, Repr

/-! ## Toepassingsbereik (art. 2:336) -/

/-- Art. 2:336: deze afdeling geldt voor de bv en de nv, tenzij hun aandelen of certificaten zijn toegelaten tot de ruime kring
(`Notering.ruim`: een gereglementeerde markt, een multilaterale handelsfaciliteit of een vergelijkbaar systeem uit een staat die geen lidstaat is). -/
@[artikel "2:336"]
def art2_336_van (r : Rechtsvorm) (n : Notering) : Bool :=
  (r == .beslotenVennootschap || r == .naamlozeVennootschap) && !n.ruim

/-- **Een nv op een handelsfaciliteit of op de beurs valt er niet onder; een niet-genoteerde bv of nv wel, en een stichting nooit.**
Telde men alleen de smalle kring (`Notering.beurs`), dan viel de nv op de handelsfaciliteit er ten onrechte wel onder. -/
theorem art2_336_kringen : art2_336_van .naamlozeVennootschap .multilateraleHandelsfaciliteit = false ∧
    art2_336_van .naamlozeVennootschap .gereglementeerdeMarkt = false ∧ art2_336_van .naamlozeVennootschap .geen = true ∧
    art2_336_van .beslotenVennootschap .geen = true ∧ art2_336_van .stichting .geen = false := by decide

/-! ## Uitstoting op verzoek van een derde van het kapitaal (art. 2:336a) -/

/-- De verzoekers samen en het geplaatste kapitaal, beide als nominaal bedrag. Welke aandelen meetellen, zegt art. 2:24d (`Verzoekersbelang.van`). -/
structure Verzoekersbelang where
  kapitaal : Nat
  geplaatst : Nat
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 1 en 2:342 lid 1: de verzoekers verschaffen samen ten minste een derde van het geplaatste kapitaal. -/
@[artikel "2:336a" 1, artikel "2:342" 1]
def art2_336a_lid1_derde (v : Verzoekersbelang) : Bool := decide (v.geplaatst ≤ 3 * v.kapitaal)

/-- Wie het verzoek van art. 2:336a lid 1 of 2:342 lid 1 indient. -/
@[artikel "2:336a" 2]
inductive Verzoeker where
  /-- De vennootschap of een dochter van haar. -/
  | vennootschapOfDochter
  /-- Een aandeelhouder. `anderenHouden`: de vennootschap of een dochter houdt certificaten van zijn aandelen, en van dit aantal zijn de certificaten bij
  anderen. `ingestemd`: hij is aandeelhouder ten titel van beheer, en voor dit aantal door hem beheerde aandelen hebben "de desbetreffende
  certificaathouders" tevoren ingestemd. `none`: dat geval doet zich niet voor. Doen beide zich voor, dan telt `ingestemd` alleen aandelen waarvan de
  certificaten bij anderen zijn. -/
  | aandeelhouder (anderenHouden ingestemd : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 2: voor hoeveel van zijn `aantal` aandelen iemand het verzoek kan indienen. De vennootschap of een dochter kan het nooit. Wie aandelen
houdt waarvan de vennootschap of een dochter certificaten heeft, kan het voor zover die certificaten bij anderen zijn. Een beheerder kan het alleen voor
aandelen die hij beheert en waarvoor tevoren is ingestemd. De twee beperkingen kunnen samen gelden. -/
@[artikel "2:336a" 2]
def Verzoeker.mag : Verzoeker → Nat → Nat
  | .vennootschapOfDochter, _ => 0
  | .aandeelhouder anderenHouden ingestemd, aantal => min (min aantal (anderenHouden.getD aantal)) (ingestemd.getD aantal)

/-- De aandelen van een houder in het geplaatste kapitaal. -/
structure Aandelenpakket where
  aantal : Nat
  nominaal : Nat := 1
  stem : StemrechtVoorTelling := .stemgerechtigd

/-- Art. 2:24d met art. 2:336a lid 2: het belang waarmee voor `artikelnummer` wordt gerekend. Aandelen zonder stem tellen niet mee, maar statutair stemloze
bv-aandelen voor art. 2:336a lid 1 wel; art. 2:342 staat niet in de rij van art. 2:24d lid 2. Van de verzoekers telt alleen wat zij volgens lid 2 mogen
inbrengen; in het geplaatste kapitaal tellen al hun aandelen. -/
@[artikel "2:24d" 1, artikel "2:24d" 2, artikel "2:336a" 1, artikel "2:336a" 2, artikel "2:342" 1]
def Verzoekersbelang.van (artikelnummer : String) (verzoekers : List (Verzoeker × Aandelenpakket)) (overige : List Aandelenpakket) : Verzoekersbelang :=
  let telt := fun (p : Aandelenpakket) => p.stem.teltMee artikelnummer
  let alles := (verzoekers.map (·.2) ++ overige).filter telt
  { kapitaal := ((verzoekers.filter fun v => telt v.2).map fun v => v.1.mag v.2.aantal * v.2.nominaal).sum
    geplaatst := (alles.map fun p => p.aantal * p.nominaal).sum }

/-- **Statutair stemloze bv-aandelen tellen mee voor de uitstoting (2:336a lid 1), maar niet voor het stemrecht (2:342 lid 1).** Wie er 40 van de 100
heeft, kan het eerste vragen en het tweede niet. -/
theorem art2_336a_342_stemloos :
    let v := fun a => Verzoekersbelang.van a [(.aandeelhouder none none, { aantal := 40, stem := .statutairStemloosBv })] [{ aantal := 60 }]
    v "336a lid 1" = ⟨40, 100⟩ ∧ v "342 lid 1" = ⟨0, 60⟩ ∧
    art2_336a_lid1_derde (v "336a lid 1") = true ∧ art2_336a_lid1_derde (v "342 lid 1") = false := by decide

/-- Art. 2:336a lid 1: de ondernemingskamer kan bevelen dat een aandeelhouder zijn aandelen overdraagt (art. 2:341) als de verzoekers, met wat zij volgens
lid 2 mogen inbrengen, een derde van het kapitaal verschaffen, en zijn gedragingen het belang van de vennootschap zodanig schaden "of hebben geschaad"
dat zijn aandeelhouderschap in redelijkheid niet kan worden geduld. `zodanigOnduldbaar` is dat oordeel: invoer. -/
@[artikel "2:336a" 1, artikel "2:336a" 2]
def art2_336a_lid1_bevelen (verzoekers : List (Verzoeker × Aandelenpakket)) (overige : List Aandelenpakket) (zodanigOnduldbaar : Bool) : Bool :=
  let v := Verzoekersbelang.van "336a lid 1" verzoekers overige
  decide (0 < v.kapitaal) && art2_336a_lid1_derde v && zodanigOnduldbaar

/-- Hoe de verweerders worden opgeroepen. -/
inductive Oproepvorm where
  /-- Door de griffier bij gewone brief, zoals art. 271 Rv voorschrijft. -/
  | gewoneBrief
  /-- Bij exploot, zoals art. 2:336a lid 3 voorschrijft. -/
  | exploot
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 3: de ondernemingskamer beveelt in ieder geval de oproeping van de verweerders, bij exploot en niet bij brief van de griffier.
`verweerders`: het aantal. Zonder verweerders is er niemand om op te roepen (`none`). -/
@[artikel "2:336a" 3]
def art2_336a_lid3_oproep (verweerders : Nat) : Option Oproepvorm :=
  if 0 < verweerders then some .exploot else none

vereist WetboekVanBurgerlijkeRechtsvordering art "271" voor art2_336a_lid3_oproep omdat "lid 3 wijkt af van de oproeping door de griffier bij gewone brief"
vereist WetboekVanBurgerlijkeRechtsvordering art "279" voor art2_336a_lid3_oproep omdat "onverminderd art. 279 Rv"

/-- Art. 2:336a lid 4: iedere belanghebbende kan een verweerschrift indienen "tot een door de ondernemingskamer bepaald tijdstip voorafgaand aan de
aanvang van de mondelinge behandeling". `ingediend`, `tijdstip` en `aanvang`: momenten, bijvoorbeeld in minuten. Een tijdstip dat niet voor de aanvang
ligt, is geen geldige grens. -/
@[artikel "2:336a" 4]
def art2_336a_lid4_verweerschrift (belanghebbende : Bool) (ingediend tijdstip aanvang : Nat) : Bool :=
  belanghebbende && decide (tijdstip < aanvang) && decide (ingediend < tijdstip)

vereist WetboekVanBurgerlijkeRechtsvordering art "282" lid 1 voor art2_336a_lid4_verweerschrift omdat "lid 4 wijkt af van de termijn voor het verweerschrift"

/-- Wie op zich neemt maatregelen te treffen (art. 2:336a lid 5 en 2:343 lid 5). -/
inductive Maatregelnemer where
  | vennootschap
  /-- Een andere aandeelhouder dan wie de uittreding van art. 2:343 vraagt. -/
  | medeAandeelhouder
  /-- De aandeelhouder die de uittreding vraagt. -/
  | uittreder
  | buitenstaander
  deriving DecidableEq, Repr

/-- Wiens nadeel de maatregelen zoveel mogelijk ongedaan maken of beperken. -/
inductive NadeelVan where
  | vennootschap
  | uittreder
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 5: de ondernemingskamer kan haar beslissing aanhouden, voor een termijn die zij bepaalt, als de vennootschap of een of meer
aandeelhouders maatregelen op zich nemen die "het nadeel dat de vennootschap lijdt" zoveel mogelijk ongedaan maken of beperken. -/
@[artikel "2:336a" 5]
def art2_336a_lid5_aanhouden (door : Maatregelnemer) (beperktNadeelVan : List NadeelVan) : Bool :=
  door != .buitenstaander && beperktNadeelVan.contains .vennootschap

/-- Art. 2:343 lid 5: bij uittreding gaat het om "het nadeel dat de aandeelhouder lijdt", en om maatregelen van de vennootschap of van
mede-aandeelhouders. -/
@[artikel "2:343" 5]
def art2_343_lid5_aanhouden (door : Maatregelnemer) (beperktNadeelVan : List NadeelVan) : Bool :=
  (door == .vennootschap || door == .medeAandeelhouder) && beperktNadeelVan.contains .uittreder

/-- **Bij uitstoting telt het nadeel van de vennootschap, bij uittreding dat van de aandeelhouder.** Wie alleen het ene beperkt, krijgt in de andere
procedure geen aanhouding, en wie zelf wil uittreden kan haar niet met eigen maatregelen uitlokken. -/
theorem art2_336a_343_aanhouden : art2_336a_lid5_aanhouden .vennootschap [.vennootschap] = true ∧
    art2_336a_lid5_aanhouden .medeAandeelhouder [.vennootschap] = true ∧ art2_336a_lid5_aanhouden .vennootschap [.uittreder] = false ∧
    art2_336a_lid5_aanhouden .buitenstaander [.vennootschap] = false ∧ art2_343_lid5_aanhouden .vennootschap [.uittreder] = true ∧
    art2_343_lid5_aanhouden .medeAandeelhouder [.uittreder] = true ∧ art2_343_lid5_aanhouden .vennootschap [.vennootschap] = false ∧
    art2_343_lid5_aanhouden .uittreder [.uittreder] = false ∧ art2_343_lid5_aanhouden .buitenstaander [.uittreder] = false := by decide

/-- Art. 2:336a lid 6: de ondernemingskamer behandelt ook vorderingen die samenhangen met de gedragingen van lid 1, tussen dezelfde partijen
of tussen een van hen en de vennootschap. Die kunnen met een verzoekschrift worden ingediend. -/
@[artikel "2:336a" 6]
def art2_336a_lid6_samenhang (samenhangend zelfdePartijen partijMetVennootschap : Bool) : Bool :=
  samenhangend && (zelfdePartijen || partijMetVennootschap)

/-- Art. 2:336a lid 7: de ondernemingskamer kan een zaak splitsen als het verzoek en de vorderingen van lid 6 zich naar haar oordeel niet
lenen voor gezamenlijke behandeling in één feitelijke instantie. `vorderingLid6`: er is zo'n vordering; zonder die vordering is er niets
te splitsen (lezing, zie de kop). `oordeel`: invoer. -/
@[artikel "2:336a" 7]
def art2_336a_lid7_splitsen (vorderingLid6 oordeel : Bool) : Bool := vorderingLid6 && oordeel

vereist WetboekVanBurgerlijkeRechtsvordering art "71" lid 4 voor art2_336a_lid7_splitsen omdat "de beslissing tot splitsing vermeldt hoe partijen verschijnen en welk griffierecht zij betalen"

/-- **Een derde is precies een derde: 33 van de 100 is te weinig, 34 genoeg, en 100 van 300 ook.** -/
theorem art2_336a_derde : art2_336a_lid1_derde ⟨33, 100⟩ = false ∧ art2_336a_lid1_derde ⟨34, 100⟩ = true ∧
    art2_336a_lid1_derde ⟨100, 300⟩ = true := by decide

/-- **De vennootschap en haar dochter kunnen het nooit vragen; een beheerder alleen voor de aandelen waarvoor is ingestemd, en wie certificaten bij de
vennootschap heeft alleen voor de andere.** Het gaat nooit om meer aandelen dan hij heeft. -/
theorem art2_336a_verzoeker : Verzoeker.mag .vennootschapOfDochter 10 = 0 ∧ Verzoeker.mag (.aandeelhouder none (some 0)) 10 = 0 ∧
    Verzoeker.mag (.aandeelhouder none (some 6)) 10 = 6 ∧ Verzoeker.mag (.aandeelhouder (some 4) none) 10 = 4 ∧
    Verzoeker.mag (.aandeelhouder (some 12) none) 10 = 10 ∧ Verzoeker.mag (.aandeelhouder (some 4) (some 0)) 10 = 0 ∧
    Verzoeker.mag (.aandeelhouder none none) 10 = 10 := by decide

/-! ## Afwijken van de regeling (art. 2:337) -/

/-- Art. 2:337 lid 1: op een afwijking van deze afdeling in de statuten of een overeenkomst "kan ... geen beroep worden gedaan", voor zover zij de
overdracht onmogelijk of uiterst bezwaarlijk maakt. Zij is dus niet nietig, maar niet in te roepen. `maaktOnmogelijkOfBezwaarlijk`: dat is het geval. Lezing: de afwijking wordt als geheel getoetst. -/
@[artikel "2:337" 1]
def art2_337_lid1_werkt (maaktOnmogelijkOfBezwaarlijk : Bool) : Bool := !maaktOnmogelijkOfBezwaarlijk

/-- Hoe een geschil wordt beslecht: door de ondernemingskamer of door arbitrage. -/
inductive Forum where
  | ondernemingskamer
  | arbitrage
  deriving DecidableEq, Repr

/-- Art. 2:337 lid 2: de statuten of een overeenkomst kunnen bepalen dat geschillen als in deze afdeling bedoeld aan arbitrage worden onderworpen. -/
@[artikel "2:337" 2]
def art2_337_lid2_forum (arbitrageBeding : Bool) : Forum :=
  if arbitrageBeding then .arbitrage else .ondernemingskamer

/-- **Met een arbitragebeding gaat het geschil naar arbiters, anders naar de ondernemingskamer; op een afwijking die de overdracht onmogelijk maakt, kan geen
beroep worden gedaan, op een andere wel.** -/
theorem art2_337_arbitrage : art2_337_lid2_forum true = .arbitrage ∧ art2_337_lid2_forum false = .ondernemingskamer ∧
    art2_337_lid1_werkt true = false ∧ art2_337_lid1_werkt false = true := by decide

/-! ## Het verbod na de oproeping (art. 2:338) -/

/-- Art. 2:338 lid 1: vanaf de betekening van het verzoekschrift tot de dag waarop de beschikking onherroepelijk wordt, mag de verweerder
zijn aandelen niet vervreemden, verpanden of met vruchtgebruik belasten, tenzij de verzoekers toestemmen. `betekend` en `onherroepelijk`
zijn de data. Lezing: de dag van onherroepelijkheid telt niet meer mee. `toegestaan`: de verzoekers of de ondernemingskamer hebben
toestemming gegeven. -/
@[artikel "2:338" 1]
def art2_338_lid1_verbod (betekend onherroepelijk : Option Dag) (op : Dag) (toegestaan : Bool) : Bool :=
  !toegestaan && betekend.any (· ≤ op) && onherroepelijk.all (op < ·)

/-- Art. 2:338 lid 1, tweede zin: weigeren de verzoekers toestemming, dan kan de ondernemingskamer op verzoek van de verweerder toestemming
verlenen als die bij de rechtshandeling een redelijk belang heeft. `verzocht`: de verweerder heeft erom gevraagd; zonder dat verzoek geeft de
ondernemingskamer geen toestemming. -/
@[artikel "2:338" 1]
def art2_338_lid1_okToestemming (verzoekersWeigeren verzocht redelijkBelang : Bool) : Bool :=
  verzoekersWeigeren && verzocht && redelijkBelang

/-- Art. 2:338 lid 1, laatste zin: tegen de beslissing van de ondernemingskamer over die toestemming staat geen hogere voorziening open. -/
@[artikel "2:338" 1]
def art2_338_lid1_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- Art. 2:338 lid 1 en 2: of de verweerder zijn aandelen kan overdragen. Voor de toewijzing beslist het verbod van lid 1 (`verbod`); daarna kan het
"slechts ... met inachtneming van de artikelen 339 tot en met 341" (`volgensAfdeling`), ook als de verzoekers iets anders goedvinden. -/
@[artikel "2:338" 2]
def art2_338_lid2_overdracht (verbod toegewezen volgensAfdeling : Bool) : Bool := if toegewezen then volgensAfdeling else !verbod

/-- Art. 2:338 lid 3: de ondernemingskamer kan een voorlopige voorziening treffen, die werkt tot het tijdstip van de overdracht.
`overdracht`: die dag, als zij al bekend is. -/
@[artikel "2:338" 3]
def art2_338_lid3_voorlopig (getroffen : Bool) (overdracht : Option Dag) (op : Dag) : Bool :=
  getroffen && overdracht.all (op < ·)

vereist WetboekVanBurgerlijkeRechtsvordering art "223" voor art2_338_lid3_voorlopig omdat "art. 223 Rv is van overeenkomstige toepassing"

/-- **Het verbod loopt van de betekening tot de dag voor onherroepelijkheid. Toestemming van de verzoekers of van de ondernemingskamer haalt
het weg, en na toewijzing gaat de verkoop alleen langs de afdeling.** -/
theorem art2_338_verbod : let b : Option Dag := some 10
    let o : Option Dag := some 20
    art2_338_lid1_verbod b o 9 false = false ∧ art2_338_lid1_verbod b o 10 false = true ∧
    art2_338_lid1_verbod b o 19 false = true ∧ art2_338_lid1_verbod b o 20 false = false ∧
    art2_338_lid1_verbod b none 99 false = true ∧
    art2_338_lid1_verbod b o 15 (art2_338_lid1_okToestemming true true true) = false ∧
    art2_338_lid1_verbod b o 15 (art2_338_lid1_okToestemming false true true) = true ∧
    art2_338_lid1_okToestemming true false true = false ∧
    art2_338_lid2_overdracht false true false = false ∧ art2_338_lid2_overdracht true true true = true ∧
    art2_338_lid2_overdracht (art2_338_lid1_verbod b o 15 false) false false = false ∧
    art2_338_lid2_overdracht (art2_338_lid1_verbod b o 15 true) false false = true := by decide

/-! ## De deskundigen en de waarde (art. 2:339) -/

/-- Art. 2:339 lid 1: bij toewijzing benoemt de ondernemingskamer een of meer deskundigen die schriftelijk over de prijs berichten. Dat
moet, tenzij de ondernemingskamer het volgens lid 3 achterwege laat (`achterwege`). `aantal`: het aantal benoemde deskundigen. De artikelen 186 tot en met
191 Rv zijn voor het overige van overeenkomstige toepassing, tenzij de aard van de zaak zich daartegen verzet; de artikelen 2:351 en 2:352
gelden zonder dat voorbehoud. -/
@[artikel "2:339" 1]
def art2_339_lid1_deskundigen (toegewezen achterwege : Bool) (aantal : Nat) : Bool :=
  !toegewezen || achterwege || decide (1 ≤ aantal)

vereist WetboekVanBurgerlijkeRechtsvordering art "186" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "187" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "188" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "189" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "190" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "191" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
-- Art. 2:351 en 2:352 (bevoegdheden van de deskundigen) staan in Enquete.lean; die regels dragen daar ook het label van 2:339 lid 1.

/-- Art. 2:339 lid 1: tegen de benoeming van deskundigen staat geen hogere voorziening open. -/
@[artikel "2:339" 1]
def art2_339_lid1_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- Art. 2:339 lid 2: geldt er tussen partijen een beding over de vaststelling van de waarde, in de zin van art. 2:337 lid 1, dan stellen
de deskundigen hun bericht daarmee op. Een beding dat art. 2:337 lid 1 niet doorstaat, bindt hen niet. -/
@[artikel "2:339" 2]
def art2_339_lid2_metBeding (beding maaktOnmogelijkOfBezwaarlijk : Bool) : Bool :=
  beding && art2_337_lid1_werkt maaktOnmogelijkOfBezwaarlijk

/-- Art. 2:339 lid 3: de ondernemingskamer kan de benoeming van deskundigen achterwege laten als partijen het eens zijn over de waardering,
of als de statuten of een overeenkomst een duidelijke maatstaf geeft waarmee de ondernemingskamer de prijs zonder meer kan vaststellen.
Lezing: "alsmede" betekent "of", en op de maatstaf moet volgens art. 2:337 lid 1 een beroep kunnen worden gedaan (zie de kop). -/
@[artikel "2:339" 3]
def art2_339_lid3_zonderDeskundigen (overeenstemming duidelijkeMaatstaf prijsZonderMeer : Bool) : Bool :=
  overeenstemming || (duidelijkeMaatstaf && prijsZonderMeer)

/-- **Overeenstemming over de waarde is genoeg om geen deskundigen te benoemen, ook zonder duidelijke maatstaf.** Zonder die overeenstemming
en zonder maatstaf blijft de benoeming verplicht. Lezing met "en" zou de overeenstemming alleen niet laten volstaan. -/
theorem art2_339_lid3_of : art2_339_lid3_zonderDeskundigen true false false = true ∧
    art2_339_lid3_zonderDeskundigen false true true = true ∧ art2_339_lid3_zonderDeskundigen false true false = false ∧
    art2_339_lid3_zonderDeskundigen false false true = false ∧ art2_339_lid1_deskundigen true false 0 = false ∧
    art2_339_lid1_deskundigen true (art2_339_lid3_zonderDeskundigen true false false) 0 = true := by decide

/-! ## De prijs en de kosten (art. 2:340) -/

/-- Wie de kosten van het deskundigenbericht kan dragen (art. 2:340 lid 1). -/
inductive Geschilkostendrager where
  | verzoeker
  | verweerder
  | vennootschap
  deriving DecidableEq, Repr

/-- Art. 2:340 lid 1, eerste zin: zijn er deskundigen benoemd, dan bepaalt de ondernemingskamer de prijs pas "nadat de deskundigen hun bericht hebben
uitgebracht". -/
@[artikel "2:340" 1]
def art2_340_lid1_prijsBepalen (deskundigenBenoemd berichtUitgebracht : Bool) : Bool := !deskundigenBenoemd || berichtUitgebracht

/-- Art. 2:340 lid 1, tweede tot en met vierde zin: na het bericht van de deskundigen bepaalt de ondernemingskamer de prijs, en in dezelfde beschikking wie van de partijen
de kosten draagt. De vennootschap draagt de kosten alleen na te zijn gehoord. `dragers`: de partijen die dragen; dat zijn er ten minste één. -/
@[artikel "2:340" 1]
def art2_340_lid1_kosten (dragers : List Geschilkostendrager) (vennootschapGehoord : Bool) : Bool :=
  !dragers.isEmpty && (!dragers.contains .vennootschap || vennootschapGehoord)

/-- Art. 2:340 lid 1, hogere voorziening. De tekst zwijgt; art. 2:341a lid 1 gaat uit van een rechtsmiddel tegen deze beschikking. Lezing:
die staat open. -/
@[artikel "2:340" 1]
def art2_340_lid1_hogereVoorziening : HogereVoorziening := .mogelijk

/-- Art. 2:340 lid 2: wordt geen deskundige benoemd, dan bepaalt de ondernemingskamer de prijs in de beschikking die het verzoek toewijst. -/
@[artikel "2:340" 2]
def art2_340_lid2_prijsInToewijzing (toegewezen deskundigenBenoemd : Bool) : Bool :=
  toegewezen && !deskundigenBenoemd

/-- Art. 2:340 lid 3: bedingen over de vaststelling van de waarde houdt de ondernemingskamer niet aan, voor zover dat tot een kennelijk
onredelijke prijs zou leiden. `beding`: er is zo'n beding. Uitkomst: de ondernemingskamer houdt er rekening mee. Het onredelijke deel is hier
niet gemeten (zie de kop): het beding telt geheel of niet. -/
@[artikel "2:340" 3]
def art2_340_lid3_rekeningMet (beding kennelijkOnredelijk : Bool) : Bool := beding && !kennelijkOnredelijk

/-- **Met deskundigen komt de prijs na hun bericht, en niet al in de toewijzing; zonder deskundigen staat hij in de toewijzing.** -/
theorem art2_340_prijsmoment (bericht : Bool) : art2_340_lid1_prijsBepalen true false = false ∧ art2_340_lid1_prijsBepalen true true = true ∧
    art2_340_lid1_prijsBepalen false bericht = true ∧ art2_340_lid2_prijsInToewijzing true false = true ∧
    art2_340_lid2_prijsInToewijzing true true = false := by cases bericht <;> decide

/-- **Een beding dat de deskundigen wel volgen, houdt de ondernemingskamer niet aan als de prijs kennelijk onredelijk is.** De deskundigen
rekenen ermee (art. 2:339 lid 2); de rechter niet (art. 2:340 lid 3). -/
theorem art2_340_beding : art2_339_lid2_metBeding true false = true ∧ art2_340_lid3_rekeningMet true true = false ∧
    art2_340_lid3_rekeningMet true false = true ∧ art2_340_lid2_prijsInToewijzing true false = true ∧
    art2_340_lid2_prijsInToewijzing true true = false := by decide

/-- **De vennootschap draagt de kosten van het bericht alleen na te zijn gehoord, en er moet altijd iemand dragen.** -/
theorem art2_340_kosten : art2_340_lid1_kosten [.vennootschap] false = false ∧ art2_340_lid1_kosten [.vennootschap] true = true ∧
    art2_340_lid1_kosten [.verzoeker, .vennootschap] false = false ∧ art2_340_lid1_kosten [.verzoeker, .verweerder] false = true ∧
    art2_340_lid1_kosten [] true = false := by decide

/-! ## Overname van aandelen na de beschikking (art. 2:341 en 2:343a) -/

/-- Art. 2:341 lid 1 en 2:343a lid 1, tweede zin: betekening van de beschikking telt voor de termijn alleen als de beschikking
uitvoerbaar bij voorraad is bij het uitspreken (`uitvoerbaarBijBeschikking`), of later alsnog zo verklaard, of als zij onherroepelijk is
geworden. `betekend`: de dag van betekening; de andere data zijn de dag van die gebeurtenis, als zij er is. -/
@[artikel "2:341" 1, artikel "2:343a" 1, artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_343a_betekeningWerkt (betekend : Dag) (uitvoerbaarBijBeschikking : Bool) (uitvoerbaarVerklaardOp onherroepelijkOp : Option Dag) :
    Bool :=
  uitvoerbaarBijBeschikking || uitvoerbaarVerklaardOp.any (· ≤ betekend) || onherroepelijkOp.any (· ≤ betekend)

/-- Iets is uiterlijk op de laatste dag van de termijn gedaan; eerder dan het begin mag ook. -/
def uiterlijkBinnen (van : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) (gedaan : Option Dag) : Bool :=
  gedaan.any fun d => (AlgemeneTermijnenwet.einddag van duur).any (d ≤ ·)

/-- Art. 2:341 lid 1 en 2:343a lid 1, eerste zin: de aandelen worden geleverd binnen twee weken nadat de beschikking is betekend, tegen gelijktijdige
betaling en "behoudens" lid 2. `vanaf`: de dag van betekening, of na lid 3 de dag waarop de terugval vaststaat (zie de kop). `werkt`: de betekening heeft
dat gevolg (`art2_341_343a_betekeningWerkt`). `eerstAanbieden`: lid 2 geldt, en de aandelen zijn niet teruggevallen. `geleverdOp`: de dag van de levering.
Uitkomst: de plicht is nagekomen, of zij geldt niet. -/
@[artikel "2:341" 1, artikel "2:343a" 1, artikel "2:341" 3, artikel "2:343a" 3]
def art2_341_343a_levering (vanaf : Dag) (werkt eerstAanbieden betalingAangeboden : Bool) (geleverdOp : Option Dag) : Bool :=
  !(werkt && !eerstAanbieden && betalingAangeboden) || uiterlijkBinnen vanaf (.weken 2) geleverdOp

/-- Art. 2:341 lid 1, eerste zin: de verzoekers moeten de aandelen die hun worden geleverd aanvaarden, tegen gelijktijdige betaling van de vastgestelde
prijs. -/
@[artikel "2:341" 1]
def art2_341_lid1_aanvaarden (werkt eerstAanbieden aangeboden aanvaard betaald : Bool) : Bool :=
  !(werkt && !eerstAanbieden && aangeboden) || (aanvaard && betaald)

/-- Art. 2:343a lid 1, eerste zin: bij uittreding heeft ook de overnemer een termijn: "ieder van de verweerders" neemt binnen twee weken na de betekening "het
door de ondernemingskamer vastgestelde aantal aandelen" over, tegen gelijktijdige betaling. `aantal`: hoeveel hij uiterlijk die dag overnam en betaalde. -/
@[artikel "2:343a" 1]
def art2_343a_lid1_overnemen (vanaf : Dag) (werkt eerstAanbieden aangeboden : Bool) (vastgesteld aantal : Nat) (overgenomenOp : Option Dag) : Bool :=
  !(werkt && !eerstAanbieden && aangeboden) || (uiterlijkBinnen vanaf (.weken 2) overgenomenOp && decide (vastgesteld ≤ aantal))

/-- Art. 2:341 lid 1, vierde zin, en 2:343a lid 1, derde zin: "de aandeelhouders" die in hun verweerschrift vragen in dezelfde positie te worden geplaatst als
de verzoekers of de verweerders, worden met hen gelijkgesteld. Een andere belanghebbende met een verweerschrift niet. Bij uittreding (`uittreding`) telt
een certificaathouder net zo (art. 2:343a lid 8). `partij`: hij is zelf verzoeker of verweerder. -/
@[artikel "2:341" 1, artikel "2:343a" 1, artikel "2:343a" 8]
def art2_341_343a_gelijkgesteld (partij : Bool) (houder : Option Houder) (uittreding wensInVerweerschrift : Bool) : Bool :=
  partij || (wensInVerweerschrift && match houder with
    | some .aandeelhouder => true
    | some .certificaathouder => uittreding
    | none => false)

/-- Art. 2:341 lid 1, derde zin: de aanvaarding gaat zoveel mogelijk naar evenredigheid van ieders aandelenbezit, tenzij anders wordt
overeengekomen. `anders`: dat is overeengekomen; dan geeft de wet geen verdeling (`none`). Lid 5 kent dat voorbehoud niet: daar is `anders`
false. `bezit`: het aantal aandelen van ieder. -/
@[artikel "2:341" 1, artikel "2:341" 5]
def art2_341_verdeling (anders : Bool) (aantal : Nat) (bezit : List Nat) : Option (List Nat) :=
  if anders then none else some (evenredig aantal bezit)

/-- Of de aandelen eerst aan anderen moeten worden aangeboden, en volgens welke regeling (art. 2:341 lid 2 en 2:343a lid 2). -/
inductive Aanbiedingsregeling where
  | geen
  /-- Art. 2:195 lid 1, bij de bv. `statutenRuimer`: de statuten laten ook andere soorten toe. -/
  | wettelijk (statutenRuimer : Bool)
  /-- Een regeling in de statuten, met de verdeling die daaruit volgt; ook aan "anderen" dan mede-aandeelhouders. -/
  | statutair (verdeling : List Nat)
  deriving DecidableEq, Repr

/-- Art. 2:341 lid 2 en 2:343a lid 2, eerste zin: moeten de aandelen "ingevolge artikel 195 of een regeling in de statuten" worden aangeboden, dan biedt
de vennootschap ze namens de verweerder of verzoeker aan, zoveel mogelijk volgens die regeling. Dat gebeurt schriftelijk, met de vastgestelde prijs erbij
en onverwijld na een betekening die werkt (vijfde zin; `werkt`). `none`: er is geen aanbod. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_aanbod (r : Aanbiedingsregeling) (werkt : Bool) (aantal soort : Nat) (mede : List Medeaandeelhouder) : Option (List Nat) :=
  if !werkt then none else match r with
    | .geen => none
    | .wettelijk ruimer => some (art2_195_aanbod aantal soort mede ruimer)
    | .statutair verdeling => some verdeling

/-- **Zonder aanbiedingsregeling, of zonder werkende betekening, is er geen aanbod. De statuten verdelen anders dan art. 2:195.** -/
theorem art2_341_lid2_aanbod_grenzen : let mede : List Medeaandeelhouder := [{ aantal := 30 }, { aantal := 10 }]
    art2_341_lid2_aanbod .geen true 8 0 mede = none ∧ art2_341_lid2_aanbod (.wettelijk false) true 8 0 mede = some [6, 2] ∧
    art2_341_lid2_aanbod (.wettelijk false) false 8 0 mede = none ∧ art2_341_lid2_aanbod (.statutair [8, 0]) true 8 0 mede = some [8, 0] := by decide

/-- Art. 2:341 lid 2 en 2:343a lid 2, tweede zin: zij kunnen het aanbod binnen een maand na verzending aanvaarden "door schriftelijke kennisgeving aan de
vennootschap". `aanvaardOp`: de dag van de aanvaarding, als die er is. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_aanvaarding (verzondenOp : Dag) (aanvaardOp : Option Dag) (schriftelijkAanVennootschap : Bool) : Bool :=
  schriftelijkAanVennootschap && binnenTermijn verzondenOp (.maanden 1) aanvaardOp

/-- Art. 2:341 lid 2 en 2:343a lid 2, vierde zin: na ontvangst van de mededeling moet de verweerder (of de verzoeker) de toegewezen aandelen onverwijld
leveren aan wie ze heeft aanvaard, tegen gelijktijdige betaling. `onverwijldGeleverd`: open norm. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_leveren (mededelingOntvangen betalingAangeboden onverwijldGeleverd : Bool) : Bool :=
  !(mededelingOntvangen && betalingAangeboden) || onverwijldGeleverd

/-- Art. 2:341 lid 2 en 2:343a lid 2: binnen een week na het verstrijken van die maand deelt de vennootschap aan de verweerder en de
verzoekers mee of en hoeveel aandelen zijn aanvaard en aan wie zij zijn toegewezen.
`mededeeldOp`: de dag van die mededeling, als zij er is. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_mededeling (verzondenOp : Dag) (mededeeldOp : Option Dag) : Bool :=
  (AlgemeneTermijnenwet.einddag verzondenOp (.maanden 1)).any fun e => uiterlijkBinnen e (.weken 1) mededeeldOp

/-- Art. 2:341 lid 3 en 2:343a lid 3: voor hoeveel aandelen lid 1 alsnog geldt: wat niet is aanvaard, en wat wel is aanvaard maar niet is betaald
"binnen twee weken na ontvangst van de mededeling". `aanvaardingen`: per aanvaarder het aantal en de dag van betaling. `ontvangenOp`: de dag waarop de
verweerder (of de verzoeker) die mededeling ontving. `wildeLeveren`: hij wilde tot gelijktijdige levering overgaan; anders telt de betaaltermijn niet. -/
@[artikel "2:341" 3, artikel "2:343a" 3]
def art2_341_lid3_terug (aangeboden : Nat) (aanvaardingen : List (Nat × Option Dag)) (ontvangenOp : Dag) (wildeLeveren : Bool) : Nat :=
  let nietBetaald := aanvaardingen.filter fun a => wildeLeveren && !uiterlijkBinnen ontvangenOp (.weken 2) a.2
  (aangeboden - (aanvaardingen.map (·.1)).sum) + (nietBetaald.map (·.1)).sum

/-- Wie de aandelen levert. -/
inductive Leverancier where
  | zelf
  | vennootschapNamens
  deriving DecidableEq, Repr

/-- Art. 2:341 lid 4 en 2:343a lid 4: blijft de verweerder (of de verzoeker) in gebreke met de levering, dan levert de vennootschap namens hem
tegen gelijktijdige betaling. -/
@[artikel "2:341" 4, artikel "2:343a" 4]
def art2_341_lid4_leverancier (inGebreke : Bool) : Leverancier :=
  if inGebreke then .vennootschapNamens else .zelf

/-- **Alleen wie in gebreke blijft, wordt door de vennootschap vervangen; de andere kant hoeft pas te leveren na de mededeling en tegen betaling.** -/
theorem art2_341_lid4_grenzen : art2_341_lid4_leverancier true = .vennootschapNamens ∧ art2_341_lid4_leverancier false = .zelf ∧
    art2_341_lid2_leveren true true false = false ∧ art2_341_lid2_leveren true true true = true ∧
    art2_341_lid2_leveren false true false = true ∧ art2_341_lid2_leveren true false false = true := by decide

/-- Art. 2:341 lid 5 en 2:343a lid 5: blijft een van de aanvaarders in gebreke, dan moeten de overigen binnen twee weken nadat dat vaststaat
die aandelen overnemen. `inGebrek`: er is iemand in gebreke; `vastgesteldOp`: de dag waarop dat vaststaat; `overgenomenOp`: de dag waarop de
overigen hebben overgenomen. Uitkomst: de overnameplicht is nagekomen, of zij geldt niet. -/
@[artikel "2:341" 5, artikel "2:343a" 5]
def art2_341_lid5_overigenOvernemen (inGebrek : Bool) (vastgesteldOp : Dag) (overgenomenOp : Option Dag) : Bool :=
  !inGebrek || binnenTermijn vastgesteldOp (.weken 2) overgenomenOp

/-- Art. 2:341 lid 6: is een verzoeker aandeelhouder ten titel van beheer, dan zijn de certificaathouders die met het verzoek hebben ingestemd
naast hem aansprakelijk. Ook gebruikt voor de veroordeling van art. 2:340 lid 4. -/
@[artikel "2:341" 6, artikel "2:340" 4]
def art2_341_lid6_aansprakelijk (beheer certificaathoudersIngestemd : Bool) : Bool :=
  beheer && certificaathoudersIngestemd

/-- Art. 2:341 lid 6, tweede zin, en 2:343a lid 6, tweede zin: blijft een van de aansprakelijke certificaathouders in gebreke, dan moeten
de andere die aansprakelijk zijn dat deel betalen. `aansprakelijk`: de eerste zin geldt voor hem; `betaaltAndere`: de anderen betalen. -/
@[artikel "2:341" 6, artikel "2:343a" 6]
def art2_341_lid6_overigen (aansprakelijk inGebrek betaaltAndere : Bool) : Bool :=
  !(aansprakelijk && inGebrek) || betaaltAndere

/-- Art. 2:341 lid 6 en 2:343a lid 6: ieder van de aansprakelijke certificaathouders draagt "zoveel mogelijk naar evenredigheid van zijn bezit aan
certificaten". Blijft er een in gebreke, dan verdelen de overigen zijn deel op dezelfde manier. `certificaten`: het bezit van wie aansprakelijk is. -/
@[artikel "2:341" 6, artikel "2:343a" 6]
def art2_341_lid6_delen (verschuldigd : Nat) (certificaten : List Nat) : List Nat := evenredig verschuldigd certificaten

/-- **De certificaathouders delen naar hun certificaten, niet per hoofd, en samen nooit meer dan verschuldigd is.** -/
theorem art2_341_lid6_delen_nietMeer (n : Nat) (c : List Nat) : (art2_341_lid6_delen n c).sum ≤ n ∧
    art2_341_lid6_delen 100 [30, 10] = [75, 25] := ⟨evenredig_nietMeer n c, by decide⟩

/-- Art. 2:340 lid 4: de beschikking veroordeelt de verzoekers tot contante betaling van de aandelen die zij, zo nodig na art. 2:341 lid 5,
moeten overnemen. `toegewezen`: het verzoek is toegewezen en deze beschikking bepaalt de prijs. Is art. 2:341 lid 6 van toepassing, dan omvat die veroordeling ook de certificaathouders die met het verzoek hebben
ingestemd. Uitkomst: (verzoekers veroordeeld, certificaathouders mede veroordeeld). Hier staat de def omdat zij art. 2:341 lid 6 gebruikt. -/
@[artikel "2:340" 4]
def art2_340_lid4_veroordeling (toegewezen beheer certificaathoudersIngestemd : Bool) : Bool × Bool :=
  (toegewezen, toegewezen && art2_341_lid6_aansprakelijk beheer certificaathoudersIngestemd)

/-- Art. 2:341 lid 7, ook van 2:343a lid 7 en 2:343c lid 4, laatste zin: op verzoek van een partij beslist de ondernemingskamer over
geschillen over de uitvoering. `geschil`: het gaat over de uitvoering. -/
@[artikel "2:341" 7, artikel "2:343a" 7, artikel "2:343c" 4]
def art2_341_lid7_beslist (geschil opVerzoekVanPartij : Bool) : Bool := geschil && opVerzoekVanPartij

/-- Art. 2:341 lid 7, tweede zin: tegen die beslissing staat geen hogere voorziening open. -/
@[artikel "2:341" 7]
def art2_341_lid7_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- Art. 2:343a lid 7, tweede zin: dezelfde beslissing over de uitvoering; ook daartegen staat geen hogere voorziening open. -/
@[artikel "2:343a" 7]
def art2_343a_lid7_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- **Een beschikking die niet uitvoerbaar bij voorraad is, werkt pas als zij daarna alsnog zo wordt verklaard of onherroepelijk is. De levering
telt tot en met de veertiende dag, niet later.** -/
theorem art2_341_termijn : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_343a_betekeningWerkt b false (some (b + 1)) none = false ∧ art2_341_343a_betekeningWerkt b false (some (b - 1)) none = true ∧
    art2_341_343a_betekeningWerkt b true none none = true ∧ art2_341_343a_betekeningWerkt b false none none = false ∧
    art2_341_343a_levering b true false true (some (b + 14)) = true ∧ art2_341_343a_levering b true false true (some (b + 15)) = false ∧
    art2_341_343a_levering b true false true none = false ∧ art2_341_343a_levering b true false true (some (b - 1)) = true := by decide +kernel

/-- **Zonder werkende betekening, zolang de aandelen eerst aan anderen worden aangeboden, of zonder aangeboden betaling hoeft er niet te worden geleverd.**
Bij uitstoting moeten de verzoekers aanvaarden en betalen; bij uittreding neemt ieder binnen twee weken zijn hele aantal over. -/
theorem art2_341_plichten : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_343a_levering b (art2_341_343a_betekeningWerkt b false none none) false true none = true ∧
    art2_341_343a_levering b true true true none = true ∧ art2_341_343a_levering b true false false none = true ∧
    art2_341_lid1_aanvaarden true false true true false = false ∧ art2_341_lid1_aanvaarden true false true false true = false ∧
    art2_341_lid1_aanvaarden true false true true true = true ∧ art2_341_lid1_aanvaarden true true true false false = true ∧
    art2_341_lid1_aanvaarden false false true false false = true ∧ art2_341_lid1_aanvaarden true false false false false = true ∧
    art2_343a_lid1_overnemen b true false true 5 5 (some (b + 14)) = true ∧ art2_343a_lid1_overnemen b true false true 5 5 (some (b + 15)) = false ∧
    art2_343a_lid1_overnemen b true false true 5 4 (some b) = false ∧ art2_343a_lid1_overnemen b true true true 5 0 none = true ∧
    art2_343a_lid1_overnemen b false false true 5 0 none = true ∧ art2_343a_lid1_overnemen b true false false 5 0 none = true := by decide +kernel

/-- **De verdeling over de verzoekers geeft samen nooit meer aandelen dan er zijn.** Zonder afspraak is het de verdeling van de wet; is er iets anders overeengekomen, dan is er geen. -/
theorem art2_341_verdeling_nietMeer (n : Nat) (bezit l : List Nat) (h : art2_341_verdeling false n bezit = some l) : l.sum ≤ n := by
  unfold art2_341_verdeling at h
  simp at h
  subst h
  exact evenredig_nietMeer n bezit

/-- **Is anders overeengekomen, dan geeft de wet geen verdeling; zonder die afspraak verdeelt zij naar evenredigheid.** -/
theorem art2_341_verdeling_anders : art2_341_verdeling true 10 [1, 1] = none ∧ art2_341_verdeling false 10 [1, 1] = some [5, 5] := by
  decide

/-! ## Vernietiging van de prijsbeschikking (art. 2:341a en 2:343b) -/

/-- Art. 2:341a lid 1: wordt de prijsbeschikking na een rechtsmiddel vernietigd, dan blijft de rechtsgrond van wat erop is gedaan in stand,
maar ontstaat er een verbintenis tot ongedaanmaking van de ingetreden gevolgen. Alleen een beschikking waartegen een hogere voorziening
openstaat, kan worden vernietigd. Uitkomst: (rechtsgrond blijft, ongedaanmaking verplicht). -/
@[artikel "2:341a" 1]
def art2_341a_lid1 (hogereVoorziening : HogereVoorziening) (vernietigd : Bool) : Bool × Bool :=
  (true, vernietigd && hogereVoorziening == .mogelijk)

/-- Art. 2:341a lid 2: is de ongedaanmaking bezwaarlijk, of vordert de billijkheid dat, dan kan de ondernemingskamer desgevraagd de verplichting tot
ongedaanmaking beperken of uitsluiten. `desgevraagd`: een partij heeft erom gevraagd; zonder verzoek doet zij het niet. -/
@[artikel "2:341a" 2]
def art2_341a_lid2_beperken (bezwaarlijkOngedaan billijkheid desgevraagd : Bool) : Bool := desgevraagd && (bezwaarlijkOngedaan || billijkheid)

/-- Art. 2:341a lid 2, tweede zin: de ondernemingskamer kan een partij die daardoor onbillijk wordt bevoordeeld een uitkering in geld opleggen
aan de partij die benadeeld wordt. Alleen als zij de ongedaanmaking heeft beperkt of uitgesloten. -/
@[artikel "2:341a" 2]
def art2_341a_lid2_uitkering (beperkt onbillijkBevoordeeld : Bool) : Bool := beperkt && onbillijkBevoordeeld

/-- Art. 2:343b: bij vernietiging van de prijsbeschikking (art. 2:343a lid 1) is art. 2:341a van overeenkomstige toepassing. Die beschikking
heeft een hogere voorziening, zoals die van art. 2:340 lid 1. -/
@[artikel "2:343b"]
def art2_343b (vernietigd : Bool) : Bool × Bool := art2_341a_lid1 art2_340_lid1_hogereVoorziening vernietigd

attribute [artikel "2:343b"] art2_341a_lid2_beperken art2_341a_lid2_uitkering

/-- **Een vernietigde prijsbeschikking haalt de levering niet terug; zij maakt een verbintenis tot ongedaanmaking, die de ondernemingskamer
kan beperken.** Zonder hogere voorziening is er niets om te vernietigen. -/
theorem art2_341a_grens : art2_343b true = (true, true) ∧ art2_343b false = (true, false) ∧ art2_341a_lid1 .mogelijk true = (true, true) ∧ art2_341a_lid1 .uitgesloten true = (true, false) ∧
    art2_341a_lid1 .mogelijk false = (true, false) ∧ art2_341a_lid2_beperken false false true = false ∧
    art2_341a_lid2_beperken true false false = false ∧
    art2_341a_lid2_uitkering (art2_341a_lid2_beperken true false true) true = true ∧
    art2_341a_lid2_uitkering (art2_341a_lid2_beperken false false true) true = false := by decide

/-! ## Het stemrecht van de vruchtgebruiker of pandhouder (art. 2:342) -/

/-- Wie een beperkt recht op het aandeel heeft, met wat over het stemrecht is afgesproken. -/
inductive Beperktgerechtigde where
  /-- Vruchtgebruiker bij de nv (art. 2:88). `erfrechtelijk`: het vruchtgebruik van art. 4:19 of 4:21; `andersBepaald`: partijen
  of de kantonrechter bepaalden daarbij anders. -/
  | vruchtgebruiker (s : Stemrechtafspraak) (erfrechtelijk andersBepaald : Bool := false)
  /-- Pandhouder bij de nv (art. 2:89). `stil`, `erkendOfBetekend`: een stil pand op beursaandelen geeft pas rechten na erkenning of
  betekening (lid 6). -/
  | pandhouderNv (s : Stemrechtafspraak) (stil erkendOfBetekend : Bool := false)
  /-- Pandhouder bij de bv (art. 2:198). `voorwaardeVervuld`: een opschortende voorwaarde is vervuld, of er is er geen. -/
  | pandhouderBv (b : BeperktRechtBv) (voorwaardeVervuld : Bool)
  /-- Vruchtgebruiker bij de bv (art. 2:197). -/
  | vruchtgebruikerBv (b : BeperktRechtBv) (erfrechtelijk andersBepaald : Bool := false)
  deriving DecidableEq, Repr

/-- Of hij stemgerechtigd is (art. 2:342 lid 1: "een stemgerechtigde vruchtgebruiker of pandhouder"). -/
@[artikel "2:342" 1]
def Beperktgerechtigde.stemt : Beperktgerechtigde → Bool
  | .vruchtgebruiker s erfrechtelijk andersBepaald => art2_88_stemtVruchtgebruiker s erfrechtelijk andersBepaald
  | .pandhouderNv s stil erkend => art2_89_pandhouderStemt s stil erkend
  | .pandhouderBv b voorwaardeVervuld => b.pandhouderStemt voorwaardeVervuld
  | .vruchtgebruikerBv b erfrechtelijk andersBepaald => b.vruchtgebruikerStemt erfrechtelijk andersBepaald

/-- **Wie bij de bv nog niet als pandhouder of vruchtgebruiker bekend is, stemt niet, en heeft dus ook geen stemrecht te verliezen** (art. 2:342 lid 1 met 2:196a lid 1). -/
theorem art2_342_nietBekend (b : BeperktRechtBv) (v e a : Bool) (h : b.bekendBijBv = false) : (Beperktgerechtigde.pandhouderBv b v).stemt = false ∧ (Beperktgerechtigde.vruchtgebruikerBv b e a).stemt = false ∧
    (Beperktgerechtigde.pandhouderBv { afspraak := { bepaald := true, vrijOverdraagbaar := true } } true).stemt = true ∧ (Beperktgerechtigde.vruchtgebruikerBv {} true false).stemt = true := by
  simp [Beperktgerechtigde.stemt, BeperktRechtBv.pandhouderStemt, BeperktRechtBv.vruchtgebruikerStemt, BeperktRechtBv.stemtVolgens, h, art2_198_pandhouderStemt, art2_88_stemtVruchtgebruiker]

/-- Art. 2:342 lid 1: op verzoek van houders van ten minste een derde van het kapitaal kan de ondernemingskamer bevelen dat het stemrecht van
een stemgerechtigde vruchtgebruiker of pandhouder overgaat op de aandeelhouder, als hij door zijn gedragingen het belang van de vennootschap zodanig
schaadt dat in redelijkheid niet kan worden geduld dat hij het stemrecht blijft uitoefenen (`zodanigOnduldbaar`). Anders dan in 2:336a lid 1
staat er niet "of heeft geschaad". Lid 2 past art. 2:336a lid 2 toe: van de verzoekers telt alleen wat zij mogen inbrengen. -/
@[artikel "2:342" 1, artikel "2:342" 2]
def art2_342_lid1_bevelen (verzoekers : List (Verzoeker × Aandelenpakket)) (overige : List Aandelenpakket) (b : Beperktgerechtigde)
    (zodanigOnduldbaar : Bool) : Bool :=
  let v := Verzoekersbelang.van "342 lid 1" verzoekers overige
  decide (0 < v.kapitaal) && art2_336a_lid1_derde v && b.stemt && zodanigOnduldbaar

/- Art. 2:342 lid 2: van toepassing zijn art. 2:336a leden 2 tot en met 5 en art. 2:339 lid 2; van overeenkomstige toepassing zijn art. 2:337 en
art. 2:338 leden 1 en 3, tweede volzin. Die regels hebben hier hun eigen label. -/
attribute [artikel "2:342" 2] Verzoeker.mag art2_336a_lid3_oproep art2_336a_lid4_verweerschrift art2_336a_lid5_aanhouden
  art2_337_lid1_werkt art2_337_lid2_forum art2_338_lid1_okToestemming art2_338_lid1_hogereVoorziening art2_339_lid2_metBeding

/-- Art. 2:342 lid 2 met art. 2:338 lid 1: zolang het verbod loopt, kan de vruchtgebruiker of pandhouder "het vruchtgebruik of het pandrecht niet op een
ander ... doen overgaan". Over de aandelen zelf gaat dit verbod niet. -/
@[artikel "2:342" 2, artikel "2:338" 1]
def art2_342_lid2_kanRechtOverdragen (betekend onherroepelijk : Option Dag) (op : Dag) (toegestaan : Bool) : Bool :=
  !art2_338_lid1_verbod betekend onherroepelijk op toegestaan

/-- Art. 2:342 lid 2 met art. 2:338 lid 3, tweede volzin: alleen art. 223 Rv geldt, dus een voorlopige voorziening "voor de duur van het geding". De
langere werking van de eerste volzin, tot de overdracht van de aandelen, past hier niet: er worden geen aandelen overgedragen. -/
@[artikel "2:342" 2, artikel "2:338" 3]
def art2_342_lid2_voorlopig (getroffen gedingLoopt : Bool) : Bool := getroffen && gedingLoopt

vereist WetboekVanBurgerlijkeRechtsvordering art "223" voor art2_342_lid2_voorlopig omdat "alleen art. 223 Rv geldt overeenkomstig"

/-- **Tijdens het verbod kan de vruchtgebruiker zijn recht niet overdragen, en een voorlopige voorziening eindigt met het geding.** Bij uitstoting werkt
zij door tot de overdracht. -/
theorem art2_342_lid2_grenzen : art2_342_lid2_kanRechtOverdragen (some 10) (some 20) 15 false = false ∧
    art2_342_lid2_kanRechtOverdragen (some 10) (some 20) 15 true = true ∧ art2_342_lid2_kanRechtOverdragen (some 10) (some 20) 20 false = true ∧
    art2_342_lid2_voorlopig true false = false ∧ art2_342_lid2_voorlopig true true = true ∧ art2_342_lid2_voorlopig false true = false ∧
    art2_338_lid3_voorlopig true none 30 = true := by decide

/-- Art. 2:342 lid 3: het stemrecht gaat over door het in kracht van gewijsde gaan van de toewijzing, niet bij de beschikking zelf.
`onherroepelijkOp`: die dag. Tot dan stemt de vruchtgebruiker of pandhouder nog. -/
@[artikel "2:342" 3]
def art2_342_lid3_stemtNog (b : Beperktgerechtigde) (toegewezen : Bool) (onherroepelijkOp : Option Dag) (op : Dag) : Bool :=
  b.stemt && !(toegewezen && onherroepelijkOp.any (· ≤ op))

/-- **Het stemrecht verhuist pas als de toewijzing onherroepelijk is, niet bij de beschikking zelf.** Tot die dag stemt de vruchtgebruiker of
pandhouder, ook als de ondernemingskamer al heeft toegewezen. Een bevel vraagt een derde van het kapitaal. -/
theorem art2_342_overgang : let b : Beperktgerechtigde := .vruchtgebruiker { bepaald := true, vrijOverdraagbaar := true }
    let kan := fun (z : Verzoeker) n (b : Beperktgerechtigde) o => art2_342_lid1_bevelen [(z, { aantal := n })] [{ aantal := 100 - n }] b o
    let gewoon : Verzoeker := .aandeelhouder none none
    art2_342_lid3_stemtNog b true (some 20) 19 = true ∧ art2_342_lid3_stemtNog b true (some 20) 20 = false ∧
    art2_342_lid3_stemtNog b false (some 20) 25 = true ∧ kan gewoon 34 b true = true ∧ kan gewoon 34 b false = false ∧
    kan gewoon 33 b true = false ∧ kan .vennootschapOfDochter 34 b true = false ∧
    kan gewoon 34 (.vruchtgebruiker {}) true = false ∧ kan gewoon 34 (.vruchtgebruiker {} true) true = true ∧
    kan gewoon 34 (.vruchtgebruiker {} true true) true = false ∧
    kan gewoon 34 (.pandhouderNv { bepaald := true, vrijOverdraagbaar := true }) true = true ∧
    kan gewoon 34 (.pandhouderNv { bepaald := true, vrijOverdraagbaar := true } true) true = false ∧
    kan gewoon 34 (.pandhouderNv { bepaald := true, vrijOverdraagbaar := true, overgegaan := some false }) true = false ∧
    kan gewoon 34 (.pandhouderBv { afspraak := { bepaald := true, vrijOverdraagbaar := true } } false) true = false ∧
    art2_342_lid1_bevelen [] [] b true = false ∧ art2_342_lid3_stemtNog (.vruchtgebruiker {} true) true none 5 = true := by decide

/-! ## Uittreding en overname door medeaandeelhouders of de vennootschap (art. 2:343) -/

/-- Art. 2:343 lid 6: voor dit artikel zijn certificaten van aandelen gelijk aan aandelen, maar een aandeelhouder kan de ondernemingskamer niet
vragen de houders van certificaten te bevelen hun aandelen over te nemen. Een certificaathouder mag dat wel. -/
@[artikel "2:343" 6]
def art2_343_lid6_bevelbaar (verzoeker overnemer : Houder) : Bool :=
  !(verzoeker == .aandeelhouder && overnemer == .certificaathouder)

/-- Van wie de gedragingen zijn waardoor de aandeelhouder in zijn rechten of belangen is geschaad (art. 2:343 lid 1). -/
inductive GedragingVan where
  /-- Van de mede-aandeelhouder die moet overnemen. -/
  | overnemer
  /-- Van een andere mede-aandeelhouder. -/
  | andereMedeAandeelhouder
  | vennootschap
  /-- Van iemand anders. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:343 lid 1, eerste zin: op verzoek van de aandeelhouder die door gedragingen van een of meer mede-aandeelhouders zodanig is geschaad dat het
voortduren van zijn aandeelhouderschap in redelijkheid niet meer van hem kan worden gevergd (`onduldbaar`, invoer), kan de ondernemingskamer "die
mede-aandeelhouders" bevelen zijn aandelen over te nemen, volgens art. 2:343a lid 1 tot en met 3. `door`: van wie de gedragingen zijn. -/
@[artikel "2:343" 1]
def art2_343_lid1_medeAandeelhouders (verzoeker overnemer : Houder) (door : List GedragingVan) (onduldbaar : Bool) : Bool :=
  onduldbaar && door.contains .overnemer && art2_343_lid6_bevelbaar verzoeker overnemer

/-- Art. 2:343 lid 1, tweede en derde zin: de ondernemingskamer kan ook bevelen dat de vennootschap de aandelen overneemt, op grond van gedragingen van
mede-aandeelhouders of van de vennootschap zelf. `aantal`: hoeveel aandelen de vennootschap mag verkrijgen (`art2_343_lid1_nv` of
`art2_343_lid1_bv`). Uitkomst: het aantal aandelen dat zij moet overnemen. -/
@[artikel "2:343" 1]
def art2_343_lid1_vennootschap (door : List GedragingVan) (onduldbaar : Bool) (aantal : Nat) : Nat :=
  if onduldbaar && door.any (· != .buitenstaander) then aantal else 0

/-- Het grootste aantal, hooguit `aantal`, waarvoor `mag` geldt; `0` als dat er niet is. -/
def grootsteAantal (mag : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if mag (n + 1) then n + 1 else grootsteAantal mag n

/-- **Het gevonden aantal is nooit meer dan gevraagd, en als het niet nul is, mag het ook.** -/
theorem grootsteAantal_mag (mag : Nat → Bool) (n : Nat) :
    grootsteAantal mag n ≤ n ∧ (grootsteAantal mag n = 0 ∨ mag (grootsteAantal mag n) = true) := by
  induction n with
  | zero => simp [grootsteAantal]
  | succ n ih =>
    unfold grootsteAantal
    split
    · rename_i h; exact ⟨Nat.le_refl _, .inr h⟩
    · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩

/-- Wat de statuten over het verkrijgen van eigen aandelen zeggen. -/
inductive Statuteneis where
  | geen
  /-- Zij beperken de verkrijging tot dit aantal aandelen; `0` is een verbod. -/
  | hoogstens (aantal : Nat)
  /-- Een "vergelijkbaar statutair voorschrift": zij vragen een machtiging of goedkeuring. -/
  | machtiging
  deriving DecidableEq, Repr

/-- Of de statuten het verkrijgen van `n` aandelen toelaten. Een eis van machtiging telt niet (art. 2:343 lid 1, derde zin). -/
@[artikel "2:343" 1]
def Statuteneis.laatToe : Statuteneis → Nat → Bool
  | .hoogstens aantal, n => decide (n ≤ aantal)
  | _, _ => true

/-- De statuten op de dag van het verzoek en nu (art. 2:343 lid 1, derde zin). -/
structure StatutenBijVerzoek where
  toen : Statuteneis := .geen
  nu : Statuteneis := .geen
  /-- Hoeveel een statutenwijziging na het verzoek de verplichte reserves heeft verhoogd. Een hogere wettelijke reserve telt hier niet. -/
  reservesVerhoogd : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:343 lid 1, derde zin: een statutaire grens telt alleen als zij bij het verzoek gold en nog geldt: een wijziging ten nadele van de verzoeker telt
niet. -/
@[artikel "2:343" 1]
def StatutenBijVerzoek.verbiedt (s : StatutenBijVerzoek) (n : Nat) : Bool := !s.toen.laatToe n && !s.nu.laatToe n

/-- Art. 2:343 lid 1, derde zin: een statutenwijziging na het verzoek die de verplichte reserves verhoogt, is ten nadele van de verzoeker en telt niet. -/
@[artikel "2:343" 1]
def StatutenBijVerzoek.stand (s : StatutenBijVerzoek) (v : Vermogensstand) : Vermogensstand :=
  { v with verplichteReserves := v.verplichteReserves - s.reservesVerhoogd }

/-- Art. 2:343 lid 1, derde zin, nv: het verzoek kan niet worden toegewezen "voorzover" art. 2:98 de verkrijging door de vennootschap in de weg staat.
Uitkomst: hoeveel van de `aantal` aandelen wel (zie de kop). `i`: de verkrijging, waarvan prijs en nominaal bedrag per aandeel worden ingevuld. De
machtiging van art. 2:98 lid 4 wordt gedacht. -/
@[artikel "2:343" 1]
def art2_343_lid1_nv (i : Inkoop) (t : Toetsbalans) (s : StatutenBijVerzoek) (aantal prijsPerAandeel nominaalPerAandeel : Nat) : Nat :=
  let t' : Toetsbalans := { t with stand := s.stand t.stand }
  grootsteAantal (fun n =>
    let nominaal := n * nominaalPerAandeel
    let prijs := n * prijsPerAandeel
    let gedacht : Inkoopmachtiging := { verleend := i.op, maanden := 0, maximum := nominaal, prijsgrenzen := some (prijs, prijs) }
    ({ i with prijs, nominaal, statutenVerbieden := s.verbiedt n, machtiging := some gedacht } : Inkoop).toegestaan t') aantal

/-- Art. 2:343 lid 1, derde zin, bv: hetzelfde met art. 2:207. Alleen een verkrijging die geldig én toegestaan is (art. 2:207 lid 1, 2 en 4) wordt
toegewezen. Of het bestuur moet voorzien dat de bv haar schulden niet kan blijven betalen, hangt af van het aantal: `nietBetalenVanaf` is het
kleinste aantal aandelen waarbij dat zo is. Net zo is `allesMetStemVanaf` het kleinste aantal waarna de bv alle aandelen met stemrecht zou hebben. -/
@[artikel "2:343" 1]
def art2_343_lid1_bv (i : InkoopBv) (stand : Vermogensstand) (nietBetalenVanaf allesMetStemVanaf : Option Nat) (s : StatutenBijVerzoek)
    (aantal prijsPerAandeel : Nat) : Nat :=
  grootsteAantal (fun n =>
    ({ i with prijs := n * prijsPerAandeel, statutenVerbieden := s.verbiedt n, allesMetStem := allesMetStemVanaf.any (· ≤ n) } : InkoopBv).gevolg
      { stand := s.stand stand, voorzienbaarNietBetalen := nietBetalenVanaf.any (· ≤ n) } == .geldig) aantal

/-- Art. 2:343 lid 1, laatste zin: bij toewijzing is art. 2:207 lid 3 niet van toepassing. De bestuurders vergoeden dan het tekort niet dat de bv door
de verkrijging leed. `kanNietBetalen` en `wistOfBehoorde`: de voorwaarden van art. 2:207 lid 3. -/
@[artikel "2:343" 1]
def art2_343_lid1_geenTekort (toegewezen : Bool) (tekort : Nat) (kanNietBetalen wistOfBehoorde : Bool) (a : Aangesprokene) : Nat :=
  if toegewezen then 0 else tekortVanBestuurder (.verkrijging false false) tekort kanNietBetalen wistOfBehoorde a

/-- Art. 2:343 lid 1, laatste zin: ook de uittreder zelf, "de vervreemder van de aandelen" in art. 2:207 lid 3, betaalt bij toewijzing niets terug.
`prijs`: wat hij voor zijn aandelen kreeg. -/
@[artikel "2:343" 1]
def art2_343_lid1_geenTekortUittreder (toegewezen : Bool) (tekort prijs : Nat) (wistOfBehoorde : Bool) : Nat :=
  if toegewezen then 0 else tekortVanOntvanger (.verkrijging false false) tekort prijs wistOfBehoorde

/- Art. 2:343 lid 2: van toepassing of van overeenkomstige toepassing zijn art. 2:336a leden 3, 4, 6 en 7, art. 2:337, art. 2:338 leden 1
en 3, art. 2:339 en art. 2:340 leden 1 tot en met 3. Die regels hebben hier hun eigen label; art. 2:343c lid 3 gebruikt ze ook, behalve
de leden 6 en 7 van art. 2:336a. -/
attribute [artikel "2:343" 2] art2_336a_lid3_oproep art2_336a_lid4_verweerschrift art2_336a_lid6_samenhang
  art2_336a_lid7_splitsen art2_337_lid1_werkt art2_337_lid2_forum art2_338_lid1_verbod art2_338_lid1_okToestemming art2_338_lid3_voorlopig
  art2_339_lid1_deskundigen art2_339_lid2_metBeding art2_339_lid3_zonderDeskundigen art2_340_lid1_kosten
  art2_340_lid2_prijsInToewijzing art2_340_lid3_rekeningMet art2_340_lid1_prijsBepalen art2_338_lid1_hogereVoorziening
  art2_339_lid1_hogereVoorziening art2_340_lid1_hogereVoorziening

/-- Art. 2:343 lid 3: de ondernemingskamer kan desverzocht een billijke verhoging van de prijs toepassen voor gedragingen van de verweerder of van
anderen, als aannemelijk is dat die gedragingen de waarde hebben verminderd en die vermindering niet, of niet volledig, voor rekening van de
verzoeker hoort te blijven. `volledigVoorVerzoeker`: de vermindering blijft geheel voor zijn rekening. -/
@[artikel "2:343" 3]
def art2_343_lid3_verhoging (verzocht aannemelijk volledigVoorVerzoeker : Bool) : Bool :=
  verzocht && aannemelijk && !volledigVoorVerzoeker

/-- Art. 2:343 lid 4: bij toewijzing veroordeelt de beschikking de verzoeker ook tot levering aan de verweerders van "de hun, zo nodig na toepassing van
artikel 343a lid 5, over te dragen aandelen". `perVerweerder`: het vastgestelde aantal van ieder; `extra`: wat ieder volgens art. 2:343a lid 5
overneemt van wie in gebreke blijft. Uitkomst: hoeveel hij aan ieder moet leveren. -/
@[artikel "2:343" 4]
def art2_343_lid4_veroordeling (toegewezen : Bool) (perVerweerder extra : List Nat) : List Nat :=
  if toegewezen then List.zipWith (· + ·) perVerweerder extra else []

/-- **De uittreder levert ieder zijn deel, met wat hij van een nalatige verweerder overneemt; zonder toewijzing niets.** De nalatige krijgt hier 0. -/
theorem art2_343_lid4_grenzen : art2_343_lid4_veroordeling true [6, 2, 0] (evenredig 4 [6, 2, 0]) = [9, 3, 0] ∧
    art2_343_lid4_veroordeling false [6, 2, 0] [3, 1, 0] = [] := by decide

/-- **Een aandeelhouder kan niet vragen dat certificaathouders zijn aandelen moeten overnemen, maar een certificaathouder kan dat wel van aandeelhouders
vragen. Alleen wie zich zelf misdroeg, kan worden bevolen; gedrag van een ander of van de vennootschap is niet genoeg.** -/
theorem art2_343_certificaten : art2_343_lid6_bevelbaar .aandeelhouder .certificaathouder = false ∧
    art2_343_lid6_bevelbaar .certificaathouder .aandeelhouder = true ∧ art2_343_lid6_bevelbaar .aandeelhouder .aandeelhouder = true ∧
    art2_343_lid1_medeAandeelhouders .aandeelhouder .certificaathouder [.overnemer] true = false ∧
    art2_343_lid1_medeAandeelhouders .aandeelhouder .aandeelhouder [.overnemer] true = true ∧
    art2_343_lid1_medeAandeelhouders .aandeelhouder .aandeelhouder [.overnemer] false = false ∧
    art2_343_lid1_medeAandeelhouders .aandeelhouder .aandeelhouder [.vennootschap, .andereMedeAandeelhouder] true = false := by decide

/-- **Een verhoging is er alleen als de verzoeker er om vraagt, aannemelijk is dat de waarde is gedrukt en het verlies niet geheel voor hem is.** -/
theorem art2_343_lid3_grens : art2_343_lid3_verhoging true true false = true ∧ art2_343_lid3_verhoging false true false = false ∧
    art2_343_lid3_verhoging true false false = false ∧ art2_343_lid3_verhoging true true true = false := by decide

/-- **De nv neemt zoveel aandelen over als haar vrije vermogen toelaat, niet alles of niets.** Met € 400 vrij en € 40 per aandeel zijn dat er tien. Een
machtiging telt niet mee, een statutair verbod alleen als het toen en nu geldt, en een later verhoogde reserve niet. -/
theorem art2_343_lid1_nv_grens : let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let i : Inkoop := { op := Datum.nr ⟨2026, 9, 1⟩, nominaal := 0, geplaatst := 500 }
    art2_343_lid1_nv i t {} 10 40 5 = 10 ∧ art2_343_lid1_nv i t {} 15 40 5 = 10 ∧ art2_343_lid1_nv i t {} 15 41 5 = 9 ∧
    art2_343_lid1_nv i t { toen := .hoogstens 0, nu := .hoogstens 0 } 10 40 5 = 0 ∧ art2_343_lid1_nv i t { nu := .hoogstens 0 } 10 40 5 = 10 ∧
    art2_343_lid1_nv i t { toen := .hoogstens 0 } 10 40 5 = 10 ∧ art2_343_lid1_nv i t { toen := .hoogstens 4, nu := .hoogstens 2 } 10 40 5 = 4 ∧ art2_343_lid1_nv i t { toen := .machtiging, nu := .machtiging } 10 40 5 = 10 ∧
    art2_343_lid1_nv i { stand := ⟨1000, 500, 300⟩ } {} 10 40 5 = 5 ∧
    art2_343_lid1_nv i { stand := ⟨1000, 500, 300⟩ } { reservesVerhoogd := 200 } 10 40 5 = 10 := by decide +kernel

/-- **Ook de bv neemt over zoveel als mag, en niet meer dan zij kan blijven betalen. Bij toewijzing vergoeden bestuurders en uittreder geen tekort.** -/
theorem art2_343_lid1_bv_grens : let v : Vermogensstand := ⟨1000, 600, 300⟩
    art2_343_lid1_bv {} v none none {} 10 70 = 10 ∧ art2_343_lid1_bv {} v none none {} 10 71 = 9 ∧
    art2_343_lid1_bv {} v (some 4) none {} 10 70 = 3 ∧ art2_343_lid1_bv {} v (some 1) none {} 10 70 = 0 ∧ art2_343_lid1_bv {} v none (some 10) {} 10 70 = 9 ∧
    art2_343_lid1_bv {} v none none { toen := .hoogstens 0, nu := .hoogstens 0 } 10 70 = 0 ∧ art2_343_lid1_bv {} v none none { nu := .hoogstens 0 } 10 70 = 10 ∧
    art2_343_lid1_bv { volgestort := false } v none none {} 10 70 = 0 ∧
    art2_343_lid1_geenTekort true 500 true true {} = 0 ∧ art2_343_lid1_geenTekort false 500 true true {} = 500 ∧
    art2_343_lid1_geenTekortUittreder true 500 300 true = 0 ∧ art2_343_lid1_geenTekortUittreder false 500 300 true = 300 := by decide +kernel

/-! ## De overname door de verweerders (art. 2:343a) -/

/-- Art. 2:343a lid 3 en 5: wat de verweerders niet afnemen, verdelen zij zoveel mogelijk naar evenredigheid van het aantal dat ieder volgens
lid 1 moet afnemen, niet naar zijn aandelenbezit. `vastgesteld`: dat aantal per verweerder. -/
@[artikel "2:343a" 3, artikel "2:343a" 5]
def art2_343a_verdeling (nietAfgenomen : Nat) (vastgesteld : List Nat) : List Nat := evenredig nietAfgenomen vastgesteld

/-- Art. 2:343a lid 6: is een verweerder aandeelhouder ten titel van beheer, dan zijn naast hem de certificaathouders aansprakelijk, maar alleen
de certificaathouders die de ondernemingskamer heeft opgeroepen. `anders`: het resultaat van lid 8, dat zij anders zijn dan de verzoeker. -/
@[artikel "2:343a" 6]
def art2_343a_lid6_aansprakelijk (verweerderBeheer opgeroepen anders : Bool) : Bool :=
  verweerderBeheer && opgeroepen && anders

/-- Art. 2:343a lid 6, vierde zin: zo nodig verstrekt de verweerder (de beheerder) de ondernemingskamer de gegevens die zij nodig heeft om de
certificaathouders op te roepen. Uitkomst: die plicht is nagekomen, of zij geldt niet. -/
@[artikel "2:343a" 6]
def art2_343a_lid6_gegevens (verweerderBeheer nodig verstrekt : Bool) : Bool := !(verweerderBeheer && nodig) || verstrekt

/-- Art. 2:343a lid 8: voor dit artikel zijn certificaten aandelen, en in lid 6 gaat het om certificaathouders anders dan de verzoeker. -/
@[artikel "2:343a" 8]
def art2_343a_lid8_anders (certificaathouder verzoekerZelf : Bool) : Bool := certificaathouder && !verzoekerZelf

/-- **Wie de ondernemingskamer niet heeft opgeroepen, of de verzoeker zelf is, draagt niet mee aan het beheertekort.** -/
theorem art2_343a_certificaten : art2_343a_lid6_aansprakelijk true true (art2_343a_lid8_anders true false) = true ∧
    art2_343a_lid6_aansprakelijk true false (art2_343a_lid8_anders true false) = false ∧
    art2_343a_lid6_aansprakelijk true true (art2_343a_lid8_anders true true) = false ∧
    art2_343a_lid6_aansprakelijk false true true = false ∧ art2_343a_lid6_gegevens true true false = false ∧
    art2_343a_lid6_gegevens true false false = true ∧ art2_343a_lid6_gegevens false true false = true ∧
    art2_343a_lid6_gegevens true true true = true := by decide

/-- **De verweerders delen de rest naar het aantal dat zij moeten nemen, en de rest gaat nooit over de grens heen.** -/
theorem art2_343a_verdeling_nietMeer (n : Nat) (vastgesteld : List Nat) : (art2_343a_verdeling n vastgesteld).sum ≤ n :=
  evenredig_nietMeer n vastgesteld

/-! ## De prijs vaststellen als partijen het over de overdracht eens zijn (art. 2:343c) -/

/-- Wie bepaalt welke aanwijzing de deskundigen krijgen: partijen samen, of de ondernemingskamer naar billijkheid. -/
inductive Waardering where
  | partijen
  | naarBillijkheid
  deriving DecidableEq, Repr

/-- Art. 2:343c lid 1: bestaat overeenstemming dat de aandeelhouder zijn aandelen zal overdragen tegen een nader vast te stellen prijs, dan
kunnen partijen gezamenlijk de ondernemingskamer vragen die prijs vast te stellen. Eén partij kan het vragen als de andere in
haar verweerschrift verklaart zich niet te verzetten; zwijgen is niet genoeg. -/
@[artikel "2:343c" 1]
def art2_343c_lid1_verzoek (overeenstemming gezamenlijk anderVerklaartGeenVerzet : Bool) : Bool :=
  overeenstemming && (gezamenlijk || anderVerklaartGeenVerzet)

/-- Art. 2:343c lid 2: partijen kunnen aanwijzingen vragen over de waarderingsmaatstaf, de waarderingsdatum en andere omstandigheden. Voorzover
partijen het daarover niet eens zijn, beslist de ondernemingskamer naar billijkheid. Lezing: dat geldt per aanwijzing (zie de kop). `eensOver`:
per aanwijzing, of partijen het eens zijn. -/
@[artikel "2:343c" 2]
def art2_343c_lid2_beslist (eensOver : List Bool) : List Waardering :=
  eensOver.map fun e => if e then .partijen else .naarBillijkheid

/- Art. 2:343c lid 3: de regels van art. 2:343 lid 2 (behalve de leden 6 en 7 van art. 2:336a), lid 6 van art. 2:343 en art. 2:343a gelden
zoveel mogelijk ook hier. Die regels hebben hun eigen label; deze attribuutregel zegt alleen dat zij meedoen. -/
attribute [artikel "2:343c" 3] art2_336a_lid3_oproep art2_336a_lid4_verweerschrift art2_337_lid1_werkt art2_337_lid2_forum
  art2_338_lid1_verbod art2_338_lid1_okToestemming art2_338_lid3_voorlopig art2_339_lid1_deskundigen art2_339_lid2_metBeding
  art2_339_lid3_zonderDeskundigen art2_340_lid1_kosten art2_340_lid2_prijsInToewijzing art2_340_lid3_rekeningMet
  art2_343_lid6_bevelbaar art2_341_343a_betekeningWerkt art2_341_343a_levering art2_341_343a_gelijkgesteld
  art2_341_lid2_aanbod art2_341_lid2_aanvaarding art2_341_lid2_mededeling art2_341_lid3_terug art2_343a_verdeling
  art2_341_lid4_leverancier art2_341_lid5_overigenOvernemen art2_341_lid6_overigen art2_343a_lid6_aansprakelijk
  art2_343a_lid8_anders art2_343a_lid6_gegevens art2_341_lid6_delen art2_341_lid2_leveren art2_343a_lid1_overnemen
  art2_341_lid7_beslist art2_340_lid1_prijsBepalen

/-- Art. 2:343c lid 4: verklaren partijen dat het deskundigenbericht tussen hen als vaststellingsovereenkomst zal werken, dan geldt het
voorlopige deskundigenbericht (art. 190 lid 4 en 202 lid 1 Rv). Een partij kan zich op art. 7:904 lid 1 BW slechts beroepen gedurende
vier weken vanaf de verzending van dat bericht aan haar door de griffier. `verklaard`: de verklaring is gedaan; `verzondenOp` en `beroepOp`: de dagen. Uitkomst: het beroep is toegelaten. -/
@[artikel "2:343c" 4]
def art2_343c_lid4_beroepOpen (verklaard : Bool) (verzondenOp : Dag) (beroepOp : Option Dag) : Bool :=
  verklaard && binnenTermijn verzondenOp (.weken 4) beroepOp

vereist WetboekVanBurgerlijkeRechtsvordering art "190" lid 4 voor art2_343c_lid4_beroepOpen omdat "het voorlopig deskundigenbericht"
vereist WetboekVanBurgerlijkeRechtsvordering art "202" lid 1 voor art2_343c_lid4_beroepOpen omdat "het voorlopig deskundigenbericht"

/-- Art. 2:343c lid 4, tweede zin, met art. 7:904 lid 1: het deskundigenbericht is een beslissing van een derde. Is gebondenheid daaraan onaanvaardbaar,
dan is het vernietigbaar, maar alleen voor de partij die er binnen de vier weken een beroep op doet. -/
@[artikel "2:343c" 4, artikel "7:904" 1]
def art2_343c_lid4_vernietigbaar (verklaard : Bool) (verzondenOp : Dag) (beroepOp : Option Dag) (onaanvaardbaar : Bool) : Bool :=
  art2_343c_lid4_beroepOpen verklaard verzondenOp beroepOp && art7_904_lid1_vernietigbaar .derde onaanvaardbaar

/-- Art. 2:343c lid 4, derde zin: "Bij toepassing van artikel 904 lid 2 van Boek 7 is de ondernemingskamer bevoegd." Zij, en niet de gewone rechter,
vervangt een bericht dat is vernietigd, nietig blijkt of niet op tijd komt. -/
@[artikel "2:343c" 4, artikel "7:904" 2]
def art2_343c_lid4_vervangt (verklaard vernietigd nietig nietOpTijd anders : Bool) : Bool :=
  verklaard && art7_904_lid2_rechter .derde vernietigd nietig nietOpTijd anders

/-- **Na vier weken staat het deskundigenbericht vast, hoe onaanvaardbaar het ook is; daarvoor is het vernietigbaar en vervangt de ondernemingskamer
het.** Zonder de verklaring van partijen geldt dit alles niet. -/
theorem art2_343c_lid4_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_343c_lid4_vernietigbaar true b (some (b + 28)) true = true ∧ art2_343c_lid4_vernietigbaar true b (some (b + 29)) true = false ∧
    art2_343c_lid4_vernietigbaar true b (some (b + 28)) false = false ∧ art2_343c_lid4_vernietigbaar false b (some b) true = false ∧
    art2_343c_lid4_vervangt true true false false false = true ∧ art2_343c_lid4_vervangt false true false false false = false ∧
    art2_343c_lid4_vervangt true false false false false = false := by decide +kernel

/-- Art. 2:343c lid 5: tegen beslissingen van de ondernemingskamer op grond van dit artikel staat geen hogere voorziening open. -/
@[artikel "2:343c" 5]
def art2_343c_lid5_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- **Partijen die het eens zijn, vragen samen om de prijs; één partij vraagt het alleen als de ander verklaart zich niet te verzetten. Zonder overeenstemming
is er niets om vast te stellen. Over een aanwijzing waarover zij het niet eens zijn, beslist de ondernemingskamer naar billijkheid.** Na een vaststelling met deskundigen heeft een partij vier weken om zich op art. 7:904 lid 1 BW te beroepen. -/
theorem art2_343c_verzoek : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_343c_lid1_verzoek true true false = true ∧ art2_343c_lid1_verzoek true false true = true ∧
    art2_343c_lid1_verzoek true false false = false ∧ art2_343c_lid1_verzoek false true true = false ∧
    art2_343c_lid2_beslist [false] = [.naarBillijkheid] ∧ art2_343c_lid2_beslist [true] = [.partijen] ∧
    art2_343c_lid2_beslist [true, false, true] = [.partijen, .naarBillijkheid, .partijen] ∧
    art2_343c_lid4_beroepOpen true b (some (b + 28)) = true ∧ art2_343c_lid4_beroepOpen true b (some (b + 29)) = false ∧
    art2_343c_lid4_beroepOpen false b (some (b + 1)) = false := by decide +kernel

/-- **Wat de ondernemingskamer over de toestemming, de deskundigen of de uitvoering beslist, kan niet worden vernietigd, dus leidt niet tot
ongedaanmaking. De prijsbeschikking wel.** -/
theorem art2_341a_geenRechtsmiddel : (art2_341a_lid1 art2_338_lid1_hogereVoorziening true).2 = false ∧
    (art2_341a_lid1 art2_339_lid1_hogereVoorziening true).2 = false ∧ (art2_341a_lid1 art2_341_lid7_hogereVoorziening true).2 = false ∧
    (art2_341a_lid1 art2_343a_lid7_hogereVoorziening true).2 = false ∧ (art2_341a_lid1 art2_343c_lid5_hogereVoorziening true).2 = false ∧
    (art2_341a_lid1 art2_340_lid1_hogereVoorziening true).2 = true := by decide

/-! ## Grenzen van de regels -/

/-- **Een verzoek vraagt een derde én een onduldbaar belang. Een samenhangende vordering wordt alleen met het verzoek behandeld als zij tussen
de juiste partijen loopt, en een oproep is er alleen als er een verweerder is. Een verweerschrift komt voor het
bepaalde tijdstip, dat zelf voor de mondelinge behandeling ligt.** -/
theorem art2_336a_grenzen : let gewoon : Verzoeker := .aandeelhouder none none
    art2_336a_lid1_bevelen [(gewoon, { aantal := 33 })] [{ aantal := 67 }] true = false ∧
    art2_336a_lid1_bevelen [(gewoon, { aantal := 34 })] [{ aantal := 66 }] false = false ∧
    art2_336a_lid1_bevelen [(gewoon, { aantal := 34 })] [{ aantal := 66 }] true = true ∧
    art2_336a_lid1_bevelen [(gewoon, { aantal := 30 }), (.aandeelhouder none (some 4), { aantal := 40 })] [{ aantal := 30 }] true = true ∧
    art2_336a_lid1_bevelen [(.aandeelhouder none (some 1), { aantal := 40 })] [{ aantal := 60 }] true = false ∧
    art2_336a_lid1_bevelen [(.vennootschapOfDochter, { aantal := 40 })] [{ aantal := 60 }] true = false ∧
    art2_336a_lid1_bevelen [] [] true = false ∧ art2_336a_lid6_samenhang true true false = true ∧
    art2_336a_lid6_samenhang true false true = true ∧ art2_336a_lid6_samenhang true false false = false ∧
    art2_336a_lid6_samenhang false true true = false ∧ art2_336a_lid7_splitsen false true = false ∧
    art2_336a_lid7_splitsen true false = false ∧ art2_336a_lid7_splitsen true true = true ∧
    art2_336a_lid3_oproep 0 = none ∧ art2_336a_lid3_oproep 1 = some .exploot ∧
    art2_336a_lid4_verweerschrift false 9 10 20 = false ∧ art2_336a_lid4_verweerschrift true 10 10 20 = false ∧
    art2_336a_lid4_verweerschrift true 9 10 20 = true ∧ art2_336a_lid4_verweerschrift true 9 20 20 = false := by decide

/-- **Zonder betekening geldt er geen verbod, ook niet als de beschikking nog niet onherroepelijk is.** -/
theorem art2_338_geenBetekening : art2_338_lid1_verbod none (some 20) 15 false = false ∧
    art2_338_lid1_verbod none none 15 false = false := by decide

/-- **Een voorlopige voorziening werkt tot de dag van de overdracht, en alleen als zij is getroffen.** -/
theorem art2_338_voorlopig : art2_338_lid3_voorlopig true none 5 = true ∧ art2_338_lid3_voorlopig true (some 10) 9 = true ∧
    art2_338_lid3_voorlopig true (some 10) 10 = false ∧ art2_338_lid3_voorlopig false none 5 = false := by decide

/-- **Eén deskundige is genoeg, en zonder toewijzing hoeft er niemand te worden benoemd.** -/
theorem art2_339_deskundigen_aantal : art2_339_lid1_deskundigen true false 1 = true ∧
    art2_339_lid1_deskundigen true false 2 = true ∧ art2_339_lid1_deskundigen false false 0 = true := by decide

/-- **Een beding telt voor de deskundigen alleen als het de overdracht niet onmogelijk maakt.** -/
theorem art2_339_metBeding_grenzen : art2_339_lid2_metBeding false false = false ∧ art2_339_lid2_metBeding true true = false ∧
    art2_339_lid2_metBeding true false = true := by decide

/-- **Betekening telt op de dag zelf mee, en een verklaring of onherroepelijkheid op de dag van betekening ook.** -/
theorem art2_341_betekening_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_343a_betekeningWerkt b false (some b) none = true ∧ art2_341_343a_betekeningWerkt b false none (some b) = true ∧
    art2_341_343a_betekeningWerkt b false none none = false ∧ art2_341_343a_gelijkgesteld true none false false = true ∧
    art2_341_343a_gelijkgesteld false (some .aandeelhouder) false false = false ∧
    art2_341_343a_gelijkgesteld false (some .aandeelhouder) false true = true ∧
    art2_341_343a_gelijkgesteld false (some .certificaathouder) false true = false ∧
    art2_341_343a_gelijkgesteld false (some .certificaathouder) true true = true ∧ art2_341_343a_gelijkgesteld false none true true = false := by decide +kernel

/-- **Een maand om te aanvaarden, en daarna een week om mee te delen.** Na één maand is het 1 oktober; de mededeling mag tot en met 8 oktober. -/
theorem art2_341_termijnen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid2_aanvaarding b (some (Datum.nr ⟨2026, 10, 1⟩)) true = true ∧
    art2_341_lid2_aanvaarding b (some (Datum.nr ⟨2026, 10, 1⟩)) false = false ∧
    art2_341_lid2_aanvaarding b (some (Datum.nr ⟨2026, 10, 2⟩)) true = false ∧
    art2_341_lid2_mededeling b (some (Datum.nr ⟨2026, 10, 8⟩)) = true ∧
    art2_341_lid2_mededeling b (some (Datum.nr ⟨2026, 10, 9⟩)) = false := by decide +kernel

/-- **Lid 1 geldt alleen voor de aandelen die niet zijn aanvaard of niet binnen twee weken zijn betaald, niet voor de rest.** De termijn telt tot en met
de veertiende dag na ontvangst van de mededeling, en alleen als de aandeelhouder wilde leveren. -/
theorem art2_341_lid3_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid3_terug 5 [(5, some (b + 1))] b true = 0 ∧ art2_341_lid3_terug 5 [(4, some (b + 1))] b true = 1 ∧
    art2_341_lid3_terug 5 [] b true = 5 ∧ art2_341_lid3_terug 5 [(3, none), (2, some (b + 14))] b true = 3 ∧
    art2_341_lid3_terug 5 [(3, some (b + 15)), (1, some b)] b true = 4 ∧ art2_341_lid3_terug 5 [(5, none)] b false = 0 := by decide +kernel

/-- **Blijft een verzoeker in gebreke, dan moeten de anderen binnen twee weken overnemen, en niet later.** -/
theorem art2_341_lid5_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid5_overigenOvernemen false b none = true ∧ art2_341_lid5_overigenOvernemen true b (some (b + 14)) = true ∧
    art2_341_lid5_overigenOvernemen true b (some (b + 15)) = false ∧ art2_341_lid5_overigenOvernemen true b none = false := by decide +kernel

/-- **Bij uitstoting zijn certificaathouders alleen aansprakelijk als de verzoeker beheerder is én zij met het verzoek hebben ingestemd, en de anderen betalen
het deel van wie in gebreke blijft.** -/
theorem art2_341_lid6_grenzen : art2_341_lid6_aansprakelijk false true = false ∧ art2_341_lid6_aansprakelijk true false = false ∧
    art2_341_lid6_aansprakelijk true true = true ∧ art2_341_lid6_overigen true true false = false ∧
    art2_341_lid6_overigen true true true = true ∧ art2_341_lid6_overigen true false false = true ∧
    art2_341_lid6_overigen false false false = true := by decide

/-- **De prijsveroordeling van art. 2:340 lid 4 omvat de certificaathouders alleen bij een beheerder die ze laat instemmen.** -/
theorem art2_340_lid4_grenzen : art2_340_lid4_veroordeling true false false = (true, false) ∧
    art2_340_lid4_veroordeling true true true = (true, true) ∧ art2_340_lid4_veroordeling false true true = (false, false) := by decide

/-- **Een beslissing over de uitvoering komt alleen op verzoek van een partij én over een geschil.** -/
theorem art2_341_lid7_grenzen : art2_341_lid7_beslist true false = false ∧ art2_341_lid7_beslist false true = false ∧
    art2_341_lid7_beslist true true = true := by decide

/-- **Zonder onherroepelijkheid gaat het stemrecht niet over, ook niet na toewijzing; een vruchtgebruiker zonder stemrecht heeft het ook niet.** -/
theorem art2_342_zonderOnherroepelijk : let b : Beperktgerechtigde := .vruchtgebruiker { bepaald := true, vrijOverdraagbaar := true }
    art2_342_lid3_stemtNog b true none 5 = true ∧ art2_342_lid3_stemtNog b false none 5 = true ∧
    art2_342_lid3_stemtNog (.vruchtgebruiker {}) true none 5 = false ∧
    art2_342_lid3_stemtNog (.pandhouderBv { afspraak := { bepaald := true, vrijOverdraagbaar := true } } false) false none 5 = false := by decide

/-- **De vennootschap neemt over wat zij mag verkrijgen, ook als alleen zij zich misdroeg, maar niet om gedrag van een buitenstaander.** -/
theorem art2_343_vennootschap_grenzen : art2_343_lid1_vennootschap [.vennootschap] true 7 = 7 ∧
    art2_343_lid1_vennootschap [.andereMedeAandeelhouder] true 7 = 7 ∧ art2_343_lid1_vennootschap [.buitenstaander] true 7 = 0 ∧
    art2_343_lid1_vennootschap [.vennootschap] false 7 = 0 ∧ art2_343_lid1_vennootschap [] true 7 = 0 := by decide

end Wetgeving.BurgerlijkWetboek
