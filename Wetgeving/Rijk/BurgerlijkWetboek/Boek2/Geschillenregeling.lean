import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.EigenAandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig

/-!
# Burgerlijk Wetboek Boek 2, titel 8 afdeling 1: de geschillenregeling (art. 2:336–2:343c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:342a is vervallen; er is geen regel voor. De ondernemingskamer van het gerechtshof Amsterdam is hier geen type. Haar oordelen
(over open normen, over de noodzaak van een maatregel, over de billijkheid) zijn invoer: de regel zegt wat volgt als zij er één heeft gegeven.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:336a lid 2 ("voor zover certificaten door anderen worden gehouden"): het verzoek mag voor het deel van de aandelen waarvoor de
  voorwaarde geldt. `Verzoeker.mag` geeft dat aantal. Een beheerder vraagt voor zijn beheerde aandelen, of niet: de instemming is er of niet.
- Art. 2:337 lid 1 ("voorzover"): de afwijking wordt als geheel getoetst. Open punt: een deel dat wel kan, is niet uitgewerkt; de regels kennen
  geen onderdelen van een afwijking.
- Art. 2:340 lid 3 ("voorzover ... tot een kennelijk onredelijke prijs"): open punt. De tekst geeft geen maat voor het onredelijke deel van de
  prijs; het beding telt geheel of niet.
- Art. 2:343 lid 1, derde zin ("voorzover artikel 98 of 207 ... in de weg staat"): bij de nv valt alleen het nominale bedrag boven de helft van
  het kapitaal af (art. 2:98 lid 2); `art2_343_lid1_nv` geeft het aantal dat wordt toegewezen. De overige eisen (statuten, prijs, vrije ruimte)
  gelden voor het geheel; de prijs van het geheel blijft gelden, want de tekst geeft geen prijs per aandeel. Open punt bij de bv (art. 2:207):
  de toets gaat over de prijs, en `art2_343_lid1_bv` blijft een Bool.
- Art. 2:336a lid 7: splitsen kan alleen als er een vordering van lid 6 is; het verzoek alleen is niet te splitsen.
- Art. 2:338 lid 1 ("tot de dag waarop de beschikking onherroepelijk is"): het verbod geldt tot die dag, niet tot en met.
  De betekening telt mee op de dag zelf.
- Art. 2:339 lid 3 ("indien ... alsmede indien"): de twee gronden zijn alternatieven. Lezing met "en": beide moeten gelden.
- Art. 2:340 lid 1: de tekst zegt niets over een hogere voorziening tegen de prijsbeschikking. Art. 2:341a lid 1 gaat ervan uit dat
  er een is; daarom is die hier open.
- Art. 2:341a en 2:343b: de "beschikking als bedoeld in art. 2:343a lid 1" is de prijsbeschikking.
- Art. 2:343c lid 3, "lid 6": lid 6 van art. 2:343, niet van art. 2:343c (dat geen lid 6 heeft).
- Art. 2:341 lid 2 en 2:343a lid 2: "onverwijld" is geen termijn en niet als termijn uitgewerkt.
- Art. 2:343 lid 1 ("verkrijging in de weg staat"), nv en bv: de machtiging van art. 2:98 lid 4 wordt als verleend gedacht. Een verbod in de
  statuten telt alleen als het op de dag van het verzoek gold én nog geldt. Een wijziging na het verzoek die ten nadele van de verzoeker is,
  telt niet mee; een die hem ten goede komt, wel.
- Art. 2:341 lid 1 ("geschiedt nadat"): een verklaring of onherroepelijkheid op de dag van betekening telt mee (`≤`). De strikte lezing
  (alleen op een eerdere dag) zou `≤` vervangen door `<`; op dagniveau beslist de tekst dat niet.
- Art. 2:341 lid 1 ("tenzij anders wordt overeengekomen"): de verdeling naar evenredigheid geldt zonder die afspraak. Met een afspraak geeft de
  wet geen verdeling (`none`).
- Art. 2:343c lid 2 ("voorzover partijen niet eenstemmig zijn"): per aanwijzing afzonderlijk (waarderingsmaatstaf, datum, overige
  omstandigheden); `art2_343c_lid2_beslist` geeft per aanwijzing wie beslist.

De regels van art. 2:343 lid 2 en 2:343c lid 3 zijn met `attribute` aan de bestaande regels gehangen; de tekst noemt die regels
daar, niet opnieuw.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gedeeld -/

/-- Of tegen een beschikking van de ondernemingskamer nog een hogere voorziening openstaat. -/
inductive HogereVoorziening where
  | mogelijk
  | uitgesloten
  deriving DecidableEq, Repr

/-! ## Toepassingsbereik (art. 2:336) -/

/-- Art. 2:336: deze afdeling geldt voor de bv en de nv, tenzij hun aandelen of certificaten zijn toegelaten tot de ruime kring
(`Notering.ruim`: een gereglementeerde markt, een multilaterale handelsfaciliteit of een vergelijkbaar systeem buiten de EU). -/
@[artikel "2:336"]
def art2_336_van (r : Rechtsvorm) (n : Notering) : Bool :=
  (r == .beslotenVennootschap || r == .naamlozeVennootschap) && !n.ruim

/-- **Een nv op een handelsfaciliteit of op de beurs valt er niet onder; een niet-genoteerde bv of nv wel, en een stichting nooit.**
Telde men alleen de smalle kring (`Notering.beurs`), dan viel de nv op de handelsfaciliteit er ten onrechte wel onder. -/
theorem art2_336_kringen : art2_336_van .naamlozeVennootschap .multilateraleHandelsfaciliteit = false ∧
    art2_336_van .naamlozeVennootschap .gereglementeerdeMarkt = false ∧ art2_336_van .naamlozeVennootschap .geen = true ∧
    art2_336_van .beslotenVennootschap .geen = true ∧ art2_336_van .stichting .geen = false := by decide

/-! ## Uitstoting op verzoek van een derde van het kapitaal (art. 2:336a) -/

/-- De verzoekers samen en het geplaatste kapitaal, beide als nominaal bedrag. -/
structure Verzoekersbelang where
  kapitaal : Nat
  geplaatst : Nat
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 1 en 2:342 lid 1: de verzoekers verschaffen samen ten minste een derde van het geplaatste kapitaal. -/
@[artikel "2:336a" 1, artikel "2:342" 1]
def art2_336a_lid1_derde (v : Verzoekersbelang) : Bool := decide (v.geplaatst ≤ 3 * v.kapitaal)

/-- Art. 2:336a lid 1: de ondernemingskamer kan bevelen dat een aandeelhouder zijn aandelen overdraagt (art. 2:341) als de verzoekers
een derde hebben en zijn gedragingen het belang van de vennootschap zodanig schaden dat zijn aandeelhouderschap in redelijkheid niet
kan worden geduld. `zodanigOnduldbaar` is dat oordeel: invoer, geen berekening. -/
@[artikel "2:336a" 1]
def art2_336a_lid1_bevelen (v : Verzoekersbelang) (zodanigOnduldbaar : Bool) : Bool :=
  art2_336a_lid1_derde v && zodanigOnduldbaar

/-- Wie het verzoek van art. 2:336a lid 1 indient. -/
@[artikel "2:336a" 2]
inductive Verzoeker where
  /-- De vennootschap of een dochter van haar. -/
  | vennootschapOfDochter
  /-- Een houder van aandelen waarvan de vennootschap of een dochter certificaten houdt. `anderenHouden`: het aantal aandelen waarvan de certificaten bij anderen berusten. -/
  | certificatenBijVennootschap (anderenHouden : Nat)
  /-- Een aandeelhouder ten titel van beheer. `certificaathoudersVooraf`: de certificaathouders hebben vooraf ingestemd. -/
  | beheerder (certificaathoudersVooraf : Bool)
  /-- Ieder ander. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 2: de vennootschap of een dochter vraagt het nooit. Wie certificaten heeft die niet alleen bij de vennootschap of een
dochter berusten, vraagt het voor zover die van anderen zijn. Een beheerder vraagt het alleen voor de aandelen die hij beheert, en alleen
met instemming van de certificaathouders. `aantal`: voor hoeveel aandelen de verzoeker het vraagt. Uitkomst: voor hoeveel het mag (zie de kop). -/
@[artikel "2:336a" 2]
def Verzoeker.mag : Verzoeker → Nat → Nat
  | .vennootschapOfDochter, _ => 0
  | .certificatenBijVennootschap anderenHouden, aantal => min anderenHouden aantal
  | .beheerder vooraf, aantal => if vooraf then aantal else 0
  | .ander, aantal => aantal

/-- Hoe de verweerders worden opgeroepen. -/
inductive Oproepvorm where
  /-- Bij dagvaarding, zoals art. 271 Rv gewoon is. -/
  | dagvaarding
  /-- Bij exploot, zoals art. 2:336a lid 3 voorschrijft. -/
  | exploot
  deriving DecidableEq, Repr

/-- Art. 2:336a lid 3: de ondernemingskamer beveelt in ieder geval de oproeping van de verweerders, bij exploot en niet bij dagvaarding.
`verweerders`: het aantal. Zonder verweerders is er niemand om op te roepen (`none`). -/
@[artikel "2:336a" 3]
def art2_336a_lid3_oproep (verweerders : Nat) : Option Oproepvorm :=
  if 0 < verweerders then some .exploot else none

vereist WetboekVanBurgerlijkeRechtsvordering art "271" voor art2_336a_lid3_oproep omdat "lid 3 wijkt af van de dagvaarding"
vereist WetboekVanBurgerlijkeRechtsvordering art "279" voor art2_336a_lid3_oproep omdat "onverminderd art. 279 Rv"

/-- Art. 2:336a lid 4: iedere belanghebbende kan een verweerschrift indienen tot een door de ondernemingskamer bepaald tijdstip voor de
aanvang van de mondelinge behandeling. `opTijd`: het is op of voor dat tijdstip ingediend. -/
@[artikel "2:336a" 4]
def art2_336a_lid4_verweerschrift (belanghebbende opTijd : Bool) : Bool := belanghebbende && opTijd

vereist WetboekVanBurgerlijkeRechtsvordering art "282" lid 1 voor art2_336a_lid4_verweerschrift omdat "lid 4 wijkt af van de termijn voor het verweerschrift"

/-- Art. 2:336a lid 5 en 2:343 lid 5: de ondernemingskamer kan haar beslissing voor een termijn aanhouden als blijkt dat de vennootschap
of aandeelhouders maatregelen toezeggen die het nadeel zoveel mogelijk ongedaan maken of beperken. `toegezegdEnGeschikt`: dat oordeel,
invoer. -/
@[artikel "2:336a" 5, artikel "2:343" 5]
def art2_336a_lid5_aanhouden (toegezegdEnGeschikt : Bool) : Bool := toegezegdEnGeschikt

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

vereist WetboekVanBurgerlijkeRechtsvordering art "71" lid 4 voor art2_336a_lid7_splitsen omdat "de gesplitste zaken gaan verder in de stand waarin zij zijn"

/-- **Een derde is precies een derde: 33 van de 100 is te weinig, 34 genoeg, en 100 van 300 ook.** -/
theorem art2_336a_derde : art2_336a_lid1_derde ⟨33, 100⟩ = false ∧ art2_336a_lid1_derde ⟨34, 100⟩ = true ∧
    art2_336a_lid1_derde ⟨100, 300⟩ = true := by decide

/-- **De vennootschap en haar dochter vragen het nooit; een beheerder alleen voor zijn beheerde aandelen en met instemming van de
certificaathouders. Bij certificaten van anderen mag het verzoek voor zover die van anderen zijn, en niet voor meer aandelen dan gevraagd.** -/
theorem art2_336a_verzoeker : Verzoeker.mag .vennootschapOfDochter 10 = 0 ∧ Verzoeker.mag (.beheerder false) 10 = 0 ∧
    Verzoeker.mag (.beheerder true) 10 = 10 ∧ Verzoeker.mag (.certificatenBijVennootschap 0) 10 = 0 ∧
    Verzoeker.mag (.certificatenBijVennootschap 4) 10 = 4 ∧ Verzoeker.mag (.certificatenBijVennootschap 12) 10 = 10 := by decide

/-! ## Afwijken van de regeling (art. 2:337) -/

/-- Art. 2:337 lid 1: een afwijking in de statuten of een overeenkomst van deze afdeling werkt niet, voor zover zij de overdracht
onmogelijk of uiterst bezwaarlijk maakt. `maaktOnmogelijkOfBezwaarlijk`: dat is het geval. Lezing: de afwijking wordt als geheel getoetst. -/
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

/-- **Een arbitrageclausule maakt een onmogelijke afwijking niet geldig.** Het geschil kan naar de arbitrage, maar een afwijking die de
overdracht onmogelijk maakt, werkt daarna nog steeds niet. -/
theorem art2_337_arbitrage : art2_337_lid2_forum true = .arbitrage ∧ art2_337_lid1_werkt true = false := by decide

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

/-- Art. 2:338 lid 2: na toewijzing kan de verweerder de aandelen alleen overdragen met inachtneming van art. 2:339 tot en met 2:341.
`volgensAfdeling`: de overdracht gaat zo. -/
@[artikel "2:338" 2]
def art2_338_lid2_overdracht (toegewezen volgensAfdeling : Bool) : Bool := !toegewezen || volgensAfdeling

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
    art2_338_lid2_overdracht true false = false ∧ art2_338_lid2_overdracht false false = true := by decide

/-! ## De deskundigen en de waarde (art. 2:339) -/

/-- Art. 2:339 lid 1: bij toewijzing benoemt de ondernemingskamer een of meer deskundigen die schriftelijk over de prijs berichten. Dat
moet, tenzij lid 3 het achterwege laat (`zonderUitzondering`). `aantal`: het aantal benoemde deskundigen. De artikelen 186 tot en met
191 Rv zijn voor het overige van overeenkomstige toepassing, tenzij de aard van de zaak zich daartegen verzet; de artikelen 2:351 en 2:352
gelden zonder dat voorbehoud. -/
@[artikel "2:339" 1]
def art2_339_lid1_deskundigen (toegewezen zonderUitzondering : Bool) (aantal : Nat) : Bool :=
  !toegewezen || zonderUitzondering || decide (1 ≤ aantal)

vereist WetboekVanBurgerlijkeRechtsvordering art "186" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "187" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "188" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "189" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "190" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist WetboekVanBurgerlijkeRechtsvordering art "191" voor art2_339_lid1_deskundigen omdat "deskundigen, overeenkomstig toegepast"
vereist BurgerlijkWetboek art "2:351" voor art2_339_lid1_deskundigen omdat "de deskundigen hebben de inzage van art. 2:351 nodig"
vereist BurgerlijkWetboek art "2:352" voor art2_339_lid1_deskundigen omdat "bevelen bij belemmering van de inzage, art. 2:352"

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
Lezing: "alsmede" betekent "of" (zie de kop). -/
@[artikel "2:339" 3]
def art2_339_lid3_zonderDeskundigen (overeenstemming duidelijkeMaatstaf prijsZonderMeer : Bool) : Bool :=
  overeenstemming || (duidelijkeMaatstaf && prijsZonderMeer)

/-- **Overeenstemming over de waarde is genoeg om geen deskundigen te benoemen, ook zonder duidelijke maatstaf.** Zonder die overeenstemming
en zonder maatstaf blijft de benoeming verplicht. Lezing met "en" zou de overeenstemming alleen niet laten volstaan. -/
theorem art2_339_lid3_of : art2_339_lid3_zonderDeskundigen true false false = true ∧
    art2_339_lid3_zonderDeskundigen false true true = true ∧ art2_339_lid3_zonderDeskundigen false true false = false ∧
    art2_339_lid3_zonderDeskundigen false false true = false ∧ art2_339_lid1_deskundigen true false 0 = false ∧
    art2_339_lid1_deskundigen true true 0 = true := by decide

/-! ## De prijs en de kosten (art. 2:340) -/

/-- Wie de kosten van het deskundigenbericht kan dragen (art. 2:340 lid 1). -/
inductive Geschilkostendrager where
  | verzoeker
  | verweerder
  | vennootschap
  deriving DecidableEq, Repr

/-- Art. 2:340 lid 1: na het bericht van de deskundigen bepaalt de ondernemingskamer de prijs, en in dezelfde beschikking wie van de partijen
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

/-- Art. 2:341 lid 1 en 2:343a lid 1, laatste zin: betekening van de beschikking telt voor de termijn alleen als de beschikking
uitvoerbaar bij voorraad is bij het uitspreken (`uitvoerbaarBijBeschikking`), of later alsnog zo verklaard, of als zij onherroepelijk is
geworden. `betekend`: de dag van betekening; de andere data zijn de dag van die gebeurtenis, als zij er is. -/
@[artikel "2:341" 1, artikel "2:343a" 1]
def art2_341_343a_betekeningWerkt (betekend : Dag) (uitvoerbaarBijBeschikking : Bool) (uitvoerbaarVerklaardOp onherroepelijkOp : Option Dag) :
    Bool :=
  uitvoerbaarBijBeschikking || uitvoerbaarVerklaardOp.any (· ≤ betekend) || onherroepelijkOp.any (· ≤ betekend)

/-- Art. 2:341 lid 1 en 2:343a lid 1: de aandelen worden binnen twee weken na de betekening geleverd tegen gelijktijdige betaling.
`geleverdOp`: de dag van de levering, als die er is. -/
@[artikel "2:341" 1, artikel "2:343a" 1]
def art2_341_343a_levering (betekend : Dag) (geleverdOp : Option Dag) : Bool :=
  binnenTermijn betekend (.weken 2) geleverdOp

/-- Art. 2:341 lid 1, laatste zin, en 2:343a lid 1, laatste zin: wie in het verweerschrift vraagt in dezelfde positie te worden geplaatst als
de verzoekers of de verweerders, telt mee. `partij`: hij is zelf verzoeker of verweerder. -/
@[artikel "2:341" 1, artikel "2:343a" 1]
def art2_341_343a_gelijkgesteld (partij wensInVerweerschrift : Bool) : Bool := partij || wensInVerweerschrift

/-- Art. 2:341 lid 1, derde zin: de aanvaarding gaat zoveel mogelijk naar evenredigheid van ieders aandelenbezit, tenzij anders wordt
overeengekomen. `anders`: dat is overeengekomen; dan geeft de wet geen verdeling (`none`). Lid 5 kent dat voorbehoud niet: daar is `anders`
false. `bezit`: het aantal aandelen van ieder. -/
@[artikel "2:341" 1, artikel "2:341" 5]
def art2_341_verdeling (anders : Bool) (aantal : Nat) (bezit : List Nat) : Option (List Nat) :=
  if anders then none else some (evenredig aantal bezit)

/-- Art. 2:341 lid 2 en 2:343a lid 2: moeten de aandelen eerst worden aangeboden aan de anderen (art. 2:195 of een regeling in de statuten),
dan biedt de vennootschap ze namens de verweerder of verzoeker aan, verdeeld zoals art. 2:195 lid 1 dat doet. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_aanbod (aantal soort : Nat) (mede : List Medeaandeelhouder) (statutenRuimer : Bool) : List Nat :=
  art2_195_aanbod aantal soort mede statutenRuimer

/-- Art. 2:341 lid 2 en 2:343a lid 2: de aandeelhouders kunnen het aanbod binnen één maand na verzending aanvaarden.
`aanvaardOp`: de dag van de aanvaarding, als die er is. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_aanvaarding (verzondenOp : Dag) (aanvaardOp : Option Dag) : Bool :=
  binnenTermijn verzondenOp (.maanden 1) aanvaardOp

/-- Art. 2:341 lid 2 en 2:343a lid 2: binnen een week na het verstrijken van die maand deelt de vennootschap mee wie hoeveel heeft aanvaard.
`mededeeldOp`: de dag van die mededeling, als zij er is. -/
@[artikel "2:341" 2, artikel "2:343a" 2]
def art2_341_lid2_mededeling (verzondenOp : Dag) (mededeeldOp : Option Dag) : Bool :=
  (AlgemeneTermijnenwet.einddag verzondenOp (.maanden 1)).any fun e => binnenTermijn e (.weken 1) mededeeldOp

/-- Art. 2:341 lid 3 en 2:343a lid 3: lid 1 geldt voor de aandelen die niet of niet volledig zijn aanvaard, of waarvoor de prijs niet binnen
twee weken na de mededeling tijdig is betaald aan de partij die tot gelijktijdige levering wilde overgaan. `aangeboden` en `aanvaard`:
aantallen aandelen. `gelijktijdigeLeveringGewild`: die partij wilde dat; zonder die wens telt de betaaltermijn niet. -/
@[artikel "2:341" 3, artikel "2:343a" 3]
def art2_341_lid3_terug (aangeboden aanvaard : Nat) (mededeeldOp : Dag) (betaaldOp : Option Dag) (gelijktijdigeLeveringGewild : Bool) : Bool :=
  decide (aanvaard < aangeboden) || (gelijktijdigeLeveringGewild && !binnenTermijn mededeeldOp (.weken 2) betaaldOp)

/-- Art. 2:341 lid 4 en 2:343a lid 4: blijft de verweerder (of de verzoeker) in gebreke met de levering, dan levert de vennootschap namens hem
tegen gelijktijdige betaling. -/
inductive Leverancier where
  | zelf
  | vennootschapNamens
  deriving DecidableEq, Repr

@[artikel "2:341" 4, artikel "2:343a" 4]
def art2_341_lid4_leverancier (inGebreke : Bool) : Leverancier :=
  if inGebreke then .vennootschapNamens else .zelf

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

/-- Art. 2:340 lid 4: de beschikking veroordeelt de verzoekers tot contante betaling van de aandelen die zij, zo nodig na art. 2:341 lid 5,
moeten overnemen. Is art. 2:341 lid 6 van toepassing, dan omvat die veroordeling ook de certificaathouders die met het verzoek hebben
ingestemd. Uitkomst: (verzoekers veroordeeld, certificaathouders mede veroordeeld). Hier staat de def omdat zij art. 2:341 lid 6 gebruikt. -/
@[artikel "2:340" 4]
def art2_340_lid4_veroordeling (beheer certificaathoudersIngestemd : Bool) : Bool × Bool :=
  (true, art2_341_lid6_aansprakelijk beheer certificaathoudersIngestemd)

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
    art2_341_343a_levering b (some (b + 14)) = true ∧ art2_341_343a_levering b (some (b + 15)) = false ∧
    art2_341_343a_levering b none = false := by decide +kernel

/-- **Een verdeling naar evenredigheid laat nooit meer over dan er is, of het nu gaat om het bezit van de verzoekers of om het aantal dat
de verweerders moeten nemen.** Zonder afspraak is het de verdeling van de wet; is er iets anders overeengekomen, dan is er geen. -/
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
@[artikel "2:343b" 1]
def art2_343b_lid1 (vernietigd : Bool) : Bool × Bool := art2_341a_lid1 .mogelijk vernietigd

/-- **Een vernietigde prijsbeschikking haalt de levering niet terug; zij maakt een verbintenis tot ongedaanmaking, die de ondernemingskamer
kan beperken.** Zonder hogere voorziening is er niets om te vernietigen. -/
theorem art2_341a_grens : art2_341a_lid1 .mogelijk true = (true, true) ∧ art2_341a_lid1 .uitgesloten true = (true, false) ∧
    art2_341a_lid1 .mogelijk false = (true, false) ∧ art2_341a_lid2_beperken false false true = false ∧
    art2_341a_lid2_beperken true false false = false ∧
    art2_341a_lid2_uitkering (art2_341a_lid2_beperken true false true) true = true ∧
    art2_341a_lid2_uitkering (art2_341a_lid2_beperken false false true) true = false := by decide

/-! ## Het stemrecht van de vruchtgebruiker of pandhouder (art. 2:342) -/

/-- Art. 2:342 lid 1: op verzoek van houders van ten minste een derde van het kapitaal kan de ondernemingskamer bevelen dat het stemrecht van
een vruchtgebruiker of pandhouder op de aandeelhouder overgaat, als die door zijn gedragingen het belang van de vennootschap zodanig schaadt dat
hij het stemrecht niet kan blijven uitoefenen. `s`: wat over het stemrecht is afgesproken; `naarAnder` betekent dat het bij hem ligt. -/
@[artikel "2:342" 1]
def art2_342_lid1_bevelen (v : Verzoekersbelang) (s : Stemrechtafspraak) (zodanigOnduldbaar : Bool) : Bool :=
  art2_336a_lid1_derde v && s.naarAnder && zodanigOnduldbaar

/- Art. 2:342 lid 2: van toepassing of van overeenkomstige toepassing zijn art. 2:336a leden 2 tot en met 5, art. 2:337, art. 2:338 lid 1
(de vruchtgebruiker of pandhouder kan het recht niet op een ander overdragen) en art. 2:339 lid 2. Die regels hebben hier hun eigen label. -/
attribute [artikel "2:342" 2] Verzoeker.mag art2_336a_lid3_oproep art2_336a_lid4_verweerschrift art2_336a_lid5_aanhouden
  art2_337_lid1_werkt art2_337_lid2_forum art2_338_lid1_verbod art2_338_lid1_okToestemming art2_339_lid2_metBeding

/-- Art. 2:342 lid 3: het stemrecht gaat over door het in kracht van gewijsde gaan van de toewijzing, niet bij de beschikking zelf.
`onherroepelijkOp`: die dag. Tot dan stemt de vruchtgebruiker of pandhouder nog. -/
@[artikel "2:342" 3]
def art2_342_lid3_stemtNog (s : Stemrechtafspraak) (toegewezen : Bool) (onherroepelijkOp : Option Dag) (op : Dag) : Bool :=
  s.naarAnder && !(toegewezen && onherroepelijkOp.any (· ≤ op))

/-- **Het stemrecht verhuist pas als de toewijzing onherroepelijk is, niet bij de beschikking zelf.** Tot die dag stemt de vruchtgebruiker of
pandhouder, ook als de ondernemingskamer al heeft toegewezen. Een bevel vraagt een derde van het kapitaal. -/
theorem art2_342_overgang : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true }
    s.naarAnder = true ∧ art2_342_lid3_stemtNog s true (some 20) 19 = true ∧ art2_342_lid3_stemtNog s true (some 20) 20 = false ∧
    art2_342_lid3_stemtNog s false (some 20) 25 = true ∧ art2_342_lid1_bevelen ⟨34, 100⟩ s true = true ∧
    art2_342_lid1_bevelen ⟨33, 100⟩ s true = false ∧ art2_342_lid1_bevelen ⟨34, 100⟩ {} true = false := by decide

/-! ## Uittreding en overname door medeaandeelhouders of de vennootschap (art. 2:343) -/

/-- Wie een verzoek doet of wie wordt bevolen: een aandeelhouder of een certificaathouder (art. 2:343 lid 6). -/
inductive Houder where
  | aandeelhouder
  | certificaathouder
  deriving DecidableEq, Repr

/-- Art. 2:343 lid 6: voor dit artikel zijn certificaten van aandelen gelijk aan aandelen, maar een aandeelhouder kan de ondernemingskamer niet
vragen de houders van certificaten te bevelen hun aandelen over te nemen. Een certificaathouder mag dat wel. -/
@[artikel "2:343" 6]
def art2_343_lid6_bevelbaar (verzoeker overnemer : Houder) : Bool :=
  !(verzoeker == .aandeelhouder && overnemer == .certificaathouder)

/-- Art. 2:343 lid 1, eerste zin: op verzoek van de aandeelhouder die door gedragingen van één of meer mede-aandeelhouders in zijn rechten of
belangen is geschaad, kan de ondernemingskamer die mede-aandeelhouders bevelen zijn aandelen over te nemen, volgens art. 2:343a lid 1 tot en
met 3. `onduldbaar`: zijn aandeelhouderschap kan in redelijkheid niet meer van hem worden gevergd (invoer). -/
@[artikel "2:343" 1]
def art2_343_lid1_medeAandeelhouders (verzoeker overnemer : Houder) (onduldbaar : Bool) : Bool :=
  onduldbaar && art2_343_lid6_bevelbaar verzoeker overnemer

/-- Art. 2:343 lid 1, tweede zin: de ondernemingskamer kan ook bevelen dat de vennootschap de aandelen overneemt, op grond van gedragingen van
mede-aandeelhouders of van de vennootschap zelf. `toegestaan`: de verkrijging is voor de vennootschap toegestaan (zie de verkrijging hieronder). -/
@[artikel "2:343" 1]
def art2_343_lid1_vennootschap (onduldbaar toegestaan : Bool) : Bool := onduldbaar && toegestaan

/-- Art. 2:343 lid 1, derde zin, nv: het verzoek kan niet worden toegewezen voor zover art. 2:98 de verkrijging door de vennootschap in de weg
staat. Dat is het nominale bedrag boven de helft van het kapitaal (2:98 lid 2); de rest wordt wel toegewezen, als de overige eisen gelden.
Geen rekening met het vereiste van een machtiging (art. 2:98 lid 4): een machtiging voor het hele bedrag wordt gedacht op de dag van het
verzoek. `statutenBijIndienen`: een verbod in de statuten op die dag; `i.statutenVerbieden` is de stand nu. Een verbod telt alleen als het
beide gold (zie de kop). Uitkomst: het nominale bedrag dat wordt toegewezen, `0` als het geheel niet mag. -/
@[artikel "2:343" 1]
def art2_343_lid1_nv (i : Inkoop) (t : Toetsbalans) (statutenBijIndienen : Bool) : Nat :=
  let gedacht : Inkoopmachtiging := { verleend := i.op, maanden := 0, maximum := i.nominaal }
  let j : Inkoop := { i with statutenVerbieden := statutenBijIndienen && i.statutenVerbieden, machtiging := some gedacht }
  let toe := min i.nominaal (if i.notering.ruim then (i.geplaatst - 2 * i.alGehouden) / 2 else i.nominaal)
  if ({ j with nominaal := toe } : Inkoop).toegestaan t then toe else 0

/-- Art. 2:343 lid 1, derde zin, bv: het verzoek kan niet worden toegewezen voor zover art. 2:207 de verkrijging in de weg staat. Alleen een
verkrijging die geldig is (art. 2:207 lid 2 en 4) wordt toegewezen. `statutenBijIndienen`: het statutenverbod op de dag van het verzoek; het
verbod telt alleen als het ook nu geldt (zie de kop). Open punt: het deel dat wel mag, is hier niet gemeten; de toets gaat over de prijs. -/
@[artikel "2:343" 1]
def art2_343_lid1_bv (i : InkoopBv) (t : Uitkeringstoets) (statutenBijIndienen : Bool) : Bool :=
  ({ i with statutenVerbieden := statutenBijIndienen && i.statutenVerbieden } : InkoopBv).gevolg t == .geldig

/-- Art. 2:343 lid 1, laatste zin: bij toewijzing van het verzoek is art. 2:207 lid 3 niet van toepassing. De bestuurders betalen dan niet
het tekort dat de bv door de verkrijging leed. `tekort`: het tekort; `kanNietBetalen` en `wistOfBehoorde`: de voorwaarden van art. 2:207 lid 3. -/
@[artikel "2:343" 1]
def art2_343_lid1_geenTekort (toegewezen : Bool) (tekort : Nat) (kanNietBetalen wistOfBehoorde : Bool) (a : Aangesprokene) : Nat :=
  if toegewezen then 0 else tekortVanBestuurder tekort kanNietBetalen wistOfBehoorde a

/- Art. 2:343 lid 2: van toepassing of van overeenkomstige toepassing zijn art. 2:336a leden 3, 4, 6 en 7, art. 2:337, art. 2:338 leden 1
en 3, art. 2:339 en art. 2:340 leden 1 tot en met 3. Die regels hebben hier hun eigen label; art. 2:343c lid 3 gebruikt ze ook, behalve
de leden 6 en 7 van art. 2:336a. -/
attribute [artikel "2:343" 2] art2_336a_lid3_oproep art2_336a_lid4_verweerschrift art2_336a_lid6_samenhang
  art2_336a_lid7_splitsen art2_337_lid1_werkt art2_337_lid2_forum art2_338_lid1_verbod art2_338_lid1_okToestemming art2_338_lid3_voorlopig
  art2_339_lid1_deskundigen art2_339_lid2_metBeding art2_339_lid3_zonderDeskundigen art2_340_lid1_kosten
  art2_340_lid2_prijsInToewijzing art2_340_lid3_rekeningMet

/-- Art. 2:343 lid 3: de ondernemingskamer kan desverzocht een billijke verhoging van de prijs toepassen voor gedragingen van de verweerder of van
anderen, als aannemelijk is dat die gedragingen de waarde hebben verminderd en die vermindering niet, of niet volledig, voor rekening van de
verzoeker hoort te blijven. `volledigVoorVerzoeker`: de vermindering blijft geheel voor zijn rekening. -/
@[artikel "2:343" 3]
def art2_343_lid3_verhoging (verzocht aannemelijk volledigVoorVerzoeker : Bool) : Bool :=
  verzocht && aannemelijk && !volledigVoorVerzoeker

/-- Art. 2:343 lid 4: bij toewijzing van het verzoek tot uittreding veroordeelt de beschikking de verzoeker tot levering aan de verweerders,
zo nodig na art. 2:343a lid 5. -/
@[artikel "2:343" 4]
def art2_343_lid4_veroordeling (toegewezen : Bool) : Bool := toegewezen

/-- **Een aandeelhouder kan niet vragen dat certificaathouders worden bevolen, maar een certificaathouder kan wel aandeelhouders bevelen.** -/
theorem art2_343_certificaten : art2_343_lid6_bevelbaar .aandeelhouder .certificaathouder = false ∧
    art2_343_lid6_bevelbaar .certificaathouder .aandeelhouder = true ∧ art2_343_lid6_bevelbaar .aandeelhouder .aandeelhouder = true ∧
    art2_343_lid1_medeAandeelhouders .aandeelhouder .certificaathouder true = false := by decide

/-- **Een verhoging is er alleen als de verzoeker er om vraagt, aannemelijk is dat de waarde is gedrukt en het verlies niet geheel voor hem is.**
Wat de verzoeker zelf veroorzaakte, valt daaronder niet. -/
theorem art2_343_lid3_grens : art2_343_lid3_verhoging true true false = true ∧ art2_343_lid3_verhoging false true false = false ∧
    art2_343_lid3_verhoging true false false = false ∧ art2_343_lid3_verhoging true true true = false := by decide

/-- **Een nv krijgt alleen toegewezen wat art. 2:98 toelaat: het deel boven de helft van het kapitaal valt af, de rest niet. Een machtiging telt
niet mee. Een statutenverbod telt alleen als het bij het verzoek gold én nog geldt: een verbod dat later is opgeheven of ingevoerd, telt niet.** -/
theorem art2_343_lid1_nv_grens : let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let i : Inkoop := { op := Datum.nr ⟨2026, 9, 1⟩, prijs := 400, nominaal := 50, geplaatst := 500 }
    art2_343_lid1_nv i t false = 50 ∧ art2_343_lid1_nv i t true = 50 ∧ art2_343_lid1_nv { i with statutenVerbieden := true } t true = 0 ∧
    art2_343_lid1_nv { i with statutenVerbieden := true } t false = 50 ∧ art2_343_lid1_nv { i with prijs := 401 } t false = 0 ∧
    art2_343_lid1_nv { i with notering := .gereglementeerdeMarkt, nominaal := 260 } t false = 250 ∧
    art2_343_lid1_nv { i with notering := .gereglementeerdeMarkt, nominaal := 251 } t false = 250 ∧
    art2_343_lid1_nv { i with notering := .gereglementeerdeMarkt, nominaal := 250 } t false = 250 ∧
    art2_343_lid1_nv { i with notering := .gereglementeerdeMarkt, nominaal := 260, alGehouden := 50 } t false = 200 := by decide +kernel

/-- **Een bv neemt de aandelen alleen over als de verkrijging geldig is; het tekort komt bij toewijzing niet op de bestuurders.** -/
theorem art2_343_lid1_bv_grens : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }
    let i : InkoopBv := { prijs := 700 }
    art2_343_lid1_bv i t false = true ∧ art2_343_lid1_bv { i with prijs := 701 } t false = false ∧
    art2_343_lid1_bv i { t with voorzienbaarNietBetalen := true } false = false ∧ art2_343_lid1_bv i t true = true ∧
    art2_343_lid1_bv { i with statutenVerbieden := true } t true = false ∧ art2_343_lid1_bv { i with statutenVerbieden := true } t false = true ∧
    art2_343_lid1_geenTekort true 500 true true {} = 0 ∧ art2_343_lid1_geenTekort false 500 true true {} = 500 := by decide +kernel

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

/-- Art. 2:343a lid 8: voor dit artikel zijn certificaten aandelen, en in lid 6 gaat het om certificaathouders anders dan de verzoeker. -/
@[artikel "2:343a" 8]
def art2_343a_lid8_anders (certificaathouder verzoekerZelf : Bool) : Bool := certificaathouder && !verzoekerZelf

/-- **Wie de ondernemingskamer niet heeft opgeroepen, of de verzoeker zelf is, draagt niet mee aan het beheertekort.** -/
theorem art2_343a_certificaten : art2_343a_lid6_aansprakelijk true true (art2_343a_lid8_anders true false) = true ∧
    art2_343a_lid6_aansprakelijk true false (art2_343a_lid8_anders true false) = false ∧
    art2_343a_lid6_aansprakelijk true true (art2_343a_lid8_anders true true) = false ∧
    art2_343a_lid6_aansprakelijk false true true = false := by decide

/-- **De verweerders delen de rest naar het aantal dat zij moeten nemen, en de rest gaat nooit over de grens heen.** -/
theorem art2_343a_verdeling_nietMeer (n : Nat) (vastgesteld : List Nat) : (art2_343a_verdeling n vastgesteld).sum ≤ n :=
  evenredig_nietMeer n vastgesteld

/-! ## Afspraken over de waarde zonder de rechter (art. 2:343c) -/

/-- Hoe de waarde wordt bepaald: door partijen, of naar billijkheid door de ondernemingskamer. -/
inductive Waardering where
  | partijen
  | naarBillijkheid
  deriving DecidableEq, Repr

/-- Art. 2:343c lid 1: bestaat overeenstemming dat de aandeelhouder zijn aandelen zal overdragen tegen een nader vast te stellen prijs, dan
kunnen partijen gezamenlijk de ondernemingskamer vragen die prijs vast te stellen. Eén partij kan het vragen als de andere in het
verweerschrift geen verzet voert. -/
@[artikel "2:343c" 1]
def art2_343c_lid1_verzoek (overeenstemming gezamenlijk eenzijdigZonderVerzet : Bool) : Bool :=
  overeenstemming && (gezamenlijk || eenzijdigZonderVerzet)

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
  art2_343a_lid8_anders

/-- Art. 2:343c lid 4: verklaren partijen dat het deskundigenbericht tussen hen als vaststellingsovereenkomst zal werken, dan geldt het
voorlopige deskundigenbericht (art. 190 lid 4 en 202 lid 1 Rv). Een partij kan zich op art. 7:904 lid 1 BW pas beroepen binnen vier weken
na de verzending van dat bericht. `verklaard`: de verklaring is gedaan; `verzondenOp` en `beroepOp`: de dagen. Uitkomst: het beroep is toegelaten. -/
@[artikel "2:343c" 4]
def art2_343c_lid4_beroepOpen (verklaard : Bool) (verzondenOp : Dag) (beroepOp : Option Dag) : Bool :=
  verklaard && binnenTermijn verzondenOp (.weken 4) beroepOp

vereist WetboekVanBurgerlijkeRechtsvordering art "190" lid 4 voor art2_343c_lid4_beroepOpen omdat "het voorlopig deskundigenbericht"
vereist WetboekVanBurgerlijkeRechtsvordering art "202" lid 1 voor art2_343c_lid4_beroepOpen omdat "het voorlopig deskundigenbericht"
vereist BurgerlijkWetboek art "7:904" lid 1 voor art2_343c_lid4_beroepOpen omdat "de vaststellingsovereenkomst na het deskundigenbericht"
vereist BurgerlijkWetboek art "7:904" lid 2 voor art2_343c_lid4_beroepOpen omdat "de ondernemingskamer is bevoegd bij toepassing van lid 2"

/-- Art. 2:343c lid 5: tegen beslissingen van de ondernemingskamer op grond van dit artikel staat geen hogere voorziening open. -/
@[artikel "2:343c" 5]
def art2_343c_lid5_hogereVoorziening : HogereVoorziening := .uitgesloten

/-- **Partijen die het eens zijn, vragen samen om de prijs; één partij vraagt het alleen als de ander geen verzet voert. Zonder overeenstemming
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
de juiste partijen loopt, en een oproep is er alleen als er een verweerder is.** -/
theorem art2_336a_grenzen : art2_336a_lid1_bevelen ⟨33, 100⟩ true = false ∧ art2_336a_lid1_bevelen ⟨34, 100⟩ false = false ∧
    art2_336a_lid1_bevelen ⟨34, 100⟩ true = true ∧ art2_336a_lid6_samenhang true true false = true ∧
    art2_336a_lid6_samenhang true false true = true ∧ art2_336a_lid6_samenhang true false false = false ∧
    art2_336a_lid6_samenhang false true true = false ∧ art2_336a_lid7_splitsen false true = false ∧
    art2_336a_lid7_splitsen true false = false ∧ art2_336a_lid7_splitsen true true = true ∧
    art2_336a_lid3_oproep 0 = none ∧ art2_336a_lid3_oproep 1 = some .exploot ∧
    art2_336a_lid4_verweerschrift false true = false ∧ art2_336a_lid4_verweerschrift true false = false ∧
    art2_336a_lid4_verweerschrift true true = true := by decide

/-- **Ook een gewone aandeelhouder kan het verzoek doen.** -/
theorem art2_336a_ander : Verzoeker.mag .ander 10 = 10 := by decide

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
    art2_341_343a_betekeningWerkt b false none none = false ∧ art2_341_343a_gelijkgesteld true false = true ∧
    art2_341_343a_gelijkgesteld false false = false ∧ art2_341_343a_gelijkgesteld false true = true := by decide +kernel

/-- **Een maand om te aanvaarden, en daarna een week om mee te delen.** Na één maand is het 1 oktober; de mededeling mag tot en met 8 oktober. -/
theorem art2_341_termijnen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid2_aanvaarding b (some (Datum.nr ⟨2026, 10, 1⟩)) = true ∧
    art2_341_lid2_aanvaarding b (some (Datum.nr ⟨2026, 10, 2⟩)) = false ∧
    art2_341_lid2_mededeling b (some (Datum.nr ⟨2026, 10, 8⟩)) = true ∧
    art2_341_lid2_mededeling b (some (Datum.nr ⟨2026, 10, 9⟩)) = false := by decide +kernel

/-- **Wie gelijktijdige levering wilde en niet binnen twee weken betaald krijgt, verliest zijn aandelen aan de anderen; wie alles aanvaardt en op
tijd betaalt, niet. Zonder die wens telt de betaaltermijn niet.** Betaald binnen twee weken na de mededeling, en niet later. -/
theorem art2_341_lid3_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid3_terug 5 5 b (some (b + 1)) true = false ∧ art2_341_lid3_terug 5 4 b (some (b + 1)) true = true ∧
    art2_341_lid3_terug 5 5 b none true = true ∧ art2_341_lid3_terug 5 5 b (some (b + 14)) true = false ∧
    art2_341_lid3_terug 5 5 b (some (b + 15)) true = true ∧ art2_341_lid3_terug 5 5 b none false = false := by decide +kernel

/-- **Blijft een verzoeker in gebreke, dan moeten de anderen binnen twee weken overnemen, en niet later.** -/
theorem art2_341_lid5_grenzen : let b := Datum.nr ⟨2026, 9, 1⟩
    art2_341_lid5_overigenOvernemen false b none = true ∧ art2_341_lid5_overigenOvernemen true b (some (b + 14)) = true ∧
    art2_341_lid5_overigenOvernemen true b (some (b + 15)) = false ∧ art2_341_lid5_overigenOvernemen true b none = false := by decide +kernel

/-- **Certificaathouders zijn alleen aansprakelijk als de verzoeker of verweerder beheerder is én zij hebben ingestemd, en de anderen betalen
het deel van wie in gebreke blijft.** -/
theorem art2_341_lid6_grenzen : art2_341_lid6_aansprakelijk false true = false ∧ art2_341_lid6_aansprakelijk true false = false ∧
    art2_341_lid6_aansprakelijk true true = true ∧ art2_341_lid6_overigen true true false = false ∧
    art2_341_lid6_overigen true true true = true ∧ art2_341_lid6_overigen true false false = true ∧
    art2_341_lid6_overigen false false false = true := by decide

/-- **De prijsveroordeling van art. 2:340 lid 4 omvat de certificaathouders alleen bij een beheerder die ze laat instemmen.** -/
theorem art2_340_lid4_grenzen : art2_340_lid4_veroordeling false false = (true, false) ∧
    art2_340_lid4_veroordeling true true = (true, true) := by decide

/-- **Een beslissing over de uitvoering komt alleen op verzoek van een partij én over een geschil.** -/
theorem art2_341_lid7_grenzen : art2_341_lid7_beslist true false = false ∧ art2_341_lid7_beslist false true = false ∧
    art2_341_lid7_beslist true true = true := by decide

/-- **Zonder onherroepelijkheid gaat het stemrecht niet over, ook niet na toewijzing; een vruchtgebruiker zonder stemrecht heeft het ook niet.** -/
theorem art2_342_zonderOnherroepelijk : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true }
    art2_342_lid3_stemtNog s true none 5 = true ∧ art2_342_lid3_stemtNog s false none 5 = true ∧
    art2_342_lid3_stemtNog ({} : Stemrechtafspraak) true none 5 = false := by decide

/-- **De vennootschap neemt over als de gedragingen het rechtvaardigen én de verkrijging mag.** -/
theorem art2_343_vennootschap_grenzen : art2_343_lid1_vennootschap false true = false ∧
    art2_343_lid1_vennootschap true false = false ∧ art2_343_lid1_vennootschap true true = true := by decide

end Wetgeving.BurgerlijkWetboek
