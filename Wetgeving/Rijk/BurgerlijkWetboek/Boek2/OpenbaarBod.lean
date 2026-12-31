import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Enquete
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVergadering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 2, titel 8 afdeling 3: het openbaar bod (art. 2:359a–2:359d)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Artikel 2:359a zegt voor welke vennootschap de afdeling geldt, 2:359b geeft de statutaire maatregelen bij een bod, 2:359c is de uitkoop door de bieder en
2:359d de overneming op verzoek van de minderheid. Geen artikel is vervallen. "Aandeel" en "aandeelhouder" omvatten in de hele afdeling het certificaat dat met
medewerking van de vennootschap is uitgegeven, en zijn houder (art. 2:359a lid 2, `Effectensoort.telt`).

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:114b lid 1 (`Bedenktijdbesluit.gebruikt359b`): "die geen gebruik maakt van de mogelijkheid bedoeld in artikel 359b lid 1 onderdeel a" slaat op de
  vennootschap, dus bij elke notering. Andere lezing: "die" hoort bij "staat". "Gebruik maakt" betekent dat de statuten de bepaling bevatten; een
  mededeling over een bod is daarvoor niet nodig.
- Art. 2:359b lid 1: de statuten kunnen elk onderdeel apart overnemen. Art. 2:114b lid 1 noemt ook alleen onderdeel a. Andere lezing: alles of niets.
- Art. 2:359b lid 1 onder a en b, en lid 2: de tijdige oproep (42 dagen) is een voorwaarde voor de goedkeuring en voor de bijzondere vergadering van lid 2.
  Andere lezing: het is alleen een plicht, en een late oproep tast het gevolg niet aan.
- Art. 2:359b lid 1 onder b: zonder de vereiste goedkeuring mag het besluit niet verder worden uitgevoerd.
- Art. 2:359b lid 2, derde zin: één stem per aandeel geldt "ten aanzien van dat besluit"; de beperkingen van het stemrecht vervallen voor de hele vergadering,
  want die woorden staan daar niet bij. Andere lezing: ook alleen voor dat besluit.
- Art. 2:359b lid 4: een goedkeuring op de dag die precies 18 maanden voor de aankondiging ligt, is op tijd (`maandenEerder`; bestaat die dag niet,
  dan de laatste van de maand).
- Art. 2:359c lid 1, tweede zin, en 2:359d lid 1, tweede zin: groepsmaatschappijen zitten met elkaar in één groep (art. 2:24b). Bij 2:359d moet een van hen de
  bieder zijn; bij 2:359c staat dat er niet, alleen dat de overdracht aan de bieder is.
- Art. 2:359c lid 2 en 2:359d lid 2: bij verschillende soorten geldt de drempel ook per soort. In 2:359d lid 2 ontbreekt het woord "slechts"; wij lezen het erbij.
- Art. 2:359c lid 3 en 2:359d lid 3: de dag van afloop zelf telt niet mee; de laatste dag heeft drie maanden later hetzelfde nummer (of is de laatste
  van die maand), en verschuift volgens art. 1 lid 1 van de Algemene termijnenwet.
- Art. 2:359c lid 6, vierde zin: deskundigen kunnen "in afwijking van de tweede of derde zin". Stelt de rechter de prijs zonder die vermoedens vast, dan laat de
  eerste zin hem vrij; ook dan kan hij deskundigen bevelen.
- Art. 2:359c lid 6, zevende zin: elke uitkering of betaling gaat eerst af van de gelopen rente en dan van de prijs, zoals bij art. 6:44 lid 1. De gelopen
  rente blijft apart, en komt pas na een jaar bij het bedrag waarover rente loopt (art. 6:119 lid 2). Zo rekent `art2_92a_prijs` ook voor 2:92a lid 5 (dezelfde
  woorden). Andere lezing: zij verlaagt eerst de prijs.
- Art. 2:359c lid 1 en 2:359d lid 1: aandelen waarvoor de wet geen stem toelaat, zoals die van de doelvennootschap zelf, tellen niet mee, bij niemand (art. 2:24d lid 1).
- Art. 2:359c lid 6, zevende zin: "in dit tijdvak" is vanaf de dag die de rechter bepaalde tot de dag van overdracht; die laatste dag telt niet mee.
- Art. 2:359c lid 6, eerste zin, noemt alleen lid 1 en 2. Een vordering die volgens lid 3 te laat is, komt ook niet aan een prijs toe.
- Art. 2:359d lid 7 noemt lid 8 van 2:359c niet, maar lid 9, laatste zin, wel: alleen het consigneren wordt zo ook in een dagblad bekendgemaakt.

Open: wat "op korte termijn" is (2:359b lid 2) en hoe hoog een billijke vergoeding (2:359b lid 3) of prijs (2:359c lid 6) is, zijn open normen: invoer. "De prijs luidt
in geld" (2:359c lid 6): alle prijzen zijn bedragen in euro. Richtlijn 2004/25/EG (2:359b lid 4) staat niet in Lean; of de bieder een vergelijkbare
bepaling toepast, is daarom invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie (art. 2:359a) -/

/-- Art. 2:359a lid 1: deze afdeling geldt voor de vennootschap waarvan aandelen zijn toegelaten tot de handel op een gereglementeerde markt
(`Notering.beurs`; een multilaterale handelsfaciliteit of een vergelijkbaar systeem telt niet mee), tenzij het een beleggingsmaatschappij of een
maatschappij voor collectieve belegging in effecten is waarvan de rechten van deelneming op verzoek direct of indirect ten laste van de activa worden ingekocht of
terugbetaald (`openEindeFonds`). -/
@[artikel "2:359a" 1]
def art2_359a_lid1_van (n : Notering) (openEindeFonds : Bool) : Bool := n.beurs && !openEindeFonds

/-- Een aandeel, of een certificaat van aandelen dat met of zonder medewerking van de vennootschap is uitgegeven. -/
inductive Effectensoort where
  | aandeel
  | certificaat (medewerking : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:359a lid 2: een certificaat dat met medewerking van de vennootschap is uitgegeven, wordt gelijkgesteld met een aandeel, en de houder met een
aandeelhouder. Zonder die medewerking valt het certificaat niet onder die gelijkstelling. -/
@[artikel "2:359a" 2]
def Effectensoort.telt : Effectensoort → Bool
  | .aandeel => true
  | .certificaat medewerking => medewerking

/-! ## Statutaire maatregelen bij een openbaar bod (art. 2:359b) -/

/-- Waarop de vergoeding van art. 2:359b lid 3 betrekking kan hebben: een onderdeel van lid 1, of lid 2. -/
inductive Maatregel359b where
  | onderA | onderB | onderC | onderD | onderE | lid2
  deriving DecidableEq, Repr

/-- Art. 2:359b lid 3: de aandeelhouder heeft recht op een billijke vergoeding van de schade die hij lijdt door de toepassing van lid 1 onder c, d of e, of
lid 2. Onderdelen a en b staan er niet bij. `schadeGeleden`: hij lijdt schade door die toepassing. De hoogte van de vergoeding is niet gemodelleerd. -/
@[artikel "2:359b" 3]
def art2_359b_lid3_vergoeding (m : Maatregel359b) (schadeGeleden : Bool) : Bool :=
  match m with
  | .onderA | .onderB => false
  | _ => schadeGeleden

/-- Art. 2:359b lid 1, aanhef: de statuten kunnen bepalen dat een openbare mededeling over de aankondiging van een openbaar bod, als bedoeld in art. 5:70 of
5:74 Wft, tot gevolg heeft dat de onderdelen a tot en met e gelden. Het gevolg ontstaat dus pas met die mededeling. `statutair`: de statuten bevatten de
bepaling voor het onderdeel waar het om gaat (voor onderdeel a is dat `Bedenktijdbesluit.gebruikt359b`); `mededeling`: de mededeling is gedaan;
`opEigenAandelen`: het bod is op "aandelen uitgegeven door de vennootschap"; `buitenWerking`: de vennootschap besloot volgens lid 4 dat het niet geldt
(`art2_359b_lid4_besluitGeldig`). -/
@[artikel "2:359b" 1, artikel "2:359b" 4]
def art2_359b_lid1_actief (statutair mededeling opEigenAandelen buitenWerking : Bool) : Bool :=
  statutair && mededeling && opEigenAandelen && !buitenWerking

/-- Art. 2:359b lid 1 onder a en b, en lid 2: de oproeping voor de algemene vergadering geschiedt niet later dan op de tweeënveertigste dag voor die van de
vergadering. `dagenVoor`: het aantal dagen tussen de oproeping en de vergadering. -/
@[artikel "2:359b" 1, artikel "2:359b" 2]
def art2_359b_lid1_oproep (dagenVoor : Nat) : Bool := decide (42 ≤ dagenVoor)

/-- Art. 2:359b lid 1 onder a: zolang het bod loopt (tot de openbaarmaking van het resultaat, of tot het bod vervalt), verricht de vennootschap geen handeling
die het slagen van het bod kan frustreren, tenzij vooraf de algemene vergadering daarvoor goedkeuring heeft verleend met een tijdige oproep, of de handeling
het zoeken naar een alternatief openbaar bod betreft. Lezing: de tijdige oproep is een voorwaarde van de goedkeuring (zie de kop). Geeft of de handeling mag.
`bodLoopt`, `frustreert`, `alternatief`: de feiten. `goedgekeurd`: de algemene vergadering heeft voorafgaand aan de handeling goedgekeurd. `oproepTijdig`: zie `art2_359b_lid1_oproep`. -/
@[artikel "2:359b" 1]
def art2_359b_lid1_a_mag (actief bodLoopt frustreert goedgekeurd oproepTijdig alternatief : Bool) : Bool :=
  !(actief && bodLoopt && frustreert && !alternatief && !(goedgekeurd && oproepTijdig))

/-- Art. 2:359b lid 1 onder b: besluiten die voor de mededeling zijn genomen en nog niet geheel zijn uitgevoerd, behoeven de goedkeuring van de algemene
vergadering als het besluit niet tot de normale uitoefening van de onderneming behoort en de uitvoering het slagen van het bod kan frustreren. Geeft of de
uitvoering mag. `genomenVoor`: het besluit is voor de mededeling genomen; `nietGeheelUitgevoerd`; `normaal`: het behoort tot de normale uitoefening;
`frustreert`; `goedgekeurd` en `oproepTijdig`: zie onder a. -/
@[artikel "2:359b" 1]
def art2_359b_lid1_b_mag (actief genomenVoor nietGeheelUitgevoerd normaal frustreert goedgekeurd oproepTijdig : Bool) : Bool :=
  !(actief && genomenVoor && nietGeheelUitgevoerd && !normaal && frustreert) || (goedgekeurd && oproepTijdig)

/-- Art. 2:359b lid 1 onder c: statutaire beperkingen van de overdracht van aandelen, en beperkingen die tussen de vennootschap en haar aandeelhouders of
tussen aandeelhouders onderling zijn overeengekomen, gelden niet jegens de bieder als hem tijdens de periode voor aanvaarding aandelen worden aangeboden.
`beperking`: er is zo'n beperking; `aangebodenAanBieder`: hem worden in die periode aandelen aangeboden. Geeft of de beperking jegens de bieder geldt. -/
@[artikel "2:359b" 1]
def art2_359b_lid1_c_geldt (actief beperking aangebodenAanBieder : Bool) : Bool := beperking && !(actief && aangebodenAanBieder)

/-- Art. 2:359b lid 1 onder d: statutaire beperkingen van de uitoefening van het stemrecht, en zulke beperkingen die zijn overeengekomen, gelden niet in de
algemene vergadering die besluit over handelingen als bedoeld onder a of b. `overAOrB`: die vergadering besluit daarover. Geeft of de beperking geldt. -/
@[artikel "2:359b" 1]
def art2_359b_lid1_d_geldt (actief beperking overAOrB : Bool) : Bool := beperking && !(actief && overAOrB)

/-- Art. 2:359b lid 1 onder e: in de algemene vergadering over handelingen of besluiten als bedoeld onder a of b geeft elk aandeel "in verband met"
dat besluit één stem. `overAOrB`: het besluit waarover wordt gestemd, is zo'n besluit; bij andere besluiten verandert er niets. `stemmenPerAandeel`: het stemtal dat het aandeel anders zou hebben (bijvoorbeeld een meervoudig stemrecht). -/
@[artikel "2:359b" 1]
def art2_359b_lid1_e_stemtal (actief overAOrB : Bool) (stemmenPerAandeel : Nat) : Nat :=
  if actief && overAOrB then 1 else stemmenPerAandeel

/-- Art. 2:359b lid 2: de houder van ten minste 75 procent van het geplaatste kapitaal, door een openbaar bod, kan op korte termijn na het einde van de
aanvaardingstermijn een algemene vergadering bijeenroepen waarin de bijzondere statutaire rechten van aandeelhouders bij benoeming of ontslag van een bestuurder of
commissaris niet gelden. De statuten moeten dat bepalen. `kapitaal`: het kapitaal van de houder; `geplaatst`: het geplaatste kapitaal;
`naAanvaarding`: de periode voor aanvaarding is voorbij; `opKorteTermijn`: de vergadering wordt daarna op korte termijn bijeengeroepen (open norm); `buitenWerking`: zie lid 1. `dagenVoor`: het aantal dagen tussen de oproeping en de vergadering, met de dagen-regel van lid 1 (`art2_359b_lid1_oproep`). -/
@[artikel "2:359b" 2, artikel "2:359b" 4]
def art2_359b_lid2_bevoegd (statutair buitenWerking doorBod : Bool) (kapitaal geplaatst : Nat) (naAanvaarding opKorteTermijn : Bool) (dagenVoor : Nat) : Bool :=
  statutair && !buitenWerking && doorBod && decide (75 * geplaatst ≤ 100 * kapitaal) && naAanvaarding && opKorteTermijn && art2_359b_lid1_oproep dagenVoor

/-- Art. 2:359b lid 2: in die vergadering gelden de bijzondere statutaire rechten bij benoeming of ontslag van een bestuurder of commissaris niet.
`bijzonderRecht`: de statuten geven zo'n recht; `bevoegd`: de houder is bevoegd; `benoemingOfOntslag`: het besluit gaat over benoeming of ontslag. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_bijzonderRechtGeldt (bijzonderRecht bevoegd benoemingOfOntslag : Bool) : Bool :=
  bijzonderRecht && !(bevoegd && benoemingOfOntslag)

/-- Art. 2:359b lid 2: in die vergadering geeft elk aandeel "ten aanzien van dat besluit" (benoeming of ontslag) één stem; bij andere besluiten blijft het
gewone stemtal. `bevoegd`: de houder is bevoegd, zie hierboven. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_stemtal (bevoegd benoemingOfOntslag : Bool) (stemmenPerAandeel : Nat) : Nat :=
  if bevoegd && benoemingOfOntslag then 1 else stemmenPerAandeel

/-- Art. 2:359b lid 2: in die vergadering gelden statutaire en overeengekomen beperkingen van het stemrecht niet. `beperking`: er is zo'n beperking. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_beperkingGeldt (beperking bevoegd : Bool) : Bool := beperking && !bevoegd

/-- Art. 2:359b lid 4: wordt een openbaar bod aangekondigd op een vennootschap die lid 1 of lid 2 toepast, door een rechtspersoon die niet dezelfde of een
vergelijkbare bepaling toepast, of door een dochtermaatschappij van zo'n rechtspersoon, dan kan de doelvennootschap besluiten dat lid 1 of lid 2 niet geldt. Dat besluit vraagt
goedkeuring van de algemene vergadering, die niet eerder mag zijn verleend dan 18 maanden voor de aankondiging. Geeft of het besluit geldig is. Het
besluit kan over lid 1 gaan, over lid 2, of over allebei.
`toepast`: de vennootschap past lid 1 of lid 2 toe; `anderBod`: de bieder, of de rechtspersoon waarvan hij dochter is, past niet zo'n bepaling toe (invoer);
`goedgekeurd`: de algemene vergadering heeft goedgekeurd; `verleend`, `aankondiging`: de dag van goedkeuring en de dag van aankondiging. -/
@[artikel "2:359b" 4]
def art2_359b_lid4_besluitGeldig (toepast anderBod goedgekeurd : Bool) (verleend aankondiging : Dag) : Bool :=
  toepast && anderBod && goedgekeurd && decide (maandenEerder aankondiging 18 ≤ verleend)

/-- Art. 2:359b lid 5: de toepassing van lid 1 of lid 2 wordt gemeld aan de Stichting Autoriteit Financiële Markten. `toegepast`: lid 1 of lid 2 is toegepast. -/
@[artikel "2:359b" 5]
def art2_359b_lid5_meldAFM (toegepast : Bool) : Bool := toegepast

/-- Art. 2:359b lid 5, tweede zin: melding ook aan de toezichthouder van een andere lidstaat van de Europese Unie waar de aandelen zijn toegelaten of toelating is aangevraagd.
`andereLidstaatEU`: de aandelen zijn toegelaten tot de handel op een gereglementeerde markt in een andere lidstaat van de Europese Unie, of toelating is daar aangevraagd (invoer; een land buiten de EU telt niet mee). -/
@[artikel "2:359b" 5]
def art2_359b_lid5_meldAndereLidstaat (toegepast andereLidstaatEU : Bool) : Bool := toegepast && andereLidstaatEU

/-- Wie een rechtsvordering over de toepassing van lid 1 tot en met 4 kan instellen. Een houder van certificaten telt alleen als zij met medewerking van de
vennootschap zijn uitgegeven. -/
inductive Eiser359b where
  | aandeelhouder
  | certificaathouder (medewerking : Bool)
  | bestuurder
  | commissaris
  | ander
  deriving DecidableEq, Repr

/-- Of de eiser van art. 2:359b lid 6 bij de ondernemingskamer terecht kan. -/
@[artikel "2:359b" 6]
def Eiser359b.bevoegd : Eiser359b → Bool
  | .aandeelhouder | .bestuurder | .commissaris => true
  | .certificaathouder medewerking => medewerking
  | .ander => false

/-- Art. 2:359b lid 6: de ondernemingskamer van het gerechtshof Amsterdam neemt kennis van alle rechtsvorderingen betreffende de toepassing van de leden 1
tot en met 4, ingediend door een aandeelhouder, een houder van certificaten die met medewerking van de vennootschap zijn uitgegeven, een bestuurder of een
commissaris. `betreftLid1Tm4`: de vordering betreft die toepassing. -/
@[artikel "2:359b" 6]
def art2_359b_lid6_ondernemingskamer (wie : Eiser359b) (betreftLid1Tm4 : Bool) : Bool :=
  betreftLid1Tm4 && wie.bevoegd

/-! ## Uitkoop door de bieder (art. 2:359c) -/

/-- Welk openbaar bod is uitgebracht: een bod als bedoeld in art. 5:70 of in art. 5:74 van de Wft. -/
inductive Openbaarbod where
  | artikel570
  | artikel574
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "5:70" voor Openbaarbod omdat "de mededeling betreft een openbaar bod als bedoeld in art. 5:70 Wft"
vereist WetOpHetFinancieelToezicht art "5:74" voor Openbaarbod omdat "de mededeling betreft een openbaar bod als bedoeld in art. 5:74 Wft; alleen daar telt het 90 procent-criterium van 2:359c lid 6"

/-- Een aandeelhouder die mee eist (2:359c) of tegen wie wordt geëist (2:359d), met zijn deel van de doelvennootschap. -/
structure Grootaandeelhouder where
  /-- Het kapitaal dat hij "als aandeelhouder voor eigen rekening" verschaft. Wat hij voor rekening van een ander houdt, telt niet. -/
  kapitaalEigenRekening : Nat
  /-- Het deel daarvan waarvoor volgens de wet geen stem kan worden uitgebracht, omdat hij een dochtermaatschappij van de doelvennootschap is. -/
  wettelijkStemloos : Nat := 0
  /-- De stemrechten die hij vertegenwoordigt. -/
  stemrechten : Nat
  /-- Hij heeft het openbaar bod uitgebracht. -/
  bieder : Bool := false
  /-- De groep van art. 2:24b waarin hij zit, als nummer; `none`: hij is geen groepsmaatschappij. -/
  groep : Option Nat := none
  deriving DecidableEq, Repr

/-- Of zij samen een groep vormen waarvan de delen worden opgeteld: twee of meer groepsmaatschappijen, allemaal in dezelfde groep (art. 2:24b). -/
@[artikel "2:359c" 1, artikel "2:359d" 1, artikel "2:24b"]
def zijnGroepsmaatschappijen (l : List Grootaandeelhouder) : Bool := allenInEenGroep (l.map (·.groep))

/-- Art. 2:359c lid 1 en 2:359d lid 1: samen ten minste 95 procent van het geplaatste kapitaal "alsmede" ten minste 95 procent van de stemrechten. Aandelen waarvoor
volgens de wet geen stem kan worden uitgebracht, tellen bij het kapitaal aan geen van beide kanten mee (art. 2:24d lid 1). `stemloosBijAnderen`: wat anderen dan `l`
daarvan houden, zoals de doelvennootschap zelf. -/
@[artikel "2:359c" 1, artikel "2:359d" 1, artikel "2:24d" 1]
def halen95 (l : List Grootaandeelhouder) (geplaatst stemrechten : Nat) (stemloosBijAnderen : Nat := 0) : Bool :=
  decide (95 * tellendDeel "359c" geplaatst (stemloosBijAnderen + (l.map (·.wettelijkStemloos)).sum) ≤
      100 * (l.map fun h => tellendDeel "359c" h.kapitaalEigenRekening h.wettelijkStemloos).sum) &&
    decide (95 * stemrechten ≤ 100 * (l.map (·.stemrechten)).sum)

/-- Art. 2:359c lid 1: de bieder die zelf 95 procent haalt, kan tegen de gezamenlijke andere aandeelhouders overdracht aan hem vorderen. Twee of meer
groepsmaatschappijen die samen 95 procent halen, kunnen dat ook, als zij de vordering samen instellen "tot overdracht aan degene die het openbaar bod heeft
uitgebracht". `eisers`: wie de vordering instellen; `tegenAllen`: tegen alle andere aandeelhouders; `aanBieder`: tot overdracht aan de bieder. -/
@[artikel "2:359c" 1]
def art2_359c_lid1_kan (eisers : List Grootaandeelhouder) (geplaatst stemrechten : Nat) (tegenAllen aanBieder : Bool)
    (stemloosBijAnderen : Nat := 0) : Bool :=
  (match eisers with
    | [a] => a.bieder
    | _ => zijnGroepsmaatschappijen eisers) && halen95 eisers geplaatst stemrechten stemloosBijAnderen && tegenAllen && aanBieder

/-- Een soort aandelen: het geplaatste kapitaal en de stemrechten ervan, en wat de grootaandeelhouders daarin hebben. -/
structure Aandelensoort where
  houders : List Grootaandeelhouder
  geplaatst : Nat
  stemrechten : Nat
  /-- Aandelen van deze soort bij anderen waarvoor volgens de wet geen stem kan worden uitgebracht. -/
  stemloosBijAnderen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:359c lid 2 en 2:359d lid 2: zijn er verschillende soorten, dan kan de vordering worden ingesteld voor de soort waarvan de eisers (of bij 2:359d de
bieder, alleen of samen met groepsmaatschappijen) 95 procent van het kapitaal en van de stemrechten hebben. Uitkomst: voor die soort kan het. -/
@[artikel "2:359c" 2, artikel "2:359d" 2]
def Aandelensoort.vatbaar (s : Aandelensoort) (verschillendeSoorten : Bool) : Bool :=
  !verschillendeSoorten || halen95 s.houders s.geplaatst s.stemrechten s.stemloosBijAnderen

/-- Art. 2:359c lid 3: de vordering moet binnen drie maanden na afloop van de termijn voor aanvaarding van het bod worden ingesteld. `aanvaardingEinde`: de
laatste dag van die termijn; `ingesteld`: de dag van instelling. De termijn begint na afloop,
en een laatste dag op een zaterdag, zondag of feestdag schuift op (zie de kop). -/
@[artikel "2:359c" 3]
def art2_359c_lid3_tijdig (aanvaardingEinde ingesteld : Dag) : Bool :=
  decide (aanvaardingEinde < ingesteld) && binnenTermijn aanvaardingEinde (.maanden 3) (some ingesteld)

/-- Art. 2:359c lid 4: over de vordering oordeelt in eerste aanleg de ondernemingskamer van het gerechtshof Amsterdam; van de uitspraak staat alleen beroep in
cassatie open. `ronde`: 0 is de eerste aanleg, 1 de cassatie. -/
@[artikel "2:359c" 4]
def art2_359c_lid4_rechter : Nat → Option Uitkooprechter
  | 0 => some .ondernemingskamer
  | 1 => some .hogeRaad
  | _ => none

/-- Art. 2:359c lid 5: is tegen een of meer verweerders verstek verleend, dan moet de rechter ambtshalve onderzoeken of de eisers aan lid 1 of lid 2 voldoen.
`verstek`: er is verstek verleend; `ambtshalveOnderzocht`: de rechter heeft dat onderzocht. -/
@[artikel "2:359c" 5]
def art2_359c_lid5_ambtshalve (verstek ambtshalveOnderzocht : Bool) : Bool := !verstek || ambtshalveOnderzocht

/-- Art. 2:359c lid 6, eerste zin: beletten lid 1 en 2 de toewijzing niet, dan stelt de rechter een billijke prijs vast. Ook de termijn van lid 3 moet in acht
zijn genomen. Uitkomst: hij komt aan de prijs toe. -/
@[artikel "2:359c" 6]
def art2_359c_lid6_prijsNodig (lid1 lid2 tijdig : Bool) : Bool := lid1 && lid2 && tijdig

/-- Welke weg de rechter voor de billijke prijs volgt (art. 2:359c lid 6). -/
inductive Prijsbepaling359c where
  /-- De waarde van de bij het bod geboden tegenprestatie geldt als billijke prijs. -/
  | tegenprestatie
  /-- Een of drie deskundigen berichten over de waarde van de aandelen; daarna stelt de rechter de prijs vast. -/
  | deskundigen
  /-- De rechter stelt de prijs vast zonder vermoeden en zonder deskundigen. -/
  | rechter
  deriving DecidableEq, Repr

/-- Art. 2:359c lid 6, tweede en derde zin: de waarde van de tegenprestatie is een billijke prijs bij een bod als bedoeld in art. 5:70 Wft, en bij een bod als
bedoeld in art. 5:74 Wft "mits" ten minste 90 procent van de aandelen waarop het bod betrekking had, is verworven. Daarbuiten stelt de rechter de prijs vast.
Vierde zin: in afwijking van de tweede of derde zin kan de rechter deskundigen bevelen (`deskundigenBevolen`). `verworven`, `bodOmvang`: het aantal
aandelen dat is verworven, en het aantal waarop het bod betrekking had. -/
@[artikel "2:359c" 6]
def art2_359c_lid6_prijsbepaling (bod : Openbaarbod) (verworven bodOmvang : Nat) (deskundigenBevolen : Bool) : Prijsbepaling359c :=
  if deskundigenBevolen then .deskundigen
  else match bod with
    | .artikel570 => .tegenprestatie
    | .artikel574 => if decide (90 * bodOmvang ≤ 100 * verworven) then .tegenprestatie else .rechter

/-- Art. 2:359c lid 6, vierde zin: een of drie deskundigen, zoals in 2:92a lid 5. `aantal`: het aantal deskundigen. -/
@[artikel "2:359c" 6]
def art2_359c_lid6_aantalDeskundigen (aantal : Nat) : Bool := art2_92a_deskundigen aantal

-- Art. 2:359c lid 6, vijfde zin: beveelt de rechter een deskundigenbericht, dan gelden de eerste drie zinnen van art. 2:350 lid 3 en art. 2:351 en 2:352, zoals
-- bij de uitkoop van 2:92a lid 5.
attribute [artikel "2:359c" 6] uitkoopdeskundigenGeregeld art2_350_lid3_verhogen art2_350_lid3_vergoeding art2_351_lid1_inzage
  art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging art2_351_lid2_inlichtingen art2_351_lid3_toegestaan art2_351_lid4_hoor art2_351_lid4_geheim
  art2_351_lid5_uitsluitingVervalt art2_352_lid1_bevelen art2_352_lid2_last art2_352_lid2_binnentreden

/-- Art. 2:359c lid 6, zevende zin: wat er per aandeel moet worden betaald, met dezelfde woorden als art. 2:92a lid 5: rente vanaf de dag die de rechter bepaalde
(`peildag`) tot de overdracht, "zo lang en voor zover de prijs niet is betaald". Uitkeringen die "in dit tijdvak" betaalbaar worden gesteld, strekken op die dag
tot betaling van de prijs; eerdere en latere niet. `betalingen`: wat al is betaald, met de dag. Zie de kop voor de lezing. -/
@[artikel "2:359c" 6]
def art2_359c_lid6_rente (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (uitkeringen betalingen : List (Dag × Nat)) : Nat :=
  art2_92a_prijs voet prijs peildag overdracht uitkeringen betalingen

/-- Art. 2:359c lid 7, eerste zin: wijst de rechter de vordering toe, dan veroordeelt hij de overnemer de prijs met rente te betalen "tegen levering van het
onbezwaarde recht op de aandelen". Uitkomst: wat de overnemer nu aan deze houder moet betalen. -/
@[artikel "2:359c" 7]
def art2_359c_lid7_veroordeling (toegewezen levertOnbezwaard : Bool) (prijsMetRente : Nat) : Nat :=
  art2_92a_lid6_veroordeling toegewezen levertOnbezwaard prijsMetRente

/-- Art. 2:359c lid 7: over de kosten beslist de rechter. Een verweerder die geen verweer heeft gevoerd, wordt niet in de kosten veroordeeld; `verweerGevoerd`:
die verweerder heeft verweer gevoerd, dus kan hij worden veroordeeld. -/
@[artikel "2:359c" 7]
def art2_359c_lid7_kosten (verweerGevoerd : Bool) : Bool := verweerGevoerd

/-- Art. 2:359c lid 8: staat het bevel tot overdracht bij gewijsde vast, dan deelt de overnemer de dag en plaats van betaalbaarstelling en de prijs schriftelijk
mee aan de houders "van wie hij het adres kent", en kondigt hij ze aan in een landelijk verspreid dagblad, tenzij hij van allen het adres kent. `none`: er
hoeft nog niets. `houders`: het aantal houders van de over te nemen aandelen; `adresBekend`: van hoeveel hij het adres kent. -/
@[artikel "2:359c" 8]
def art2_359c_lid8_kennisgeving (gewijsde : Bool) (houders adresBekend : Nat) : Option Overnamebericht :=
  art2_92a_lid7_kennisgeving gewijsde houders adresBekend

/-- Art. 2:359c lid 9, eerste zin: de overnemer kan zich altijd bevrijden door de vastgestelde prijs met rente voor alle nog niet overgenomen aandelen te
consigneren, "onder mededeling van hem bekende rechten van pand en vruchtgebruik en de hem bekende beslagen", met dezelfde woorden als art. 2:92a lid 8. Er is geen
termijn, maar de rechter moet hebben toegewezen en de prijs hebben vastgesteld. `prijsMetRente`: per aandeel; `none`: nog niet vastgesteld. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_bevrijd (toegewezen : Bool) (prijsMetRente : Option Nat) (nietOvergenomen gestort : Nat) (lastenGemeld : Bool) : Bool :=
  art2_92a_lid8_bevrijd toegewezen prijsMetRente nietOvergenomen gestort lastenGemeld

/-- Art. 2:359c lid 9, laatste zin: de overnemer maakt het consigneren en de prijs per aandeel bekend "op de wijze van lid 8". Dat het bevel in gewijsde is
gegaan, is daarvoor niet nodig: hij kan zich "altijd" bevrijden. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_bekendmaking (geconsigneerd : Bool) (houders adresBekend : Nat) : Option Overnamebericht :=
  art2_359c_lid8_kennisgeving geconsigneerd houders adresBekend

/-- Art. 2:359c lid 9, derde zin: door het consigneren gaat het recht op de aandelen onbezwaard op de overnemer over, en gaan rechten van pand of vruchtgebruik
over op het recht op uitkering. `consigneertAlles`: hij consigneerde volgens de eerste zin (`art2_359c_lid9_bevrijd`). Geeft `(onbezwaard, op de uitkering)`. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_overgang (consigneertAlles pandOfVruchtgebruik : Bool) : Bool × Bool :=
  (consigneertAlles, consigneertAlles && pandOfVruchtgebruik)

/-- Art. 2:359c lid 9, tweede zin: door de mededeling van de bekende beslagen gaat het beslag op de aandelen over op het recht op uitkering.
`mededeling`: de consignatie gaat met die mededeling gepaard; `beslagBekend`: er is een bekend beslag. Aan wie de mededeling gaat, zegt de tekst niet. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_beslag (mededeling beslagBekend : Bool) : Bool := art2_92a_lid8_beslag mededeling beslagBekend

/-- Art. 2:359c lid 9, vierde zin, en met dezelfde woorden 2:92a lid 8 en 2:201a lid 8: na de overgang kan aan aandeel- en dividendbewijzen waarop daarna uitkeringen betaalbaar zijn gesteld, geen recht jegens de
vennootschap meer worden ontleend. Geeft of dat recht nog bestaat. `overgegaan`, `uitkeringNaOvergang`: de feiten. -/
@[artikel "2:359c" 9, artikel "2:92a" 8, artikel "2:201a" 8]
def art2_359c_lid9_bewijsRecht (overgegaan uitkeringNaOvergang : Bool) : Bool := !(overgegaan && uitkeringNaOvergang)

/-! ## Overneming door de minderheid (art. 2:359d) -/

/-- Art. 2:359d lid 1: een andere aandeelhouder kan vorderen dat zijn aandelen worden overgenomen door de bieder die zelf 95 procent haalt, of door twee of meer
groepsmaatschappijen die dat samen halen, "en een van hen het openbaar bod heeft uitgebracht". `eiserIsAnder`: de eiser is een andere aandeelhouder. -/
@[artikel "2:359d" 1]
def art2_359d_lid1_kan (eiserIsAnder : Bool) (verweerders : List Grootaandeelhouder) (geplaatst stemrechten : Nat)
    (stemloosBijAnderen : Nat := 0) : Bool :=
  eiserIsAnder && verweerders.any (·.bieder) && (verweerders.length == 1 || zijnGroepsmaatschappijen verweerders) &&
    halen95 verweerders geplaatst stemrechten stemloosBijAnderen

/-- Art. 2:359d lid 3: binnen drie maanden na afloop van de termijn voor aanvaarding, zoals 2:359c lid 3. -/
@[artikel "2:359d" 3]
def art2_359d_lid3_tijdig (aanvaardingEinde ingesteld : Dag) : Bool := art2_359c_lid3_tijdig aanvaardingEinde ingesteld

/-- Art. 2:359d lid 4: de ondernemingskamer van het gerechtshof Amsterdam oordeelt in eerste aanleg, en alleen cassatie staat open, zoals 2:359c lid 4. -/
@[artikel "2:359d" 4]
def art2_359d_lid4_rechter : Nat → Option Uitkooprechter := art2_359c_lid4_rechter

/-- Art. 2:359d lid 5: verstek tegen een of meer gedaagden, en de rechter onderzoekt ambtshalve of de gedaagden aan lid 1 of lid 2 voldoen. -/
@[artikel "2:359d" 5]
def art2_359d_lid5_ambtshalve (verstek ambtshalveOnderzocht : Bool) : Bool := art2_359c_lid5_ambtshalve verstek ambtshalveOnderzocht

/-- Art. 2:359d lid 6: staat het bevel tot overneming vast, dan deelt de overnemer dag en plaats van betaalbaarstelling van de prijs schriftelijk mee aan de
houders van de over te nemen aandelen. Anders dan in 2:359c lid 8 staat er niet "van wie hij het adres kent", en ook geen dagblad. `houders`: hun aantal. -/
@[artikel "2:359d" 6]
def art2_359d_lid6_mededeling (gewijsde : Bool) (houders : Nat) : Option Overnamebericht := if gewijsde then some ⟨houders, false⟩ else none

-- Art. 2:359d lid 7: art. 2:359c leden 6, 7 en 9 zijn van overeenkomstige toepassing; lid 8 niet.
attribute [artikel "2:359d" 7] art2_359c_lid6_prijsNodig art2_359c_lid6_prijsbepaling art2_359c_lid6_aantalDeskundigen art2_359c_lid6_rente
  art2_359c_lid7_veroordeling art2_359c_lid7_kosten art2_359c_lid9_bevrijd art2_359c_lid9_bekendmaking art2_359c_lid9_overgang art2_359c_lid9_beslag
  art2_359c_lid9_bewijsRecht uitkoopdeskundigenGeregeld art2_350_lid3_verhogen art2_350_lid3_vergoeding art2_351_lid1_inzage
  art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging art2_351_lid2_inlichtingen art2_351_lid3_toegestaan art2_351_lid4_hoor art2_351_lid4_geheim
  art2_351_lid5_uitsluitingVervalt art2_352_lid1_bevelen art2_352_lid2_last art2_352_lid2_binnentreden

/-! ## Stellingen -/

/-- **Deze afdeling geldt voor de beursvennootschap: een gereglementeerde markt, geen multilaterale handelsfaciliteit, geen buitenlands systeem en geen
beleggingsfonds dat op verzoek inkoopt. Een certificaat telt als aandeel alleen met medewerking van de vennootschap.** -/
@[artikel "2:359a" 1, artikel "2:359a" 2]
theorem enquete_359a_kring :
    art2_359a_lid1_van .gereglementeerdeMarkt false = true ∧ art2_359a_lid1_van .multilateraleHandelsfaciliteit false = false ∧
    art2_359a_lid1_van .vergelijkbaarBuitenEU false = false ∧ art2_359a_lid1_van .geen false = false ∧
    art2_359a_lid1_van .gereglementeerdeMarkt true = false ∧
    Effectensoort.telt (.certificaat true) = true ∧ Effectensoort.telt (.certificaat false) = false ∧ Effectensoort.telt .aandeel = true := by
  decide

/-- **Na een bod mag de vennootschap niet frustreren, tenzij de algemene vergadering vooraf heeft goedgekeurd met een oproep van ten minste 42 dagen. Het
zoeken naar een alternatief bod mag altijd. Met 41 dagen is de goedkeuring niet genoeg, en zonder statutenbepaling of mededeling geldt niets.** -/
@[artikel "2:359b" 1]
theorem enquete_359b_lid1_a :
    art2_359b_lid1_oproep 42 = true ∧ art2_359b_lid1_oproep 41 = false ∧
    art2_359b_lid1_actief true true true false = true ∧ art2_359b_lid1_actief true false true false = false ∧
    art2_359b_lid1_actief false true true false = false ∧ art2_359b_lid1_actief true true false false = false ∧
    art2_359b_lid1_a_mag true true true false true false = false ∧ art2_359b_lid1_a_mag true true true true true false = true ∧
    art2_359b_lid1_a_mag true true true true false false = false ∧ art2_359b_lid1_a_mag true true true false false true = true ∧
    art2_359b_lid1_a_mag true false true false false false = true ∧ art2_359b_lid1_a_mag false true true false false false = true := by
  decide

/-- **Een besluit dat voor het bod is genomen en niet normaal is, mag pas worden uitgevoerd na goedkeuring met een tijdige oproep. Is het normaal of frustreert
het niet, dan mag het.** -/
@[artikel "2:359b" 1]
theorem enquete_359b_lid1_b :
    art2_359b_lid1_b_mag true true true false true false false = false ∧ art2_359b_lid1_b_mag true true true false true true true = true ∧
    art2_359b_lid1_b_mag true true true false true true false = false ∧ art2_359b_lid1_b_mag true true true true true false false = true ∧
    art2_359b_lid1_b_mag true false true false true false false = true ∧ art2_359b_lid1_b_mag true true true false false false false = true := by
  decide

/-- **De statutaire beperkingen van overdracht en stemrecht vallen weg waar art. 2:359b het zegt: jegens de bieder die aandelen aangeboden krijgt, en in de
vergadering over het bod. Met één stem per aandeel, ook bij een meervoudig stemrecht.** -/
@[artikel "2:359b" 1]
theorem enquete_359b_lid1_cde :
    art2_359b_lid1_c_geldt true true true = false ∧ art2_359b_lid1_c_geldt true true false = true ∧
    art2_359b_lid1_c_geldt false true true = true ∧ art2_359b_lid1_c_geldt true false true = false ∧
    art2_359b_lid1_d_geldt true true true = false ∧ art2_359b_lid1_d_geldt true true false = true ∧
    art2_359b_lid1_e_stemtal true true 10 = 1 ∧ art2_359b_lid1_e_stemtal true false 10 = 10 ∧ art2_359b_lid1_e_stemtal false true 10 = 10 := by
  decide

/-- **Een houder van 75 procent kan na het bod een vergadering bijeenroepen, maar niet met 74 procent, niet zonder statutenbepaling, en niet zonder korte
termijn of met een oproep van tien dagen. Over benoeming of ontslag geeft elk aandeel dan
één stem, over andere besluiten het gewone aantal.** -/
@[artikel "2:359b" 2]
theorem enquete_359b_lid2 :
    art2_359b_lid2_bevoegd true false true 75 100 true true 42 = true ∧ art2_359b_lid2_bevoegd true false true 74 100 true true 42 = false ∧
    art2_359b_lid2_bevoegd true false true 745 1000 true true 42 = false ∧
    art2_359b_lid2_bevoegd true false true 75 100 true false 42 = false ∧ art2_359b_lid2_bevoegd true false true 75 100 false true 42 = false ∧ art2_359b_lid2_bevoegd false false true 75 100 true true 42 = false ∧
    art2_359b_lid2_bevoegd true false false 75 100 true true 42 = false ∧ art2_359b_lid2_bevoegd true false true 75 100 true true 10 = false ∧
    art2_359b_lid2_bijzonderRechtGeldt true true true = false ∧ art2_359b_lid2_bijzonderRechtGeldt true true false = true ∧
    art2_359b_lid2_bijzonderRechtGeldt true false true = true ∧
    art2_359b_lid2_stemtal true true 10 = 1 ∧ art2_359b_lid2_stemtal false true 10 = 10 ∧ art2_359b_lid2_stemtal true false 10 = 10 ∧
    art2_359b_lid2_beperkingGeldt true true = false ∧ art2_359b_lid2_beperkingGeldt true false = true ∧
    art2_359b_lid1_oproep 10 = false := by
  decide

/-- **Een aandeelhouder krijgt vergoeding voor schade door lid 1 onder c, d of e en door lid 2, maar niet voor onderdeel a of b, ook niet met schade.** -/
@[artikel "2:359b" 3]
theorem enquete_359b_lid3_vergoeding :
    art2_359b_lid3_vergoeding .onderA true = false ∧ art2_359b_lid3_vergoeding .onderB true = false ∧
    art2_359b_lid3_vergoeding .onderC true = true ∧ art2_359b_lid3_vergoeding .onderD true = true ∧
    art2_359b_lid3_vergoeding .onderE true = true ∧ art2_359b_lid3_vergoeding .lid2 true = true ∧
    art2_359b_lid3_vergoeding .onderC false = false := by
  decide

/-- **Een goedkeuring die 18 maanden voor de aankondiging is verleend, telt nog. Een dag eerder niet.** -/
@[artikel "2:359b" 4]
theorem enquete_359b_lid4_termijn :
    art2_359b_lid4_besluitGeldig true true true (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 7, 1⟩) = true ∧
    art2_359b_lid4_besluitGeldig true true true (Datum.nr ⟨2024, 12, 31⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359b_lid4_besluitGeldig true false true (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359b_lid4_besluitGeldig true true false (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359b_lid4_besluitGeldig false true true (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359b_lid4_besluitGeldig true true true (Datum.nr ⟨2025, 2, 28⟩) (Datum.nr ⟨2026, 8, 31⟩) = true ∧
    art2_359b_lid4_besluitGeldig true true true (Datum.nr ⟨2025, 2, 27⟩) (Datum.nr ⟨2026, 8, 31⟩) = false := by
  decide +kernel

/-- **Een geldig besluit van lid 4 kan zowel lid 1 als lid 2 buiten werking zetten; met een te oude goedkeuring blijven zij gelden.** -/
@[artikel "2:359b" 4]
theorem enquete_359b_lid4_buitenWerking : let besluit := fun d => art2_359b_lid4_besluitGeldig true true true (Datum.nr d) (Datum.nr ⟨2026, 7, 1⟩)
    art2_359b_lid1_actief true true true (besluit ⟨2025, 1, 1⟩) = false ∧ art2_359b_lid1_actief true true true (besluit ⟨2024, 12, 31⟩) = true ∧
    art2_359b_lid2_bevoegd true (besluit ⟨2025, 1, 1⟩) true 75 100 true true 42 = false ∧
    art2_359b_lid2_bevoegd true (besluit ⟨2024, 12, 31⟩) true 75 100 true true 42 = true := by
  decide +kernel

/-- **Wie lid 1 of lid 2 toepast, meldt dat aan de AFM, en naar de toezichthouder van een andere lidstaat van de Europese Unie alleen als de aandelen daar zijn toegelaten of toelating is aangevraagd.** -/
@[artikel "2:359b" 5]
theorem enquete_359b_lid5_melding :
    art2_359b_lid5_meldAFM true = true ∧ art2_359b_lid5_meldAFM false = false ∧
    art2_359b_lid5_meldAndereLidstaat true true = true ∧ art2_359b_lid5_meldAndereLidstaat true false = false ∧
    art2_359b_lid5_meldAndereLidstaat false true = false := by
  decide

/-- **Een aandeelhouder, een bestuurder, een commissaris en een certificaathouder met medewerking kunnen bij de ondernemingskamer terecht. Een certificaathouder
zonder medewerking niet, en wie niet over lid 1 tot en met 4 gaat, ook niet.** -/
@[artikel "2:359b" 6]
theorem enquete_359b_lid6_wie :
    art2_359b_lid6_ondernemingskamer .aandeelhouder true = true ∧ art2_359b_lid6_ondernemingskamer (.certificaathouder true) true = true ∧
    art2_359b_lid6_ondernemingskamer (.certificaathouder false) true = false ∧ art2_359b_lid6_ondernemingskamer .bestuurder true = true ∧
    art2_359b_lid6_ondernemingskamer .commissaris true = true ∧ art2_359b_lid6_ondernemingskamer .ander true = false ∧
    art2_359b_lid6_ondernemingskamer .aandeelhouder false = false := by
  decide

/-- **Werkt de bepaling van 2:359b lid 1 onder a (statuten en mededeling), dan heeft de nv geen geldige bedenktijd.** De invoer `gebruikt359b` van het bedenktijdbesluit
(2:114b lid 1, NvVergadering; het label van `Bedenktijdbesluit` loopt over lid 1 tot en met 3) is die statutaire bepaling. Met de statuten alleen is de bedenktijd al ongeldig (`Bedenktijdbesluit.geldig`); deze stelling neemt de mededeling erbij, zodat de regel van 2:359b lid 1 zelf in de stelling staat. Lezing: zie de kop. -/
@[artikel "2:114b" 1, artikel "2:359b" 1]
theorem enquete_359b_lid1_a_bedenktijd (b : Bedenktijdbesluit) (statuten mededeling opEigenAandelen buitenWerking : Bool) (hStatuten : b.gebruikt359b = statuten)
    (hActief : art2_359b_lid1_actief statuten mededeling opEigenAandelen buitenWerking = true) : b.geldig = false := by
  have hs : statuten = true := by
    simp only [art2_359b_lid1_actief, Bool.and_eq_true] at hActief
    exact hActief.1.1.1
  have hg : b.gebruikt359b = true := by rw [hStatuten, hs]
  simp [Bedenktijdbesluit.geldig, hg]

/-- **De bieder met 95 procent van kapitaal én stemmen kan uitkopen; groepsmaatschappijen alleen samen, uit één groep, en tot overdracht aan de bieder.** Een
buitenstaander erbij maakt de vordering onmogelijk, ook als de anderen samen genoeg hebben. -/
@[artikel "2:359c" 1, artikel "2:24b"]
theorem enquete_359c_eiser_drempel : let kan := fun l => art2_359c_lid1_kan l 1000 1000 true true
    let bieder : Grootaandeelhouder := { kapitaalEigenRekening := 950, stemrechten := 950, bieder := true }
    let g : Grootaandeelhouder := { kapitaalEigenRekening := 475, stemrechten := 475, groep := some 1 }
    kan [bieder] = true ∧ kan [{ bieder with kapitaalEigenRekening := 949 }] = false ∧ kan [{ bieder with stemrechten := 949 }] = false ∧
    kan [{ bieder with bieder := false }] = false ∧ kan [g, g] = true ∧ kan [g, { g with groep := some 2 }] = false ∧
    kan [g, { g with groep := none }] = false ∧ kan [{ g with groep := none }, { g with groep := none }] = false ∧
    kan [g, g, { kapitaalEigenRekening := 50, stemrechten := 50 }] = false ∧ kan [] = false ∧
    zijnGroepsmaatschappijen [] = false ∧ zijnGroepsmaatschappijen [g] = false ∧
    art2_359c_lid1_kan [bieder] 1000 1000 false true = false ∧ art2_359c_lid1_kan [g, g] 1000 1000 true false = false := by
  decide

/-- **Aandelen die de doelvennootschap zelf houdt, tellen niet mee, en stemloze aandelen van een dochter helpen niemand aan 95 procent** (art. 2:24d lid 1). Met 86 van de 100 aandelen, waarvan
de vennootschap er 10 zelf heeft, is de drempel gehaald. Dat geldt ook per soort, en als de minderheid om overneming vraagt. -/
@[artikel "2:359c" 1, artikel "2:359d" 1, artikel "2:24d" 1]
theorem enquete_359c_eigenAandelen : let b := fun k => ({ kapitaalEigenRekening := k, stemrechten := 90, bieder := true, groep := some 1 } : Grootaandeelhouder)
    let dochter : Grootaandeelhouder := { kapitaalEigenRekening := 10, wettelijkStemloos := 10, stemrechten := 0, groep := some 1 }
    art2_359c_lid1_kan [b 86] 100 90 true true 10 = true ∧ art2_359c_lid1_kan [b 86] 100 90 true true = false ∧ art2_359c_lid1_kan [b 85] 100 90 true true 10 = false ∧
    art2_359c_lid1_kan [b 80, dochter] 100 90 true true = false ∧ art2_359c_lid1_kan [b 85, dochter] 100 90 true true = false ∧
    art2_359c_lid1_kan [b 86, dochter] 100 90 true true = true ∧
    art2_359d_lid1_kan true [b 86] 100 90 10 = true ∧ art2_359d_lid1_kan true [b 86] 100 90 = false ∧
    Aandelensoort.vatbaar { houders := [b 86], geplaatst := 100, stemrechten := 90, stemloosBijAnderen := 10 } true = true ∧
    Aandelensoort.vatbaar { houders := [b 86], geplaatst := 100, stemrechten := 90 } true = false := by
  decide

/-- **Bij meer soorten telt elke soort apart: 95 procent van de ene soort helpt niet voor de andere.** -/
@[artikel "2:359c" 2, artikel "2:359d" 2]
theorem enquete_359c_soorten : let s := fun k v => ({ houders := [{ kapitaalEigenRekening := k, stemrechten := v, bieder := true }], geplaatst := 100, stemrechten := 100 } : Aandelensoort)
    (s 95 95).vatbaar true = true ∧ (s 94 95).vatbaar true = false ∧ (s 95 94).vatbaar true = false ∧ (s 94 94).vatbaar false = true ∧
    art2_359c_lid6_prijsNodig true true true = true ∧ art2_359c_lid6_prijsNodig true ((s 94 95).vatbaar true) true = false ∧
    art2_359c_lid6_prijsNodig false true true = false ∧ art2_359c_lid6_prijsNodig true true false = false := by
  decide

/-- **Binnen drie maanden na de dag van afloop, en niet op die dag zelf: 30 juni is de laatste dag, 1 juli niet.** 2 mei 2026 is
een zaterdag: dan is maandag 4 mei de laatste dag. -/
@[artikel "2:359c" 3]
theorem enquete_359c_lid3_termijn :
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 3, 31⟩) = false ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 2, 2⟩) (Datum.nr ⟨2026, 5, 4⟩) = true ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 2, 2⟩) (Datum.nr ⟨2026, 5, 5⟩) = false := by
  decide +kernel

/-- **De ondernemingskamer oordeelt eerst, daarna alleen de Hoge Raad. Verstek zonder ambtshalve onderzoek mag niet.** -/
@[artikel "2:359c" 4, artikel "2:359c" 5]
theorem enquete_359c_cassatie_verstek :
    art2_359c_lid4_rechter 0 = some .ondernemingskamer ∧ art2_359c_lid4_rechter 1 = some .hogeRaad ∧ art2_359c_lid4_rechter 2 = none ∧
    art2_359c_lid5_ambtshalve true false = false ∧ art2_359c_lid5_ambtshalve true true = true ∧
    art2_359c_lid5_ambtshalve false false = true := by
  decide

/-- **Bij een bod van 5:70 is de tegenprestatie de billijke prijs, ook bij weinig verworven aandelen. Bij 5:74 pas bij 90 procent, anders stelt de rechter de
prijs vast. Het aantal deskundigen is één of drie.** -/
@[artikel "2:359c" 6]
theorem enquete_359c_lid6_prijs :
    art2_359c_lid6_prijsbepaling .artikel570 0 100 false = .tegenprestatie ∧
    art2_359c_lid6_prijsbepaling .artikel574 90 100 false = .tegenprestatie ∧
    art2_359c_lid6_prijsbepaling .artikel574 89 100 false = .rechter ∧
    art2_359c_lid6_prijsbepaling .artikel574 895 1000 false = .rechter ∧
    art2_359c_lid6_prijsbepaling .artikel570 0 100 true = .deskundigen ∧
    art2_359c_lid6_aantalDeskundigen 1 = true ∧ art2_359c_lid6_aantalDeskundigen 2 = false ∧ art2_359c_lid6_aantalDeskundigen 3 = true := by
  decide

/-- **De rente loopt vanaf de dag die de rechter bepaalt. Uitkeringen in die tijd gaan van de prijs af, allemaal, maar een uitkering van ervoor, van de dag van
overdracht of van erna niet. Over wat al is betaald, loopt geen rente meer.** -/
@[artikel "2:359c" 6]
theorem enquete_359c_lid6_rente : let p := Datum.nr ⟨2025, 1, 1⟩
    let o := Datum.nr ⟨2026, 1, 1⟩
    let na := fun u => art2_359c_lid6_rente (fun _ => 600) 10000 p o u []
    na [] = 10600 ∧ na [(p, 1000)] = 9540 ∧ na [(p, 1000), (p, 1000)] = 8480 ∧ na [(p - 1, 1000)] = 10600 ∧ na [(o + 1, 1000)] = 10600 ∧
    na [(o, 1000)] = 10600 ∧ art2_359c_lid6_rente (fun _ => 600) 10000 p o [] [(p, 5000)] = 5300 ∧
    art2_359c_lid6_rente (fun _ => 600) 10000 p o [] [(o, 5000)] = 5600 := by
  decide +kernel

/-- **Betaald wordt alleen tegen onbezwaarde levering, en in de kosten kan alleen wie verweer voerde.** -/
@[artikel "2:359c" 7]
theorem enquete_359c_veroordeling : art2_359c_lid7_veroordeling true true 10600 = 10600 ∧ art2_359c_lid7_veroordeling true false 10600 = 0 ∧
    art2_359c_lid7_veroordeling false true 10600 = 0 ∧ art2_359c_lid7_kosten false = false ∧ art2_359c_lid7_kosten true = true := by
  decide

/-- **Een brief gaat alleen naar houders met een bekend adres, en een dagblad is nodig zodra er één ontbreekt.** Bij consignatie gaat het net zo. -/
@[artikel "2:359c" 8, artikel "2:359c" 9]
theorem enquete_359c_kennisgeving : art2_359c_lid8_kennisgeving true 10 10 = some ⟨10, false⟩ ∧ art2_359c_lid8_kennisgeving true 10 9 = some ⟨9, true⟩ ∧
    art2_359c_lid8_kennisgeving true 10 0 = some ⟨0, true⟩ ∧ art2_359c_lid8_kennisgeving false 10 9 = none ∧
    art2_359c_lid9_bekendmaking true 10 9 = some ⟨9, true⟩ ∧ art2_359c_lid9_bekendmaking false 10 9 = none := by
  decide

/-- **Consigneren bevrijdt alleen na de toewijzing, met de vastgestelde prijs en rente voor alle aandelen, en met melding van de bekende lasten. Pand en vruchtgebruik gaan dan over op de
uitkering, en beslag door de mededeling.** Aan bewijzen met een latere uitkering is daarna geen recht meer te ontlenen. -/
@[artikel "2:359c" 9]
theorem enquete_359c_consignatie : let vrij := art2_359c_lid9_bevrijd
    vrij true (some 10600) 5 53000 true = true ∧ vrij false (some 10600) 5 53000 true = false ∧ vrij true none 5 53000 true = false ∧
    vrij true (some 10600) 5 52999 true = false ∧ vrij true (some 10600) 6 53000 true = false ∧ vrij true (some 10600) 5 53000 false = false ∧
    art2_359c_lid9_beslag true true = true ∧ art2_359c_lid9_beslag false true = false ∧ art2_359c_lid9_beslag true false = false ∧
    art2_359c_lid9_overgang (vrij true (some 10600) 5 53000 true) true = (true, true) ∧
    art2_359c_lid9_overgang (vrij true (some 10600) 5 53000 false) true = (false, false) ∧ art2_359c_lid9_overgang true false = (true, false) ∧
    art2_359c_lid9_bewijsRecht true true = false ∧ art2_359c_lid9_bewijsRecht true false = true ∧ art2_359c_lid9_bewijsRecht false true = true := by
  decide

/-- **De minderheid vordert van de bieder zelf, of van groepsmaatschappijen uit één groep waarvan er een het bod deed.** Bij 2:359c hoeft de bieder niet onder de
eisende groepsmaatschappijen te zijn, hier wel onder de verweerders. -/
@[artikel "2:359d" 1, artikel "2:359c" 1]
theorem enquete_359d_verweerder : let kan := fun l => art2_359d_lid1_kan true l 1000 1000
    let bieder : Grootaandeelhouder := { kapitaalEigenRekening := 950, stemrechten := 950, bieder := true }
    let g : Grootaandeelhouder := { kapitaalEigenRekening := 475, stemrechten := 475, groep := some 1 }
    kan [bieder] = true ∧ art2_359d_lid1_kan false [bieder] 1000 1000 = false ∧ kan [{ bieder with bieder := false }] = false ∧
    kan [{ bieder with kapitaalEigenRekening := 949 }] = false ∧ kan [{ bieder with stemrechten := 949 }] = false ∧
    kan [g, { g with bieder := true }] = true ∧ kan [g, g] = false ∧ art2_359c_lid1_kan [g, g] 1000 1000 true true = true ∧
    kan [g, { g with bieder := true, groep := some 2 }] = false := by
  decide

/-- **Binnen drie maanden na afloop, zoals bij 2:359c. De ondernemingskamer oordeelt eerst, en verstek vraagt een ambtshalve onderzoek.** -/
@[artikel "2:359d" 3, artikel "2:359d" 4, artikel "2:359d" 5]
theorem enquete_359d_termijn_rechter_verstek :
    art2_359d_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    art2_359d_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359d_lid4_rechter 1 = some .hogeRaad ∧ art2_359d_lid4_rechter 2 = none ∧
    art2_359d_lid5_ambtshalve true false = false := by
  decide +kernel

/-- **Bij de overneming krijgen alle houders een brief en is er geen dagblad, ook als adressen ontbreken; bij de uitkoop door de bieder is dat andersom.** -/
@[artikel "2:359d" 6, artikel "2:359c" 8]
theorem enquete_359d_mededeling : art2_359d_lid6_mededeling true 10 = some ⟨10, false⟩ ∧ art2_359d_lid6_mededeling false 10 = none ∧
    art2_359c_lid8_kennisgeving true 10 7 = some ⟨7, true⟩ := by
  decide

end Wetgeving.BurgerlijkWetboek
