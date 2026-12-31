import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVergadering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 2, titel 8 afdeling 3: het openbaar bod (art. 2:359a–2:359d)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Alle vier artikelen zijn geldend in de XML (status `goed`); geen is vervallen. Artikel 2:359a bepaalt voor welke vennootschap de afdeling geldt. Artikel 2:359b
geeft de statutaire maatregelen bij een bod. Artikel 2:359c is de uitkoop door de bieder, 2:359d de uitkoop door de minderheid tegen de bieder. Lean rekent
alleen met de voorwaarden die de tekst noemt. Niet bewezen: dat de regels van 2:359b tot en met 2:359d alleen gelden voor een vennootschap die aan 2:359a lid 1 voldoet. De regels nemen die invoer niet op; `enquete_359a_kring` bewijst alleen de kring, niet die samenhang.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:114b lid 1 (NvVergadering, `Bedenktijdbesluit.gebruikt359b`): de uitzondering "die geen gebruik maakt van de mogelijkheid bedoeld in artikel 359b
  lid 1 onderdeel a" is gelezen als op de vennootschap gericht, zodat zij geldt voor alle noteringen (zoals `Bedenktijdbesluit.geldig` doet). Andere lezing:
  "die" hoort bij "staat", en dan geldt de uitzondering alleen voor een vergelijkbaar systeem uit een staat buiten de EU. Koppeling:
  `enquete_359b_lid1_a_bedenktijd`. "Gebruik maakt" is gelezen als: de statuten bevatten de bepaling (niet: er is een mededeling gedaan).
- Art. 2:359b lid 1, aanhef: de gevolgen van de statutaire bepaling (onderdelen a tot en met e) ontstaan pas met een openbare mededeling over een bod
  (`art2_359b_lid1_actief`). Voor de bedenktijd is de statutaire bepaling zelf de invoer (zie hierboven). Andere lezing: de bepaling blokkeert de bedenktijd
  alleen als er een bod is, dus niet bij een verzoek van houders (2:114b lid 2 onder a).
- Art. 2:359b lid 1 onder a en b: de tijdige oproep (ten minste 42 dagen) is een voorwaarde van de goedkeuring door de algemene vergadering. Andere lezing: de
  oproep is alleen een verplichting van de vennootschap; dan maakt een late oproep de goedkeuring niet ongeldig.
- Art. 2:359b lid 4: "niet eerder dan 18 maanden voordat het bod is aangekondigd" is: de goedkeuring is verleend op of na de dag die 18 maanden voor de
  aankondiging ligt (`verleend` ≥ de dag die 18 maanden vóór `aankondiging` ligt, geklemd op de laatste dag van die maand; `art2_359b_lid4_terugMaanden`). Een gelijke dag telt mee.
- Art. 2:359c lid 1 en 2:359d lid 1: groepsmaatschappij is gelezen als art. 2:24b (`art2_24b_groep`: economische eenheid en organisatorisch verbonden). De
  eisers zijn de bieder alleen, of twee of meer groepsmaatschappijen. Een mengvorm (de bieder met groepsmaatschappijen) is niet gemodelleerd.
- Art. 2:359c lid 3 en 2:359d lid 3: "na afloop" telt de dag van afloop niet mee, en de einddag is een modelkeuze, zoals bij 2:355 lid 2. Geen Atw-regel: de Atw-tekst zegt niet hoe de dag van afloop telt, en niet dat maanden op de laatste dag klemmen. Wel verschuift art. 1 lid 1 Atw een einddag op een weekend of feestdag.
- Art. 2:359c lid 6, eerste tot en met vierde zin: de tegenprestatie geldt als billijke prijs bij een bod van 5:70 Wft en bij een bod van 5:74 Wft als ten
  minste 90 procent van de aandelen waarop het bod betrekking had, is verworven. De rechter kan in alle gevallen deskundigen bevelen ("in afwijking van de
  tweede of derde zin"). Andere lezing: deskundigen alleen waar de tegenprestatie-regel geldt.
- Art. 2:359c lid 6, zevende zin (rente en uitkeringen): dezelfde zin als 2:92a lid 5, daarom dezelfde functie, `art2_92a_prijs`. Die houdt één uitkering bij.
- Art. 2:359d lid 7: "van overeenkomstige toepassing" op 2:359c lid 6, 7 en 9, niet op lid 8. Lid 6 van 2:359d schrijft zelf de mededeling (aan alle houders,
  zonder dagblad, zonder vermelding van de prijs).

Open, en niet als regel uitgewerkt:
- "op korte termijn" (2:359b lid 2): invoer `opKorteTermijn`. De bijzondere statutaire rechten van lid 2 zijn gemodelleerd als een recht dat in die vergadering over benoeming of ontslag niet geldt (`art2_359b_lid2_bijzonderRechtGeldt`); wat die rechten inhouden, is invoer.
- 2:359b lid 1, aanhef: "op aandelen uitgegeven door de vennootschap" is niet gemodelleerd. Het bod gaat over aandelen van de vennootschap zelf; dat is niet als voorwaarde ingevoerd.
- 2:359b lid 5: `andereLidstaatEU` is invoer: de toezichthouder van een andere lidstaat van de Europese Unie. Een land buiten de EU telt niet mee; de regel controleert dat niet.
- 2:359c lid 6, zevende zin: "uitkeringen" is meervoud; `art2_92a_prijs` houdt één uitkering bij, zoals 2:92a lid 5. Meer uitkeringen zijn niet gemodelleerd.
- 2:359c lid 8: "aan de houders van wie hij het adres kent" is niet gemodelleerd. `adresVanAllen` bepaalt alleen of het dagblad geldt.
- 2:359c lid 9, tweede zin: aan wie de mededeling van de bekende rechten en beslagen gaat, zegt de tekst niet. De regel modelleert alleen het overgaan van het beslag op het recht op uitkering (`art2_359c_lid9_beslag`).
- De hoogte van de billijke vergoeding (2:359b lid 3): alleen of er recht op vergoeding is, niet het bedrag.
- De eerste drie zinnen van 2:350 lid 3 en de artikelen 2:351 en 2:352 voor de deskundigen (2:359c lid 6, zesde zin): niet gemodelleerd.
- De mededeling van 2:359c lid 9, vijfde zin: die gaat "op de wijze van lid 8"; alleen lid 8 zelf is gemodelleerd.
- Het getal van "de prijs luidt in geld" (2:359c lid 6): de prijs is een bedrag in euro (`Nat`); omrekening van een andere tegenprestatie is niet gemodelleerd.
- De toezichthouders van andere lidstaten (2:359b lid 5): alleen of er gemeld wordt, niet aan wie.
- "Een dochtermaatschappij" en "een vergelijkbare bepaling" (2:359b lid 4): invoer `anderBod`.
- De richtlijn 2004/25/EG (artikel 9 lid 2 en 3, artikel 11, genoemd in 2:359b lid 4) staat niet in Lean.

Koppelingen:
- 2:359a lid 1 aan `Notering.beurs` (1:1 Wft, in Kapitaalvennootschap).
- 2:359b lid 1 onder a aan `Bedenktijdbesluit.gebruikt359b` (2:114b lid 1, NvVergadering; het label van `Bedenktijdbesluit` loopt over lid 1 tot en met 3): `enquete_359b_lid1_a_bedenktijd`.
- 2:359c lid 4 en 2:359d lid 4 aan de rechterlijke volgorde van 2:92a lid 2 (`Uitkooprechter`).
- 2:359c lid 6 aan `art2_92a_deskundigen` (een of drie deskundigen) en `art2_92a_prijs` (rente).
- 2:359c lid 1 en 2:359d lid 1 aan `art2_24b_groep` (2:24b, Groep.lean).
- 2:359c lid 3 en 2:359d lid 3 aan `Wetgeving.AlgemeneTermijnenwet.einddag` (het Atw-model; zie de lezingen).
- 2:359b lid 4 aan `art2_359b_lid4_terugMaanden` (de terugrekening, met `Kalender.datumVan` en `Kalender.maandLengte`).
- 2:359c en 2:359d tegen het 95-procentsregime van 2:92a: dat is een ander regime (geen bod, andere eisers); niet gerekend met `Uitkoop`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie (art. 2:359a) -/

/-- Art. 2:359a lid 1: deze afdeling geldt voor de vennootschap waarvan aandelen zijn toegelaten tot de handel op een gereglementeerde markt
(`Notering.beurs`; een multilaterale handelsfaciliteit of een vergelijkbaar systeem telt niet mee), tenzij het een beleggingsmaatschappij of een
maatschappij voor collectieve belegging is waarvan de rechten van deelneming op verzoek direct of indirect ten laste van de activa worden ingekocht of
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
lid 2. Onderdelen a en b staan er niet bij. `schadeGeleden`: de aandeelhouder lijdt schade. De hoogte van de vergoeding is niet gemodelleerd. -/
@[artikel "2:359b" 3]
def art2_359b_lid3_vergoeding (m : Maatregel359b) (schadeGeleden : Bool) : Bool :=
  match m with
  | .onderA | .onderB => false
  | _ => schadeGeleden

/-- Art. 2:359b lid 1, aanhef: de statuten kunnen bepalen dat een openbare mededeling over de aankondiging van een openbaar bod, als bedoeld in art. 5:70 of
5:74 Wft, tot gevolg heeft dat de onderdelen a tot en met e gelden. Het gevolg ontstaat dus pas met die mededeling. `statutair`: de statuten bevatten de
bepaling (dat is `Bedenktijdbesluit.gebruikt359b`); `mededeling`: de mededeling is gedaan. -/
@[artikel "2:359b" 1]
def art2_359b_lid1_actief (statutair mededeling : Bool) : Bool := statutair && mededeling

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

/-- Art. 2:359b lid 1 onder e: in de algemene vergadering over handelingen of besluiten als bedoeld onder a of b geeft elk aandeel één stem.
`stemmenPerAandeel`: het stemtal dat het aandeel anders zou hebben (bijvoorbeeld een meervoudig stemrecht). -/
@[artikel "2:359b" 1]
def art2_359b_lid1_e_stemtal (actief overAOrB : Bool) (stemmenPerAandeel : Nat) : Nat :=
  if actief && overAOrB then 1 else stemmenPerAandeel

/-- Art. 2:359b lid 2: de houder van ten minste 75 procent van het geplaatste kapitaal, door een openbaar bod, kan op korte termijn na het einde van de
aanvaardingstermijn een algemene vergadering bijeenroepen waarin de bijzondere statutaire rechten bij benoeming, schorsing of ontslag van bestuurders of
commissarissen niet gelden. De statuten moeten dat bepalen. `kapitaal`: het kapitaal van de houder; `geplaatst`: het geplaatste kapitaal;
`opKorteTermijn`: de vergadering is op korte termijn bijeengeroepen (invoer: "op korte termijn" is open). `dagenVoor`: het aantal dagen tussen de oproeping en de vergadering, met de dagen-regel van lid 1 (`art2_359b_lid1_oproep`). -/
@[artikel "2:359b" 2]
def art2_359b_lid2_bevoegd (statutair doorBod : Bool) (kapitaal geplaatst : Nat) (opKorteTermijn : Bool) (dagenVoor : Nat) : Bool :=
  statutair && doorBod && decide (75 * geplaatst ≤ 100 * kapitaal) && opKorteTermijn && art2_359b_lid1_oproep dagenVoor

/-- Art. 2:359b lid 2: in die vergadering gelden de bijzondere statutaire rechten bij benoeming of ontslag van een bestuurder of commissaris niet.
`bijzonderRecht`: de statuten geven zo'n recht; `bevoegd`: de houder is bevoegd; `benoemingOfOntslag`: het besluit gaat over benoeming of ontslag. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_bijzonderRechtGeldt (bijzonderRecht bevoegd benoemingOfOntslag : Bool) : Bool :=
  bijzonderRecht && !(bevoegd && benoemingOfOntslag)

/-- Art. 2:359b lid 2: in die vergadering geeft elk aandeel ten aanzien van het besluit één stem. `bevoegd`: de houder is bevoegd, zie hierboven. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_stemtal (bevoegd : Bool) (stemmenPerAandeel : Nat) : Nat :=
  if bevoegd then 1 else stemmenPerAandeel

/-- Art. 2:359b lid 2: in die vergadering gelden statutaire en overeengekomen beperkingen van het stemrecht niet. `beperking`: er is zo'n beperking. -/
@[artikel "2:359b" 2]
def art2_359b_lid2_beperkingGeldt (beperking bevoegd : Bool) : Bool := beperking && !bevoegd

/-- De dag die `n` maanden vóór dagnummer `d` ligt, geklemd op de laatste dag van die maand: 31 augustus min 18 maanden is 28 februari. Zo rekent 2:359b lid 4
de termijn van 18 maanden terug. -/
def art2_359b_lid4_terugMaanden (d : Dag) (n : Nat) : Dag :=
  let dat := Kalender.datumVan d
  let totaal := dat.jaar * 12 + (dat.maand - 1) - n
  let j := totaal / 12
  let m := totaal % 12 + 1
  (⟨j, m, min dat.dag (Kalender.maandLengte j m)⟩ : Datum).nr

/-- Art. 2:359b lid 4: wordt een openbaar bod aangekondigd op een vennootschap die lid 1 of lid 2 toepast, door een bieder die niet dezelfde of een
vergelijkbare bepaling toepast (of een dochtermaatschappij daarvan), dan kan de doelvennootschap besluiten dat lid 1 of lid 2 niet geldt. Dat besluit vraagt
goedkeuring van de algemene vergadering, die niet eerder mag zijn verleend dan 18 maanden voor de aankondiging. Geeft of het besluit geldig is.
`toepast`: de vennootschap past lid 1 of lid 2 toe; `anderBod`: de bieder past niet dezelfde of een vergelijkbare bepaling toe (invoer);
`goedgekeurd`: de algemene vergadering heeft goedgekeurd; `verleend`, `aankondiging`: de dag van goedkeuring en de dag van aankondiging. -/
@[artikel "2:359b" 4]
def art2_359b_lid4_besluitGeldig (toepast anderBod goedgekeurd : Bool) (verleend aankondiging : Dag) : Bool :=
  toepast && anderBod && goedgekeurd && decide (art2_359b_lid4_terugMaanden aankondiging 18 ≤ verleend)

/-- Art. 2:359b lid 5: de toepassing van lid 1 of lid 2 wordt gemeld aan de Stichting Autoriteit Financiële Markten. `toegepast`: lid 1 of lid 2 is toegepast. -/
@[artikel "2:359b" 5]
def art2_359b_lid5_meldAFM (toegepast : Bool) : Bool := toegepast

/-- Art. 2:359b lid 5, tweede zin: melding ook aan de toezichthouder van een andere lidstaat van de Europese Unie waar de aandelen zijn toegelaten of toelating is aangevraagd.
`andereLidstaatEU`: de aandelen zijn toegelaten in een andere lidstaat van de Europese Unie, of toelating is daar aangevraagd (invoer; een land buiten de EU telt niet mee). -/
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

/-- Art. 2:359c lid 1: wie de vordering instelt, is de bieder zelf, die het bod heeft uitgebracht (`eiserIsBieder`), of twee of meer groepsmaatschappijen die
samen de vordering instellen tot overdracht aan de bieder. `eisers`: per eiser (economische eenheid, organisatorisch verbonden), met art. 2:24b. -/
@[artikel "2:359c" 1]
def art2_359c_lid1_eiser (uitgebracht eiserIsBieder : Bool) (eisers : List (Bool × Bool)) : Bool :=
  uitgebracht && (eiserIsBieder || decide (2 ≤ (eisers.filter fun p => art2_24b_groep p.1 p.2).length))

/-- Art. 2:359c lid 1: de eisers verschaffen samen ten minste 95 procent van het geplaatste kapitaal van de doelvennootschap, en vertegenwoordigen samen
ten minste 95 procent van de stemrechten. `kapitaalEisers`, `stemmenEisers`: van de eisers samen; `geplaatst`, `stemrechten`: van de doelvennootschap. -/
@[artikel "2:359c" 1]
def art2_359c_lid1_drempel (kapitaalEisers geplaatst stemmenEisers stemrechten : Nat) : Bool :=
  decide (95 * geplaatst ≤ 100 * kapitaalEisers) && decide (95 * stemrechten ≤ 100 * stemmenEisers)

/-- Art. 2:359c lid 2: zijn er verschillende soorten aandelen, dan kan de vordering alleen worden ingesteld ten aanzien van de soort waarvan de eisers ten
minste 95 procent van het kapitaal en de stemrechten hebben. `soortVoldoet`: de drempel van lid 1 haalt de eisers in die soort. -/
@[artikel "2:359c" 2]
def art2_359c_lid2_soort (verschillendeSoorten soortVoldoet : Bool) : Bool := !verschillendeSoorten || soortVoldoet

/-- Art. 2:359c lid 3: de vordering moet binnen drie maanden na afloop van de termijn voor aanvaarding van het bod worden ingesteld. `aanvaardingEinde`: de
laatste dag van die termijn; `ingesteld`: de dag van instelling. Lezing: "na afloop" telt de dag van afloop niet mee, en de einddag is een modelkeuze (zie de kop)
(zoals 2:355 lid 2): maanden klemmen op de laatste dag van de maand (modelkeuze); een zaterdag, zondag of feestdag schuift op (Atw art. 1 lid 1). -/
@[artikel "2:359c" 3]
def art2_359c_lid3_tijdig (aanvaardingEinde ingesteld : Dag) : Bool :=
  aanvaardingEinde < ingesteld &&
    (Wetgeving.AlgemeneTermijnenwet.einddag aanvaardingEinde (Wetgeving.AlgemeneTermijnenwet.Termijnduur.maanden 3) .overig).any (ingesteld ≤ ·)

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

/-- Welke weg de rechter voor de billijke prijs volgt (art. 2:359c lid 6). -/
inductive Prijsbepaling359c where
  /-- De waarde van de bij het bod geboden tegenprestatie geldt als billijke prijs. -/
  | tegenprestatie
  /-- Een of drie deskundigen berichten over de waarde van de aandelen. -/
  | deskundigen
  /-- De rechter stelt de prijs zelf vast. -/
  | rechter
  deriving DecidableEq, Repr

/-- Art. 2:359c lid 6, tweede en derde zin: de waarde van de tegenprestatie is een billijke prijs bij een bod als bedoeld in art. 5:70 Wft, en bij een bod als
bedoeld in art. 5:74 Wft als ten minste 90 procent van de aandelen waarop het bod betrekking had, is verworven. Daarbuiten stelt de rechter de prijs vast.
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

/-- Art. 2:359c lid 6, zevende zin: de prijs wordt verhoogd met de wettelijke rente vanaf de dag die de rechter bepaalt, tot de overdracht. Uitkeringen die in
die tijd betaalbaar worden gesteld, gaan op de dag van betaalbaarstelling af van de prijs. Dat is de regel van 2:92a lid 5, daarom dezelfde functie
(`art2_92a_prijs`; die houdt één uitkering bij). -/
@[artikel "2:359c" 6]
def art2_359c_lid6_rente (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (uitkering : Option (Dag × Nat)) : Nat :=
  art2_92a_prijs voet prijs peildag overdracht uitkering

/-- Art. 2:359c lid 7: wie de vordering toewijst, veroordeelt de overnemer tot betaling van de vastgestelde prijs met rente, tegen levering van het onbezwaarde
recht op de aandelen. `toegewezen`: de vordering is toegewezen. -/
@[artikel "2:359c" 7]
def art2_359c_lid7_veroordeling (toegewezen : Bool) : Bool := toegewezen

/-- Art. 2:359c lid 7: over de kosten beslist de rechter. Een verweerder die geen verweer heeft gevoerd, wordt niet in de kosten veroordeeld; `verweerGevoerd`:
die verweerder heeft verweer gevoerd, dus kan hij worden veroordeeld. -/
@[artikel "2:359c" 7]
def art2_359c_lid7_kosten (verweerGevoerd : Bool) : Bool := verweerGevoerd

/-- Art. 2:359c lid 8: staat het bevel tot overdracht vast, dan deelt de overnemer dag, plaats en prijs schriftelijk mee aan de houders van wie hij het adres
kent, en kondigt het aan in een landelijk verspreid dagblad, tenzij hij van allen het adres kent. Geeft `(schriftelijk, dagblad)`. `gewijsde`: het bevel staat
vast; `adresVanAllen`: hij kent van allen het adres. -/
@[artikel "2:359c" 8]
def art2_359c_lid8_kennisgeving (gewijsde adresVanAllen : Bool) : Bool × Bool :=
  (gewijsde, gewijsde && !adresVanAllen)

/-- Art. 2:359c lid 9, eerste zin: de overnemer kan zich altijd van de verplichtingen van lid 7 en 8 bevrijden door de prijs met rente voor alle nog niet
overgenomen aandelen te consigneren. `consigneertAlles`: dat is gedaan. Er is geen termijn. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_bevrijd (consigneertAlles : Bool) : Bool := consigneertAlles

/-- Art. 2:359c lid 9, derde zin: door het consigneren gaat het recht op de aandelen onbezwaard op de overnemer over, en gaan rechten van pand of vruchtgebruik
over op het recht op uitkering. Geeft `(onbezwaard, op de uitkering)`. `pandOfVruchtgebruik`: die rechten bestaan. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_overgang (consigneertAlles pandOfVruchtgebruik : Bool) : Bool × Bool :=
  (consigneertAlles, consigneertAlles && pandOfVruchtgebruik)

/-- Art. 2:359c lid 9, tweede zin: door de mededeling van de bekende beslagen gaat het beslag op de aandelen over op het recht op uitkering.
`mededeling`: de consignatie gaat met die mededeling gepaard; `beslagBekend`: er is een bekend beslag. Aan wie de mededeling gaat, zegt de tekst niet (zie de kop). -/
@[artikel "2:359c" 9]
def art2_359c_lid9_beslag (mededeling beslagBekend : Bool) : Bool := mededeling && beslagBekend

/-- Art. 2:359c lid 9, vierde zin: na de overgang kan aan aandeel- en dividendbewijzen waarop daarna uitkeringen betaalbaar zijn gesteld, geen recht jegens de
vennootschap meer worden ontleend. Geeft of dat recht nog bestaat. `overgegaan`, `uitkeringNaOvergang`: de feiten. -/
@[artikel "2:359c" 9]
def art2_359c_lid9_bewijsRecht (overgegaan uitkeringNaOvergang : Bool) : Bool := !(overgegaan && uitkeringNaOvergang)

/-! ## Overneming door de minderheid (art. 2:359d) -/

/-- Art. 2:359d lid 1: een andere aandeelhouder kan de vordering tot overneming van zijn aandelen instellen tegen de bieder die als aandeelhouder voor eigen
rekening ten minste 95 procent van het kapitaal en de stemrechten heeft, of tegen twee of meer groepsmaatschappijen die dat samen doen, waarvan er een het bod
heeft uitgebracht. `bieder`: de verweerder is de bieder zelf; `groepen`: per verweerder (economische eenheid, organisatorisch verbonden), met art. 2:24b;
`eenVanHenBod`: een van hen heeft het bod uitgebracht. -/
@[artikel "2:359d" 1]
def art2_359d_lid1_verweerder (bieder : Bool) (groepen : List (Bool × Bool)) (eenVanHenBod : Bool) : Bool :=
  bieder || (decide (2 ≤ (groepen.filter fun p => art2_24b_groep p.1 p.2).length) && eenVanHenBod)

/-- Art. 2:359d lid 1: de drempel van 95 procent, zoals in 2:359c lid 1, nu voor de verweerders. -/
@[artikel "2:359d" 1]
def art2_359d_lid1_drempel (kapitaalVerweerders geplaatst stemmenVerweerders stemrechten : Nat) : Bool :=
  art2_359c_lid1_drempel kapitaalVerweerders geplaatst stemmenVerweerders stemrechten

/-- Art. 2:359d lid 2: zijn er verschillende soorten aandelen, dan kan de vordering alleen ten aanzien van de soort worden ingesteld waarvan degene die het bod
heeft uitgebracht, alleen of samen met groepsmaatschappijen, ten minste 95 procent heeft. `soortVoldoet`: die drempel is in die soort gehaald. -/
@[artikel "2:359d" 2]
def art2_359d_lid2_soort (verschillendeSoorten soortVoldoet : Bool) : Bool := !verschillendeSoorten || soortVoldoet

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
houders van de over te nemen aandelen. Anders dan 2:359c lid 8: aan alle houders, zonder dagblad, en de prijs wordt in de mededeling niet genoemd.
`gewijsde`: het bevel staat vast. -/
@[artikel "2:359d" 6]
def art2_359d_lid6_mededeling (gewijsde : Bool) : Bool := gewijsde

/-- Art. 2:359d lid 7: 2:359c lid 6, 7 en 9 zijn van overeenkomstige toepassing, lid 8 niet. Geeft de drie uitkomsten volgens de regels van 2:359c: de
prijsbepaling (lid 6), de kosten van het verweer (lid 7, `verweerGevoerd`) en de bevrijding door consignatie (lid 9, `consigneertAlles`). -/
@[artikel "2:359d" 7]
def art2_359d_lid7_overeenkomstig (bod : Openbaarbod) (verworven bodOmvang : Nat) (deskundigenBevolen verweerGevoerd consigneertAlles : Bool) :
    Prijsbepaling359c × Bool × Bool :=
  (art2_359c_lid6_prijsbepaling bod verworven bodOmvang deskundigenBevolen, art2_359c_lid7_kosten verweerGevoerd,
    art2_359c_lid9_bevrijd consigneertAlles)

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
    art2_359b_lid1_actief true true = true ∧ art2_359b_lid1_actief true false = false ∧ art2_359b_lid1_actief false true = false ∧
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
termijn of met een oproep van tien dagen. Het stemrecht wordt één stem per aandeel.** -/
@[artikel "2:359b" 2]
theorem enquete_359b_lid2 :
    art2_359b_lid2_bevoegd true true 75 100 true 42 = true ∧ art2_359b_lid2_bevoegd true true 74 100 true 42 = false ∧
    art2_359b_lid2_bevoegd true true 745 1000 true 42 = false ∧
    art2_359b_lid2_bevoegd true true 75 100 false 42 = false ∧ art2_359b_lid2_bevoegd false true 75 100 true 42 = false ∧
    art2_359b_lid2_bevoegd true false 75 100 true 42 = false ∧ art2_359b_lid2_bevoegd true true 75 100 true 10 = false ∧
    art2_359b_lid2_bijzonderRechtGeldt true true true = false ∧ art2_359b_lid2_bijzonderRechtGeldt true true false = true ∧
    art2_359b_lid2_bijzonderRechtGeldt true false true = true ∧
    art2_359b_lid2_stemtal true 10 = 1 ∧ art2_359b_lid2_stemtal false 10 = 10 ∧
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

/-- **De melding gaat altijd naar de AFM, en naar de toezichthouder van een andere lidstaat van de Europese Unie alleen als de aandelen daar zijn toegelaten of toelating is aangevraagd.** -/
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
theorem enquete_359b_lid1_a_bedenktijd (b : Bedenktijdbesluit) (statuten mededeling : Bool) (hStatuten : b.gebruikt359b = statuten)
    (hActief : art2_359b_lid1_actief statuten mededeling = true) : b.geldig = false := by
  have hs : statuten = true := by
    simp only [art2_359b_lid1_actief, Bool.and_eq_true] at hActief
    exact hActief.1
  have hg : b.gebruikt359b = true := by rw [hStatuten, hs]
  simp [Bedenktijdbesluit.geldig, hg]

/-- **Een uitkoop na een bod vraagt 95 procent van het kapitaal én van de stemrechten, en bij meer soorten aandelen 95 procent per soort. Alleen de bieder zelf of
twee of meer groepsmaatschappijen kunnen eisen; een groepsmaatschappij zonder organisatorisch verband telt niet mee.** -/
@[artikel "2:359c" 1, artikel "2:359c" 2]
theorem enquete_359c_eiser_drempel :
    art2_359c_lid1_drempel 95 100 95 100 = true ∧ art2_359c_lid1_drempel 94 100 95 100 = false ∧
    art2_359c_lid1_drempel 95 100 94 100 = false ∧ art2_359c_lid1_drempel 945 1000 950 1000 = false ∧
    art2_359c_lid1_drempel 950 1000 945 1000 = false ∧
    art2_359c_lid1_eiser true true [] = true ∧ art2_359c_lid1_eiser true false [(true, true)] = false ∧
    art2_359c_lid1_eiser true false [(true, true), (true, true)] = true ∧
    art2_359c_lid1_eiser true false [(true, true), (true, false)] = false ∧
    art2_359c_lid1_eiser false true [] = false ∧
    art2_359c_lid2_soort true (art2_359c_lid1_drempel 90 100 95 100) = false ∧
    art2_359c_lid2_soort true (art2_359c_lid1_drempel 95 100 95 100) = true ∧
    art2_359c_lid2_soort false (art2_359c_lid1_drempel 90 100 95 100) = true := by
  decide

/-- **Binnen drie maanden na de dag van afloop, en niet op die dag zelf: 30 juni is de laatste dag, 1 juli niet.** -/
@[artikel "2:359c" 3]
theorem enquete_359c_lid3_termijn :
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359c_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 3, 31⟩) = false := by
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

/-- **De rente loopt vanaf de dag die de rechter bepaalt, en een uitkering die in die tijd betaalbaar wordt gesteld, gaat van de prijs af.** Dezelfde getallen als
2:92a lid 5, want het is dezelfde regel. -/
@[artikel "2:359c" 6]
theorem enquete_359c_lid6_rente :
    art2_359c_lid6_rente (fun _ => 600) 10000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) none = 10600 ∧
    art2_359c_lid6_rente (fun _ => 600) 10000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) (some (Datum.nr ⟨2025, 1, 1⟩, 1000)) = 9540 := by
  decide +kernel

/-- **Kosten alleen voor een verweerder die verweer voerde. Dagblad alleen als niet van allen het adres bekend is. Consignatie bevrijdt, en pand of
vruchtgebruik gaat over op de uitkering.** -/
@[artikel "2:359c" 7, artikel "2:359c" 8, artikel "2:359c" 9]
theorem enquete_359c_veroordeling_kennisgeving_consignatie :
    art2_359c_lid7_kosten false = false ∧ art2_359c_lid7_kosten true = true ∧
    art2_359c_lid8_kennisgeving true true = (true, false) ∧ art2_359c_lid8_kennisgeving true false = (true, true) ∧
    art2_359c_lid8_kennisgeving false false = (false, false) ∧
    art2_359c_lid9_beslag true true = true ∧ art2_359c_lid9_beslag false true = false ∧ art2_359c_lid9_beslag true false = false ∧
    art2_359c_lid9_bevrijd true = true ∧ art2_359c_lid9_bevrijd false = false ∧
    art2_359c_lid9_overgang true true = (true, true) ∧ art2_359c_lid9_overgang true false = (true, false) ∧
    art2_359c_lid9_bewijsRecht true true = false ∧ art2_359c_lid9_bewijsRecht true false = true ∧
    art2_359c_lid9_bewijsRecht false true = true := by
  decide

/-- **De minderheid vordert van de bieder zelf, of van twee of meer groepsmaatschappijen waarvan één het bod deed. Een groepsmaatschappij alleen niet.** -/
@[artikel "2:359d" 1, artikel "2:359d" 2]
theorem enquete_359d_verweerder :
    art2_359d_lid1_verweerder true [] false = true ∧ art2_359d_lid1_verweerder false [(true, true)] true = false ∧
    art2_359d_lid1_verweerder false [(true, true), (true, true)] true = true ∧
    art2_359d_lid1_verweerder false [(true, true), (true, true)] false = false ∧
    art2_359d_lid1_drempel 95 100 95 100 = true ∧ art2_359d_lid1_drempel 94 100 95 100 = false ∧
    art2_359d_lid2_soort true false = false ∧ art2_359d_lid2_soort false false = true := by
  decide

/-- **Binnen drie maanden na afloop, zoals bij 2:359c. De ondernemingskamer oordeelt eerst, en verstek vraagt een ambtshalve onderzoek.** -/
@[artikel "2:359d" 3, artikel "2:359d" 4, artikel "2:359d" 5]
theorem enquete_359d_termijn_rechter_verstek :
    art2_359d_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    art2_359d_lid3_tijdig (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_359d_lid4_rechter 1 = some .hogeRaad ∧ art2_359d_lid4_rechter 2 = none ∧
    art2_359d_lid5_ambtshalve true false = false := by
  decide +kernel

/-- **De mededeling van de overneming is aan alle houders, en de prijsregel van 2:359c lid 6 geldt ook hier: bij 5:74 zonder 90 procent is de prijs aan de rechter.**
Lid 8 van 2:359c (dagblad) geldt niet. -/
@[artikel "2:359d" 6, artikel "2:359d" 7]
theorem enquete_359d_mededeling_prijs :
    art2_359d_lid6_mededeling true = true ∧ art2_359d_lid6_mededeling false = false ∧
    (art2_359d_lid7_overeenkomstig .artikel574 89 100 false false false).1 = .rechter ∧
    (art2_359d_lid7_overeenkomstig .artikel570 1 100 false false false).1 = .tegenprestatie ∧
    art2_359d_lid7_overeenkomstig .artikel570 1 100 false false true = (.tegenprestatie, false, true) ∧
    art2_359d_lid7_overeenkomstig .artikel570 1 100 false true false = (.tegenprestatie, true, false) := by
  decide

end Wetgeving.BurgerlijkWetboek
