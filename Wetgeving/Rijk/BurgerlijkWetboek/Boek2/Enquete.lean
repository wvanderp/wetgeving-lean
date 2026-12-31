import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Geschillenregeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtsvormen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling

/-!
# Burgerlijk Wetboek Boek 2, titel 8 afdeling 2: het recht van enquête (art. 2:344–2:359)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Geen artikel van deze afdeling is vervallen. Oordelen van de ondernemingskamer (OK) zijn invoer: de regel zegt wat volgt als zij er een heeft gegeven.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:346 lid 1 onder b ("rechthebbenden zijn op een bedrag van aandelen ... tot een nominale waarde van € 225 000"): "tot" hoort bij "een bedrag" en
  betekent "ten bedrage van". Het is dus een ondergrens, naast het tiende deel. Dat volgt uit de hele zin: "of zoveel minder als de statuten bepalen"
  maakt de drempel lager, en als plafond zou de voorwaarde iedere houder van één aandeel bevoegd maken, zodat het tiende deel niets meer deed.
- Art. 2:346 lid 1 onder d: "in afwijking van de onderdelen b en c" betekent dat op de beurs (`Notering.ruim`) alleen de honderdste of de
  slotkoers van € 20 miljoen telt, ook bij een kapitaal tot € 22,5 miljoen. Voor een niet-genoteerde nv of bv telt de slotkoers niet.
- "Zoveel minder als de statuten bepalen": de statutaire drempel is een aantal leden (onderdeel a) of een nominaal bedrag (b tot en met d). Drukken de
  statuten haar uit in stemmen of koerswaarde, dan moet zij eerst worden omgerekend.
- Art. 2:349 lid 1, derde zin (wie wordt op de hoogte gesteld): de twee keer "onderscheidenlijk" lezen wij als twee rijen. De raad van commissarissen hoort
  het voornemen, het bestuur en de ondernemingsraad horen het indienen. Wie zelf indient, hoeft zichzelf niet in te lichten. Andere lezing: het
  orgaan dat niet indient hoort het voornemen, en de ondernemingsraad het indienen.
- Art. 2:349a lid 2: een onmiddellijke voorziening geldt "voor ten hoogste de duur van het geding", en ontbinding kan dat niet; van de rij van art. 2:356
  vallen ook het vernietigen van een besluit en ontslag af, want die zijn definitief. Lid 2 verwijst zelf niet naar die rij: ook een voorziening
  die daar niet staat, is niet uitgesloten.
- Art. 2:349a lid 1 zegt "aanvang van de behandeling", art. 2:336a lid 4 "aanvang van de mondelinge behandeling". Dat lezen wij als hetzelfde moment.
- Art. 2:138 lid 7 en 2:248 lid 7 noemen alleen de aanstelling van art. 2:356 onder c. Een aanstelling als onmiddellijke voorziening (art. 2:349a lid 2) telt
  hier net zo, zoals art. 2:132a lid 2 en 2:142a lid 2 met zoveel woorden zeggen. Andere lezing: wie zo is aangesteld, kan wel worden aangesproken.
- Art. 2:351 lid 2, tweede zin: de inlichtingenplicht bij de nauw verbonden rechtspersoon geldt pas als de OK de onderzoekers voor die rechtspersoon heeft
  gemachtigd, want de zin sluit bij de eerste aan. Andere lezing: de plicht geldt ook zonder machtiging.
- Art. 2:351 lid 4, derde zin: het verbod geldt voor het hele concept en voor delen ervan. "Die hem ... zijn voorgelegd" zegt hoe men eraan komt; wie
  er op een andere manier aan komt, valt naar deze lezing ook onder "een ieder".
- Art. 2:354: "dan wel" geeft twee gronden met elk een eigen voorwaarde. Doen beide zich voor, dan kan op beide groepen worden verhaald. Andere lezing: de
  OK moet kiezen.
- Art. 2:355 lid 2 ("binnen twee maanden na nederlegging"): de termijn begint op de dag na de nederlegging, en verschuift volgens art. 1 lid 1 van de
  Algemene termijnenwet als de laatste dag een zaterdag, zondag of feestdag is. Een verzoek op de dag van nederlegging zelf is niet te vroeg. Bestaat de
  dag niet in de tweede maand, dan eindigt de termijn op de laatste dag van die maand (`Kalender.plusMaanden`).

Zonder regel, want de zin geeft de rechter ruimte of tempo zonder uitkomst om mee te rekenen: de meeste spoed en het ambtshalve horen van getuigen en
deskundigen (2:349a lid 1), de redelijke termijn (2:349a lid 3), de raadsheer-commissaris die ook anderen kan horen (2:350 lid 4, zesde zin) het zo
nodig regelen van gevolgen (2:357 lid 2) en de opdracht aan de openbare macht om bijstand te verlenen (2:352 lid 2). De omvang van het onderzoek (geheel, een
gedeelte of een tijdvak, 2:345 lid 1) is vrij; alleen het tijdvak heeft gevolgen (`inOnderzochtTijdvak`). Het handelsregister zelf (2:358 lid 2) is niet gemodelleerd, en verordening (EU) 1024/2013 over het toezicht
van de ECB (2:348) staat niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gedeeld -/

/-- De toezichthouder die volgens art. 2:348 een afschrift van het verzoekschrift krijgt. -/
inductive EnqueteToezichthouder where
  | dnb
  | afm
  | ecb
  deriving DecidableEq, Repr

/-- De voorzieningen van art. 2:356, onderdelen a tot en met f. -/
@[artikel "2:356"]
inductive Enquetevoorziening where
  /-- a: schorsing van een besluit van de bestuurders, de commissarissen, de algemene vergadering of een ander orgaan. -/
  | besluitSchorsen
  /-- a: vernietiging van zo'n besluit. -/
  | besluitVernietigen
  /-- b: schorsing van een of meer bestuurders of commissarissen. -/
  | functionarisSchorsen
  /-- b: ontslag van een of meer bestuurders of commissarissen. -/
  | ontslag
  /-- c: tijdelijke aanstelling van een of meer bestuurders of commissarissen. -/
  | tijdelijkeAanstelling
  /-- d: tijdelijke afwijking van de door de ondernemingskamer aangegeven bepalingen van de statuten. -/
  | tijdelijkeAfwijkingStatuten
  /-- e: tijdelijke overdracht van aandelen ten titel van beheer. -/
  | tijdelijkeOverdrachtBeheer
  /-- f: ontbinding van de rechtspersoon. -/
  | ontbinding
  deriving DecidableEq, Repr

/-- Art. 2:358 lid 1: de voorzieningen onder a tot en met e kan de ondernemingskamer voorlopig ten uitvoer laten leggen; onder f niet. -/
@[artikel "2:358" 1]
def Enquetevoorziening.voorlopigUitvoerbaar : Enquetevoorziening → Bool
  | .ontbinding => false
  | _ => true

/-- Art. 2:349a lid 2 (lezing, zie de kop): een onmiddellijke voorziening geldt "voor ten hoogste de duur van het geding". Dat kan niet met wat definitief is:
vernietiging van een besluit, ontslag en ontbinding. -/
@[artikel "2:349a" 2]
def Enquetevoorziening.onmiddellijkMogelijk : Enquetevoorziening → Bool
  | .besluitVernietigen | .ontslag | .ontbinding => false
  | _ => true

/-- Art. 2:349a lid 2 en 2:356 onder c: een tijdelijke aanstelling door de ondernemingskamer. Het is de enige voorziening die een bestuurder of
commissaris "door de ondernemingskamer aangesteld" maakt. -/
@[artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.doorOKAangesteld (v : Enquetevoorziening) : Bool := v == .tijdelijkeAanstelling

/-- De flag `tijdelijkDoorOndernemingskamer` van een toezichtfunctie (art. 2:132a en 2:142a, in NvBestuur) krijgt haar waarde uit de voorziening.
Een tijdelijke aanstelling telt niet als benoeming. Een andere voorziening verandert niets aan wat al gold. -/
@[artikel "2:132a" 2, artikel "2:142a" 2, artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.toezichtfunctie (v : Enquetevoorziening) (f : Toezichtfunctie) : Toezichtfunctie :=
  { f with tijdelijkDoorOndernemingskamer := f.tijdelijkDoorOndernemingskamer || v.doorOKAangesteld }

/-- De flag van art. 2:142b lid 4 (NvToezicht): een tijdelijke aanstelling door de ondernemingskamer is geen benoeming. -/
@[artikel "2:142b" 4, artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.quotum (v : Enquetevoorziening) (q : Quotumbenoeming) : Quotumbenoeming :=
  { q with tijdelijkDoorOndernemingskamer := q.tijdelijkDoorOndernemingskamer || v.doorOKAangesteld }

/-- Iemand die de curator aanspreekt (art. 2:138 lid 7 en 2:248 lid 7, in NvBestuur). Een bestuurder die de ondernemingskamer aanstelt (art. 2:356
onder c) is, net als een bewindvoerder van de rechter, niet mee aansprakelijk. -/
@[artikel "2:138" 7, artikel "2:248" 7, artikel "2:356"]
def Enquetevoorziening.aangesprokene (v : Enquetevoorziening) (a : Aangesprokene) : Aangesprokene :=
  { a with doorRechterAangesteld := a.doorRechterAangesteld || v.doorOKAangesteld }

/-! ## Wie (art. 2:344) -/

/-- Art. 2:344 a en b: deze afdeling geldt voor de coöperatie, de onderlinge waarborgmaatschappij, de nv en de bv, en voor de stichting en de
vereniging met volledige rechtsbevoegdheid die een onderneming in stand houden waarvoor de wet een ondernemingsraad verplicht.
`orVerplicht`: die verplichting geldt. `volledigeRechtsbevoegdheid`: de vereniging heeft volledige rechtsbevoegdheid. -/
@[artikel "2:344"]
def art2_344_van (r : Rechtsvorm) (orVerplicht volledigeRechtsbevoegdheid : Bool) : Bool :=
  match r with
  | .cooperatie | .onderlingeWaarborgmaatschappij | .naamlozeVennootschap | .beslotenVennootschap => true
  | .stichting => orVerplicht
  | .vereniging => orVerplicht && volledigeRechtsbevoegdheid
  | .personenvennootschap | .natuurlijkPersoon => false

/-- Art. 2:344 onder b: een onderneming moet ingevolge de wet een ondernemingsraad hebben. Dat is de WOR-regel `Onderneming.wettelijkVerplicht` (art. 2 lid 1 en art. 5 WOR), die hier met de onderneming rekent. -/
@[artikel "2:344"]
def art2_344_orVerplicht (o : Wetgeving.WetOpDeOndernemingsraden.Onderneming) (d : Dag) : Bool := o.wettelijkVerplicht d

/-- **Een stichting met vijftig personen en zonder ontheffing valt onder deze afdeling, omdat de WOR er een ondernemingsraad verplicht.** -/
@[artikel "2:344"]
theorem art2_344_wor (o : Wetgeving.WetOpDeOndernemingsraden.Onderneming) (d : Dag) (hp : 50 ≤ o.personen) (hn : o.ontheffing.vrijOp d = false) :
    art2_344_van .stichting (art2_344_orVerplicht o d) true = true := by
  simp [art2_344_orVerplicht, Wetgeving.WetOpDeOndernemingsraden.Onderneming.wettelijkVerplicht, art2_344_van, Wetgeving.WetOpDeOndernemingsraden.grensOndernemingsraad, hp, hn]

/-- **Een coöperatie, onderlinge waarborgmaatschappij, nv of bv valt er altijd onder; een stichting of vereniging alleen als zij een onderneming in stand
houdt waarvoor een ondernemingsraad verplicht is, de vereniging bovendien alleen met volledige rechtsbevoegdheid.** -/
theorem art2_344_kringen : art2_344_van .cooperatie false false = true ∧ art2_344_van .naamlozeVennootschap false false = true ∧
    art2_344_van .beslotenVennootschap false false = true ∧ art2_344_van .onderlingeWaarborgmaatschappij false false = true ∧
    art2_344_van .stichting false true = false ∧ art2_344_van .stichting true true = true ∧
    art2_344_van .vereniging true false = false ∧ art2_344_van .vereniging true true = true ∧
    art2_344_van .natuurlijkPersoon true true = false := by decide

/-! ## Het onderzoek (art. 2:345) -/

/-- Van wie het beleid en de gang van zaken worden onderzocht (art. 2:345 lid 1). -/
inductive Onderzoeksobject where
  | rechtspersoon
  /-- Een commanditaire vennootschap of vennootschap onder firma. `volledigAansprakelijk`: de rechtspersoon is daarvan volledig aansprakelijke vennoot. -/
  | cvOfVof (volledigAansprakelijk : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:345 lid 1, tweede zin: het beleid van de rechtspersoon omvat ook dat van een cv of vof "waarvan de rechtspersoon volledig aansprakelijke
vennoot is". -/
@[artikel "2:345" 1]
def Onderzoeksobject.valtEronder : Onderzoeksobject → Bool
  | .rechtspersoon => true
  | .cvOfVof volledigAansprakelijk => volledigAansprakelijk
  | .ander => false

/-- Art. 2:345 lid 1 en 2:351 lid 1, vierde zin: iemand had zijn functie in het tijdvak waarover het onderzoek zich uitstrekt. `tijdvak`: de eerste en laatste
dag ervan; `none`: het onderzoek is niet tot een tijdvak beperkt. `begin` en `eind`: de eerste en laatste dag in die functie. -/
@[artikel "2:345" 1, artikel "2:351" 1]
def inOnderzochtTijdvak (tijdvak : Option (Dag × Dag)) (begin eind : Dag) : Bool :=
  tijdvak.all fun t => decide (begin ≤ t.2) && decide (t.1 ≤ eind)

/-- Art. 2:345 lid 2, tweede zin: de advocaat-generaal kan ter voorbereiding van een verzoek een of meer deskundigen belasten met het inwinnen van
inlichtingen over het beleid en de gang van zaken. -/
@[artikel "2:345" 2]
def art2_345_lid2_voorbereiding (ag voorbereiding : Bool) : Bool := ag && voorbereiding

/-- Art. 2:345 lid 2, derde zin: de rechtspersoon moet die deskundigen de gevraagde inlichtingen geven, en desgevraagd ook inzage in zijn boeken en
bescheiden. `belast`: de advocaat-generaal heeft hen belast. Uitkomst: de plicht is nagekomen, of zij geldt niet. -/
@[artikel "2:345" 2]
def art2_345_lid2_inlichtingen (belast inlichtingenGevraagd inlichtingenGegeven inzageGevraagd inzageGegeven : Bool) : Bool :=
  !belast || ((!inlichtingenGevraagd || inlichtingenGegeven) && (!inzageGevraagd || inzageGegeven))

/-! ## Wie mag verzoeken (art. 2:345 lid 2, 2:346 en 2:347) -/

/-- De leden van een vereniging, coöperatie of onderlinge waarborgmaatschappij en wat zij samen vertegenwoordigen (art. 2:346 lid 1 onder a). -/
structure Ledenbelang where
  ledental : Nat
  verzoekers : Nat
  stemmenTotaal : Nat
  stemmenVerzoekers : Nat
  deriving DecidableEq, Repr

/-- Het geplaatste kapitaal van een nv of bv, en wat de verzoekers samen hebben (art. 2:346 lid 1 onder b tot en met d). Bedragen in euro:
`nominaal` is het nominale bedrag van de aandelen of certificaten van de verzoekers; `slotwaarde` hun waarde volgens de slotkoers op de laatste
handelsdag voor de indiening. Aandelen waarvoor volgens de wet geen stem kan worden uitgebracht, tellen in geen
van beide mee; statutair stemloze bv-aandelen wel (art. 2:24d: lid 2 noemt art. 2:346). -/
structure Enquetebelang where
  geplaatst : Nat
  nominaal : Nat
  slotwaarde : Nat
  deriving DecidableEq, Repr

/-- De grens van art. 2:346 lid 1 onder b en c: € 22,5 miljoen geplaatst kapitaal. -/
@[artikel "2:346" 1]
def enqueteKapitaalGrens : Nat := 22500000

/-- Art. 2:346 lid 1 onder a: ten minste 300 leden, of zoveel leden als een tiende van het ledental, of zoveel als samen een tiende van de stemmen
kunnen uitbrengen, "of zoveel minder als de statuten bepalen". `statutair`: het aantal leden dat volgens de statuten genoeg is. -/
@[artikel "2:346" 1]
def art2_346_lid1_a (l : Ledenbelang) (statutair : Option Nat) : Bool :=
  decide (300 ≤ l.verzoekers) || decide (l.ledental ≤ 10 * l.verzoekers) || decide (l.stemmenTotaal ≤ 10 * l.stemmenVerzoekers) ||
    statutair.any (· ≤ l.verzoekers)

/-- Art. 2:346 lid 1 onder b: een nv of bv met een geplaatst kapitaal van maximaal € 22,5 miljoen: een tiende van het kapitaal, of aandelen met
een nominale waarde van € 225 000 (zie de kop), of zoveel minder als de statuten bepalen. `statutair`: het nominale bedrag dat volgens de statuten
genoeg is. -/
@[artikel "2:346" 1]
def art2_346_lid1_b (e : Enquetebelang) (statutair : Option Nat) : Bool :=
  decide (e.geplaatst ≤ enqueteKapitaalGrens) &&
    (decide (e.geplaatst ≤ 10 * e.nominaal) || decide (225000 ≤ e.nominaal) || statutair.any (· ≤ e.nominaal))

/-- Art. 2:346 lid 1 onder c: een nv of bv met meer dan € 22,5 miljoen geplaatst kapitaal: een honderdste van het kapitaal, of zoveel minder als de
statuten bepalen. -/
@[artikel "2:346" 1]
def art2_346_lid1_c (e : Enquetebelang) (statutair : Option Nat) : Bool :=
  decide (enqueteKapitaalGrens < e.geplaatst) && (decide (e.geplaatst ≤ 100 * e.nominaal) || statutair.any (· ≤ e.nominaal))

/-- Art. 2:346 lid 1 onder d: voor een nv of bv waarvan de aandelen of certificaten zijn toegelaten tot een gereglementeerde markt, een multilaterale
handelsfaciliteit of een vergelijkbaar systeem uit een staat die geen lidstaat is, in plaats van b en c: een honderdste van het kapitaal, of een waarde
van € 20 miljoen volgens de slotkoers, of zoveel minder als de statuten bepalen. -/
@[artikel "2:346" 1]
def art2_346_lid1_d (e : Enquetebelang) (statutair : Option Nat) : Bool :=
  decide (e.geplaatst ≤ 100 * e.nominaal) || decide (20000000 ≤ e.slotwaarde) || statutair.any (· ≤ e.nominaal)

/-- Wie het verzoek om een onderzoek indient, en op welke grond. -/
inductive Enqueteverzoeker where
  /-- 2:346 lid 1 onder a: de leden van een vereniging, coöperatie of onderlinge waarborgmaatschappij. -/
  | leden (l : Ledenbelang) (statutair : Option Nat)
  /-- 2:346 lid 1 onder b tot en met d: de houders van aandelen of certificaten van een nv of bv. -/
  | aandeelhouders (notering : Notering) (e : Enquetebelang) (statutair : Option Nat)
  /-- 2:346 lid 1 onder e: de rechtspersoon zelf, door zijn bestuur. -/
  | rechtspersoon
  /-- 2:346 lid 1 onder f: wie de bevoegdheid heeft bij de statuten of bij overeenkomst met de rechtspersoon. -/
  | toegekend
  /-- 2:346 lid 2, namens de rechtspersoon: de raad van commissarissen, of een toezichthoudend orgaan dat bij of krachtens de statuten is ingesteld. -/
  | toezichthouders
  /-- 2:346 lid 2, namens de rechtspersoon: de niet uitvoerende bestuurders. `taakverdeling`: art. 2:129a of 2:239a is toegepast. -/
  | nietUitvoerendeBestuurders (taakverdeling : Bool)
  /-- 2:346 lid 3: de curator. `failliet`: de rechtspersoon is failliet. -/
  | curator (failliet : Bool)
  /-- 2:347: een vereniging van werknemers. `ledenInOnderneming`: zij telt in de onderneming werkzame personen onder haar leden; `jaren`: hoe lang zij
  volledige rechtsbevoegdheid heeft; `statutairDoel`: zij behartigt volgens haar statuten de belangen van haar leden als werknemers; `werkzaam`: zij is
  als zodanig in de bedrijfstak of onderneming werkzaam. -/
  | werknemersvereniging (ledenInOnderneming : Bool) (jaren : Nat) (statutairDoel werkzaam : Bool)
  /-- 2:345 lid 2: de advocaat-generaal bij het ressortsparket. `openbaarBelang`: hij doet het om redenen van openbaar belang. -/
  | advocaatGeneraal (openbaarBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:347: een vereniging van werknemers is bevoegd met leden in de onderneming, ten minste twee jaar volledige rechtsbevoegdheid, en "mits" zij
volgens haar statuten haar leden als werknemers behartigt en als zodanig werkzaam is. -/
@[artikel "2:347"]
def art2_347_bevoegd (ledenInOnderneming : Bool) (jaren : Nat) (statutairDoel werkzaam : Bool) : Bool :=
  ledenInOnderneming && decide (2 ≤ jaren) && statutairDoel && werkzaam

/-- Art. 2:346 en 2:347: bevoegd om een verzoek als bedoeld in art. 2:345 lid 1 in te dienen bij een rechtspersoon met rechtsvorm `r`. Onderdeel a geldt
voor de vereniging, de coöperatie en de onderlinge waarborgmaatschappij, onderdelen b tot en met d voor de nv en de bv, net als de taakverdeling van
art. 2:129a en 2:239a. De advocaat-generaal ontleent
zijn verzoek aan art. 2:345 lid 2, niet aan deze artikelen. -/
@[artikel "2:346" 1, artikel "2:346" 2, artikel "2:346" 3, artikel "2:347"]
def Enqueteverzoeker.bevoegd (r : Rechtsvorm) : Enqueteverzoeker → Bool
  | .leden l statutair =>
    (r == .vereniging || r == .cooperatie || r == .onderlingeWaarborgmaatschappij) && art2_346_lid1_a l statutair
  | .aandeelhouders n e statutair => (r == .naamlozeVennootschap || r == .beslotenVennootschap) &&
    if n.ruim then art2_346_lid1_d e statutair else art2_346_lid1_b e statutair || art2_346_lid1_c e statutair
  | .rechtspersoon | .toegekend | .toezichthouders => true
  | .nietUitvoerendeBestuurders taakverdeling => (r == .naamlozeVennootschap || r == .beslotenVennootschap) && taakverdeling
  | .curator failliet => failliet
  | .werknemersvereniging ledenInOnderneming jaren statutairDoel werkzaam => art2_347_bevoegd ledenInOnderneming jaren statutairDoel werkzaam
  | .advocaatGeneraal _ => false

/-- Art. 2:345: wie een verzoek kan doen: wie bevoegd is volgens art. 2:346 en 2:347 (lid 1), en de advocaat-generaal om redenen van openbaar belang
(lid 2, eerste zin). -/
@[artikel "2:345" 1, artikel "2:345" 2]
def Enqueteverzoeker.magVerzoeken (r : Rechtsvorm) : Enqueteverzoeker → Bool
  | .advocaatGeneraal openbaarBelang => openbaarBelang
  | v => v.bevoegd r

/-- Of het verzoek is "gedaan door de rechtspersoon" (art. 2:349 lid 1, tweede zin), ook als een orgaan het namens hem doet (art. 2:346 lid 2). -/
@[artikel "2:346" 2, artikel "2:349" 1]
def Enqueteverzoeker.isRechtspersoon : Enqueteverzoeker → Bool
  | .rechtspersoon | .toezichthouders | .nietUitvoerendeBestuurders _ => true
  | _ => false

/-! ## Toezichthouders (art. 2:348) -/

/-- Een toezichthouder op de rechtspersoon. -/
structure Enquetetoezicht where
  instelling : EnqueteToezichthouder
  /-- Het toezicht bestaat "wegens het bedrijf dat hij uitoefent". -/
  wegensBedrijf : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:348: de griffier stuurt een afschrift van het verzoekschrift ook aan De Nederlandsche Bank, de Autoriteit Financiële Markten of de Europese
Centrale Bank, als de rechtspersoon wegens zijn bedrijf onder haar toezicht staat. Dat kan er meer dan één zijn. -/
@[artikel "2:348"]
def art2_348_afschrift (toezicht : List Enquetetoezicht) : List EnqueteToezichthouder :=
  (toezicht.filter (·.wegensBedrijf)).map (·.instelling)

/-! ## Ontvankelijkheid (art. 2:349) -/

/-- Wat er voor het verzoek is gebeurd (art. 2:349). -/
structure Enquetevoorfase where
  /-- De bezwaren zijn tevoren schriftelijk kenbaar gemaakt aan het bestuur. -/
  bezwaarAanBestuur : Bool := false
  /-- En aan de raad van commissarissen, of een toezichthoudend orgaan volgens de statuten (lid 1, vierde zin). `none`: zo'n orgaan is er niet. -/
  bezwaarAanRaad : Option Bool := none
  /-- Sindsdien is er zoveel tijd verlopen dat de rechtspersoon redelijkerwijs de bezwaren kon onderzoeken en maatregelen kon nemen (open norm). -/
  tijdGehad : Bool := false
  /-- De ondernemingsraad van een onderneming die de rechtspersoon zelfstandig of als volledig aansprakelijke vennoot in stand houdt, kon tevoren
  schriftelijk van zijn gevoelen doen blijken. `none`: er is zo'n raad niet. -/
  ondernemingsraad : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:349 lid 1: de verzoekers en de advocaat-generaal zijn niet ontvankelijk als niet blijkt dat zij hun bezwaren tevoren schriftelijk aan het
bestuur en de raad van commissarissen kenbaar hebben gemaakt en de rechtspersoon daarna genoeg tijd had. Dat geldt niet voor een verzoek van de
rechtspersoon (tweede zin), en niet voor de curator (art. 2:346 lid 3). -/
@[artikel "2:349" 1, artikel "2:346" 3]
def art2_349_lid1_ontvankelijk (v : Enqueteverzoeker) (f : Enquetevoorfase) : Bool :=
  v.isRechtspersoon || v matches .curator _ || (f.bezwaarAanBestuur && f.bezwaarAanRaad.getD true && f.tijdGehad)

/-- Art. 2:349 lid 2, eerste zin: een vereniging van werknemers is "voorts" niet ontvankelijk als zij de ondernemingsraad niet tevoren de gelegenheid gaf
schriftelijk zijn gevoelen te geven. Is er geen ondernemingsraad, dan geldt die eis niet. -/
@[artikel "2:349" 2]
def art2_349_lid2_ontvankelijk (v : Enqueteverzoeker) (f : Enquetevoorfase) : Bool :=
  !(v matches .werknemersvereniging ..) || f.ondernemingsraad.getD true

/-- Art. 2:349 lid 2, tweede zin: de advocaat-generaal deelt bij zijn verzoek mee of hij de ondernemingsraad de gelegenheid gaf. Dat hij het deed,
is geen eis. `meegedeeld`: wat hij erover meldt; `none`: niets. -/
@[artikel "2:349" 2]
def art2_349_lid2_agMeldt (v : Enqueteverzoeker) (meegedeeld : Option Bool) : Bool := !(v matches .advocaatGeneraal _) || meegedeeld.isSome

/-- Wie bij een verzoek van de rechtspersoon wordt ingelicht (art. 2:349 lid 1, derde zin), en waarover. -/
inductive EnqueteKennisgeving where
  /-- De raad van commissarissen (of het toezichthoudend orgaan), van het voornemen om het verzoek in te dienen. -/
  | raadVanVoornemen
  /-- Het bestuur, van het indienen. -/
  | bestuurVanIndienen
  /-- De ondernemingsraad, van het indienen. -/
  | ondernemingsraadVanIndienen
  deriving DecidableEq, Repr

/-- Art. 2:349 lid 1, derde zin: doet de rechtspersoon het verzoek, dan worden zo spoedig mogelijk ingelicht "de raad van commissarissen onderscheidenlijk
het bestuur en de ondernemingsraad" over "het voornemen ... onderscheidenlijk het indienen". Wie zelf indient, valt weg (lezing, zie de kop).
`raad` en `ondernemingsraad`: die zijn er. -/
@[artikel "2:349" 1]
def art2_349_lid1_kennisgeving (v : Enqueteverzoeker) (raad ondernemingsraad : Bool) : List EnqueteKennisgeving :=
  let or := if ondernemingsraad then [EnqueteKennisgeving.ondernemingsraadVanIndienen] else []
  match v with
  | .rechtspersoon => (if raad then [.raadVanVoornemen] else []) ++ or
  | .toezichthouders | .nietUitvoerendeBestuurders _ => .bestuurVanIndienen :: or
  | _ => []

/-- Art. 2:345 lid 1: de ondernemingskamer kan op schriftelijk verzoek een of meer personen benoemen tot het instellen van een onderzoek, als deze
afdeling op de rechtspersoon van toepassing is (`art2_344_van`, met `orVerplicht` en `volledigeRechtsbevoegdheid`), de verzoeker het mag vragen, het verzoek ontvankelijk is (art. 2:349) en
het onderzoek over de rechtspersoon gaat. -/
@[artikel "2:345" 1, artikel "2:345" 2]
def art2_345_lid1_kanBenoemen (r : Rechtsvorm) (orVerplicht volledigeRechtsbevoegdheid schriftelijk : Bool) (v : Enqueteverzoeker) (f : Enquetevoorfase)
    (o : Onderzoeksobject) : Bool :=
  art2_344_van r orVerplicht volledigeRechtsbevoegdheid && schriftelijk && v.magVerzoeken r && art2_349_lid1_ontvankelijk v f && art2_349_lid2_ontvankelijk v f && o.valtEronder

/-! ## De behandeling (art. 2:349a, 2:350) -/

/-- Hoe de verzoekers en de rechtspersoon voor de ondernemingskamer verschijnen (art. 2:349a lid 1, derde zin). -/
inductive EnqueteVerschijning where
  /-- Bij advocaat. -/
  | advocaat
  /-- Bijgestaan door hun advocaten. -/
  | bijgestaan
  /-- Zonder advocaat. -/
  | zonderAdvocaat
  deriving DecidableEq, Repr

/-- Art. 2:349a lid 1, derde zin: de verzoekers en de rechtspersoon verschijnen hetzij bij advocaat, hetzij bijgestaan door hun advocaten. -/
@[artikel "2:349a" 1]
def art2_349a_lid1_verschijning (v : EnqueteVerschijning) : Bool := v != .zonderAdvocaat

-- Art. 2:349a lid 1, tweede zin, is dezelfde regel als art. 2:336a lid 4 (Geschillenregeling.lean). Art. 2:114b lid 4 (de bedenktijd) past lid 1 toe
-- zonder de eerste zin, art. 2:355 lid 3 het hele artikel.
attribute [artikel "2:349a" 1, artikel "2:114b" 4, artikel "2:355" 3] art2_336a_lid4_verweerschrift
attribute [artikel "2:114b" 4, artikel "2:355" 3] art2_349a_lid1_verschijning

/-- Art. 2:349a lid 3, eerste zin: is er nog geen onderzoek gelast, dan komt er alleen een onmiddellijke voorziening als er naar het voorlopig oordeel van
de ondernemingskamer gegronde redenen zijn om aan een juist beleid of juiste gang van zaken te twijfelen. -/
@[artikel "2:349a" 3]
def art2_349a_lid3_voorlopig (onderzoekGelast gegrondeTwijfel : Bool) : Bool := onderzoekGelast || gegrondeTwijfel

/-- Waarom een onmiddellijke voorziening nodig is (art. 2:349a lid 2). -/
structure Voorzieningsgrond where
  /-- "in verband met de toestand van de rechtspersoon". -/
  toestand : Bool := false
  /-- "in het belang van het onderzoek". -/
  onderzoek : Bool := false
  /-- Zij is ook vereist "gelet op de belangen van de rechtspersoon en degenen die krachtens de wet en de statuten bij zijn organisatie zijn betrokken". -/
  belangenVragenHet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:349a lid 2 en 3: in elke stand van het geding kan de ondernemingskamer op verzoek van de indieners een onmiddellijke voorziening treffen, als die
gelet op de belangen van de rechtspersoon en de betrokkenen vereist is wegens de toestand van de rechtspersoon of in het belang van het onderzoek. -/
@[artikel "2:349a" 2, artikel "2:349a" 3]
def art2_349a_lid2_kan (opVerzoekIndieners : Bool) (g : Voorzieningsgrond) (onderzoekGelast gegrondeTwijfel : Bool) (v : Enquetevoorziening) : Bool :=
  opVerzoekIndieners && g.belangenVragenHet && (g.toestand || g.onderzoek) && art2_349a_lid3_voorlopig onderzoekGelast gegrondeTwijfel &&
    v.onmiddellijkMogelijk

/-- Art. 2:349a lid 2: de voorziening geldt "voor ten hoogste de duur van het geding". `tot`: de dag die de ondernemingskamer eventueel bepaalde;
`eindeGeding`: de dag waarop het geding eindigde. -/
@[artikel "2:349a" 2]
def art2_349a_lid2_geldt (getroffenOp : Dag) (tot eindeGeding : Option Dag) (op : Dag) : Bool :=
  decide (getroffenOp ≤ op) && tot.all (op < ·) && eindeGeding.all (op < ·)

/-- Art. 2:350 lid 1: de ondernemingskamer wijst het verzoek slechts toe als blijkt van gegronde redenen om aan een juist beleid of juiste gang van zaken
te twijfelen (`gegrond`). `kanBenoemen`: aan art. 2:345 is voldaan (`art2_345_lid1_kanBenoemen`). -/
@[artikel "2:350" 1]
def art2_350_lid1_toewijzen (kanBenoemen gegrond : Bool) : Bool := kanBenoemen && gegrond

/-- Art. 2:350 lid 2, eerste zin: wijst de ondernemingskamer het verzoek af en beslist zij daarbij dat het niet op redelijke grond is gedaan, dan kan de
rechtspersoon van de verzoekers bij de ondernemingskamer vergoeding vorderen van de schade die hij door het verzoek lijdt. -/
@[artikel "2:350" 2]
def art2_350_lid2_schadevordering (afgewezen nietOpRedelijkeGrond : Bool) : Bool := afgewezen && nietOpRedelijkeGrond

/-- Art. 2:350 lid 2, tweede zin, ook voor art. 2:354: voor zo'n vordering geldt als woonplaats van de verzoeker "mede" de woonplaats die hij voor de
indiening koos. Zijn eigen woonplaats blijft dus ook tellen. -/
@[artikel "2:350" 2, artikel "2:354"]
def art2_350_lid2_woonplaatsen (eigen : String) (gekozen : Option String) : List String := eigen :: gekozen.toList

/-- Art. 2:350 lid 3, eerste zin: wordt het verzoek toegewezen, dan stelt de ondernemingskamer vast hoeveel het onderzoek ten hoogste mag kosten.
Uitkomst: dat is gebeurd, of het hoefde niet. -/
@[artikel "2:350" 3]
def art2_350_lid3_vastgesteld (toegewezen : Bool) (maximum : Option Nat) : Bool := !toegewezen || maximum.isSome

/-- Art. 2:350 lid 3, tweede zin: hangende het onderzoek kan de ondernemingskamer het maximum verhogen, op verzoek van de benoemde personen en na verhoor,
althans oproeping van de oorspronkelijke verzoekers. Uitkomst: het maximum dat daarna geldt; verlagen kan zo niet. -/
@[artikel "2:350" 3]
def art2_350_lid3_verhogen (verzocht gehoordOfOpgeroepen : Bool) (maximum nieuw : Nat) : Nat :=
  if verzocht && gehoordOfOpgeroepen then max maximum nieuw else maximum

/-- Art. 2:350 lid 3, derde zin: de ondernemingskamer bepaalt de vergoeding van de personen die zij benoemt; zij spreken die dus niet zelf af.
Uitkomst: wat hun toekomt; `none` zolang er niets is bepaald. -/
@[artikel "2:350" 3]
def art2_350_lid3_vergoeding (benoemdDoorOK : Bool) (bepaald : Option Nat) : Option Nat := if benoemdDoorOK then bepaald else none

/-- Art. 2:350 lid 3, vierde zin: of verweerkosten van de onderzoekers voor rekening van de rechtspersoon komen: zij zijn redelijk en in redelijkheid
gemaakt, en gaan over de vaststelling van aansprakelijkheid vanwege het onderzoek of het verslag. -/
@[artikel "2:350" 3]
def art2_350_lid3_verweer (redelijkEnGemaakt terzakeVanAansprakelijkheid : Bool) : Bool := redelijkEnGemaakt && terzakeVanAansprakelijkheid

/-- Art. 2:350 lid 3, vierde zin: wat de rechtspersoon betaalt: de kosten van het onderzoek, hooguit het maximum van de eerste zin, "alsmede" de
verweerkosten. Het maximum gaat over het onderzoek, niet over het verweer. -/
@[artikel "2:350" 3]
def art2_350_lid3_betaalt (maximum onderzoekskosten verweerkosten : Nat) (redelijkEnGemaakt terzakeVanAansprakelijkheid : Bool) : Nat :=
  min maximum onderzoekskosten + if art2_350_lid3_verweer redelijkEnGemaakt terzakeVanAansprakelijkheid then verweerkosten else 0

/-- Art. 2:350 lid 3, vierde zin, slot: bij geschil over die kosten beslist de ondernemingskamer op verzoek van de meest gerede partij. -/
@[artikel "2:350" 3]
def art2_350_lid3_geschil (geschil opVerzoek : Bool) : Bool := geschil && opVerzoek

/-- Art. 2:350 lid 3, vijfde zin: de rechtspersoon moet zekerheid stellen als de ondernemingskamer dat heeft bepaald. Uitkomst: aan die plicht is voldaan,
of zij is er niet. -/
@[artikel "2:350" 3]
def art2_350_lid3_zekerheid (bepaald gesteld : Bool) : Bool := !bepaald || gesteld

/-- Art. 2:350 lid 4, eerste zin: tegelijk met de onderzoekers benoemt de ondernemingskamer een raadsheer-commissaris. `onderzoekersOp` en `rcOp`: de dagen
van benoeming. -/
@[artikel "2:350" 4]
def art2_350_lid4_benoemd (onderzoekersOp rcOp : Option Dag) : Bool := onderzoekersOp.isNone || rcOp == onderzoekersOp

/-- Art. 2:350 lid 4, tweede en derde zin: de raadsheer-commissaris kan op verlangen van verzoekers of belanghebbenden aanwijzingen geven over de wijze
waarop het onderzoek wordt uitgevoerd, als de goede gang van zaken van het onderzoek dat vereist, en niet dan nadat de onderzoekers hun zienswijze
konden geven (`gelegenheid`). -/
@[artikel "2:350" 4]
def art2_350_lid4_aanwijzingVerzoekers (goedeGangVereist verlangd gelegenheid : Bool) : Bool :=
  goedeGangVereist && verlangd && gelegenheid

/-- Art. 2:350 lid 4, vierde en vijfde zin: de raadsheer-commissaris kan ook de onderzoekers op hun verlangen een aanwijzing geven. De eis van de goede gang
van zaken staat daar niet. Hij beslist niet dan nadat de rechtspersoon zijn zienswijze kon geven, als die in de procedure is verschenen. -/
@[artikel "2:350" 4]
def art2_350_lid4_aanwijzingOnderzoekers (verlangd rechtspersoonVerschenen gelegenheidRechtspersoon : Bool) : Bool :=
  verlangd && (!rechtspersoonVerschenen || gelegenheidRechtspersoon)

/-- Art. 2:350 lid 4, laatste zin: tegen beslissingen van de raadsheer-commissaris "als bedoeld in dit lid" staat geen beroep in cassatie open. Over de
bevelen van art. 2:352 zegt de zin niets. -/
@[artikel "2:350" 4]
def art2_350_lid4_beroep : HogereVoorziening := .uitgesloten

/-! ## De bevoegdheden van de onderzoekers (art. 2:351, 2:352, 2:352a) -/

/-- Wat de onderzoekers willen zien (art. 2:351 lid 1). -/
inductive Onderzoeksmateriaal where
  /-- Boeken, bescheiden en andere gegevensdragers. -/
  | gegevensdragers
  /-- De bezittingen. -/
  | bezittingen
  deriving DecidableEq, Repr

/-- Art. 2:351 lid 1, eerste en tweede zin: de onderzoekers mogen de gegevensdragers raadplegen waarvan zij zelf de kennisneming voor hun taak "nodig
achten", en de bezittingen moeten hun "desverlangd" worden getoond. Het gaat om de rechtspersoon en de cv of vof van art. 2:345 lid 1 (`o`). -/
@[artikel "2:351" 1]
def art2_351_lid1_inzage (o : Onderzoeksobject) (m : Onderzoeksmateriaal) (achtenNodig verlangd : Bool) : Bool :=
  o.valtEronder && match m with
    | .gegevensdragers => achtenNodig
    | .bezittingen => verlangd

/-- Art. 2:351 lid 1, derde en vierde zin: bestuurders, commissarissen en wie in dienst is van de rechtspersoon of de vennootschap, moeten desgevraagd alle
inlichtingen geven die nodig zijn voor het onderzoek. Dat geldt ook voor wie dat was gedurende het tijdvak van het onderzoek. -/
@[artikel "2:351" 1]
def art2_351_lid1_inlichtingsplicht (gevraagd nodig nu wasGedurendeTijdvak : Bool) : Bool := gevraagd && nodig && (nu || wasGedurendeTijdvak)

/-- Art. 2:351 lid 2, eerste zin: de ondernemingskamer kan de onderzoekers, op hun verzoek en als het voor de juiste vervulling van hun taak nodig is,
machtigen tot raadpleging van de gegevensdragers en het zich doen tonen van de bezittingen van een nauw verbonden rechtspersoon. -/
@[artikel "2:351" 2]
def art2_351_lid2_machtiging (verzocht nodig nauwVerbonden : Bool) : Bool := verzocht && nodig && nauwVerbonden

/-- Art. 2:351 lid 2, tweede zin: de inlichtingenplicht van lid 1 geldt overeenkomstig bij de nauw verbonden rechtspersoon, als er een machtiging is
(lezing, zie de kop). -/
@[artikel "2:351" 2]
def art2_351_lid2_inlichtingen (gemachtigd gevraagd nodig nu wasGedurendeTijdvak : Bool) : Bool :=
  gemachtigd && art2_351_lid1_inlichtingsplicht gevraagd nodig nu wasGedurendeTijdvak

/-- Art. 2:351 lid 3: wat de onderzoekers bij het onderzoek blijkt, mogen zij niet verder bekendmaken dan hun opdracht met zich brengt. -/
@[artikel "2:351" 3]
def art2_351_lid3_toegestaan (verderDanOpdracht : Bool) : Bool := !verderDanOpdracht

/-- Art. 2:351 lid 4, eerste en tweede zin: de onderzoekers stellen een verslag op, en geven wie daarin wordt genoemd de gelegenheid opmerkingen te maken
over wezenlijke bevindingen die op hemzelf betrekking hebben. -/
@[artikel "2:351" 4]
def art2_351_lid4_hoor (genoemd wezenlijkOverHemzelf gelegenheid : Bool) : Bool := !(genoemd && wezenlijkOverHemzelf) || gelegenheid

/-- Art. 2:351 lid 4, derde zin: het is een ieder verboden mededelingen te doen uit het conceptverslag of delen daarvan die hem voor die opmerkingen zijn
voorgelegd. `uitConcept`: de mededeling komt daaruit. De regel is `true` als zij mag. -/
@[artikel "2:351" 4]
def art2_351_lid4_geheim (uitConcept : Bool) : Bool := !uitConcept

/-- Art. 2:351 lid 5: de onderzoekers zijn niet aansprakelijk voor schade door het verslag, "tenzij" zij opzettelijk onbehoorlijk handelden of met kennelijk
grove miskenning van een behoorlijke taakvervulling. Uitkomst: de uitsluiting vervalt. Of zij dan aansprakelijk zijn, volgt uit andere regels. -/
@[artikel "2:351" 5]
def art2_351_lid5_uitsluitingVervalt (opzettelijkOnbehoorlijk kennelijkGroveMiskenning : Bool) : Bool :=
  opzettelijkOnbehoorlijk || kennelijkGroveMiskenning

/-- Art. 2:352 lid 1: wordt een onderzoeker de inzage of het tonen van bezittingen geweigerd waarop hij volgens art. 2:351 recht heeft, dan geeft de
raadsheer-commissaris "op verzoek van die persoon" de bevelen die de omstandigheden nodig maken. -/
@[artikel "2:352" 1]
def art2_352_lid1_bevelen (rechtOpInzage geweigerd opVerzoek : Bool) : Bool := rechtOpInzage && geweigerd && opVerzoek

/-- Art. 2:352 lid 2, eerste zin: het bevel kan een last inhouden om een woning binnen te treden, als het gezochte in een woning is of op een plaats die
alleen door een woning toegankelijk is. (Het kan ook de openbare macht opdragen bijstand te verlenen, voor zoveel nodig.) -/
@[artikel "2:352" 2]
def art2_352_lid2_last (inWoning alleenDoorWoning : Bool) : Bool := inWoning || alleenDoorWoning

/-- Art. 2:352 lid 2, tweede zin: de woning wordt niet tegen de wil van de bewoner binnengetreden dan na vertoon van de last van de
raadsheer-commissaris. -/
@[artikel "2:352" 2]
def art2_352_lid2_binnentreden (tegenWilBewoner lastVertoond : Bool) : Bool := !tegenWilBewoner || lastVertoond

/-- Art. 2:352a, eerste en tweede zin: de onderzoekers kunnen de ondernemingskamer verzoeken personen als getuigen te horen. Het verzoek vermeldt hun namen
en adressen, en de feiten en omstandigheden waarover zij moeten worden gehoord. -/
@[artikel "2:352a"]
def art2_352a_verzoek (doorOnderzoekers namenEnAdressen feitenEnOmstandigheden : Bool) : Bool :=
  doorOnderzoekers && namenEnAdressen && feitenEnOmstandigheden

/-- Art. 2:352a, derde zin: bij zo'n verhoor mogen de onderzoekers aanwezig zijn en de getuigen vragen stellen. -/
@[artikel "2:352a"]
def art2_352a_bijVerhoor (onderzoeker verhoorVanGetuige : Bool) : Bool := onderzoeker && verhoorVanGetuige

-- Art. 2:351 en 2:352 gelden ook voor de deskundigen van art. 2:339 lid 1 (overeenkomstig, en via 2:343 lid 2 en 2:343c lid 3 ook daar), van 2:71 lid 3,
-- en van 2:92a lid 5 en 2:201a lid 5, waar ook de eerste drie zinnen van art. 2:350 lid 3 gelden.
attribute [artikel "2:71" 3, artikel "2:92a" 5, artikel "2:201a" 5, artikel "2:339" 1, artikel "2:343" 2, artikel "2:343c" 3]
  art2_351_lid1_inzage art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging art2_351_lid2_inlichtingen art2_351_lid3_toegestaan
  art2_351_lid4_hoor art2_351_lid4_geheim art2_351_lid5_uitsluitingVervalt art2_352_lid1_bevelen art2_352_lid2_last art2_352_lid2_binnentreden
attribute [artikel "2:92a" 5, artikel "2:201a" 5] art2_350_lid3_verhogen art2_350_lid3_vergoeding

/-! ## Het verslag (art. 2:353) -/

/-- Art. 2:353 lid 1: het verslag wordt ter griffie van het gerechtshof Amsterdam neergelegd, en eruit moet blijken of aan art. 2:351 lid 4, tweede zin, is
voldaan. `vermeld`: wat het daarover zegt; `none`: niets. Ook "er is niet aan voldaan" is een vermelding. -/
@[artikel "2:353" 1]
def art2_353_lid1_voldaan (terGriffie : Bool) (vermeld : Option Bool) : Bool := terGriffie && vermeld.isSome

/-- Wie een exemplaar van het verslag krijgt (art. 2:353 lid 2, eerste en tweede zin). -/
inductive Verslagontvanger where
  | advocaatGeneraal
  | rechtspersoon
  | verzoekers
  | advocatenVanVerzoekers
  | toezichthouder (t : EnqueteToezichthouder)
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 2, eerste en tweede zin: de advocaat-generaal, de rechtspersoon, de verzoekers en hun advocaten krijgen een exemplaar, en in het geval van
art. 2:348 ook de toezichthouder. -/
@[artikel "2:353" 2]
def art2_353_lid2_exemplaar (toezicht : List Enquetetoezicht) : Verslagontvanger → Bool
  | .toezichthouder t => (art2_348_afschrift toezicht).contains t
  | .ander => false
  | _ => true

/-- Voor wie het verslag, of het deel waar het om gaat, volgens de ondernemingskamer ter inzage ligt (art. 2:353 lid 2, derde zin). -/
inductive Verslaginzage where
  /-- Er is niets bepaald. -/
  | geen
  /-- Voor door haar aangewezen andere personen. -/
  | aangewezenen
  /-- Voor een ieder. -/
  | iedereen
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 2, derde zin: of het verslag voor iemand ter inzage ligt. `aangewezen`: de ondernemingskamer wees hem aan. -/
@[artikel "2:353" 2]
def Verslaginzage.voor : Verslaginzage → (aangewezen : Bool) → Bool
  | .geen, _ => false
  | .aangewezenen, aangewezen => aangewezen
  | .iedereen, _ => true

/-- Wie mededelingen mag doen uit het verslag (art. 2:353 lid 3). -/
inductive Verslagmededeler where
  | rechtspersoon
  | verenigingVanWerknemers
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 3: anderen dan de rechtspersoon mogen derden niets meedelen uit het verslag, "voor zover dat niet voor een ieder ter inzage ligt", tenzij de
voorzitter van de ondernemingskamer hen op hun verzoek heeft gemachtigd. Een vereniging van werknemers mag het zonder machtiging aan de ondernemingsraad
van een door de rechtspersoon gedreven onderneming. `i`: de inzage in het deel waaruit wordt meegedeeld. -/
@[artikel "2:353" 3]
def art2_353_lid3_mededelen (wie : Verslagmededeler) (i : Verslaginzage) (machtiging aanOndernemingsraad : Bool) : Bool :=
  match wie with
  | .rechtspersoon => true
  | .verenigingVanWerknemers => aanOndernemingsraad || i == .iedereen || machtiging
  | .ander => i == .iedereen || machtiging

/-- Waar de nederlegging van het verslag bekend wordt gemaakt (art. 2:353 lid 4). -/
inductive Nederleggingsbericht where
  | aanVerzoekers
  | aanRechtspersoon
  | staatscourant
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 4: ten spoedigste na de nederlegging geeft de griffier daarvan kennis aan de verzoekers en de rechtspersoon. Alleen als de ondernemingskamer
dat beveelt, zorgt hij ook voor bekendmaking in de Staatscourant, met de beschikking over de inzage van lid 2. -/
@[artikel "2:353" 4]
def art2_353_lid4_berichten (bevolen : Bool) : List Nederleggingsbericht :=
  [.aanVerzoekers, .aanRechtspersoon] ++ if bevolen then [.staatscourant] else []

/-! ## Kosten en wanbeleid (art. 2:354–2:355) -/

/-- Op wie de rechtspersoon de kosten van het onderzoek kan verhalen (art. 2:354). -/
inductive Kostenverhaal where
  | opVerzoekers
  /-- Op een bestuurder, een commissaris of een ander in dienst van de rechtspersoon. -/
  | opVerantwoordelijke
  deriving DecidableEq, Repr

/-- Art. 2:354: op verzoek van de rechtspersoon kan de ondernemingskamer beslissen dat hij de kosten van het onderzoek geheel of gedeeltelijk kan verhalen: op
de verzoekers, als uit het verslag blijkt dat het verzoek niet op redelijke grond is gedaan, dan wel op een bestuurder, commissaris of ander in dienst,
als daaruit blijkt dat die verantwoordelijk is voor een onjuist beleid of onbevredigende gang van zaken. Uitkomst: op wie het kan (zie de kop). -/
@[artikel "2:354"]
def art2_354_verhaal (verzochtDoorRechtspersoon nietOpRedelijkeGrond verantwoordelijk : Bool) : List Kostenverhaal :=
  if !verzochtDoorRechtspersoon then []
  else (if nietOpRedelijkeGrond then [.opVerzoekers] else []) ++ (if verantwoordelijk then [.opVerantwoordelijke] else [])

/-- Wie na het verslag voorzieningen vraagt (art. 2:355 lid 1). -/
inductive Wanbeleidverzoeker where
  | oorspronkelijk
  /-- Een ander. `v`: op welke grond van art. 2:346 of 2:347; `i` en `aangewezen`: de inzage in het verslag. -/
  | ander (v : Enqueteverzoeker) (i : Verslaginzage) (aangewezen : Bool)
  /-- De advocaat-generaal. `openbaarBelang`: om redenen van openbaar belang. -/
  | advocaatGeneraal (openbaarBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:355 lid 1: wie voorzieningen kan vragen: de oorspronkelijke verzoekers; anderen die aan art. 2:346 of 2:347 voldoen, als het verslag voor hen ter
inzage ligt; en de advocaat-generaal om redenen van openbaar belang. -/
@[artikel "2:355" 1]
def Wanbeleidverzoeker.mag (r : Rechtsvorm) : Wanbeleidverzoeker → Bool
  | .oorspronkelijk => true
  | .ander v i aangewezen => v.bevoegd r && i.voor aangewezen
  | .advocaatGeneraal openbaarBelang => openbaarBelang

/-- Art. 2:355 lid 1: blijkt uit het verslag wanbeleid, dan kan de ondernemingskamer op zo'n verzoek een of meer voorzieningen van art. 2:356 treffen "welke
zij op grond van de uitkomst van het onderzoek geboden acht". -/
@[artikel "2:355" 1]
def art2_355_lid1_treffen (r : Rechtsvorm) (wanbeleidUitVerslag : Bool) (w : Wanbeleidverzoeker) (gebodenGeacht : Bool) : Bool :=
  wanbeleidUitVerslag && w.mag r && gebodenGeacht

/-- Art. 2:355 lid 2: het verzoek moet binnen twee maanden na de nederlegging van het verslag ter griffie worden gedaan (zie de kop voor de telling). -/
@[artikel "2:355" 2]
def art2_355_lid2_tijdig (nedergelegd verzoek : Dag) : Bool := binnenTermijn nedergelegd (.maanden 2) (some verzoek)

/-- Art. 2:355 lid 4: in het geval van art. 2:348 beslist de ondernemingskamer niet voordat zij de toezichthouder "in de gelegenheid" heeft gesteld over het
verzoek te worden gehoord. Of die daar gebruik van maakt, doet er niet toe. `gelegenheid`: welke instellingen die gelegenheid kregen. -/
@[artikel "2:355" 4]
def art2_355_lid4_beslissen (toezicht : List Enquetetoezicht) (gelegenheid : List EnqueteToezichthouder) : Bool :=
  (art2_348_afschrift toezicht).all gelegenheid.contains

attribute [artikel "2:355" 3] art2_349a_lid2_kan art2_349a_lid2_geldt art2_349a_lid3_voorlopig art2_348_afschrift

/-- Art. 2:355 lid 5: de ondernemingskamer kan haar beslissing aanhouden, voor een termijn die zij bepaalt, als de rechtspersoon op zich neemt bepaalde
maatregelen te treffen die een einde maken aan het wanbeleid, of de gevolgen zoveel mogelijk ongedaan maken of beperken. Anders dan bij art. 2:336a lid
5 telt een toezegging van aandeelhouders hier niet. -/
@[artikel "2:355" 5]
def art2_355_lid5_aanhouden (rechtspersoonNeemtOpZich beeindigtWanbeleid beperktGevolgen : Bool) : Bool :=
  rechtspersoonNeemtOpZich && (beeindigtWanbeleid || beperktGevolgen)

/-! ## De voorzieningen (art. 2:357–2:359) -/

/-- Wie vraagt om de duur van een voorziening te veranderen (art. 2:357 lid 1). -/
inductive Duurverzoeker where
  /-- De verzoekers van art. 2:355. -/
  | verzoekers
  | rechtspersoon
  | advocaatGeneraal
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:357 lid 1: de ondernemingskamer bepaalt hoe lang een tijdelijke voorziening geldt; op verzoek van de verzoekers, de rechtspersoon of de
advocaat-generaal kan zij die duur verlengen of verkorten. `tot`: de eerste dag waarop de voorziening niet meer geldt; `gewijzigd`: wie om een andere dag
vroeg, en welke dag de ondernemingskamer bepaalde. -/
@[artikel "2:357" 1]
def art2_357_lid1_geldt (vanaf tot : Dag) (gewijzigd : Option (Duurverzoeker × Dag)) (op : Dag) : Bool :=
  let einde := match gewijzigd with
    | some (.ander, _) | none => tot
    | some (_, nieuw) => nieuw
  decide (vanaf ≤ op) && decide (op < einde)

/-- Art. 2:357 lid 3: een voorziening van de ondernemingskamer kan de rechtspersoon niet ongedaan maken; "een besluit daartoe is nietig". `ongedaan`: het
besluit strekt daartoe. Uitkomst: het besluit is om deze reden nietig. -/
@[artikel "2:357" 3]
def art2_357_lid3_nietig (ongedaan : Bool) : Bool := ongedaan

/-- De voorzieningen waarbij iemand tijdelijk wordt aangesteld "tot bestuurder, commissaris of beheerder van aandelen" (art. 2:357 lid 4): art. 2:356 onder
c en e. -/
@[artikel "2:356", artikel "2:357" 4]
def Enquetevoorziening.steltIemandAan (v : Enquetevoorziening) : Bool := v == .tijdelijkeAanstelling || v == .tijdelijkeOverdrachtBeheer

/-- Art. 2:357 lid 4: de ondernemingskamer kan zo iemand een beloning ten laste van de rechtspersoon toekennen. Uitkomst: wat de rechtspersoon betaalt. -/
@[artikel "2:357" 4]
def art2_357_lid4_beloning (v : Enquetevoorziening) (toegekend : Option Nat) : Nat := if v.steltIemandAan then toegekend.getD 0 else 0

/-- Art. 2:357 lid 5: zij kan hun opdragen haar regelmatig verslag uit te brengen. Uitkomst: die plicht is er. -/
@[artikel "2:357" 5]
def art2_357_lid5_verslag (v : Enquetevoorziening) (opgedragen : Bool) : Bool := v.steltIemandAan && opgedragen

/-- Art. 2:357 lid 6, ook voor art. 2:349a lid 2: de ondernemingskamer kan bepalen dat de rechtspersoon de redelijke en in redelijkheid gemaakte verweerkosten
van de bestuurder, commissaris of beheerder betaalt, over aansprakelijkheid wegens onbehoorlijke taakvervulling tijdens de tijdelijke aanstelling. Anders
dan bij de onderzoekers (art. 2:350 lid 3) moet dat dus zijn bepaald. `tijdensAanstelling`: het verwijt gaat over de taak in die tijd. -/
@[artikel "2:357" 6, artikel "2:349a" 2]
def art2_357_lid6_verweerkosten (v : Enquetevoorziening) (bepaald redelijkEnGemaakt tijdensAanstelling : Bool) : Bool :=
  v.steltIemandAan && bepaald && redelijkEnGemaakt && tijdensAanstelling

/-- Art. 2:357 lid 7: de ondernemingskamer spreekt ontbinding niet uit als het belang van de leden of aandeelhouders, van wie in dienst is, of het openbaar
belang zich daartegen verzet. Voor de andere voorzieningen geldt dat niet. -/
@[artikel "2:357" 7]
def art2_357_lid7_uitspreken (v : Enquetevoorziening) (ledenVerzet personeelVerzet openbaarVerzet : Bool) : Bool :=
  v != .ontbinding || !(ledenVerzet || personeelVerzet || openbaarVerzet)

/-- Art. 2:358 lid 1: de ondernemingskamer kan de voorlopige tenuitvoerlegging bevelen van de voorzieningen van art. 2:356 onder a tot en met e. -/
@[artikel "2:358" 1]
def art2_358_lid1_voorlopig (v : Enquetevoorziening) (bevolen : Bool) : Bool := bevolen && v.voorlopigUitvoerbaar

/-- Art. 2:358 lid 2: de griffier legt een afschrift van de beschikkingen neer bij het handelsregister; van een beschikking die niet voorlopig ten uitvoer kan
worden gelegd pas zodra zij in kracht van gewijsde is gegaan. -/
@[artikel "2:358" 2]
def art2_358_lid2_nederleggen (voorlopigUitvoerbaar inKrachtVanGewijsde : Bool) : Bool := voorlopigUitvoerbaar || inKrachtVanGewijsde

/-- Art. 2:358 lid 3: in het geval van art. 2:348 krijgt de toezichthouder van de griffier ook een afschrift van de beschikkingen. -/
@[artikel "2:358" 3]
def art2_358_lid3_afschrift (toezicht : List Enquetetoezicht) (t : EnqueteToezichthouder) : Bool := (art2_348_afschrift toezicht).contains t

/-- Art. 2:359 lid 1: cassatie staat open voor "de personen bedoeld in artikel 426, eerste lid" Rv, dus voor wie in een vorige instantie is verschenen, en
daarnaast voor de rechtspersoon, ook als die niet is verschenen. -/
@[artikel "2:359" 1]
def art2_359_lid1_cassatie (rechtspersoon verschenen : Bool) : Bool := rechtspersoon || verschenen

vereist WetboekVanBurgerlijkeRechtsvordering art "426" lid 1 voor art2_359_lid1_cassatie omdat "wie in een vorige instantie is verschenen, kan in cassatie"

/-- Art. 2:359 lid 2: valt door vernietiging de grondslag weg onder de beschikking waarbij iemand is belast met een onderzoek of is aangesteld, dan wordt de
vergoeding of beloning die de ondernemingskamer hem toekende "geacht niet onverschuldigd te zijn". Uitkomst: die
bescherming geldt. Over andere betalingen zegt dit lid niets. -/
@[artikel "2:359" 2]
def art2_359_lid2_nietOnverschuldigd (grondslagWeg toegekendDoorOK : Bool) : Bool := grondslagWeg && toegekendDoorOK

/-! ## De deskundigen bij de uitkoop (art. 2:92a lid 5 en 2:201a lid 5) -/

/-- Art. 2:92a lid 5 en 2:201a lid 5: beveelt de rechter een bericht van een of drie deskundigen, dan gelden de eerste drie zinnen van art. 2:350 lid 3. Het
bevel neemt daar de plaats in van de toewijzing, want de uitkoop zelf wordt pas later toegewezen. Uitkomst: het aantal is goed en het maximum van de
kosten is vastgesteld. -/
@[artikel "2:92a" 5, artikel "2:201a" 5, artikel "2:350" 3]
def uitkoopdeskundigenGeregeld (aantal : Nat) (maximum : Option Nat) : Bool :=
  art2_92a_deskundigen aantal && art2_350_lid3_vastgesteld true maximum

/-- Art. 2:92a lid 5, eerste zin: de rechter kan het bericht bevelen "Indien de rechter oordeelt dat de leden 1 en 4 de toewijzing van de vordering niet beletten". -/
@[artikel "2:92a" 5]
def art2_92a_lid5_bevel (u : Uitkoop) (aantal : Nat) (maximum : Option Nat) : Bool := u.toewijsbaar && uitkoopdeskundigenGeregeld aantal maximum

/-- Art. 2:201a lid 5, eerste zin: hetzelfde bij de bv, waar de eisers ook 95 procent van de stemmen moeten hebben. -/
@[artikel "2:201a" 5]
def art2_201a_lid5_bevel (u : UitkoopBv) (aantal : Nat) (maximum : Option Nat) : Bool := u.toewijsbaar && uitkoopdeskundigenGeregeld aantal maximum

/-- **De rechter laat de aandelen pas waarderen als de uitkoop zelf kan.** Met 94 procent, of tegenover een aandeel met bijzondere zeggenschap, komt er geen deskundige. Bij de bv geldt dat ook met te weinig stemmen. -/
theorem art2_92a_lid5_geenBevel : let nv : Uitkoop := { eisers := [{ kapitaal := 95 }], geplaatst := 100 }; let bv : UitkoopBv := { basis := nv, stemmenEisers := 95, stemmenTotaal := 100 }
    art2_92a_lid5_bevel nv 1 (some 5000) = true ∧ art2_92a_lid5_bevel { nv with eisers := [{ kapitaal := 94 }] } 1 (some 5000) = false ∧ art2_92a_lid5_bevel { nv with prioriteitsaandeel := true } 1 (some 5000) = false ∧
    art2_92a_lid5_bevel nv 2 (some 5000) = false ∧ art2_201a_lid5_bevel bv 3 (some 5000) = true ∧ art2_201a_lid5_bevel { bv with stemmenEisers := 94 } 3 (some 5000) = false ∧ art2_201a_lid5_bevel bv 3 none = false := by decide

/-! ## Stellingen -/

/-- **Tot en met € 22,5 miljoen kapitaal telt een tiende of € 225 000 nominaal, daarboven alleen een honderdste.** Voor een kapitaal boven € 2,25 miljoen
is € 225 000 dus de lagere drempel. -/
theorem art2_346_drempels : let bv := fun e => Enqueteverzoeker.bevoegd .beslotenVennootschap (.aandeelhouders .geen e none)
    bv ⟨2000000, 200000, 0⟩ = true ∧ bv ⟨2000000, 199999, 0⟩ = false ∧
    bv ⟨22500000, 224999, 0⟩ = false ∧ bv ⟨22500000, 225000, 0⟩ = true ∧
    bv ⟨22500001, 225000, 0⟩ = false ∧ bv ⟨22500001, 225001, 0⟩ = true ∧
    art2_346_lid1_c ⟨22500000, 225000, 0⟩ none = false ∧
    bv ⟨30000000, 299999, 20000000⟩ = false ∧ bv ⟨30000000, 300000, 0⟩ = true := by decide

/-- **€ 225 000 is een ondergrens: wie meer heeft, is ook bevoegd, en wie één euro heeft niet.** Als plafond gelezen was het andersom. -/
theorem art2_346_ondergrens (n : Nat) (h : 225000 ≤ n) : art2_346_lid1_b ⟨22500000, n, 0⟩ none = true ∧
    art2_346_lid1_b ⟨22500000, 1, 0⟩ none = false := by
  refine ⟨?_, by decide⟩
  simp [art2_346_lid1_b, enqueteKapitaalGrens, h]

/-- **Op de beurs telt de honderdste, ook bij een klein kapitaal, of de slotkoers van € 20 miljoen. Bij een niet-genoteerde nv telt de slotkoers niet.** -/
theorem art2_346_beurs : let nv := fun n e => Enqueteverzoeker.bevoegd .naamlozeVennootschap (.aandeelhouders n e none)
    nv .gereglementeerdeMarkt ⟨2000000, 20000, 0⟩ = true ∧ nv .geen ⟨2000000, 20000, 0⟩ = false ∧
    nv .multilateraleHandelsfaciliteit ⟨30000000, 1000, 20000000⟩ = true ∧ nv .geen ⟨30000000, 1000, 20000000⟩ = false ∧
    nv .vergelijkbaarBuitenEU ⟨30000000, 299999, 19999999⟩ = false := by decide

/-- **Een vereniging telt 300 leden, een tiende van het ledental, of een tiende van de stemmen.** -/
theorem art2_346_leden : let ver := fun l s => Enqueteverzoeker.bevoegd .vereniging (.leden l s)
    ver ⟨10000, 300, 10000, 0⟩ none = true ∧ ver ⟨10000, 299, 10000, 0⟩ none = false ∧
    ver ⟨1000, 100, 1000, 0⟩ none = true ∧ ver ⟨1000, 99, 1000, 0⟩ none = false ∧
    ver ⟨10000, 10, 1000, 100⟩ none = true ∧ ver ⟨10000, 10, 1000, 99⟩ none = false ∧
    ver ⟨10000, 10, 1000, 0⟩ (some 10) = true ∧ ver ⟨10000, 10, 1000, 0⟩ (some 11) = false := by decide

/-- **De statuten kunnen de drempels alleen verlagen: wie zonder statutaire drempel bevoegd is, blijft dat met elke statutaire drempel.** -/
theorem art2_346_statutenVerlagen (l : Ledenbelang) (e : Enquetebelang) (s : Option Nat) :
    (art2_346_lid1_a l none = true → art2_346_lid1_a l s = true) ∧ (art2_346_lid1_b e none = true → art2_346_lid1_b e s = true) ∧
    (art2_346_lid1_c e none = true → art2_346_lid1_c e s = true) ∧ (art2_346_lid1_d e none = true → art2_346_lid1_d e s = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [art2_346_lid1_a, art2_346_lid1_b, art2_346_lid1_c, art2_346_lid1_d, Option.any_none, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true]
  · exact fun h => .inl h
  · exact fun h => ⟨h.1, .inl h.2⟩
  · exact fun h => ⟨h.1, .inl h.2⟩
  · exact fun h => .inl h

/-- **Een statutaire drempel in euro's werkt ook boven € 22,5 miljoen en op de beurs.** -/
theorem art2_346_statutair : art2_346_lid1_b ⟨20000000, 1000, 0⟩ (some 1000) = true ∧ art2_346_lid1_b ⟨20000000, 999, 0⟩ (some 1000) = false ∧
    art2_346_lid1_c ⟨30000000, 1000, 0⟩ (some 1000) = true ∧ art2_346_lid1_c ⟨30000000, 999, 0⟩ (some 1000) = false ∧
    art2_346_lid1_d ⟨30000000, 1000, 0⟩ (some 1000) = true ∧ art2_346_lid1_d ⟨30000000, 999, 0⟩ (some 1000) = false := by decide

/-- **Leden zijn geen aandeelhouders: elk onderdeel geldt alleen voor zijn eigen rechtsvormen.** De niet uitvoerende bestuurders mogen het alleen bij een
taakverdeling volgens art. 2:129a of 2:239a, de curator alleen bij faillissement, en de advocaat-generaal alleen via art. 2:345 lid 2. -/
theorem art2_346_wie : Enqueteverzoeker.bevoegd .naamlozeVennootschap (.leden ⟨10, 10, 10, 10⟩ none) = false ∧
    Enqueteverzoeker.bevoegd .cooperatie (.leden ⟨10, 10, 10, 10⟩ none) = true ∧
    Enqueteverzoeker.bevoegd .onderlingeWaarborgmaatschappij (.leden ⟨10, 10, 10, 10⟩ none) = true ∧
    Enqueteverzoeker.bevoegd .vereniging (.aandeelhouders .geen ⟨100, 100, 0⟩ none) = false ∧
    Enqueteverzoeker.bevoegd .stichting .toegekend = true ∧ Enqueteverzoeker.bevoegd .stichting .rechtspersoon = true ∧
    Enqueteverzoeker.bevoegd .stichting .toezichthouders = true ∧
    Enqueteverzoeker.bevoegd .naamlozeVennootschap (.nietUitvoerendeBestuurders true) = true ∧
    Enqueteverzoeker.bevoegd .naamlozeVennootschap (.nietUitvoerendeBestuurders false) = false ∧
    Enqueteverzoeker.bevoegd .beslotenVennootschap (.nietUitvoerendeBestuurders true) = true ∧
    Enqueteverzoeker.bevoegd .stichting (.nietUitvoerendeBestuurders true) = false ∧
    Enqueteverzoeker.bevoegd .stichting (.curator true) = true ∧ Enqueteverzoeker.bevoegd .stichting (.curator false) = false ∧
    Enqueteverzoeker.bevoegd .stichting (.advocaatGeneraal true) = false ∧
    Enqueteverzoeker.magVerzoeken .stichting (.advocaatGeneraal true) = true ∧
    Enqueteverzoeker.magVerzoeken .stichting (.advocaatGeneraal false) = false ∧
    Enqueteverzoeker.magVerzoeken .stichting (.curator false) = false := by decide

/-- **Een vereniging van werknemers moet aan alle vier de eisen voldoen; één jaar rechtsbevoegdheid is te kort.** -/
theorem art2_347_eisen : art2_347_bevoegd true 2 true true = true ∧ art2_347_bevoegd true 1 true true = false ∧
    art2_347_bevoegd false 2 true true = false ∧ art2_347_bevoegd true 2 false true = false ∧ art2_347_bevoegd true 2 true false = false ∧
    Enqueteverzoeker.bevoegd .stichting (.werknemersvereniging true 2 true true) = true ∧
    Enqueteverzoeker.bevoegd .stichting (.werknemersvereniging true 1 true true) = false := by decide

/-- **De rechtspersoon, ook via zijn commissarissen, en de curator hoeven vooraf geen bezwaren te melden; ieder ander wel, ook de advocaat-generaal.** De
bezwaren gaan aan het bestuur én, als die er is, aan de raad. -/
theorem art2_349_lid1_grenzen : let vol : Enquetevoorfase := { bezwaarAanBestuur := true, bezwaarAanRaad := some true, tijdGehad := true }
    art2_349_lid1_ontvankelijk .rechtspersoon {} = true ∧ art2_349_lid1_ontvankelijk .toezichthouders {} = true ∧
    art2_349_lid1_ontvankelijk (.nietUitvoerendeBestuurders true) {} = true ∧
    art2_349_lid1_ontvankelijk (.curator true) {} = true ∧ art2_349_lid1_ontvankelijk (.advocaatGeneraal true) {} = false ∧
    art2_349_lid1_ontvankelijk (.advocaatGeneraal true) vol = true ∧
    art2_349_lid1_ontvankelijk .toegekend { vol with bezwaarAanBestuur := false } = false ∧
    art2_349_lid1_ontvankelijk .toegekend { vol with bezwaarAanRaad := some false } = false ∧
    art2_349_lid1_ontvankelijk .toegekend { vol with bezwaarAanRaad := none } = true ∧
    art2_349_lid1_ontvankelijk .toegekend { vol with tijdGehad := false } = false := by decide

/-- **Een vakbond moet de ondernemingsraad eerst laten spreken, maar alleen als die er is. De advocaat-generaal hoeft dat niet, als hij maar meldt hoe het
zit.** -/
theorem art2_349_lid2_grenzen : let bond : Enqueteverzoeker := .werknemersvereniging true 2 true true
    art2_349_lid2_ontvankelijk bond { ondernemingsraad := some false } = false ∧
    art2_349_lid2_ontvankelijk bond { ondernemingsraad := some true } = true ∧ art2_349_lid2_ontvankelijk bond {} = true ∧
    art2_349_lid2_ontvankelijk (.advocaatGeneraal true) { ondernemingsraad := some false } = true ∧
    art2_349_lid2_agMeldt (.advocaatGeneraal true) none = false ∧ art2_349_lid2_agMeldt (.advocaatGeneraal true) (some false) = true ∧
    art2_349_lid2_agMeldt bond none = true := by decide

/-- **Dient het bestuur in, dan hoort de raad het voornemen; dient de raad in, dan hoort het bestuur pas het indienen. De ondernemingsraad hoort het indienen in beide
gevallen, als hij er is. Bij een verzoek van een ander geldt deze plicht niet.** -/
theorem art2_349_kennisgeving :
    art2_349_lid1_kennisgeving .rechtspersoon true true = [.raadVanVoornemen, .ondernemingsraadVanIndienen] ∧
    art2_349_lid1_kennisgeving .rechtspersoon false false = [] ∧
    art2_349_lid1_kennisgeving .toezichthouders true true = [.bestuurVanIndienen, .ondernemingsraadVanIndienen] ∧
    art2_349_lid1_kennisgeving (.nietUitvoerendeBestuurders true) true false = [.bestuurVanIndienen] ∧
    art2_349_lid1_kennisgeving .toegekend true true = [] := by decide

/-- **Een onderzoek komt er alleen na een schriftelijk en ontvankelijk verzoek van een bevoegde, over een rechtspersoon van art. 2:344, en alleen bij gegronde
twijfel.** Een cv telt mee als de rechtspersoon er volledig aansprakelijke vennoot van is. -/
theorem art2_345_kanBenoemen : let kan := fun van s v o => art2_345_lid1_kanBenoemen .stichting van false s v {} o
    kan true true .rechtspersoon .rechtspersoon = true ∧ kan true false .rechtspersoon .rechtspersoon = false ∧
    kan false true .rechtspersoon .rechtspersoon = false ∧
    art2_345_lid1_kanBenoemen .naamlozeVennootschap false false true .rechtspersoon {} .rechtspersoon = true ∧ kan true true .toegekend .rechtspersoon = false ∧
    kan true true (.curator false) .rechtspersoon = false ∧ kan true true .rechtspersoon (.cvOfVof true) = true ∧
    kan true true .rechtspersoon (.cvOfVof false) = false ∧ kan true true .rechtspersoon .ander = false ∧
    art2_345_lid1_kanBenoemen .naamlozeVennootschap false true true (.werknemersvereniging true 2 true true)
      { bezwaarAanBestuur := true, tijdGehad := true, ondernemingsraad := some false } .rechtspersoon = false ∧
    art2_350_lid1_toewijzen true true = true ∧ art2_350_lid1_toewijzen true false = false ∧ art2_350_lid1_toewijzen false true = false := by decide

/-- **De deskundigen van de advocaat-generaal krijgen inlichtingen en inzage als zij erom vragen; de rechtspersoon mag dat niet weigeren.** -/
theorem art2_345_lid2_grenzen : art2_345_lid2_voorbereiding true false = false ∧ art2_345_lid2_voorbereiding false true = false ∧
    art2_345_lid2_voorbereiding true true = true ∧ art2_345_lid2_inlichtingen true true false false false = false ∧
    art2_345_lid2_inlichtingen true false false true false = false ∧ art2_345_lid2_inlichtingen true true true true true = true ∧
    art2_345_lid2_inlichtingen true false false false false = true ∧ art2_345_lid2_inlichtingen false true false true false = true := by decide

/-- **Alleen een toezichthouder wegens het bedrijf telt, en als er twee zijn, tellen beide: zij krijgen het verzoekschrift, het verslag en de beschikkingen, en
moeten allebei de gelegenheid krijgen te worden gehoord. Dat zij echt zijn gehoord, is niet nodig.** -/
theorem art2_348_toezichthouders : let t : List Enquetetoezicht := [{ instelling := .dnb }, { instelling := .ecb }, { instelling := .afm, wegensBedrijf := false }]
    art2_348_afschrift t = [.dnb, .ecb] ∧ art2_355_lid4_beslissen t [.dnb] = false ∧ art2_355_lid4_beslissen t [.ecb, .dnb] = true ∧
    art2_355_lid4_beslissen [] [] = true ∧ art2_353_lid2_exemplaar t (.toezichthouder .ecb) = true ∧
    art2_353_lid2_exemplaar t (.toezichthouder .afm) = false ∧ art2_358_lid3_afschrift t .dnb = true ∧ art2_358_lid3_afschrift t .afm = false ∧
    art2_358_lid3_afschrift [] .dnb = false := by decide

/-- **Een onmiddellijke voorziening vraagt een verzoek van de indieners, een belangenafweging en een van de twee gronden; zonder gelast onderzoek ook
gegronde twijfel. Wat definitief is, kan zo niet: ontbinding, ontslag en vernietiging van een besluit.** -/
theorem art2_349a_voorziening : let g : Voorzieningsgrond := { toestand := true, belangenVragenHet := true }
    let a : Enquetevoorziening := .tijdelijkeAanstelling
    art2_349a_lid2_kan true g false true a = true ∧ art2_349a_lid2_kan true g false false a = false ∧ art2_349a_lid2_kan true g true false a = true ∧
    art2_349a_lid2_kan false g true true a = false ∧ art2_349a_lid2_kan true { g with toestand := false } true true a = false ∧
    art2_349a_lid2_kan true { g with toestand := false, onderzoek := true } true true a = true ∧
    art2_349a_lid2_kan true { g with belangenVragenHet := false } true true a = false ∧ art2_349a_lid2_kan true g true true .ontbinding = false ∧
    art2_349a_lid2_kan true g true true .ontslag = false ∧ art2_349a_lid2_kan true g true true .functionarisSchorsen = true ∧
    art2_349a_lid2_kan true g true true .besluitVernietigen = false ∧ art2_349a_lid2_kan true g true true .besluitSchorsen = true ∧
    art2_349a_lid1_verschijning .zonderAdvocaat = false ∧ art2_349a_lid1_verschijning .bijgestaan = true ∧
    art2_349a_lid1_verschijning .advocaat = true := by decide

/-- **Een onmiddellijke voorziening overleeft het geding niet, ook niet als er geen einddag is bepaald.** -/
theorem art2_349a_duur (van einde op : Dag) (tot : Option Dag) (h : einde ≤ op) : art2_349a_lid2_geldt van tot (some einde) op = false ∧
    art2_349a_lid2_geldt 5 none none 5 = true ∧ art2_349a_lid2_geldt 5 none none 4 = false ∧ art2_349a_lid2_geldt 5 (some 8) none 8 = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have : ¬ op < einde := Nat.not_lt.mpr h
  simp [art2_349a_lid2_geldt, this]

/-- **De rechtspersoon betaalt het onderzoek tot het maximum, en daarbovenop redelijke verweerkosten. Het maximum gaat alleen omhoog, na een verzoek en verhoor
of oproeping.** -/
theorem art2_350_kosten : art2_350_lid3_vastgesteld true none = false ∧ art2_350_lid3_vastgesteld true (some 100) = true ∧
    art2_350_lid3_vastgesteld false none = true ∧ art2_350_lid3_verhogen true true 100 150 = 150 ∧ art2_350_lid3_verhogen true false 100 150 = 100 ∧
    art2_350_lid3_verhogen false true 100 150 = 100 ∧ art2_350_lid3_verhogen true true 100 50 = 100 ∧
    art2_350_lid3_betaalt 100 80 30 true true = 110 ∧ art2_350_lid3_betaalt 100 120 30 true true = 130 ∧
    art2_350_lid3_betaalt 100 80 30 false true = 80 ∧ art2_350_lid3_betaalt 100 80 30 true false = 80 ∧
    art2_350_lid3_zekerheid true false = false ∧ art2_350_lid3_zekerheid false false = true ∧ art2_350_lid3_zekerheid true true = true ∧
    art2_350_lid3_geschil true false = false ∧ art2_350_lid3_geschil false true = false ∧ art2_350_lid3_geschil true true = true ∧
    art2_350_lid3_vergoeding true (some 9) = some 9 ∧ art2_350_lid3_vergoeding false (some 9) = none := by decide

/-- **Een schadevordering vraagt afwijzing én het oordeel dat het verzoek niet op redelijke grond is gedaan. Zij kan naar de gekozen en naar de eigen
woonplaats.** -/
theorem art2_350_lid2_grenzen : art2_350_lid2_schadevordering true true = true ∧ art2_350_lid2_schadevordering true false = false ∧
    art2_350_lid2_schadevordering false true = false ∧ art2_350_lid2_woonplaatsen "Assen" (some "Amsterdam") = ["Assen", "Amsterdam"] ∧
    art2_350_lid2_woonplaatsen "Assen" none = ["Assen"] := by decide

/-- **Voor een aanwijzing op verlangen van de verzoekers moet de goede gang van zaken haar vereisen; op verlangen van de onderzoekers niet. Steeds kan de ander
eerst zijn zienswijze geven, de rechtspersoon alleen als die is verschenen.** De raadsheer-commissaris wordt tegelijk met de onderzoekers benoemd. -/
theorem art2_350_aanwijzingen : art2_350_lid4_aanwijzingVerzoekers true true true = true ∧ art2_350_lid4_aanwijzingVerzoekers false true true = false ∧
    art2_350_lid4_aanwijzingVerzoekers true false true = false ∧ art2_350_lid4_aanwijzingVerzoekers true true false = false ∧
    art2_350_lid4_aanwijzingOnderzoekers true false false = true ∧ art2_350_lid4_aanwijzingOnderzoekers true true false = false ∧
    art2_350_lid4_aanwijzingOnderzoekers true true true = true ∧ art2_350_lid4_aanwijzingOnderzoekers false false false = false ∧
    art2_350_lid4_benoemd (some 5) none = false ∧ art2_350_lid4_benoemd (some 5) (some 6) = false ∧ art2_350_lid4_benoemd (some 5) (some 5) = true ∧
    art2_350_lid4_benoemd none none = true ∧ art2_350_lid4_beroep = .uitgesloten := by decide

/-- **De onderzoekers bepalen zelf welke stukken zij nodig achten, en bezittingen moeten worden getoond zodra zij het vragen, ook zonder die noodzaak.** Bij een
cv geldt dat alleen als de rechtspersoon er volledig aansprakelijke vennoot van is. -/
theorem art2_351_inzage : art2_351_lid1_inzage .rechtspersoon .gegevensdragers true false = true ∧
    art2_351_lid1_inzage .rechtspersoon .gegevensdragers false true = false ∧ art2_351_lid1_inzage .rechtspersoon .bezittingen false true = true ∧
    art2_351_lid1_inzage .rechtspersoon .bezittingen true false = false ∧ art2_351_lid1_inzage (.cvOfVof true) .bezittingen false true = true ∧
    art2_351_lid1_inzage (.cvOfVof false) .gegevensdragers true true = false := by decide

/-- **Wie nu bestuurder, commissaris of in dienst is, of het in het onderzochte tijdvak was, geeft desgevraagd de nodige inlichtingen. Bij een nauw verbonden
rechtspersoon geldt dat pas na een machtiging, en die vraagt een verzoek, noodzaak en verbondenheid.** -/
theorem art2_351_inlichtingen : art2_351_lid1_inlichtingsplicht true true true false = true ∧ art2_351_lid1_inlichtingsplicht true true false true = true ∧
    art2_351_lid1_inlichtingsplicht true true false false = false ∧ art2_351_lid1_inlichtingsplicht false true true false = false ∧
    art2_351_lid1_inlichtingsplicht true false true false = false ∧
    art2_351_lid1_inlichtingsplicht true true false (inOnderzochtTijdvak (some (10, 20)) 5 10) = true ∧
    art2_351_lid1_inlichtingsplicht true true false (inOnderzochtTijdvak (some (10, 20)) 5 9) = false ∧
    art2_351_lid1_inlichtingsplicht true true false (inOnderzochtTijdvak (some (10, 20)) 20 30) = true ∧
    art2_351_lid1_inlichtingsplicht true true false (inOnderzochtTijdvak (some (10, 20)) 21 30) = false ∧
    art2_351_lid1_inlichtingsplicht true true false (inOnderzochtTijdvak none 5 9) = true ∧
    art2_351_lid2_inlichtingen (art2_351_lid2_machtiging true true true) true true true false = true ∧
    art2_351_lid2_inlichtingen (art2_351_lid2_machtiging false true true) true true true false = false ∧
    art2_351_lid2_machtiging true false true = false ∧ art2_351_lid2_machtiging true true false = false ∧
    art2_351_lid2_inlichtingen true true true false false = false := by decide

/-- **Onderzoekers houden zich aan hun opdracht, wie in het verslag wordt genoemd mag reageren op wat hemzelf raakt, en het concept blijft geheim. De uitsluiting
van aansprakelijkheid vervalt alleen bij opzet of kennelijk grove miskenning.** -/
theorem art2_351_verslag : art2_351_lid3_toegestaan true = false ∧ art2_351_lid3_toegestaan false = true ∧
    art2_351_lid4_hoor true true false = false ∧ art2_351_lid4_hoor true true true = true ∧ art2_351_lid4_hoor true false false = true ∧
    art2_351_lid4_hoor false true false = true ∧ art2_351_lid4_geheim true = false ∧ art2_351_lid4_geheim false = true ∧
    art2_351_lid5_uitsluitingVervalt false false = false ∧ art2_351_lid5_uitsluitingVervalt true false = true ∧
    art2_351_lid5_uitsluitingVervalt false true = true := by decide

/-- **De raadsheer-commissaris geeft alleen bevelen op verzoek van de onderzoeker, na een weigering van wat die mocht zien. Een last tot binnentreden is er
alleen voor een woning of wat daarachter ligt; met instemming van de bewoner hoeft zij niet te worden vertoond.** -/
theorem art2_352_bevelen : let mag := art2_351_lid1_inzage .rechtspersoon .bezittingen false true
    art2_352_lid1_bevelen mag true true = true ∧ art2_352_lid1_bevelen mag true false = false ∧ art2_352_lid1_bevelen mag false true = false ∧
    art2_352_lid1_bevelen false true true = false ∧ art2_352_lid2_last true false = true ∧ art2_352_lid2_last false true = true ∧
    art2_352_lid2_last false false = false ∧ art2_352_lid2_binnentreden true false = false ∧ art2_352_lid2_binnentreden true true = true ∧
    art2_352_lid2_binnentreden false false = true := by decide

/-- **Alleen de onderzoekers vragen dit getuigenverhoor, met namen, adressen en feiten, en zij mogen erbij zijn en vragen stellen.** -/
theorem art2_352a_grenzen : art2_352a_verzoek true true true = true ∧ art2_352a_verzoek false true true = false ∧
    art2_352a_verzoek true false true = false ∧ art2_352a_verzoek true true false = false ∧ art2_352a_bijVerhoor true true = true ∧
    art2_352a_bijVerhoor false true = false ∧ art2_352a_bijVerhoor true false = false := by decide

/-- **Ook de advocaten van de verzoekers krijgen een exemplaar. Het verslag moet iets zeggen over het horen, ook als er niet is gehoord. De verzoekers en de
rechtspersoon horen altijd van de nederlegging; de Staatscourant komt er alleen op bevel bij.** -/
theorem art2_353_nederlegging : art2_353_lid2_exemplaar [] .advocatenVanVerzoekers = true ∧ art2_353_lid2_exemplaar [] .verzoekers = true ∧
    art2_353_lid2_exemplaar [] .advocaatGeneraal = true ∧ art2_353_lid2_exemplaar [] .rechtspersoon = true ∧ art2_353_lid2_exemplaar [] .ander = false ∧
    art2_353_lid1_voldaan true none = false ∧ art2_353_lid1_voldaan true (some false) = true ∧ art2_353_lid1_voldaan false (some true) = false ∧
    art2_353_lid4_berichten false = [.aanVerzoekers, .aanRechtspersoon] ∧
    art2_353_lid4_berichten true = [.aanVerzoekers, .aanRechtspersoon, .staatscourant] := by decide

/-- **De rechtspersoon mag uit het verslag meedelen, een ander alleen met machtiging of als het voor een ieder ter inzage ligt; inzage voor aangewezen personen
is niet genoeg. Een vakbond mag het ook aan de ondernemingsraad.** -/
theorem art2_353_mededelen : art2_353_lid3_mededelen .rechtspersoon .geen false false = true ∧ art2_353_lid3_mededelen .ander .geen false false = false ∧
    art2_353_lid3_mededelen .ander .aangewezenen false false = false ∧ art2_353_lid3_mededelen .ander .iedereen false false = true ∧
    art2_353_lid3_mededelen .ander .geen true false = true ∧ art2_353_lid3_mededelen .ander .geen false true = false ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers .geen false true = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers .geen false false = false ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers .iedereen false false = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers .geen true false = true := by decide

/-- **Verhaal kan alleen als de rechtspersoon het vraagt, en op ieder om zijn eigen reden.** -/
theorem art2_354_grenzen : art2_354_verhaal true true false = [.opVerzoekers] ∧ art2_354_verhaal false true true = [] ∧
    art2_354_verhaal true false true = [.opVerantwoordelijke] ∧ art2_354_verhaal true false false = [] ∧
    art2_354_verhaal true true true = [.opVerzoekers, .opVerantwoordelijke] := by decide

/-- **Voorzieningen komen er alleen na gebleken wanbeleid, als de ondernemingskamer ze geboden acht. Een ander dan de oorspronkelijke verzoeker moet zelf bevoegd
zijn én inzage hebben; de advocaat-generaal moet het openbaar belang dienen.** -/
theorem art2_355_lid1_grenzen : let anders := fun v i a => Wanbeleidverzoeker.mag .stichting (.ander v i a)
    anders .toegekend .iedereen false = true ∧ anders .toegekend .aangewezenen true = true ∧ anders .toegekend .aangewezenen false = false ∧
    anders .toegekend .geen true = false ∧ anders (.curator false) .iedereen true = false ∧ anders (.advocaatGeneraal true) .iedereen true = false ∧
    Wanbeleidverzoeker.mag .stichting (.advocaatGeneraal true) = true ∧ Wanbeleidverzoeker.mag .stichting (.advocaatGeneraal false) = false ∧
    art2_355_lid1_treffen .stichting true .oorspronkelijk true = true ∧ art2_355_lid1_treffen .stichting false .oorspronkelijk true = false ∧
    art2_355_lid1_treffen .stichting true .oorspronkelijk false = false ∧
    art2_355_lid1_treffen .stichting true (.advocaatGeneraal false) true = false := by decide

/-- **Het verzoek kan vanaf de dag van nederlegging, tot en met twee maanden daarna, en langer als die dag een weekend- of feestdag is.** 15 maart 2026 is een
zondag; 28 februari 2026 een zaterdag. -/
theorem art2_355_termijn : let tijdig := fun a b => art2_355_lid2_tijdig (Datum.nr a) (Datum.nr b)
    tijdig ⟨2026, 1, 15⟩ ⟨2026, 3, 16⟩ = true ∧ tijdig ⟨2026, 1, 15⟩ ⟨2026, 3, 17⟩ = false ∧ tijdig ⟨2026, 1, 31⟩ ⟨2026, 1, 31⟩ = true ∧
    tijdig ⟨2026, 1, 31⟩ ⟨2026, 1, 30⟩ = false ∧ tijdig ⟨2026, 1, 31⟩ ⟨2026, 3, 31⟩ = true ∧ tijdig ⟨2026, 1, 31⟩ ⟨2026, 4, 1⟩ = false ∧
    tijdig ⟨2025, 12, 31⟩ ⟨2026, 3, 2⟩ = true ∧ tijdig ⟨2025, 12, 31⟩ ⟨2026, 3, 3⟩ = false := by decide +kernel

/-- **Alleen een toezegging van de rechtspersoon zelf geeft aanhouding, en een einde aan het wanbeleid of minder gevolgen is allebei genoeg.** -/
theorem art2_355_lid5_grenzen : art2_355_lid5_aanhouden true true false = true ∧ art2_355_lid5_aanhouden true false true = true ∧
    art2_355_lid5_aanhouden true false false = false ∧ art2_355_lid5_aanhouden false true true = false := by decide

/-- **De bepaalde duur verandert op verzoek van de verzoekers, de rechtspersoon of de advocaat-generaal, langer of korter, maar niet op verzoek van een
ander.** -/
theorem art2_357_duur : art2_357_lid1_geldt 10 20 none 19 = true ∧ art2_357_lid1_geldt 10 20 none 20 = false ∧ art2_357_lid1_geldt 10 20 none 9 = false ∧ art2_357_lid1_geldt 10 20 none 10 = true ∧
    art2_357_lid1_geldt 10 20 (some (.rechtspersoon, 30)) 25 = true ∧ art2_357_lid1_geldt 10 20 (some (.verzoekers, 15)) 15 = false ∧
    art2_357_lid1_geldt 10 20 (some (.advocaatGeneraal, 30)) 29 = true ∧ art2_357_lid1_geldt 10 20 (some (.ander, 30)) 25 = false := by decide

/-- **De rechtspersoon kan een voorziening niet terugdraaien. Alleen een aangestelde bestuurder, commissaris of beheerder kan een beloning en een verslagplicht
krijgen, en verweerkosten alleen als dat is bepaald.** -/
theorem art2_357_aangestelden : art2_357_lid3_nietig true = true ∧ art2_357_lid3_nietig false = false ∧
    art2_357_lid4_beloning .tijdelijkeAanstelling (some 100) = 100 ∧ art2_357_lid4_beloning .tijdelijkeOverdrachtBeheer (some 100) = 100 ∧
    art2_357_lid4_beloning .functionarisSchorsen (some 100) = 0 ∧ art2_357_lid4_beloning .tijdelijkeAanstelling none = 0 ∧
    art2_357_lid5_verslag .tijdelijkeOverdrachtBeheer true = true ∧ art2_357_lid5_verslag .tijdelijkeAanstelling false = false ∧
    art2_357_lid5_verslag .ontbinding true = false ∧ art2_357_lid6_verweerkosten .tijdelijkeAanstelling true true true = true ∧ art2_357_lid6_verweerkosten .ontslag true true true = false ∧
    art2_357_lid6_verweerkosten .tijdelijkeAanstelling false true true = false ∧ art2_357_lid6_verweerkosten .tijdelijkeAanstelling true false true = false ∧
    art2_357_lid6_verweerkosten .tijdelijkeAanstelling true true false = false := by decide

/-- **Elk van de drie belangen houdt een ontbinding tegen, maar niet een andere voorziening.** -/
theorem art2_357_ontbinding : art2_357_lid7_uitspreken .ontbinding true false false = false ∧ art2_357_lid7_uitspreken .ontbinding false true false = false ∧
    art2_357_lid7_uitspreken .ontbinding false false true = false ∧ art2_357_lid7_uitspreken .ontbinding false false false = true ∧
    art2_357_lid7_uitspreken .functionarisSchorsen true true true = true := by decide

/-- **Een ontbinding is niet voorlopig uitvoerbaar, alle andere voorzieningen wel, op bevel. Zonder voorlopige uitvoerbaarheid wacht het handelsregister op kracht van
gewijsde.** -/
theorem art2_358_voorlopig : art2_358_lid1_voorlopig .ontbinding true = false ∧
    ([Enquetevoorziening.besluitSchorsen, .besluitVernietigen, .functionarisSchorsen, .ontslag, .tijdelijkeAanstelling, .tijdelijkeAfwijkingStatuten,
      .tijdelijkeOverdrachtBeheer].all (art2_358_lid1_voorlopig · true)) = true ∧
    art2_358_lid1_voorlopig .tijdelijkeAanstelling false = false ∧ art2_358_lid2_nederleggen false false = false ∧
    art2_358_lid2_nederleggen true false = true ∧ art2_358_lid2_nederleggen false true = true := by decide

/-- **In cassatie kan wie is verschenen, en de rechtspersoon altijd. Wie niet verscheen en niet de rechtspersoon is, kan het niet.** -/
theorem art2_359_cassatie : art2_359_lid1_cassatie true false = true ∧ art2_359_lid1_cassatie false true = true ∧
    art2_359_lid1_cassatie true true = true ∧ art2_359_lid1_cassatie false false = false := by decide

/-- **Een vergoeding die de ondernemingskamer toekende, hoeft na vernietiging niet terug.** -/
theorem art2_359_lid2_grenzen : art2_359_lid2_nietOnverschuldigd true true = true ∧ art2_359_lid2_nietOnverschuldigd true false = false ∧
    art2_359_lid2_nietOnverschuldigd false true = false := by decide

/-- **Een tijdelijke aanstelling door de ondernemingskamer telt niet mee voor de grenzen van art. 2:132a en 2:142a, en maakt de aangestelde niet mee
aansprakelijk (2:138, 2:248); ook de quotumregel van 2:142b lid 4 geldt er niet voor. Een schorsing doet dat niet, en wist een eerdere aanstelling
door de ondernemingskamer ook niet uit.** -/
theorem enquete_aanstelling_telt_niet : let aan := Enquetevoorziening.tijdelijkeAanstelling
    let sch := Enquetevoorziening.functionarisSchorsen
    telbareFuncties [aan.toezichtfunctie {}] = [] ∧ (telbareFuncties [sch.toezichtfunctie {}]).length = 1 ∧
    telbareFuncties [sch.toezichtfunctie (aan.toezichtfunctie {})] = [] ∧
    Aangesprokene.meeAansprakelijk (aan.aangesprokene {}) = false ∧ Aangesprokene.meeAansprakelijk (sch.aangesprokene {}) = true ∧
    Aangesprokene.meeAansprakelijk (sch.aangesprokene (aan.aangesprokene {})) = false ∧
    (aan.quotum { zittend := ⟨3, 0⟩, vrouw := false }).kan = true ∧ (sch.quotum { zittend := ⟨3, 0⟩, vrouw := false }).kan = false ∧
    (sch.quotum (aan.quotum { zittend := ⟨3, 0⟩, vrouw := false })).kan = true := by decide

/-- **Bij de uitkoop horen een of drie deskundigen en een maximum voor hun kosten, zodra de rechter hun bericht beveelt.** -/
theorem enquete_uitkoop_deskundigen : uitkoopdeskundigenGeregeld 2 (some 100) = false ∧ uitkoopdeskundigenGeregeld 3 (some 100) = true ∧
    uitkoopdeskundigenGeregeld 1 (some 100) = true ∧ uitkoopdeskundigenGeregeld 1 none = false := by decide

end Wetgeving.BurgerlijkWetboek
