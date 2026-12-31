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

Alle artikelen van deze afdeling (2:344 tot en met 2:359) zijn geldend in de XML (status `goed`); geen is vervallen. Artikel 2:359b
staat in afdeling 3 en is hier niet uitgewerkt; alleen 2:114b lid 4 (NvVergadering) verwijst ernaar.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:346 lid 1 onder b ("rechthebbenden zijn op een bedrag van aandelen ... tot een nominale waarde van € 225 000"): de letter zegt "tot",
  en leest dan als een plafond. Wij lezen het als een ondergrens, een alternatief naast het tiende deel ("ten minste"). Drie redenen: een
  plafond zou elke kleine aandeelhouder de bevoegdheid geven, en dan is het geen drempel meer; onderdelen a, c en d gebruiken "ten minste";
  en "of zoveel minder als de statuten bepalen" heeft alleen zin bij een ondergrens. Andere lezing: een plafond. `Enquetebelang.nominaal`
  telt de aandelen en certificaten van alle verzoekers samen.
- Art. 2:346 lid 1 onder d: "in afwijking van de onderdelen b en c" betekent dat op de beurs (`Notering.ruim`) alleen de honderdste of de
  slotkoers van € 20 miljoen telt, ook bij een kapitaal tot € 22,5 miljoen. Voor een niet-genoteerde nv of bv telt de slotkoers niet.
- "Zoveel minder als de statuten bepalen" (onderdelen a tot en met d): `statutair` is invoer: de verzoekers halen de lagere statutaire
  drempel. Het getal van die drempel is niet gemodelleerd.
- Art. 2:349a lid 2 ("een zodanige voorziening ... voor ten hoogste de duur van het geding"): een onmiddellijke voorziening is een van
  onderdelen a tot en met e van art. 2:356, niet ontbinding (onderdeel f). Reden: de tekst van lid 2 noemt de voorzieningen niet bij name, en
  een ontbinding kan niet gelden "voor ten hoogste de duur van het geding"; zij is van aard definitief. Dat is een lezing. Onderdelen a en b
  zijn ook niet tijdelijk van aard, maar art. 2:358 lid 1 noemt a tot en met e als de voorzieningen die de ondernemingskamer voorlopig ten
  uitvoer mag laten leggen, dus die houden we erin. Andere lezing: alle zes. `Enquetevoorziening.onmiddellijkMogelijk`.
- Art. 2:350 lid 3, eerste zin: die stelt alleen bij toewijzing een maximum vast. Over het geval van afwijzing zwijgt de zin; de regel beweert
  daar niets (geen "geen maximum"). Het bedrag zelf is invoer (`art2_350_lid3_vaststellen`).
- Art. 2:353 lid 1: de vermelding over 2:351 lid 4, tweede zin, is een eis aan de inhoud van het verslag. De tekst koppelt er geen gevolg aan
  voor de nederlegging, en de regel doet dat dus ook niet (`art2_353_lid1_inhoud`).
- Art. 2:355 lid 2 ("binnen twee maanden na nederlegging"): de termijn wordt uitgerekend met het Atw-model (`einddag`, art. 1 tot en met 4 Atw): de
  dag van nederlegging telt niet mee: dat volgt uit "na nederlegging" in lid 2 zelf. De Atw-tekst in de cache (BWBR0002448, art. 1 tot en met 4) bevat
  geen telregel voor de dag van de gebeurtenis; de niet-meetelling is de aanname van het model (`nominaleEinddag` laat de termijn beginnen op de
  dag na het beginpunt). Dat is een lezing, geen Atw-bron. Het verlengen volgt uit art. 1 lid 1 Atw: een einddag op een zaterdag, zondag of
  algemeen erkende feestdag verschuift naar de eerstvolgende dag die dat niet is (de termijn is vooruitgerekend, dus lid 2 geldt niet).
  Maanden klemmen op de laatste dag van de maand (`Kalender.plusMaanden`): 31 december plus twee maanden is 28 of 29 februari. Dat is een modelkeuze;
  de BW-tekst zegt er niets over.
- Art. 2:355 lid 5: de regel is een eigen regel (`art2_355_lid5_aanhouden`), niet die van 2:336a lid 5. Die noemt ook de vennootschap en
  aandeelhouders als degenen die maatregelen toezeggen; 2:355 lid 5 noemt alleen de rechtspersoon.
- Art. 2:359 lid 1 ("buiten de personen bedoeld in artikel 426 lid 1 Rv ... ongeacht of deze bij de ondernemingskamer is verschenen"): de
  rechtspersoon heeft cassatie, ook als zij niet verscheen.
- Art. 2:351 lid 2, tweede zin: de derde en vierde volzin van lid 1 (inlichtingsplicht) gelden "overeenkomstig" voor de nauw verbonden
  rechtspersoon. Lezing: die plicht hangt niet af van de machtiging uit de eerste zin, want die machtiging gaat over raadplegen en
  bezittingen, niet over inlichtingen (`art2_351_lid2_inlichtingen`). Andere lezing: de plicht geldt pas na machtiging.
- Art. 2:349 lid 1: de rechtspersoon die het verzoek doet, en de curator (art. 2:346 lid 3), zijn vrijgesteld van de eis van vooraf
  kenbaar gemaakte bezwaren. De curator is vrijgesteld van het hele artikel; de rechtspersoon alleen van die eis. De advocaat-generaal
  is niet vrijgesteld.

Open, en niet als regel uitgewerkt:
- Art. 2:345 lid 1 en 2:346 lid 1: de omvang van het onderzoek (geheel, een gedeelte, een tijdvak, en het beleid van een cv of vof waarvan de
  rechtspersoon volledig aansprakelijk vennoot is) is niet gemodelleerd; de bevoegdheid geldt voor het gevraagde onderzoek.
- Art. 2:349 lid 1 ("zodanige termijn ... redelijkerwijs de gelegenheid"): een open norm; `termijnVerlopen` is invoer.
- Art. 2:349 lid 2, tweede zin, en lid 1, laatste zin: de mededelingsplicht van de advocaat-generaal en de kennisgeving van de
  rechtspersoon zijn geen voorwaarde voor ontvankelijkheid. De kennisgeving van de rechtspersoon is wel gemodelleerd
  (`art2_349_lid1_kennisgeving`); die van de advocaat-generaal niet.
- Art. 2:349a lid 1, vierde zin ("ambtshalve getuigen en deskundigen horen"): een discretionaire bevoegdheid zonder voorwaarde; geen regel.
- Art. 2:349a lid 3, laatste zin ("binnen een redelijke termijn"): geen regel.
- Art. 2:350 lid 3, derde zin (vergoeding van de onderzoekers) en vijfde zin (zekerheid): discretionair, geen regel.
- Art. 2:345 lid 2, tweede zin, tweede deel (de rechtspersoon moet inlichtingen geven en inzage verlenen): geen regel; `art2_345_lid2_voorbereiding`
  modelleert alleen de advocaat-generaal.
- Art. 2:350 lid 2 en 2:354: de woonplaats die de verzoeker heeft gekozen geldt als zijn woonplaats voor de vordering: geen regel.
- Art. 2:353 lid 2, laatste zin en lid 4 (ter inzage; Staatscourant): geen regel.
- Art. 2:357 lid 1 en lid 2 (de geldingsduur bepalen en de gevolgen regelen): discretionaire bevoegdheden zonder eigen voorwaarde; geen regel.
- Art. 2:350 lid 3, vierde zin, eerste deel ("de rechtspersoon betaalt de kosten van het onderzoek"): geen regel; alleen de verweerkosten
  (`art2_350_lid3_verweer`) zijn gemodelleerd.
- Art. 2:352a, tweede zin (de onderzoekers mogen bij het verhoor aanwezig zijn en vragen stellen): geen regel.
- Art. 2:357 lid 7 ("belang van de leden of aandeelhouders ... of het openbaar belang"): het belang dat zich verzet is invoer.
- Art. 2:358 lid 2 (handelsregister): de nederlegging is een handeling van de griffier; het register is niet gemodelleerd.
- Art. 2:348 en 2:355 lid 4 noemen de ECB; het toezicht van de ECB berust op verordening (EU) 1024/2013. Die staat niet in Lean
  (volgens de README van het BW; niet opnieuw gezocht). `EnqueteToezichthouder.ecb` is alleen een keuze van de toezichthouder.

Koppelingen aan bestaande regels (zie de README van het BW):
- Art. 2:349a lid 2 en 2:356 onder c ("tijdelijke aanstelling ... niet als benoeming"): `Enquetevoorziening.toezichtfunctie` (NvBestuur,
  2:132a en 2:142a, en via die regels 2:242a, 2:252a, 2:297a, 2:297b), `Enquetevoorziening.quotum` (NvToezicht, 2:142b lid 4) en
  `Enquetevoorziening.aangesprokene` (NvBestuur, 2:138 lid 7 en 2:248 lid 7). De stelling `enquete_aanstelling_telt_niet` bewijst het.
- Art. 2:349a lid 1, tweede tot en met derde zin: `art2_336a_lid4_verweerschrift` en `art2_349a_lid1_verschijning` gelden ook voor 2:114b
  lid 4 (de bedenktijd) en 2:355 lid 3. Lezing: 2:336a lid 4 zegt "aanvang van de mondelinge behandeling", 2:349a lid 1 alleen "aanvang van
  de behandeling". De regel rekent alleen met een tijdstip, en wij lezen "behandeling" in 2:349a en 2:114b als de mondelinge behandeling,
  zoals in 2:336a. Andere lezing: ook een eerdere, schriftelijke behandeling.
- Art. 2:349a lid 2 ("Artikel 357 lid 6 is van overeenkomstige toepassing"): `art2_357_lid6_verweerkosten` hangt aan 2:349a lid 2 (attribute).
- Art. 2:350 lid 3, eerste zin, en art. 2:351 en 2:352: de uitkoopdeskundigen van 2:92a lid 5 en 2:201a lid 5 (`uitkoopdeskundigeKostenregel`,
  de stelling `enquete_uitkoop_deskundigen`).
- Art. 2:355 lid 2: `Wetgeving.AlgemeneTermijnenwet.einddag` (Atw-model, art. 1 tot en met 4) rekent de termijn in maanden uit.

Eigen-BW verwijzingen naar artikelen zonder regel (geen `vereist`; zie de README-tabel "Verwijzingen binnen het BW"):
- Art. 2:71 lid 3 verwijst naar 2:351 en 2:352 voor de schadeloosstelling bij omzetting; 2:71 heeft nog geen regel.
- Art. 2:346 lid 2 verwijst naar 2:129a en 2:239a: 2:129a heeft een regel (Bestuurstaken.lean), 2:239a nog niet. Het regime is invoer.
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
  /-- a: schorsing of vernietiging van een besluit van de bestuurders, de commissarissen, de algemene vergadering of een ander orgaan. -/
  | besluitSchorsenOfVernietigen
  /-- b: schorsing of ontslag van een of meer bestuurders of commissarissen. -/
  | schorsenOfOntslag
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

/-- Art. 2:349a lid 2 (lezing, zie de kop): een onmiddellijke voorziening voor ten hoogste de duur van het geding is een van a tot en met e.
Dezelfde reeks als 2:358 lid 1, omdat zo'n voorziening tijdelijk is en een ontbinding dat niet is. -/
@[artikel "2:349a" 2]
def Enquetevoorziening.onmiddellijkMogelijk (v : Enquetevoorziening) : Bool := v.voorlopigUitvoerbaar

/-- Art. 2:349a lid 2 en 2:356 onder c: een tijdelijke aanstelling door de ondernemingskamer. Het is de enige voorziening die een bestuurder of
commissaris "door de ondernemingskamer aangesteld" maakt. -/
@[artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.doorOKAangesteld (v : Enquetevoorziening) : Bool := v == .tijdelijkeAanstelling

/-- De flag `tijdelijkDoorOndernemingskamer` van een toezichtfunctie (art. 2:132a en 2:142a, in NvBestuur) krijgt haar waarde uit de voorziening.
Een tijdelijke aanstelling telt niet als benoeming; een schorsing of ontslag doet dat niet. -/
@[artikel "2:132a" 2, artikel "2:142a" 2, artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.toezichtfunctie (v : Enquetevoorziening) (f : Toezichtfunctie) : Toezichtfunctie :=
  { f with tijdelijkDoorOndernemingskamer := v.doorOKAangesteld }

/-- De flag van art. 2:142b lid 4 (NvToezicht): een tijdelijke aanstelling door de ondernemingskamer is geen benoeming. -/
@[artikel "2:142b" 4, artikel "2:356", artikel "2:349a" 2]
def Enquetevoorziening.quotum (v : Enquetevoorziening) (q : Quotumbenoeming) : Quotumbenoeming :=
  { q with tijdelijkDoorOndernemingskamer := v.doorOKAangesteld }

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

/-- **Een coöperatie, een nv of een bv valt er altijd onder; een stichting of vereniging alleen als zij een onderneming met ondernemingsraad drijft.** -/
theorem art2_344_kringen : art2_344_van .cooperatie false false = true ∧ art2_344_van .naamlozeVennootschap false false = true ∧
    art2_344_van .stichting false true = false ∧ art2_344_van .stichting true true = true ∧
    art2_344_van .vereniging true false = false ∧ art2_344_van .vereniging true true = true ∧
    art2_344_van .natuurlijkPersoon true true = false := by decide

/-! ## Het verzoek om een onderzoek (art. 2:345) -/

/-- Art. 2:345 lid 1: de ondernemingskamer kan op schriftelijk verzoek van wie daartoe bevoegd is (art. 2:346 en 2:347) een onderzoek instellen,
als het verzoek ontvankelijk is (art. 2:349). Zie de kop voor de omvang van het onderzoek. -/
@[artikel "2:345" 1]
def art2_345_lid1_kanBenoemen (bevoegdeVerzoeker ontvankelijk : Bool) : Bool := bevoegdeVerzoeker && ontvankelijk

/-- Art. 2:345 lid 2, eerste zin: de advocaat-generaal kan om redenen van openbaar belang een verzoek doen (`openbaarBelang`: dat oordeel is invoer). -/
@[artikel "2:345" 2]
def art2_345_lid2_ag (openbaarBelang : Bool) : Bool := openbaarBelang

/-- Art. 2:345 lid 2, tweede zin: de advocaat-generaal kan ter voorbereiding van zijn verzoek een of meer deskundigen belasten met het inwinnen van
inlichtingen over het beleid en de gang van zaken. `ag`: het is de advocaat-generaal; `voorbereiding`: hij doet dat ter voorbereiding van een verzoek.
De plicht van de rechtspersoon om die inlichtingen te geven en inzage te verlenen is niet gemodelleerd (zie de kop). -/
@[artikel "2:345" 2]
def art2_345_lid2_voorbereiding (ag voorbereiding : Bool) : Bool := ag && voorbereiding

/-! ## Wie mag verzoeken (art. 2:346–2:347) -/

/-- De leden van een vereniging, coöperatie of onderlinge waarborgmaatschappij en wat zij samen vertegenwoordigen (art. 2:346 lid 1 onder a). -/
structure Ledenbelang where
  ledental : Nat
  verzoekers : Nat
  stemmenTotaal : Nat
  stemmenVerzoekers : Nat
  deriving DecidableEq, Repr

/-- Het geplaatste kapitaal van een nv of bv, en wat de verzoekers samen hebben (art. 2:346 lid 1 onder b tot en met d). Bedragen in euro:
`nominaal` is het nominale bedrag van de aandelen of certificaten van de verzoekers; `slotwaarde` hun waarde volgens de slotkoers. -/
structure Enquetebelang where
  geplaatst : Nat
  nominaal : Nat
  slotwaarde : Nat
  deriving DecidableEq, Repr

/-- De grens van art. 2:346 lid 1 onder b en c: € 22,5 miljoen geplaatst kapitaal. -/
@[artikel "2:346" 1]
def enqueteKapitaalGrens : Nat := 22500000

/-- Art. 2:346 lid 1 onder a: ten minste 300 leden, of zoveel leden als een tiende van het ledental, of zoveel als een tiende van de stemmen;
of zoveel minder als de statuten bepalen. `statutair`: de verzoekers halen die lagere drempel. -/
@[artikel "2:346" 1]
def art2_346_lid1_a (l : Ledenbelang) (statutair : Bool) : Bool :=
  decide (300 ≤ l.verzoekers) || decide (l.ledental ≤ 10 * l.verzoekers) || decide (l.stemmenTotaal ≤ 10 * l.stemmenVerzoekers) || statutair

/-- Art. 2:346 lid 1 onder b: een nv of bv met een geplaatst kapitaal van ten hoogste € 22,5 miljoen: een tiende van het kapitaal, of aandelen met
een nominaal bedrag van € 225 000 (lezing: een ondergrens, zie de kop), of zoveel minder als de statuten bepalen. -/
@[artikel "2:346" 1]
def art2_346_lid1_b (e : Enquetebelang) (statutair : Bool) : Bool :=
  decide (e.geplaatst ≤ enqueteKapitaalGrens) && (decide (e.geplaatst ≤ 10 * e.nominaal) || decide (225000 ≤ e.nominaal) || statutair)

/-- Art. 2:346 lid 1 onder c: een nv of bv met meer dan € 22,5 miljoen geplaatst kapitaal: een honderdste van het kapitaal, of zoveel minder als de
statuten bepalen. -/
@[artikel "2:346" 1]
def art2_346_lid1_c (e : Enquetebelang) (statutair : Bool) : Bool :=
  decide (enqueteKapitaalGrens < e.geplaatst) && (decide (e.geplaatst ≤ 100 * e.nominaal) || statutair)

/-- Art. 2:346 lid 1 onder d: voor een nv of bv waarvan de aandelen of certificaten op een gereglementeerde markt, een multilaterale handelsfaciliteit
of een vergelijkbaar systeem buiten de EU zijn toegelaten, in plaats van b en c: een honderdste van het kapitaal, of een waarde van € 20 miljoen
volgens de slotkoers van de laatste handelsdag, of zoveel minder als de statuten bepalen. -/
@[artikel "2:346" 1]
def art2_346_lid1_d (e : Enquetebelang) (statutair : Bool) : Bool :=
  decide (e.geplaatst ≤ 100 * e.nominaal) || decide (20000000 ≤ e.slotwaarde) || statutair

/-- Wie het verzoek om een onderzoek mag indienen, en op welke grond (art. 2:346 lid 1 onder a tot en met f). -/
inductive Enqueteverzoeker where
  /-- a: de leden van een vereniging, coöperatie of onderlinge waarborgmaatschappij. -/
  | leden (l : Ledenbelang) (statutair : Bool)
  /-- b tot en met d: de houders van aandelen of certificaten van een nv of bv. `notering`: of die op een beurs of in de ruime kring zijn toegelaten. -/
  | aandeelhouders (notering : Notering) (e : Enquetebelang) (statutair : Bool)
  /-- e: de rechtspersoon als bedoeld in art. 2:344 zelf. -/
  | rechtspersoon
  /-- f: wie daartoe bij de statuten of bij overeenkomst met de rechtspersoon de bevoegdheid heeft. -/
  | toegekend
  deriving DecidableEq, Repr

/-- Art. 2:346 lid 1: bevoegd om een verzoek in te dienen. Voor de aandeelhouders van een nv of bv geldt onderdeel d als de aandelen op een beurs of
in de ruime kring zijn toegelaten, anders b of c. -/
@[artikel "2:346" 1]
def Enqueteverzoeker.bevoegd : Enqueteverzoeker → Bool
  | .leden l statutair => art2_346_lid1_a l statutair
  | .aandeelhouders n e statutair => if n.ruim then art2_346_lid1_d e statutair else art2_346_lid1_b e statutair || art2_346_lid1_c e statutair
  | .rechtspersoon => true
  | .toegekend => true

/-- Art. 2:346 lid 2: namens de rechtspersoon kan de raad van commissarissen (of een ander toezichthoudend orgaan) het verzoek indienen; als art. 2:129a
of 2:239a van toepassing is, ook een niet-uitvoerend bestuurder. `toezichthouder`: de indiener is de raad of het toezichthoudend orgaan. -/
@[artikel "2:346" 2]
def art2_346_lid2_namens (toezichthouder regime129a239a nietUitvoerendBestuurder : Bool) : Bool :=
  toezichthouder || (regime129a239a && nietUitvoerendBestuurder)

/-- Art. 2:346 lid 3: bij faillissement kan de curator het verzoek indienen; art. 2:349 is dan niet van toepassing. -/
@[artikel "2:346" 3]
def art2_346_lid3_curator (faillissement curator : Bool) : Bool := faillissement && curator

/-- Art. 2:347: een vereniging van werknemers is bevoegd als zij werknemers van de onderneming onder haar leden telt, ten minste twee jaar volledige
rechtsbevoegdheid heeft, statutair de belangen van werknemers behartigt en als zodanig in de bedrijfstak of onderneming werkzaam is.
`jaren`: de jaren volledige rechtsbevoegdheid. -/
@[artikel "2:347"]
def art2_347_bevoegd (werknemersLeden : Bool) (jaren : Nat) (statutairDoel werkzaam : Bool) : Bool :=
  werknemersLeden && decide (2 ≤ jaren) && statutairDoel && werkzaam

/-- Art. 2:348: staat de rechtspersoon wegens haar bedrijf onder toezicht van De Nederlandsche Bank, de Autoriteit Financiële Markten of de Europese
Centrale Bank, dan krijgt die instelling een afschrift van het verzoekschrift. `Option`: `none` is geen toezicht, dus geen afschrift. -/
@[artikel "2:348"]
def art2_348_afschrift (toezicht : Option EnqueteToezichthouder) : Option EnqueteToezichthouder := toezicht

/-! ## Ontvankelijkheid (art. 2:349) -/

/-- Art. 2:349 lid 1, eerste zin: de verzoekers en de advocaat-generaal zijn niet ontvankelijk, tenzij zij vooraf schriftelijk hun bezwaren aan het bestuur
en de raad van commissarissen kenbaar hebben gemaakt en daarna een zodanige termijn is verlopen dat de rechtspersoon die bezwaren had kunnen onderzoeken.
`vrijgesteld`: het verzoek is van de rechtspersoon (de tweede zin) of van de curator (art. 2:346 lid 3). `termijnVerlopen`: invoer. -/
@[artikel "2:349" 1]
def art2_349_lid1_ontvankelijk (vrijgesteld bezwaarKenbaar termijnVerlopen : Bool) : Bool :=
  vrijgesteld || (bezwaarKenbaar && termijnVerlopen)

/-- Waarvan de rechtspersoon de raad van commissarissen, het bestuur of de ondernemingsraad op de hoogte moet stellen (art. 2:349 lid 1, laatste zin). -/
inductive EnqueteKennisgeving where
  /-- Het voornemen om het verzoek in te dienen: de raad van commissarissen. -/
  | voornemenAanRaad
  /-- Het indienen: het bestuur en de ondernemingsraad. -/
  | indienenAanBestuurEnOndernemingsraad
  deriving DecidableEq, Repr

/-- Art. 2:349 lid 1, laatste zin: als de rechtspersoon zelf het verzoek doet, stelt zij zo spoedig mogelijk de raad van commissarissen op de hoogte van het
voornemen, en het bestuur en de ondernemingsraad van het indienen. `voornemen`: het gaat om het voornemen (anders om het indienen). -/
@[artikel "2:349" 1]
def art2_349_lid1_kennisgeving (doorRechtspersoon voornemen : Bool) : Option EnqueteKennisgeving :=
  if !doorRechtspersoon then none else if voornemen then some .voornemenAanRaad else some .indienenAanBestuurEnOndernemingsraad

/-- Art. 2:349 lid 2, eerste zin: een vereniging van werknemers is niet ontvankelijk als zij niet tevoren de ondernemingsraad in de gelegenheid heeft gesteld
zijn gevoelen te geven. `orGehoord`: dat is gebeurd. -/
@[artikel "2:349" 2]
def art2_349_lid2_ontvankelijk (werknemersvereniging orGehoord : Bool) : Bool := !werknemersvereniging || orGehoord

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

-- Art. 2:349a lid 1, tweede zin: in afwijking van art. 282 lid 1 Rv kan iedere belanghebbende een verweerschrift indienen tot een tijdstip dat de
-- ondernemingskamer bepaalt, voor de behandeling. Het is dezelfde regel als art. 2:336a lid 4 (Geschillenregeling.lean); hier gehangen aan 2:349a lid 1,
-- aan 2:114b lid 4 (de bedenktijd) en aan 2:355 lid 3. Lezing: 2:336a lid 4 zegt "aanvang van de mondelinge behandeling", 2:349a lid 1 alleen
-- "aanvang van de behandeling". De regel rekent alleen met een tijdstip; "behandeling" lezen wij als de mondelinge behandeling, zoals in 2:336a.
attribute [artikel "2:349a" 1, artikel "2:114b" 4, artikel "2:355" 3] art2_336a_lid4_verweerschrift
attribute [artikel "2:114b" 4, artikel "2:355" 3] art2_349a_lid1_verschijning

/-- Art. 2:349a lid 2: in elke stand van het geding kan de ondernemingskamer, op verzoek van de indiener van het verzoek (art. 2:345), een onmiddellijke
voorziening treffen als die gelet op de belangen van de rechtspersoon of het belang van het onderzoek vereist is. `onmiddellijkVereist`: dat oordeel is
invoer. De voorziening geldt voor ten hoogste de duur van het geding; art. 2:357 lid 6 geldt overeenkomstig. -/
@[artikel "2:349a" 2]
def art2_349a_lid2_kan (indiener onmiddellijkVereist : Bool) (v : Enquetevoorziening) : Bool :=
  indiener && onmiddellijkVereist && v.onmiddellijkMogelijk

/-- Art. 2:349a lid 3: is er nog geen onderzoek gelast, dan wordt een onmiddellijke voorziening alleen getroffen bij gegronde redenen om aan een juist
beleid te twijfelen. `onderzoekGelast`: er is al een onderzoek gelast; dan is die eis er niet. -/
@[artikel "2:349a" 3]
def art2_349a_lid3_voorlopig (onderzoekGelast gegrondeTwijfel : Bool) : Bool := onderzoekGelast || gegrondeTwijfel

/-- Art. 2:350 lid 1: de ondernemingskamer wijst het verzoek alleen toe bij gegronde redenen om aan een juist beleid of een juiste gang van zaken te
twijfelen. `gegrond`: die redenen zijn er. -/
@[artikel "2:350" 1]
def art2_350_lid1_toewijzen (gegrond : Bool) : Bool := gegrond

/-- Art. 2:350 lid 2: wijst de ondernemingskamer het verzoek af en oordeelt zij het niet op redelijke grond gedaan, dan kan de rechtspersoon van de
verzoekers schadevergoeding vorderen. -/
@[artikel "2:350" 2]
def art2_350_lid2_schadevordering (afgewezen nietOpRedelijkeGrond : Bool) : Bool := afgewezen && nietOpRedelijkeGrond

/-- Art. 2:350 lid 3, eerste zin: wordt het verzoek toegewezen, dan stelt de ondernemingskamer het bedrag vast dat het onderzoek ten hoogste mag kosten.
`toegewezen`: het verzoek is toegewezen; dan stelt de zin een maximum vast (het bedrag is invoer). Over het geval van afwijzing zegt de zin niets;
die gevallen worden hier niet beweerd. -/
@[artikel "2:350" 3]
def art2_350_lid3_vaststellen (toegewezen : Bool) : Bool := toegewezen

/-- Art. 2:350 lid 3, tweede zin: hangende het onderzoek kan het maximum op verzoek van de benoemde personen omhoog, maar alleen na verhoor, althans
oproeping van de oorspronkelijke verzoekers. `verzocht`: de benoemde personen hebben het gevraagd; `gehoordOfOpgeroepen`: dat is gebeurd;
`vastgesteld`: er is een maximum vastgesteld (eerste zin). -/
@[artikel "2:350" 3]
def art2_350_lid3_verhogen (verzocht gehoordOfOpgeroepen vastgesteld : Bool) : Bool :=
  verzocht && gehoordOfOpgeroepen && vastgesteld

/-- Art. 2:350 lid 3, vierde zin, tweede deel: de rechtspersoon betaalt de redelijke en in redelijkheid gemaakte kosten van verweer van de onderzoekers,
terzake de vaststelling van aansprakelijkheid vanwege het onderzoek of het verslag. Niet gemodelleerd: de betaling van de kosten van het onderzoek
zelf (vierde zin, eerste deel) en de zekerheid (vijfde zin). -/
@[artikel "2:350" 3]
def art2_350_lid3_verweer (redelijkEnGemaakt terzakeVanAansprakelijkheid : Bool) : Bool := redelijkEnGemaakt && terzakeVanAansprakelijkheid

/-- Art. 2:350 lid 4, tweede zin: de raadsheer-commissaris kan aanwijzingen geven over de uitvoering van het onderzoek, als de goede gang van zaken dat
vereist en de verzoekers of belanghebbenden dat verlangen. Hij beslist pas nadat de onderzoekers hun zienswijze hebben kunnen geven.
`zienswijzeGegeven`: dat is gebeurd. -/
@[artikel "2:350" 4]
def art2_350_lid4_aanwijzingVerzoekers (goedeGangVereist verlangd zienswijzeGegeven : Bool) : Bool :=
  goedeGangVereist && verlangd && zienswijzeGegeven

/-- Art. 2:350 lid 4, vierde en vijfde zin: de raadsheer-commissaris kan ook de onderzoekers op hun verlangen een aanwijzing geven. Daarvoor is geen goede
gang van zaken nodig. Hij beslist pas nadat de rechtspersoon zijn zienswijze heeft kunnen geven, maar alleen als die in de procedure is verschenen.
`rechtspersoonVerschenen`: de rechtspersoon is verschenen; `zienswijzeRechtspersoon`: hij heeft zijn zienswijze kunnen geven. -/
@[artikel "2:350" 4]
def art2_350_lid4_aanwijzingOnderzoekers (verlangd rechtspersoonVerschenen zienswijzeRechtspersoon : Bool) : Bool :=
  verlangd && (!rechtspersoonVerschenen || zienswijzeRechtspersoon)

/-- Art. 2:350 lid 4, laatste zin: tegen beslissingen van de raadsheer-commissaris staat geen beroep in cassatie open. -/
@[artikel "2:350" 4]
def art2_350_lid4_beroep : HogereVoorziening := .uitgesloten

/-! ## De bevoegdheden van de onderzoekers (art. 2:351, 2:352, 2:352a) -/

/-- Art. 2:351 lid 1, eerste zin: de onderzoekers mogen de boeken, bescheiden en andere gegevensdragers raadplegen waarvan zij de kennisneming voor hun
taak nodig achten, en de bezittingen moeten hun desgevraagd worden getoond. `nodig`: de kennisneming is nodig. -/
@[artikel "2:351" 1]
def art2_351_lid1_inzage (nodig : Bool) : Bool := nodig

/-- Art. 2:351 lid 1, derde zin: wie bestuurder, commissaris of in dienst is van de rechtspersoon of van de vennootschap van art. 2:345 lid 1, moet
desgevraagd alle nodige inlichtingen verstrekken. Eenzelfde plicht rust op wie dat in het tijdvak van het onderzoek was. `nu`: hij is het nu;
`wasDat` en `gedurendeHetTijdvak`: hij was het, in het tijdvak van het onderzoek. -/
@[artikel "2:351" 1]
def art2_351_lid1_inlichtingsplicht (nu wasDat gedurendeHetTijdvak : Bool) : Bool := nu || (wasDat && gedurendeHetTijdvak)

/-- Art. 2:351 lid 2: de ondernemingskamer kan de onderzoekers, op hun verzoek en als dat voor hun taak nodig is, machtigen tot raadpleging bij een nauw
verbonden rechtspersoon. -/
@[artikel "2:351" 2]
def art2_351_lid2_machtiging (verzocht nodig nauwVerbonden : Bool) : Bool := verzocht && nodig && nauwVerbonden

/-- Art. 2:351 lid 2, tweede zin: de derde en vierde volzin van lid 1 zijn van overeenkomstige toepassing op de nauw verbonden rechtspersoon. Zijn
bestuurders, commissarissen en personeel moeten dus inlichtingen geven, en ook wie dat in het tijdvak van het onderzoek was (zie de kop voor de lezing
over de machtiging). `nauwVerbonden`: het gaat om zo'n rechtspersoon; de overige argumenten zoals in lid 1. -/
@[artikel "2:351" 2]
def art2_351_lid2_inlichtingen (nauwVerbonden nu wasDat gedurendeHetTijdvak : Bool) : Bool :=
  nauwVerbonden && art2_351_lid1_inlichtingsplicht nu wasDat gedurendeHetTijdvak

/-- Art. 2:351 lid 3: wat de onderzoekers bij het onderzoek vernemen, mogen zij niet verder bekendmaken dan hun opdracht meebrengt.
`verderDanOpdracht`: de bekendmaking gaat verder dan dat. De regel is `true` als zij mag. -/
@[artikel "2:351" 3]
def art2_351_lid3_toegestaan (verderDanOpdracht : Bool) : Bool := !verderDanOpdracht

/-- Art. 2:351 lid 4, eerste en tweede zin: de onderzoekers stellen een verslag op. Wie daarin wordt genoemd, krijgt de gelegenheid om op te merken over
wezenlijke bevindingen die op hem betrekking hebben. `genoemdEnWezenlijk`: hij wordt zo genoemd; `gelegenheid`: hij heeft die gekregen. -/
@[artikel "2:351" 4]
def art2_351_lid4_hoor (genoemdEnWezenlijk gelegenheid : Bool) : Bool := !genoemdEnWezenlijk || gelegenheid

/-- Art. 2:351 lid 4, derde zin: niemand mag mededelingen doen uit de inhoud van het concept-verslag, of uit het deel dat hem ter voldoening aan de
tweede zin is voorgelegd. `uitConceptOfVoorgelegdDeel`: de mededeling komt daaruit. De regel is `true` als zij mag. -/
@[artikel "2:351" 4]
def art2_351_lid4_geheim (uitConceptOfVoorgelegdDeel : Bool) : Bool := !uitConceptOfVoorgelegdDeel

/-- Art. 2:351 lid 5: de onderzoekers zijn niet aansprakelijk voor schade door het verslag, tenzij zij opzettelijk onbehoorlijk hebben gehandeld, of met
kennelijk grove miskenning van wat een behoorlijke taakvervulling meebrengt. -/
@[artikel "2:351" 5]
def art2_351_lid5_aansprakelijk (opzettelijkOnbehoorlijk kennelijkGroveMiskenning : Bool) : Bool := opzettelijkOnbehoorlijk || kennelijkGroveMiskenning

/-- Art. 2:352 lid 1: wordt een onderzoeker de inzage of het tonen van de bezittingen geweigerd, dan geeft de raadsheer-commissaris (art. 2:350 lid 4) op zijn
verzoek de nodige bevelen. `geweigerd`: dat is gebeurd. -/
@[artikel "2:352" 1]
def art2_352_lid1_bevelen (geweigerd : Bool) : Bool := geweigerd

/-- Art. 2:352 lid 2: de bevelen kunnen de openbare macht bijstand laten verlenen en een last tot binnentreden van een woning inhouden. Een woning wordt
niet tegen de wil van de bewoner binnengetreden dan na vertoon van de last van de raadsheer-commissaris. `zonderToestemming`: de bewoner wil het niet. -/
@[artikel "2:352" 2]
def art2_352_lid2_woning (woning zonderToestemming lastVertoond : Bool) : Bool := !(woning && zonderToestemming) || lastVertoond

/-- Art. 2:352a: de onderzoekers kunnen de ondernemingskamer verzoeken één of meer personen als getuigen te horen. Het verzoek noemt hun namen en adressen en
de feiten waarover zij moeten worden gehoord. -/
@[artikel "2:352a"]
def art2_352a_verzoek (namenEnAdressen feiten : Bool) : Bool := namenEnAdressen && feiten

-- De uitkoopdeskundigen van 2:92a lid 5 en 2:201a lid 5 hebben dezelfde bevoegdheden en verantwoordelijkheid als de onderzoekers van 2:351 en 2:352,
-- en de eerste drie zinnen van 2:350 lid 3 gelden voor hen. Hier gehangen aan de regels van die artikelen.
attribute [artikel "2:92a" 5, artikel "2:201a" 5] art2_351_lid1_inzage art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging
  art2_351_lid3_toegestaan art2_351_lid4_hoor art2_351_lid4_geheim art2_351_lid5_aansprakelijk art2_352_lid1_bevelen art2_352_lid2_woning
  art2_350_lid3_verhogen

/-! ## Het verslag (art. 2:353) -/

/-- Art. 2:353 lid 1: uit het verslag moet blijken of aan art. 2:351 lid 4, tweede zin, is voldaan. Dit is een eis aan de inhoud van het verslag.
`vermeld`: `none` als het er niet in staat. De tekst koppelt geen gevolg aan een verslag zonder die vermelding; de nederlegging hangt er dus niet van af. -/
@[artikel "2:353" 1]
def art2_353_lid1_inhoud (vermeld : Option Bool) : Bool := vermeld.isSome

/-- Wie een exemplaar van het verslag krijgt (art. 2:353 lid 2, eerste zin). -/
inductive Verslagontvanger where
  | advocaatGeneraal
  | rechtspersoon
  | verzoekers
  | toezichthouder
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 2: de advocaat-generaal, de rechtspersoon, de verzoekers en hun advocaten krijgen een exemplaar; de toezichthouder van art. 2:348 ook
als er toezicht is. `onderToezicht`: de rechtspersoon staat onder toezicht. -/
@[artikel "2:353" 2]
def art2_353_lid2_exemplaar (w : Verslagontvanger) (onderToezicht : Bool) : Bool :=
  match w with
  | .toezichthouder => onderToezicht
  | _ => true

/-- Wie mededelingen mag doen uit het verslag (art. 2:353 lid 3). -/
inductive Verslagmededeler where
  | rechtspersoon
  | verenigingVanWerknemers
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:353 lid 3: aan derden mag niemand dan de rechtspersoon mededelingen doen uit het verslag, behalve als het voor een ieder ter inzage ligt of de
voorzitter van de ondernemingskamer hem daartoe heeft gemachtigd. Een vereniging van werknemers mag zonder machtiging mededelen aan de ondernemingsraad.
`voorIedereen`: het verslag ligt voor een ieder ter inzage; `machtiging`: die is er; `aanOndernemingsraad`: de mededeling gaat naar die raad. -/
@[artikel "2:353" 3]
def art2_353_lid3_mededelen (wie : Verslagmededeler) (voorIedereen machtiging aanOndernemingsraad : Bool) : Bool :=
  match wie with
  | .rechtspersoon => true
  | .verenigingVanWerknemers => aanOndernemingsraad || voorIedereen || machtiging
  | .ander => voorIedereen || machtiging

/-! ## Kosten, wanbeleid en de voorzieningen (art. 2:354–2:355) -/

/-- Op wie de rechtspersoon de kosten van het onderzoek kan verhalen (art. 2:354). -/
inductive Kostenverhaal where
  | opVerzoekers
  | opBestuurderCommissarisOfAnder
  deriving DecidableEq, Repr

/-- Art. 2:354: na kennisneming van het verslag kan de ondernemingskamer op verzoek van de rechtspersoon de kosten verhalen op de verzoekers, als uit het
verslag blijkt dat het verzoek niet op redelijke grond is gedaan, en op een bestuurder, commissaris of ander in dienst, als uit het verslag blijkt dat die
verantwoordelijk is voor een onjuist beleid of een onbevredigende gang van zaken. `verzocht`: de rechtspersoon heeft het gevraagd. -/
@[artikel "2:354"]
def art2_354_verhaal (verzocht nietOpRedelijkeGrond verantwoordelijk : Bool) : List Kostenverhaal :=
  if !verzocht then []
  else (if nietOpRedelijkeGrond then [.opVerzoekers] else []) ++ (if verantwoordelijk then [.opBestuurderCommissarisOfAnder] else [])

/-- Art. 2:355 lid 1: uit het verslag blijkt wanbeleid. Dan kan de ondernemingskamer voorzieningen treffen op verzoek van de oorspronkelijke verzoekers; van
anderen die aan art. 2:346 of 2:347 voldoen, als het verslag voor hen ter inzage ligt; of van de advocaat-generaal om redenen van openbaar belang.
`inzageEnBevoegd`: die anderen zijn er. -/
@[artikel "2:355" 1]
def art2_355_lid1_verzoekbevoegd (wanbeleid oorspronkelijk inzageEnBevoegd ag : Bool) : Bool :=
  wanbeleid && (oorspronkelijk || inzageEnBevoegd || ag)

/-- Art. 2:355 lid 2: het verzoek moet binnen twee maanden na de nederlegging van het verslag ter griffie worden gedaan. De einddag rekent het Atw-model uit:
twee maanden na de nederlegging, en verlengd naar de eerstvolgende dag die geen zaterdag, zondag of algemeen erkende feestdag is (Atw art. 1 lid 1).
`nedergelegd < verzoek`: "na" sluit de dag van nederlegging uit; de Atw-bron voor die premisse ontbreekt (zie de kop). Maanden klemmen op de laatste dag
van de maand (zie de kop). -/
@[artikel "2:355" 2]
def art2_355_lid2_tijdig (nedergelegd verzoek : Dag) : Bool :=
  nedergelegd < verzoek && (Wetgeving.AlgemeneTermijnenwet.einddag nedergelegd (Wetgeving.AlgemeneTermijnenwet.Termijnduur.maanden 2) .overig).any (verzoek ≤ ·)

/-- Art. 2:355 lid 4: gaat het om een zaak als bedoeld in art. 2:348, dan neemt de ondernemingskamer geen beslissing voordat de toezichthouder is gehoord.
`toezicht`: wie er toezicht houdt. -/
@[artikel "2:355" 4]
def art2_355_lid4_beslissen (toezicht : Option EnqueteToezichthouder) (gehoord : Bool) : Bool := toezicht.isNone || gehoord

attribute [artikel "2:355" 3] art2_349a_lid2_kan art2_349a_lid3_voorlopig art2_348_afschrift art2_349a_lid1_verschijning

/-- Art. 2:355 lid 5: de ondernemingskamer kan haar beslissing aanhouden als de rechtspersoon zelf maatregelen toezegt die een einde maken aan het
wanbeleid of de gevolgen ervan beperken. `toegezegdDoorRechtspersoon`: de rechtspersoon heeft het toegezegd; `toegezegdEnGeschikt`: dat is ook
geschikt, invoer. Eigen regel, niet die van 2:336a lid 5: die noemt ook de vennootschap en aandeelhouders als toezeggende partij. -/
@[artikel "2:355" 5]
def art2_355_lid5_aanhouden (toegezegdDoorRechtspersoon toegezegdEnGeschikt : Bool) : Bool := toegezegdDoorRechtspersoon && toegezegdEnGeschikt

/-! ## De voorzieningen (art. 2:357–2:359) -/

/-- Art. 2:357 lid 3: een door de ondernemingskamer getroffen voorziening kan de rechtspersoon niet ongedaan maken; een besluit daartoe is nietig. Het
besluit werkt dus nooit. `_besluitTotOngedaanMaken`: het besluit is genomen of niet. -/
@[artikel "2:357" 3]
def art2_357_lid3_besluitWerkt (_besluitTotOngedaanMaken : Bool) : Bool := false

/-- Art. 2:357 lid 4: de ondernemingskamer kan aan wie zij tijdelijk aanstelt tot bestuurder, commissaris of beheerder van aandelen, een beloning ten laste
van de rechtspersoon toekennen. `tijdelijkAangesteld`: het gaat om zo iemand. -/
@[artikel "2:357" 4]
def art2_357_lid4_beloning (tijdelijkAangesteld : Bool) : Bool := tijdelijkAangesteld

/-- Art. 2:357 lid 5: de ondernemingskamer kan aan de tijdelijk aangestelden opdragen regelmatig verslag uit te brengen. -/
@[artikel "2:357" 5]
def art2_357_lid5_verslag (tijdelijkAangesteld opgedragen : Bool) : Bool := tijdelijkAangesteld && opgedragen

/-- Art. 2:357 lid 6: de ondernemingskamer kan bepalen dat de rechtspersoon de redelijke en in redelijkheid gemaakte kosten van verweer van een bestuurder,
commissaris of beheerder van aandelen betaalt, terzake de vaststelling van aansprakelijkheid vanwege onbehoorlijke taakvervulling tijdens de tijdelijke
aanstelling. `bepaald`: de ondernemingskamer heeft dat bepaald; `redelijkEnGemaakt`: de kosten zijn redelijk en in redelijkheid gemaakt;
`terzakeVanAansprakelijkheid`: het gaat om die vaststelling van aansprakelijkheid tijdens de aanstelling. -/
@[artikel "2:357" 6]
def art2_357_lid6_verweerkosten (bepaald redelijkEnGemaakt terzakeVanAansprakelijkheid : Bool) : Bool :=
  bepaald && redelijkEnGemaakt && terzakeVanAansprakelijkheid

attribute [artikel "2:349a" 2] art2_357_lid6_verweerkosten

/-- Art. 2:357 lid 7: de ondernemingskamer spreekt de ontbinding niet uit als het belang van de leden of aandeelhouders, of van wie in dienst is, of het
openbaar belang zich daartegen verzet. -/
@[artikel "2:357" 7]
def art2_357_lid7_ontbinden (belangVerzet : Bool) : Bool := !belangVerzet

/-- Art. 2:358 lid 1: de ondernemingskamer kan de voorlopige tenuitvoerlegging bevelen van de voorzieningen van art. 2:356 onder a tot en met e.
`bevolen`: zij heeft dat gedaan. -/
@[artikel "2:358" 1]
def art2_358_lid1_voorlopig (v : Enquetevoorziening) (bevolen : Bool) : Bool := bevolen && v.voorlopigUitvoerbaar

/-- Art. 2:358 lid 2: beschikkingen die voorlopig ten uitvoer kunnen worden gelegd, worden nedergelegd bij het handelsregister; de andere pas als zij in kracht
van gewijsde zijn gegaan. `inKrachtVanGewijsde`: dat is zo. -/
@[artikel "2:358" 2]
def art2_358_lid2_nederleggen (voorlopigUitvoerbaar inKrachtVanGewijsde : Bool) : Bool := voorlopigUitvoerbaar || inKrachtVanGewijsde

/-- Art. 2:358 lid 3: in het geval van art. 2:348 ontvangt de toezichthouder van de griffier een afschrift van de beschikkingen van de ondernemingskamer.
Dat is een ander afschrift dan dat van het verzoekschrift (2:348). `toezicht`: de rechtspersoon staat onder toezicht; dan gaat er een afschrift naar die
toezichthouder. -/
@[artikel "2:358" 3]
def art2_358_lid3_afschrift (toezicht : Option EnqueteToezichthouder) : Bool := toezicht.isSome

/-- Art. 2:359 lid 1: tegen de beschikkingen van de ondernemingskamer uit deze afdeling kan de rechtspersoon in cassatie gaan, ook als zij niet bij de
ondernemingskamer is verschenen. `_verschenen`: dat maakt niet uit. -/
@[artikel "2:359" 1]
def art2_359_lid1_cassatie (rechtspersoon _verschenen : Bool) : Bool := rechtspersoon

vereist WetboekVanBurgerlijkeRechtsvordering art "426" lid 1 voor art2_359_lid1_cassatie omdat "de rechtspersoon is bevoegd naast de personen van art. 426 lid 1 Rv"

/-- Art. 2:359 lid 2: komt door vernietiging van de beschikking, waarbij iemand is belast met een onderzoek of aangesteld, de grondslag weg, dan wordt de
vergoeding of beloning geacht niet onverschuldigd te zijn. `grondslagWeg`: dat is zo. -/
@[artikel "2:359" 2]
def art2_359_lid2_nietOnverschuldigd (grondslagWeg : Bool) : Bool := grondslagWeg

/-! ## Stellingen -/

/-- **Een bevoegde verzoeker telt een tiende van het kapitaal tot € 22,5 miljoen, en daarboven een honderdste. Precies 22,5 miljoen valt nog onder het tiende.**
Met € 225 000 aan aandelen komt een nv tot € 22,5 miljoen ook aan de bevoegdheid, maar niet met € 224 999. -/
theorem art2_346_drempels : Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨2000000, 200000, 0⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨2000000, 199999, 0⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨22500000, 224999, 0⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨22500000, 225000, 0⟩ false) = true ∧
    art2_346_lid1_b ⟨22500000, 2250000, 0⟩ false = true ∧ art2_346_lid1_c ⟨22500000, 2250000, 0⟩ false = false ∧
    art2_346_lid1_c ⟨22500001, 225000, 0⟩ false = false ∧ art2_346_lid1_c ⟨22500001, 225001, 0⟩ false = true ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨30000000, 299999, 20000000⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨30000000, 300000, 0⟩ false) = true := by decide

/-- **Op de beurs telt de honderdste, ook bij een klein kapitaal, of de slotkoers van € 20 miljoen. Een niet-genoteerde nv telt de slotkoers niet.** -/
theorem art2_346_beurs : Enqueteverzoeker.bevoegd (.aandeelhouders .gereglementeerdeMarkt ⟨2000000, 20000, 0⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .geen ⟨2000000, 20000, 0⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .multilateraleHandelsfaciliteit ⟨30000000, 1000, 20000000⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.aandeelhouders .vergelijkbaarBuitenEU ⟨30000000, 299999, 19999999⟩ false) = false := by decide

/-- **Een vereniging telt 300 leden, of een tiende van het ledental, of een tiende van de stemmen: 299 leden met te weinig stemmen is te weinig.** -/
theorem art2_346_leden : Enqueteverzoeker.bevoegd (.leden ⟨10000, 300, 10000, 0⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.leden ⟨10000, 299, 10000, 0⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.leden ⟨1000, 100, 1000, 0⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.leden ⟨1000, 99, 1000, 0⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.leden ⟨10000, 10, 1000, 100⟩ false) = true ∧
    Enqueteverzoeker.bevoegd (.leden ⟨10000, 10, 1000, 99⟩ false) = false ∧
    Enqueteverzoeker.bevoegd (.leden ⟨10000, 10, 1000, 99⟩ true) = true ∧
    Enqueteverzoeker.bevoegd .rechtspersoon = true := by decide

/-- **Een vereniging van werknemers moet twee jaar volledige rechtsbevoegdheid hebben; met één jaar is zij niet bevoegd.** -/
theorem art2_347_twee_jaar : art2_347_bevoegd true 1 true true = false ∧ art2_347_bevoegd true 2 true true = true ∧
    art2_347_bevoegd false 5 true true = false ∧ art2_347_bevoegd true 5 false true = false := by decide

/-- **Het verzoek van de rechtspersoon zelf en van de curator is niet aan de bezwaareis gebonden; dat van de advocaat-generaal wel.** -/
theorem art2_349_ontvankelijk : art2_349_lid1_ontvankelijk true false false = true ∧
    art2_349_lid1_ontvankelijk false false true = false ∧ art2_349_lid1_ontvankelijk false true true = true ∧
    art2_349_lid1_ontvankelijk false true false = false ∧ art2_349_lid2_ontvankelijk true false = false ∧
    art2_349_lid2_ontvankelijk true true = true ∧ art2_349_lid2_ontvankelijk false false = true ∧
    art2_349_lid1_kennisgeving true true = some .voornemenAanRaad ∧
    art2_349_lid1_kennisgeving true false = some .indienenAanBestuurEnOndernemingsraad ∧
    art2_349_lid1_kennisgeving false true = none := by decide

/-- **Een ontbinding is geen onmiddellijke voorziening; een tijdelijke aanstelling is er wel een, mits de indiener het vraagt en de voorziening nodig is (lid 2).** -/
theorem art2_349a_voorziening : art2_349a_lid2_kan true true .ontbinding = false ∧
    art2_349a_lid2_kan true true .tijdelijkeAanstelling = true ∧ art2_349a_lid2_kan false true .tijdelijkeAanstelling = false ∧
    art2_349a_lid2_kan true false .tijdelijkeAanstelling = false ∧ art2_349a_lid3_voorlopig false false = false ∧
    art2_349a_lid3_voorlopig true false = true ∧ art2_349a_lid3_voorlopig false true = true ∧
    art2_349a_lid1_verschijning .zonderAdvocaat = false ∧ art2_349a_lid1_verschijning .bijgestaan = true := by decide

/-- **De raadsheer-commissaris geeft de onderzoekers een aanwijzing zonder goede gang van zaken, maar de verzoekers niet.** Het maximum van de kosten
gaat alleen omhoog na verhoor of oproeping, en alleen als de ondernemingskamer een maximum heeft vastgesteld. -/
theorem art2_350_aanwijzingen : art2_350_lid4_aanwijzingOnderzoekers true true true = true ∧
    art2_350_lid4_aanwijzingVerzoekers false true true = false ∧ art2_350_lid4_aanwijzingVerzoekers true true false = false ∧
    art2_350_lid4_aanwijzingVerzoekers true true true = true ∧
    art2_350_lid3_verhogen true false true = false ∧ art2_350_lid3_verhogen true true false = false ∧
    art2_350_lid3_verhogen true true true = true ∧
    art2_350_lid3_vaststellen true = true ∧ art2_350_lid4_beroep = .uitgesloten := by decide

/-- **Een onderzoeker die de inzage geweigerd krijgt, kan de raadsheer-commissaris om bevelen vragen; een woning gaat alleen open na vertoon van de last.** -/
theorem art2_352_bevelen : art2_352_lid2_woning true true false = false ∧ art2_352_lid2_woning true true true = true ∧
    art2_352_lid2_woning true false false = true ∧ art2_352_lid1_bevelen false = false := by decide

/-- **Een onderzoeker is alleen aansprakelijk bij opzet of kennelijk grove miskenning, niet bij gewone nalatigheid.** -/
theorem art2_351_aansprakelijk : art2_351_lid5_aansprakelijk false false = false ∧ art2_351_lid5_aansprakelijk true false = true ∧
    art2_351_lid5_aansprakelijk false true = true ∧ art2_351_lid4_hoor true false = false ∧ art2_351_lid4_hoor false false = true := by decide

/-- **Wie nu bestuurder, commissaris of in dienst is, moet inlichtingen geven; wie dat in het tijdvak van het onderzoek was, ook. Wie het daarna was, niet.** -/
theorem art2_351_inlichtingen : art2_351_lid1_inlichtingsplicht false true false = false ∧ art2_351_lid1_inlichtingsplicht false true true = true ∧
    art2_351_lid1_inlichtingsplicht true false false = true ∧
    art2_351_lid2_inlichtingen true false true true = true ∧ art2_351_lid2_inlichtingen false false true true = false ∧
    art2_351_lid2_inlichtingen true false false true = false := by decide

/-- **Het verslag moet zeggen of de betrokkene is gehoord; zonder die vermelding voldoet het niet aan lid 1. Aan derden mag de rechtspersoon, en een ander
alleen met machtiging of bij inzage voor een ieder; een vereniging van werknemers ook aan haar ondernemingsraad.** -/
theorem art2_353_verslag : art2_353_lid1_inhoud none = false ∧ art2_353_lid1_inhoud (some false) = true ∧
    art2_353_lid3_mededelen .ander false false false = false ∧ art2_353_lid3_mededelen .ander true false false = true ∧
    art2_353_lid3_mededelen .ander false true false = true ∧ art2_353_lid3_mededelen .ander false false true = false ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers false false true = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers false false false = false ∧
    art2_353_lid3_mededelen .rechtspersoon false false false = true := by decide

/-- **Een verzoek om kosten te verhalen op de verzoekers vereist dat de rechtspersoon het vraagt en dat het verzoek niet op redelijke grond was.** -/
theorem art2_354_verhaal_stelling : art2_354_verhaal true true false = [.opVerzoekers] ∧ art2_354_verhaal false true true = [] ∧
    art2_354_verhaal true false true = [.opBestuurderCommissarisOfAnder] := by decide

/-- **Het verzoek na wanbeleid moet binnen twee maanden na nederlegging van het verslag; de tweede maand eindigt op dezelfde dag.** -/
theorem art2_355_termijn : art2_355_lid2_tijdig (Datum.nr ⟨2026, 1, 15⟩) (Datum.nr ⟨2026, 3, 16⟩) = true ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2026, 1, 15⟩) (Datum.nr ⟨2026, 3, 17⟩) = false ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2026, 1, 31⟩) (Datum.nr ⟨2026, 3, 31⟩) = true ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2026, 1, 31⟩) (Datum.nr ⟨2026, 4, 1⟩) = false ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2026, 1, 31⟩) (Datum.nr ⟨2026, 1, 31⟩) = false ∧
    art2_355_lid1_verzoekbevoegd false true false false = false ∧ art2_355_lid1_verzoekbevoegd true false false false = false ∧
    art2_355_lid1_verzoekbevoegd true false true false = true ∧ art2_355_lid1_verzoekbevoegd true false false true = true ∧
    art2_355_lid4_beslissen (some .dnb) false = false ∧ art2_355_lid4_beslissen none false = true ∧
    art2_355_lid5_aanhouden false true = false ∧ art2_355_lid5_aanhouden true true = true ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 3, 2⟩) = true ∧
    art2_355_lid2_tijdig (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 3, 3⟩) = false := by decide +kernel

/-- **Een door de ondernemingskamer getroffen voorziening kan de rechtspersoon niet ongedaan maken; een besluit daartoe werkt nooit.** -/
theorem art2_357_besluitWerkt : art2_357_lid3_besluitWerkt true = false ∧ art2_357_lid3_besluitWerkt false = false ∧
    art2_357_lid7_ontbinden true = false ∧ art2_357_lid7_ontbinden false = true := by decide

/-- **Een ontbinding is geen voorlopig uitvoerbare voorziening; een tijdelijke aanstelling wel.** -/
theorem art2_358_voorlopig : art2_358_lid1_voorlopig .ontbinding true = false ∧
    art2_358_lid1_voorlopig .tijdelijkeAanstelling true = true ∧ art2_358_lid1_voorlopig .tijdelijkeAanstelling false = false ∧
    art2_358_lid2_nederleggen false false = false ∧ art2_358_lid2_nederleggen true false = true ∧
    art2_358_lid3_afschrift (some .dnb) = true ∧ art2_358_lid3_afschrift none = false := by decide

/-- **De rechtspersoon heeft cassatie, ook als zij niet verscheen.** -/
theorem art2_359_cassatie : art2_359_lid1_cassatie true false = true ∧ art2_359_lid1_cassatie true true = true ∧
    art2_359_lid1_cassatie false true = false ∧ art2_359_lid2_nietOnverschuldigd false = false := by decide

/-- **Een tijdelijke aanstelling door de ondernemingskamer telt niet mee voor de grenzen van art. 2:132a en 2:142a, en maakt de aangestelde niet mee
aansprakelijk (2:138, 2:248). Een schorsing of ontslag doet dat niet.** Dat geldt ook voor de quotumregel van 2:142b lid 4. -/
theorem enquete_aanstelling_telt_niet :
    telbareFuncties [Enquetevoorziening.tijdelijkeAanstelling.toezichtfunctie {}] = [] ∧
    (telbareFuncties [Enquetevoorziening.schorsenOfOntslag.toezichtfunctie {}]).length = 1 ∧
    Aangesprokene.meeAansprakelijk (Enquetevoorziening.tijdelijkeAanstelling.aangesprokene {}) = false ∧
    Aangesprokene.meeAansprakelijk (Enquetevoorziening.schorsenOfOntslag.aangesprokene {}) = true ∧
    (Enquetevoorziening.tijdelijkeAanstelling.quotum { zittend := ⟨3, 0⟩, vrouw := false }).kan = true ∧
    (Enquetevoorziening.schorsenOfOntslag.quotum { zittend := ⟨3, 0⟩, vrouw := false }).kan = false := by decide

/-- **Een onderzoek wordt pas benoemd als het verzoek bevoegd én ontvankelijk is. Het voorbereidende onderzoek van de advocaat-generaal (lid 2) heeft die eis
niet; het hangt alleen af van zijn eigen verzoek.** -/
theorem art2_345_kanBenoemen : art2_345_lid1_kanBenoemen true false = false ∧ art2_345_lid1_kanBenoemen false true = false ∧
    art2_345_lid1_kanBenoemen true true = true ∧ art2_345_lid2_voorbereiding true false = false ∧
    art2_345_lid2_voorbereiding false true = false ∧ art2_345_lid2_voorbereiding true true = true := by decide

/-- **Wie het verzoek mag indienen: een toegekende bevoegdheid, de raad van commissarissen namens de rechtspersoon, een niet-uitvoerend bestuurder alleen
als art. 2:129a geldt, en de curator alleen bij faillissement.** -/
theorem art2_346_wie : Enqueteverzoeker.bevoegd .toegekend = true ∧ art2_346_lid2_namens true false false = true ∧
    art2_346_lid2_namens false true false = false ∧ art2_346_lid2_namens false false true = false ∧
    art2_346_lid2_namens false true true = true ∧ art2_346_lid3_curator true true = true ∧
    art2_346_lid3_curator true false = false ∧ art2_346_lid3_curator false true = false := by decide

/-- **Een schadevordering tegen de verzoekers vereist zowel afwijzing als een oordeel dat het verzoek niet op redelijke grond was. Verweerkosten vereisen
redelijkheid én een vaststelling van aansprakelijkheid. De aanwijzing aan de onderzoekers vereist de zienswijze van de rechtspersoon alleen als die
is verschenen; is zij niet verschenen, dan is die zienswijze niet nodig.** -/
theorem art2_350_schade : art2_350_lid2_schadevordering true true = true ∧ art2_350_lid2_schadevordering true false = false ∧
    art2_350_lid2_schadevordering false true = false ∧ art2_350_lid3_verweer true false = false ∧
    art2_350_lid3_verweer false true = false ∧ art2_350_lid3_verweer true true = true ∧
    art2_350_lid4_aanwijzingOnderzoekers false false false = false ∧ art2_350_lid4_aanwijzingOnderzoekers true false false = true ∧
    art2_350_lid4_aanwijzingOnderzoekers true true false = false ∧ art2_350_lid4_aanwijzingOnderzoekers true true true = true := by decide

/-- **De machtiging voor een nauw verbonden vennootschap vereist verzoek, noodzaak en die verbondenheid. Bekendmaking verder dan de opdracht en het gebruik
van het concept-verslag zijn verboden. Een getuigenverzoek noemt namen, adressen en feiten.** -/
theorem art2_351_machtiging : art2_351_lid2_machtiging false true true = false ∧ art2_351_lid2_machtiging true false true = false ∧
    art2_351_lid2_machtiging true true false = false ∧ art2_351_lid2_machtiging true true true = true ∧
    art2_351_lid3_toegestaan true = false ∧ art2_351_lid3_toegestaan false = true ∧
    art2_351_lid4_geheim true = false ∧ art2_351_lid4_geheim false = true ∧
    art2_352a_verzoek true false = false ∧ art2_352a_verzoek false true = false ∧ art2_352a_verzoek true true = true := by decide

/-- **Het verslag gaat naar de advocaat-generaal, de rechtspersoon en de verzoekers, en naar de toezichthouder alleen bij toezicht. Een vereniging van
werknemers mag aan haar ondernemingsraad mededelen zonder machtiging; een ander mag mededelen als het verslag voor een ieder ter inzage ligt, of met machtiging.** -/
theorem art2_353_exemplaar : art2_353_lid2_exemplaar .advocaatGeneraal false = true ∧ art2_353_lid2_exemplaar .rechtspersoon false = true ∧
    art2_353_lid2_exemplaar .verzoekers false = true ∧ art2_353_lid2_exemplaar .toezichthouder false = false ∧
    art2_353_lid2_exemplaar .toezichthouder true = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers false true false = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers true false false = true ∧
    art2_353_lid3_mededelen .verenigingVanWerknemers false false false = false := by decide

/-- **Een tijdelijk aangestelde krijgt een verslagplicht alleen als die is opgedragen, en de verweerkosten alleen als ze bepaald én redelijk zijn.** -/
theorem art2_357_verslag_verweer : art2_357_lid5_verslag true false = false ∧ art2_357_lid5_verslag false true = false ∧
    art2_357_lid5_verslag true true = true ∧ art2_357_lid6_verweerkosten true true false = false ∧
    art2_357_lid6_verweerkosten false true true = false ∧ art2_357_lid6_verweerkosten true true true = true := by decide

/-- Art. 2:92a lid 5 en 2:201a lid 5: de uitkoopdeskundigen zijn er één of drie, en dan gelden de eerste drie zinnen van art. 2:350 lid 3. Hier alleen
de eerste zin (`art2_350_lid3_vaststellen`). `aantal`: het aantal deskundigen; `toegewezen`: de uitkoop is toegewezen. -/
@[artikel "2:92a" 5, artikel "2:201a" 5, artikel "2:350" 3]
def uitkoopdeskundigeKostenregel (aantal : Nat) (toegewezen : Bool) : Bool :=
  art2_92a_deskundigen aantal && art2_350_lid3_vaststellen toegewezen

/-- **Bij de uitkoop met twee deskundigen geldt de kostenregel van 2:350 lid 3 niet: 2:92a lid 5 laat er maar één of drie toe. Met één of drie geldt zij
alleen bij toewijzing.** -/
theorem enquete_uitkoop_deskundigen : uitkoopdeskundigeKostenregel 2 true = false ∧ uitkoopdeskundigeKostenregel 3 true = true ∧
    uitkoopdeskundigeKostenregel 1 false = false := by decide

end Wetgeving.BurgerlijkWetboek
