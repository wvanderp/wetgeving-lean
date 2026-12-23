import Basis.Verwijzing
/-!
# Besluit omgevingsrecht, art. 2.1 en bijlage I: aangewezen categorieën inrichtingen

Bron: BWBR0027464, toestand 1 juli 2023 (`BWBR0027464_2023-07-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0027464/2023-12-31>. Vervallen per 1 januari 2024.

Art. 1.1 lid 3 en 4 van de Wet milieubeheer (oud) maken "inrichting" afhankelijk van deze
aanwijzing. De APV gebruikt dat begrip voor de tekst van 31 december 2023 (4:1, 4:6, 4:6a, 4:13,
5:34). Dit bestand neemt **feiten** over een bedrijvigheid (`Kenmerken`) en berekent in welke van de
29 categorieën van bijlage I, onderdeel C, zij valt, met de drempels en uitzonderingen.

Gemodelleerd: uit elke categorie het aanwijzende onderdeel en wat daarvoor "buiten beschouwing"
blijft. De vergunningplicht (art. 2.1 lid 2) staat in `Vergunningplicht.lean`. Niet gemodelleerd:
gedeputeerde staten als bevoegd gezag.
-/

namespace Wetgeving.BesluitOmgevingsrecht

/-! ## Categorie 1: motoren en stookinstallaties -/

/-- Een motor of installatie voor het verstoken van brandstoffen, met de feiten van 1.2. -/
structure Toestel where
  /-- Motorvermogen of thermisch vermogen in watt. -/
  watt : Nat
  /-- 1.2 a: tijdelijk in een bepaalde omgeving aanwezig. -/
  tijdelijk : Bool := false
  /-- 1.2 b: elektromotor in een voor bewoning gebruikt of bestemd (deel van een) gebouw, ten
  behoeve van dat gebouw. -/
  voorWoongebouw : Bool := false
  /-- 1.2 c: elektromotor van een brug, viaduct, verkeerstunnel, ander ondergronds bouwwerk voor
  vervoer of beweegbare waterkering. -/
  vanBrugOfTunnel : Bool := false
  deriving DecidableEq, Repr

/-- 1.1: gezamenlijk motorvermogen; motoren van 0,25 kW of minder tellen niet mee. -/
def motorvermogen (l : List Toestel) : Nat :=
  ((l.filter fun t => decide (250 < t.watt)).map (·.watt)).sum

/-- 1.1 a, met 1.2 a–c: elektromotoren samen boven 1,5 kW. -/
def cat1_1_a (elektromotoren : List Toestel) : Bool :=
  decide (1500 < motorvermogen
    (elektromotoren.filter fun t => !t.tijdelijk && !t.voorWoongebouw && !t.vanBrugOfTunnel))

/-- 1.1 b, met 1.2 a: verbrandingsmotoren samen boven 1,5 kW. -/
def cat1_1_b (verbrandingsmotoren : List Toestel) : Bool :=
  decide (1500 < motorvermogen (verbrandingsmotoren.filter fun t => !t.tijdelijk))

/-- 1.1 c, met 1.2 a: stookinstallaties samen boven 130 kW thermisch. -/
def cat1_1_c (stookinstallaties : List Toestel) : Bool :=
  decide (130000 < ((stookinstallaties.filter fun t => !t.tijdelijk).map (·.watt)).sum)

/-! ## Handelingen met stoffen en producten (categorie 2–12, 15 en 16) -/

/-- Handelingen die de aanwijzingen noemen. -/
inductive Handeling where
  | winnen | telen | vervaardigen | bewerken | verwerken | behandelen | reinigen
  | verpakken | verhandelen | opslaan | overslaan
  deriving DecidableEq, Repr

/-- De groepen stoffen en producten uit de aanwijzende onderdelen. -/
inductive Stofgroep where
  /-- 2.1 a: gassen, andere handelingen dan opslag in houders (zie `Gasopslag`). -/
  | gas
  /-- 3.1: ontplofbare stoffen die niet in 3.2 staan. -/
  | ontplofbaar
  /-- 3.2 a: patronen gevarengroep 1.4, kaliber ten hoogste 13,2 mm of schietgereedschap (stuks). -/
  | patronen
  /-- 3.2 b: zwart buskruit 1.1 (gram). -/
  | zwartBuskruit
  /-- 3.2 c: rookzwak buskruit 1.3 (gram). -/
  | rookzwakBuskruit
  /-- 3.2 d: pyrotechnisch speelgoed 1.4 (gram). -/
  | pyrotechnischSpeelgoed
  /-- 3.2 e: consumentenvuurwerk 1.4 (gram). -/
  | consumentenvuurwerk
  /-- 4.1 a: ingedeelde (milieu)gevaarlijke stoffen en preparaten. -/
  | gevaarlijkeStof
  /-- 4.1 b–f: producten daarmee, cosmetica, farmaceutica, geur- en smaakstoffen, kunststoffen,
  stoffen uit 4.3. -/
  | chemischProduct
  /-- 5.1: zeer licht ontvlambare vloeistof (liter). -/
  | zeerLichtOntvlambareVloeistof
  /-- 5.1 en 5.2 a: licht ontvlambaar, vlampunt onder 21 °C (liter). -/
  | lichtOntvlambareVloeistof
  /-- 5.1 en 5.2 b: ontvlambaar, vlampunt vanaf 21 tot 55 °C (liter). -/
  | ontvlambareVloeistof
  /-- 5.1 en 5.2 c: brandbaar, vlampunt vanaf 55 °C (liter). -/
  | brandbareVloeistof
  /-- 6.1. -/
  | harsOlieOfVet
  /-- 7.1 a, vaste mest (liter; 10 m³ = 10 000). -/
  | vasteOrganischeMest
  /-- 7.1 a, overige organische mest. -/
  | overigeOrganischeMest
  /-- 7.1 b, kan door het ammoniumnitraatgehalte niet ontploffen (kilogram). -/
  | nitraatmestNietOntplofbaar
  /-- 7.1 b, overig. -/
  | overigeNitraatmest
  /-- 8.1 c. -/
  | huidenBontLeer
  /-- 8.1 d. -/
  | slachtproducten
  /-- 9.1 a. -/
  | vlees
  /-- 9.1 b. -/
  | visEnSchaaldieren
  /-- 9.1 c. -/
  | broodEnBanket
  /-- 9.1 d. -/
  | voedingsmiddelen
  /-- 9.1 e. -/
  | diervoeder
  /-- 9.1 f. -/
  | landbouwproducten
  /-- 9.1 e/f met 9.2 a: gebald of gebundeld hooi, stro of vlas, meer dan 30% droge stof. -/
  | hooiStroVlas
  /-- 9.1 e/f met 9.2 b: bieten of aardappelen (m³ capaciteit). -/
  | bietenAardappelen
  /-- 10.1 (kilogram); de Seveso-uitzondering van 10.2 is `gewasbeschermingSeveso`. -/
  | gewasbescherming
  /-- 10.1 met de gevaarlijke stof uit de slotzin van 10.2. -/
  | gewasbeschermingSeveso
  /-- 11.1 a en e: keramiek, cement, glas. -/
  | keramiekOfGlas
  /-- 11.1 d. -/
  | asbest
  /-- 11.1 b, c, f–i: beton, ertsen, asfalt, steen, zand, grind, grond. -/
  | overigMineraal
  /-- 12.1. -/
  | metaal
  /-- 15.1. -/
  | hout
  /-- 16.1 a. -/
  | textiel
  /-- 16.1 a met 16.2: gebundeld vlas, meer dan 30% droge stof. -/
  | gebundeldVlas
  /-- 16.1 b. -/
  | papier
  deriving DecidableEq, Repr

/-- Hoofdcategorie van een stofgroep. Vlas staat in 9 en in 16. -/
def Stofgroep.categorie : Stofgroep → Nat
  | .gas => 2
  | .ontplofbaar | .patronen | .zwartBuskruit | .rookzwakBuskruit | .pyrotechnischSpeelgoed
  | .consumentenvuurwerk => 3
  | .gevaarlijkeStof | .chemischProduct => 4
  | .zeerLichtOntvlambareVloeistof | .lichtOntvlambareVloeistof | .ontvlambareVloeistof
  | .brandbareVloeistof => 5
  | .harsOlieOfVet => 6
  | .vasteOrganischeMest | .overigeOrganischeMest | .nitraatmestNietOntplofbaar
  | .overigeNitraatmest => 7
  | .huidenBontLeer | .slachtproducten => 8
  | .vlees | .visEnSchaaldieren | .broodEnBanket | .voedingsmiddelen | .diervoeder
  | .landbouwproducten | .hooiStroVlas | .bietenAardappelen => 9
  | .gewasbescherming | .gewasbeschermingSeveso => 10
  | .keramiekOfGlas | .asbest | .overigMineraal => 11
  | .metaal => 12
  | .hout => 15
  | .textiel | .gebundeldVlas | .papier => 16

/-- De handelingen die het aanwijzende onderdeel voor die groep noemt. Zij verschillen: brood is
alleen aangewezen bij vervaardigen, voedingsmiddelen niet bij opslaan. -/
def Stofgroep.handelingen : Stofgroep → List Handeling
  | .ontplofbaar | .patronen | .zwartBuskruit | .rookzwakBuskruit | .pyrotechnischSpeelgoed
  | .consumentenvuurwerk =>
      [.vervaardigen, .bewerken, .verwerken, .verpakken, .opslaan, .overslaan]
  | .vasteOrganischeMest | .overigeOrganischeMest | .slachtproducten | .visEnSchaaldieren =>
      [.bewerken, .verwerken, .opslaan, .overslaan]
  | .nitraatmestNietOntplofbaar | .overigeNitraatmest | .gewasbescherming
  | .gewasbeschermingSeveso => [.vervaardigen, .bewerken, .opslaan, .overslaan]
  | .broodEnBanket => [.vervaardigen]
  | .voedingsmiddelen => [.vervaardigen, .bewerken, .verwerken]
  | .landbouwproducten => [.telen, .behandelen, .verhandelen, .opslaan, .overslaan]
  | .hooiStroVlas | .bietenAardappelen =>
      [.telen, .behandelen, .verhandelen, .vervaardigen, .bewerken, .verwerken, .opslaan, .overslaan]
  | .keramiekOfGlas | .asbest | .overigMineraal =>
      [.winnen, .vervaardigen, .bewerken, .verwerken, .opslaan, .overslaan]
  | .metaal | .hout => [.vervaardigen, .bewerken, .verwerken, .behandelen, .opslaan, .overslaan]
  | .textiel | .gebundeldVlas =>
      [.vervaardigen, .bewerken, .verwerken, .opslaan, .overslaan, .reinigen]
  | .gas | .gevaarlijkeStof | .chemischProduct | .zeerLichtOntvlambareVloeistof
  | .lichtOntvlambareVloeistof | .ontvlambareVloeistof | .brandbareVloeistof | .harsOlieOfVet
  | .huidenBontLeer | .vlees | .diervoeder | .papier =>
      [.vervaardigen, .bewerken, .verwerken, .opslaan, .overslaan]

/-- Een handeling met een groep stoffen. `hoeveelheid` is de gezamenlijke hoeveelheid in de
eenheid die bij de groep staat (alleen van belang waar een drempel geldt). -/
structure Stofactiviteit where
  groep : Stofgroep
  handeling : Handeling
  hoeveelheid : Nat := 0
  /-- 11.2: gezamenlijk thermisch vermogen van ovens voor die producten, in watt; `none` als er
  geen oven is. -/
  ovenWatt : Option Nat := none
  deriving DecidableEq, Repr

/-- Hoeveelheden die "buiten beschouwing" blijven: 3.2, 5.2, 7.2, 7.3, 9.2, 10.2, 11.2 en 16.2. -/
def Stofactiviteit.buitenBeschouwing (s : Stofactiviteit) : Bool :=
  let opslagTot (n : Nat) := s.handeling == .opslaan && decide (s.hoeveelheid ≤ n)
  match s.groep with
  | .patronen => opslagTot 10000
  | .zwartBuskruit => opslagTot 1000
  | .rookzwakBuskruit => opslagTot 3000
  | .pyrotechnischSpeelgoed => opslagTot 10000
  | .consumentenvuurwerk => opslagTot 25000
  | .lichtOntvlambareVloeistof => opslagTot 20
  | .ontvlambareVloeistof => opslagTot 200
  | .brandbareVloeistof => opslagTot 1000
  | .vasteOrganischeMest => opslagTot 10000
  | .nitraatmestNietOntplofbaar =>
      (s.handeling == .opslaan || s.handeling == .overslaan) && decide (s.hoeveelheid ≤ 1000)
  | .hooiStroVlas | .gebundeldVlas => s.handeling == .opslaan
  | .bietenAardappelen => opslagTot 750
  | .gewasbescherming => opslagTot 10
  | .keramiekOfGlas => match s.ovenWatt with
      | some w => decide (w ≤ 5000)
      | none => false
  | _ => false

/-- Art. 2.1 lid 4: op- of overslag die een inrichting voor **detailhandel** niet aanwijst:
4.1 b–f, 6.1, 8.1, 9.1, 11.1 (behalve asbest), 12.1, 15 en 16.1. -/
@[artikel "2.1" 4]
def Stofactiviteit.detailhandelUitgezonderd (s : Stofactiviteit) : Bool :=
  (s.handeling == .opslaan || s.handeling == .overslaan) &&
    (s.groep == .chemischProduct ||
      (s.groep != .asbest && [6, 8, 9, 11, 12, 15, 16].contains s.groep.categorie))

/-- De activiteit wijst de inrichting aan. -/
def Stofactiviteit.aangewezen (detailhandel : Bool) (s : Stofactiviteit) : Bool :=
  s.groep.handelingen.contains s.handeling && !s.buitenBeschouwing &&
    !(detailhandel && s.detailhandelUitgezonderd)

/-- 3.4: bij gelijktijdige opslag telt zwart buskruit dubbel; samen ten hoogste 3 kg. -/
def cat3_4_teVeelBuskruit (l : List Stofactiviteit) : Bool :=
  let som (g : Stofgroep) :=
    ((l.filter fun s => s.groep == g && s.handeling == .opslaan).map (·.hoeveelheid)).sum
  decide (0 < som .zwartBuskruit ∧ 0 < som .rookzwakBuskruit ∧
    3000 < 2 * som .zwartBuskruit + som .rookzwakBuskruit)

/-! ## Gasopslag (2.1 a en 2.2) -/

/-- Opslag van gas in drukhouders of insluitsystemen. -/
structure Gasopslag where
  /-- Inhoud per houder, in liter. -/
  houders : List Nat
  /-- 2.2 a: licht ontvlambaar, ontvlambaar, schadelijk of irriterend. -/
  soortA : Bool := false
  /-- 2.2 b en 2.4: propaan voor verwarming, warm water, voedselbereiding of huishoudelijk gebruik. -/
  propaanHuishoudelijk : Bool := false
  /-- 2.2 c, slot: ontplofbaar, zeer licht ontvlambaar, (zeer) vergiftig, oxyderend, corrosief,
  carcinogeen, mutageen of teratogeen, en geen zuurstof. -/
  uitgeslotenVanC : Bool := false
  bovengronds : Bool := true
  opBouwplaats : Bool := false
  /-- 2.5: er staan andere stationaire houders voor tot vloeistof verdicht gas. -/
  andereStationaireHouders : Bool := false
  deriving DecidableEq, Repr

/-- 2.2 a–c en 2.5: gasopslag die buiten beschouwing blijft. -/
def Gasopslag.buitenBeschouwing (g : Gasopslag) : Bool :=
  (g.soortA && g.bovengronds && decide (g.houders.sum < 25)) ||
  (g.propaanHuishoudelijk && g.bovengronds && !g.opBouwplaats && !g.andereStationaireHouders &&
    decide (g.houders.length ≤ 2) && g.houders.all fun h => decide (h ≤ 150)) ||
  (!g.soortA && !g.propaanHuishoudelijk && !g.uitgeslotenVanC && decide (g.houders.sum < 1000))

/-! ## Afvalstoffen (categorie 28) -/

/-- Opslag en verwerking van afvalstoffen. Hoeveelheden in m³. Wat een afvalstof is, bepaalt
art. 1.1 van de Wet milieubeheer; 28.2 houdt dierlijke en organische mest erbuiten. -/
structure Afval where
  /-- 28.1 a 1°: opslagcapaciteit huishoudelijke afvalstoffen. -/
  huishoudelijk : Nat := 0
  /-- 28.1 a 2°: opslagcapaciteit bedrijfsafvalstoffen. -/
  bedrijfs : Nat := 0
  /-- 28.3 e: het gaat om opslag in containers, met deze gezamenlijke capaciteit. -/
  containers : Option Nat := none
  /-- 28.1 a 3°: aantal autowrakken en overige voertuigwrakken samen. -/
  wrakken : Nat := 0
  /-- 28.3 d: wrakken voor hulpverlening door een aangewezen organisatie, of voor onderzoek door
  politie of justitie. -/
  wrakkenHulpOfOnderzoek : Bool := false
  /-- 28.1 a 4°. -/
  gevaarlijk : Bool := false
  /-- 28.1 b: verwerken, vernietigen of overslaan. -/
  verwerkt : Bool := false
  /-- 28.1 c en d: storten of anderszins op of in de bodem brengen, huishoudelijk. -/
  bodemHuishoudelijk : Nat := 0
  /-- 28.1 c en d, bedrijfsafval. -/
  bodemBedrijfs : Nat := 0
  /-- 28.3 a, c, f of g: afvalwater, Besluit bodemkwaliteit, onderhoudsspecie, tankreiniging. -/
  overigUitgezonderd : Bool := false
  deriving DecidableEq, Repr

/-- 28.1 met 28.3. -/
def Afval.aangewezen (a : Afval) : Bool :=
  !a.overigUitgezonderd &&
    (((decide (5 ≤ a.huishoudelijk) || decide (5 ≤ a.bedrijfs)) &&
        !(match a.containers with | some c => decide (c ≤ 35) | none => false)) ||
      (decide (5 ≤ a.wrakken) && !a.wrakkenHulpOfOnderzoek) || a.gevaarlijk || a.verwerkt ||
      decide (1 ≤ a.bodemHuishoudelijk) || decide (50 ≤ a.bodemBedrijfs))

/-! ## Overige activiteiten -/

/-- De aanwijzende onderdelen die geen handeling met een stofgroep zijn. -/
inductive Activiteit where
  /-- 2.1 b en 2.3: druk of stroming van gas regelen of meten (Nm³/uur, aanvoerdruk in kPa). -/
  | gasdrukRegelen (nm3PerUur kPa : Nat)
  /-- 2.1 c: gassen tot ontbranding brengen voor een schokgolf. -/
  | schokgolf
  /-- 8.1 a: dieren kweken, fokken, mesten, houden, verhandelen, verladen of wegen. -/
  | dieren
  /-- 8.1 b en e: slachten; activiteiten met dierlijke bijproducten. -/
  | slachtenOfBijproducten
  /-- 13.1 a: vliegtuigen, motoren, motorvoertuigen, caravans, landbouwwerktuigen of bromfietsen
  vervaardigen, onderhouden, repareren, reinigen, verhandelen, verhuren enz. -/
  | voertuigbedrijf
  /-- 13.1 b en 13.2: aantal geparkeerde vrachtvoertuigen boven 3500 kg. -/
  | vrachtwagensParkeren (aantal : Nat) (openbaarParkeerterrein : Bool)
  /-- 14.1. -/
  | spoorvoertuigenOfEmplacement
  /-- 16.1 c. -/
  | grafischeTechnieken
  /-- 17.1 en 17.2. -/
  | schietenOfWerpen (krijgsmachtAlleenNietScherp : Bool)
  /-- 18.1 en 18.2: horeca, logies en aanverwante inrichtingen. `alleenLogiesOntbijt`: het aantal
  personen als uitsluitend logies en ontbijt wordt verstrekt. -/
  | horeca (alleenLogiesOntbijt : Option Nat) (standplaatsen : Nat)
  /-- 19.1 a: speelautomaten voor gebruik door anderen. -/
  | speelautomaten (aantal : Nat)
  /-- 19.1 b–d en f: dansen, sport, muziek of zwemmen. -/
  | dansenSportMuziekZwemmen
  /-- 19.1 e: recreatie met geluidsinstallatie, sportterrein of openluchttheater. -/
  | recreatieMetGeluid
  /-- 19.1 g. -/
  | gemotoriseerdeModellenOfWedstrijd
  /-- 19.1 h: ligplaatsen voor pleziervaartuigen in een jachthaven. -/
  | jachthaven (ligplaatsen : Nat)
  /-- 19.1 i. -/
  | bogenOfLuchtdrukwapens
  /-- 20.1 a 1° en 20.2: rotordiameter in centimeter. -/
  | windturbine (rotordiameter : Nat)
  /-- 20.1 a 2°. -/
  | waterkracht
  /-- 20.1 a 3° en 20.3: gezamenlijk vermogen in watt. -/
  | stralingsenergie (watt : Nat)
  /-- 20.1 a 4° en 20.4. -/
  | thermischNaarElektrisch (watt : Nat)
  /-- 20.1 b: transformatoren buiten een gesloten gebouw, vermogen in MVA. -/
  | transformatorstation (mva : Nat)
  /-- 21.1 en 21.2. -/
  | ingeperktGebruikGgo (uitsluitendUitgezonderdeTypen : Bool)
  /-- 22: opslag of overslag van andere stuk- of bulkgoederen, oppervlakte in m². -/
  | andereGoederen (oppervlakte : Nat)
  /-- 23.1 en 23.2. -/
  | ziekenhuisOfZorg (praktijkHuisartsOfDierenarts : Bool)
  /-- 24.1, 25.1 en 26.1. -/
  | koolelektroden | tanksReinigen | brandbestrijdingOefenen
  /-- 27.1 en 27.2. -/
  | afvalwater (alleenOpslagInSepticTank : Bool)
  /-- 29.1 en 29.2: militaire inrichting; het tweede geldt alleen voor schietterreinen (g). -/
  | militair (schietterreinAlleenNietScherp : Bool)
  deriving DecidableEq, Repr

/-- De categorie waarin de activiteit de inrichting aanwijst; `none` als een drempel niet is
gehaald of een uitzondering geldt.

18.2 b zondert letterlijk "inrichtingen waar ten hoogste 15 standplaatsen voor kampeermiddelen
aanwezig zijn" uit. Een café zonder standplaatsen valt daar niet onder: anders zou 18.1 leeg zijn. -/
def Activiteit.categorie : Activiteit → Option Nat
  | .gasdrukRegelen n p =>
      if (n ≤ 10 ∧ p ≤ 800) ∨ (n ≤ 500 ∧ p ≤ 20) then none else some 2
  | .schokgolf => some 2
  | .dieren | .slachtenOfBijproducten => some 8
  | .voertuigbedrijf => some 13
  | .vrachtwagensParkeren n openbaar => if 3 ≤ n ∧ openbaar = false then some 13 else none
  | .spoorvoertuigenOfEmplacement => some 14
  | .grafischeTechnieken => some 16
  | .schietenOfWerpen nietScherp => if nietScherp then none else some 17
  | .horeca logies standplaatsen =>
      if (match logies with | some n => decide (n ≤ 15) | none => false) ||
          decide (0 < standplaatsen ∧ standplaatsen ≤ 15)
      then none else some 18
  | .speelautomaten n => if 3 ≤ n then some 19 else none
  | .dansenSportMuziekZwemmen | .recreatieMetGeluid | .gemotoriseerdeModellenOfWedstrijd
  | .bogenOfLuchtdrukwapens => some 19
  | .jachthaven n => if 10 ≤ n then some 19 else none
  | .windturbine d => if d < 200 then none else some 20
  | .waterkracht => some 20
  | .stralingsenergie w => if w < 4000 then none else some 20
  | .thermischNaarElektrisch w => if w < 1500 then none else some 20
  | .transformatorstation mva => if 200 ≤ mva then some 20 else none
  | .ingeperktGebruikGgo uitgezonderd => if uitgezonderd then none else some 21
  | .andereGoederen m2 => if 2000 ≤ m2 then some 22 else none
  | .ziekenhuisOfZorg praktijk => if praktijk then none else some 23
  | .koolelektroden => some 24
  | .tanksReinigen => some 25
  | .brandbestrijdingOefenen => some 26
  | .afvalwater septic => if septic then none else some 27
  | .militair nietScherp => if nietScherp then none else some 29

/-! ## De aanwijzing (art. 2.1) -/

/-- Bijlage I, onderdeel B: gronden die een inrichting aanwijzen en tegelijk vergunningplichtig maken.
Of zo'n grond er is, hangt af van de reikwijdte van een ander besluit. -/
inductive OnderdeelB where
  /-- Lid 1 onder a. -/
  | besluitExterneVeiligheidInrichtingen | besluitInformatieRampenEnCrises
  | besluitRisicosZwareOngevallen2015 | regelingenVcm | regelingStortplaatsenBaggerspecie
  /-- Lid 1 onder b: activiteit aangewezen krachtens art. 7.2 Wet milieubeheer
  (milieueffectrapportage), met de uitzonderingen die onder b staan. -/
  | merPlichtig
  /-- Lid 1 onder c: plaats met zorg voor een gesloten stortplaats (art. 8.49 Wet milieubeheer). -/
  | geslotenStortplaats
  /-- Lid 1 onder d: art. 3.3 lid 3 en 4 (minister als bevoegd gezag). -/
  | art3_3_lid3_4
  /-- Lid 2: veehouderij op de jaarlijkse lijst voor zwevende deeltjes. -/
  | veehouderijPm10
  deriving DecidableEq, Repr

/-- Feiten over een bedrijvigheid, voor bijlage I. -/
structure Kenmerken where
  elektromotoren : List Toestel := []
  verbrandingsmotoren : List Toestel := []
  stookinstallaties : List Toestel := []
  stoffen : List Stofactiviteit := []
  gasopslag : List Gasopslag := []
  afval : Afval := {}
  activiteiten : List Activiteit := []
  /-- Art. 2.1 lid 4: inrichting voor de uitoefening van detailhandel. -/
  detailhandel : Bool := false
  /-- 4.2: apotheek of praktijk van huisarts of dierenarts. -/
  apotheekOfPraktijk : Bool := false
  /-- Bijlage I, onderdeel B: de gronden die zich voordoen. -/
  onderdeelB : List OnderdeelB := []
  deriving DecidableEq, Repr

/-- De categorieën van bijlage I, onderdeel C, waarin de bedrijvigheid valt. -/
def bijlageI_C_categorieen (k : Kenmerken) : List Nat :=
  (if cat1_1_a k.elektromotoren || cat1_1_b k.verbrandingsmotoren || cat1_1_c k.stookinstallaties
    then [1] else []) ++
  (if k.gasopslag.any fun g => !g.buitenBeschouwing then [2] else []) ++
  (if cat3_4_teVeelBuskruit k.stoffen then [3] else []) ++
  ((k.stoffen.filter fun s => s.aangewezen k.detailhandel &&
      !(k.apotheekOfPraktijk && s.groep.categorie == 4)).map (·.groep.categorie)) ++
  k.activiteiten.filterMap (·.categorie) ++
  (if k.afval.aangewezen then [28] else [])

/-- Art. 2.1 lid 1 (met lid 4): de bedrijvigheid behoort tot een aangewezen categorie als bedoeld
in art. 1.1 lid 3 van de Wet milieubeheer. -/
@[artikel "2.1" 1]
def art2_1_aangewezen (k : Kenmerken) : Bool :=
  !k.onderdeelB.isEmpty || !(bijlageI_C_categorieen k).isEmpty

/-! ## Gevolgen -/

/-- Een gewoon café is categorie 18; motoren of vermogen doen er niet toe. -/
theorem cafe_aangewezen :
    bijlageI_C_categorieen { activiteiten := [.horeca none 0] } = [18] := by decide

/-- Een bed and breakfast voor ten hoogste 15 personen is om die reden niet aangewezen. -/
theorem logiesOntbijt_nietAangewezen (n : Nat) (h : n ≤ 15) :
    art2_1_aangewezen { activiteiten := [.horeca (some n) 0] } = false := by
  simp [art2_1_aangewezen, bijlageI_C_categorieen, Activiteit.categorie, h, cat1_1_a, cat1_1_b,
    cat1_1_c, motorvermogen, cat3_4_teVeelBuskruit, Afval.aangewezen]

/-- Een winkel met kleding en levensmiddelen in voorraad is niet aangewezen; met een koelmotor
van 2 kW wel. -/
example : art2_1_aangewezen
    { detailhandel := true, stoffen := [⟨.textiel, .opslaan, 0, none⟩, ⟨.vlees, .opslaan, 0, none⟩] }
      = false := by decide
example : art2_1_aangewezen
    { detailhandel := true, stoffen := [⟨.textiel, .opslaan, 0, none⟩],
      elektromotoren := [{ watt := 2000 }] } = true := by decide

/-- Zes motoren van 0,25 kW tellen niet mee; twee van 0,8 kW samen wel. -/
example : cat1_1_a (List.replicate 6 { watt := 250 }) = false ∧
    cat1_1_a (List.replicate 2 { watt := 800 }) = true := by decide

/-- De lift en de ventilatie van een woongebouw maken er geen inrichting van. -/
example : art2_1_aangewezen
    { elektromotoren := [{ watt := 8000, voorWoongebouw := true }] } = false := by decide

/-- 25 kg consumentenvuurwerk in opslag blijft buiten beschouwing, meer niet. -/
example : bijlageI_C_categorieen { stoffen := [⟨.consumentenvuurwerk, .opslaan, 25000, none⟩] } = [] ∧
    bijlageI_C_categorieen { stoffen := [⟨.consumentenvuurwerk, .opslaan, 25001, none⟩] } = [3] := by
  decide

/-- Vier opgeslagen autowrakken wijzen niet aan, vijf wel; bij onderzoek door politie nooit. -/
theorem wrakken_drempel (n : Nat) (onderzoek : Bool) :
    Afval.aangewezen { wrakken := n, wrakkenHulpOfOnderzoek := onderzoek } =
      (decide (5 ≤ n) && !onderzoek) := by
  simp [Afval.aangewezen]

/-- Een activiteit die niet is aangewezen, verandert de aanwijzing door een andere niet: meer
activiteiten maken nooit dat een inrichting buiten bijlage I raakt. -/
theorem activiteit_erbij (k : Kenmerken) (a : Activiteit) (h : art2_1_aangewezen k = true) :
    art2_1_aangewezen { k with activiteiten := a :: k.activiteiten } = true := by
  simp only [art2_1_aangewezen, bijlageI_C_categorieen, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem, List.mem_append] at h ⊢
  rcases h with h | ⟨c, h⟩
  · exact .inl h
  · refine .inr ⟨c, ?_⟩
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · refine .inl (.inr ?_)
      rw [List.mem_filterMap] at h ⊢
      obtain ⟨b, hb, e⟩ := h
      exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
    · exact .inr h

end Wetgeving.BesluitOmgevingsrecht
