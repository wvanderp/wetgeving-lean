import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming

/-!
# Burgerlijk Wetboek Boek 1, titel 14: voogdij (art. 1:280–1:336a)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Het begin en einde van voogdij krachtens een beschikking rekent `gezagsingang` in `OuderlijkGezag.lean` uit; de gronden voor beëindiging (art. 1:327) staan in
`CurateleEnGezag.lean`. Het bewind van de voogd staat in `VoogdijBewind.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Begin en einde (art. 1:280–1:283) -/

/-- Art. 1:280 onder a: een door een ouder benoemde voogd verklaart zich bereid binnen veertien dagen na de betekening, of binnen twee maanden als hij in het buitenland is. De voogdij begint met die verklaring. -/
@[artikel "1:280"]
def art1_280_bereidverklaringTot (betekend : Dag) (buitenNederland : Bool) : Option Dag :=
  AlgemeneTermijnenwet.einddag betekend (if buitenNederland then .maanden 2 else .dagen 14)

/-- De voogdij van de aangewezen voogd begint op de dag van een tijdige verklaring; anders niet. -/
@[artikel "1:280"]
def art1_280_begint (betekend verklaard : Dag) (buitenNederland : Bool) : Option Dag :=
  if (art1_280_bereidverklaringTot betekend buitenNederland).any (fun e => decide (verklaard ≤ e)) then some verklaard else none

/-- Art. 1:281 lid 1: de beschikkingen die de voogdij beëindigen; vanaf wanneer volgt uit `gezagsingang`. -/
@[artikel "1:281" 1]
inductive Voogdijeinde where
  | ontslagOfBeeindiging
  | gezagAanOuders
  | andereVoogd299a
  deriving DecidableEq, Repr

/-- Een verzoek om samen voogd te zijn. -/
@[artikel "1:282" 1, artikel "1:282" 4]
structure SamenVoogd where
  eensluidend : Bool := true
  nauweBetrekking : Bool := true
  /-- Tijdelijke voogdij naar art. 1:296 of 1:297. -/
  tijdelijk : Bool := false
  rechtspersoon : Bool := false
  weging : Belangenweging
  deriving DecidableEq, Repr

/-- Art. 1:282 lid 1, 3 en 4: gezamenlijke voogdij, tenzij gegronde vrees voor verwaarlozing; niet bij tijdelijke voogdij en niet met een rechtspersoon. -/
@[artikel "1:282" 1, artikel "1:282" 3, artikel "1:282" 4]
def SamenVoogd.toewijsbaar (s : SamenVoogd) : Bool :=
  s.eensluidend && s.nauweBetrekking && !s.tijdelijk && !s.rechtspersoon && Gezagsverzoek.gezamenlijkeVoogdij.toets.toewijzen s.weging

/-- Hoeveel iemand voor het kind moet doen dat onder zijn voogdij staat. -/
@[artikel "1:282" 6, artikel "1:336"]
inductive Verzorgingsplicht where
  /-- Art. 1:336: ervoor zorgen dat het kind wordt verzorgd en opgevoed. -/
  | latenVerzorgen
  /-- Art. 1:282 lid 6: zelf verzorgen en opvoeden. -/
  | zelfVerzorgen
  deriving DecidableEq, Repr

/-- Art. 1:282 lid 2, 5 en 6 en 1:336: wie alleen voogd is, zorgt dát het kind wordt verzorgd; twee voogden samen moeten en mogen het zelf doen. Geschillen gaan als bij ouders naar de rechtbank. -/
@[artikel "1:282" 2, artikel "1:282" 5, artikel "1:282" 6, artikel "1:336"]
def voogdVerzorgingsplicht (gezamenlijk : Bool) : Verzorgingsplicht := if gezamenlijk then .zelfVerzorgen else .latenVerzorgen

/-- Art. 1:282 lid 6: samen zijn zij ook onderhoudsplichtig zolang de voogdij duurt, behalve als pleegouders met een pleegcontract. -/
@[artikel "1:282" 6]
def art1_282_onderhoudsplichtig (gezamenlijk pleegcontract : Bool) : Bool := gezamenlijk && !pleegcontract

/-- **Een voogd alleen betaalt niets voor het kind, twee voogden samen wel.** Wie een partner medevoogd laat worden, haalt een onderhoudsplicht in huis. -/
theorem art1_282_dubbelIsDuurder (p : Bool) : art1_282_onderhoudsplichtig false p = false ∧ art1_282_onderhoudsplichtig true false = true := by simp [art1_282_onderhoudsplichtig]

/-- Art. 1:282a, 1:282b en 1:323: na het einde van de gezamenlijke voogdij blijft bij overlijden de ander alleen over; anders bepaalt de rechter wie verdergaat. -/
@[artikel "1:282a", artikel "1:282b", artikel "1:323"]
inductive NaGezamenlijkeVoogdij where
  | anderVanRechtswege
  | rechterWijstAan
  deriving DecidableEq, Repr

@[artikel "1:282a", artikel "1:282b", artikel "1:323"]
def naGezamenlijkeVoogdij (doorOverlijden : Bool) : NaGezamenlijkeVoogdij := if doorOverlijden then .anderVanRechtswege else .rechterWijstAan

/-- Waardoor de gezamenlijke voogdij eindigt (art. 1:282a lid 1). -/
@[artikel "1:282a" 1]
inductive EindeSamenVoogd where
  | overlijden (op : Dag)
  /-- De beschikking die de gezamenlijke uitoefening of de voogdij beëindigt; `voorraadVerzonden`: de dag van verstrekking of verzending als zij uitvoerbaar bij voorraad is. -/
  | beschikking (gewijsde : Dag) (voorraadVerzonden : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 1:282a: de dag waarop de gezamenlijke voogdij eindigt. Lid 2 volgt sinds 1 juli 2025 dezelfde regel als elke andere beslissing over gezag (`gezagsingang`). -/
@[artikel "1:282a" 1, artikel "1:282a" 2]
def EindeSamenVoogd.dag : EindeSamenVoogd → Dag
  | .overlijden op => op
  | .beschikking gewijsde voorraad => gezagsingang gewijsde voorraad

/-- **Hoger beroep houdt een samen gevoerde voogdij niet in stand als de beschikking uitvoerbaar bij voorraad is.** Zij eindigt dan de dag na verzending, hoe lang het beroep ook duurt; anders pas als de beschikking vaststaat. -/
theorem art1_282a_lid2_beroep (gewijsde verzonden : Dag) :
    (EindeSamenVoogd.beschikking gewijsde (some verzonden)).dag = verzonden + 1 ∧ (EindeSamenVoogd.beschikking gewijsde none).dag = gewijsde := by
  simp [EindeSamenVoogd.dag, gezagsingang]

/-- Art. 1:283: een instelling of aanvaarde rechtspersoon met voogdij procedeert daarover zonder advocaat en kosteloos; een gewone voogd niet. -/
@[artikel "1:283"]
def art1_283_kosteloos (rechtspersoonMetVoogdij : Bool) : Bool := rechtspersoonMetVoogdij

vereist Jeugdwet art "5.2" voor art1_282_onderhoudsplichtig omdat "art. 1:282 lid 6: het pleegcontract"

/-! ## Aanwijzing door een ouder (art. 1:292 en 1:293) -/

/-- Een aanwijzing van een voogd voor na de dood, in een testament of in het gezagsregister. -/
@[artikel "1:292" 1, artikel "1:292" 2, artikel "1:292" 4]
structure Voogdaanwijzing where
  op : Dag
  personen : List String
  rechtspersoon : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:292 lid 1 en 2: een of twee personen, geen rechtspersoon. -/
@[artikel "1:292" 1, artikel "1:292" 2]
def Voogdaanwijzing.geldig (v : Voogdaanwijzing) : Bool := (v.personen.length == 1 || v.personen.length == 2) && !v.rechtspersoon

/-- Art. 1:292 lid 4: van twee verschillende aanwijzingen telt de laatste, of dat nu het testament of het register is. -/
@[artikel "1:292" 4]
def art1_292_geldende (testament register : Voogdaanwijzing) : Voogdaanwijzing := if register.op ≤ testament.op then testament else register

/-- Art. 1:293: de aanwijzing werkt niet als de andere ouder het gezag heeft (van rechtswege of door de rechter), als de overledene zelf geen gezag had, of als zijn partner van rechtswege voogd wordt (art. 1:253x). -/
@[artikel "1:293"]
def art1_293_werkt (andereOuderHeeftGezag overledeneHadGezag partnerWordtVoogd : Bool) : Bool := !andereOuderHeeftGezag && overledeneHadGezag && !partnerWordtVoogd

/-- **Zolang de andere ouder gezag heeft, kan een ouder in zijn testament niet over de opvoeding beschikken.** Ook daarna kan die ouder de aangewezen voogd een jaar lang met de soepele toets van art. 1:253h lid 3 verdringen. -/
theorem art1_293_testamentZwak (o p : Bool) : art1_293_werkt true o p = false ∧ naOverlijden true false = .ouderHoudtGezag := by simp [art1_293_werkt, naOverlijden]

/-- Art. 1:292 lid 3: wezen beide ouders iemand aan en is onbekend wie het eerst stierf, dan kiest de rechtbank wiens aanwijzing telt. Staat de volgorde vast, dan die van de langstlevende: de eerste aanwijzing verviel toen de ander het gezag alleen kreeg. -/
@[artikel "1:292" 3]
def art1_292_lid3_rechterKiest (beideAangewezen volgordeOnbekend : Bool) : Bool := beideAangewezen && volgordeOnbekend

/-! ## Benoeming door de rechter (art. 1:295–1:306a) -/

/-- Waarom de rechtbank een voogd benoemt. -/
@[artikel "1:295", artikel "1:296" 1, artikel "1:297" 1]
inductive Benoemingsgrond where
  /-- Art. 1:295: geen ouderlijk gezag en geen voogd. -/
  | geenGezag
  /-- Art. 1:296: in afwachting van het begin van de voogdij. -/
  | wachtenOpVoogd
  /-- Art. 1:297 lid 1 onder a. -/
  | tijdelijkOnmogelijk
  /-- Onder b. -/
  | onbekendeVerblijfplaats
  /-- Onder c. -/
  | inGebreke
  deriving DecidableEq, Repr

/-- Art. 1:296, 1:297 en 1:298: een tijdelijke voogd; zolang is de uitoefening door de eigenlijke voogd geschorst. -/
@[artikel "1:296" 1, artikel "1:297" 1, artikel "1:298"]
def Benoemingsgrond.tijdelijk : Benoemingsgrond → Bool
  | .geenGezag => false
  | _ => true

/-- Art. 1:297 lid 2: is de voogd in gebreke, dan kan de vervanger een beloning krijgen en is de voogd aansprakelijk voor de kosten en voor diens verrichtingen. -/
@[artikel "1:297" 2]
def Benoemingsgrond.voogdAansprakelijk (g : Benoemingsgrond) (gezamenlijkeVoogdij : Bool) : Bool := g == .inGebreke && !gezamenlijkeVoogdij

/-- **Een voogd die ziek of zoek is, betaalt niet voor zijn vervanger; een voogd die het laat afweten wel**, tenzij er een tweede voogd is die het overneemt (lid 4). -/
theorem art1_297_lid2_alleenInGebreke (g : Benoemingsgrond) (samen : Bool) : g.voogdAansprakelijk samen = true ↔ g = .inGebreke ∧ samen = false := by
  cases g <;> cases samen <;> decide

/-- Art. 1:296 lid 2 en 1:297 lid 3: is de reden weg, dan ontslaat de rechtbank de tijdelijke voogd op verzoek; bij art. 1:297 niet als zijn ontslag in strijd is met wat het kind nodig heeft. De tekst "tenzij de rechtbank dit niet in het belang van het kind noodzakelijk
oordeelt" is hier letterlijk gelezen: geen ontslag als de rechtbank het niet noodzakelijk vindt. De ruimere lezing weigert het ontslag alleen als het belang van het kind dat vordert. -/
@[artikel "1:296" 2, artikel "1:297" 3]
def Benoemingsgrond.ontslagTijdelijke (g : Benoemingsgrond) (redenVervallen verzoek noodzakelijkVoorKind : Bool) : Bool :=
  redenVervallen && verzoek && match g with
    | .geenGezag => false
    | .wachtenOpVoogd => true
    | _ => noodzakelijkVoorKind

/-- Art. 1:297 lid 4: bij twee voogden gaat de ander alleen door en herleeft de gezamenlijke voogdij vanzelf. -/
@[artikel "1:297" 4, artikel "1:324" 3, artikel "1:324" 4]
def art1_297_lid4_anderAlleen (gezamenlijk uitvalVanEen : Bool) : Bool := gezamenlijk && uitvalVanEen

/-- Art. 1:299: wie de benoeming kan vragen; de rechtbank kan het ook ambtshalve. -/
@[artikel "1:299", artikel "1:324" 2]
inductive Voogdijverzoeker where
  | bloedOfAanverwant
  | raad
  | schuldeiser
  | andereBelanghebbende
  | voogdZelf
  | ambtshalve
  deriving DecidableEq, Repr

/-- Een verzoek van pleegouders om de voogd te vervangen (art. 1:299a). -/
@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 3, artikel "1:299a" 4, artikel "1:299a" 6]
structure Pleegvoogdijverzoek where
  inGezinSinds : Datum
  verzoek : Datum
  /-- Lid 1 en 6: met instemming van de voogd, of van beide voogden. -/
  instemmingVoogd : Bool := true
  /-- Geplaatst uit hoofde van een ondertoezichtstelling of voorlopige voogdij. -/
  viaMaatregel : Bool := false
  /-- Lid 2: alle verzorgers vragen het samen. -/
  alleVerzorgers : Bool := true
  belangKind : Bool
  /-- Lid 4: de voogd wil niet zelf ontslag nemen. -/
  voogdWilNietWeg : Bool
  deriving DecidableEq, Repr

/-- Art. 1:299a: na een jaar verzorging kan de kinderrechter de verzorger tot voogd benoemen, als dat in het belang van het kind is en de voogd niet uit zichzelf opstapt. -/
@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 4, artikel "1:299a" 6]
def Pleegvoogdijverzoek.toewijsbaar (p : Pleegvoogdijverzoek) : Bool :=
  pleegjaar p.inGezinSinds p.verzoek && p.instemmingVoogd && !p.viaMaatregel && p.alleVerzorgers && p.belangKind && p.voogdWilNietWeg

/-- Art. 1:299a lid 5: zolang dit verzoek loopt, kan de voogd geen vervangende toestemming krijgen om het kind weg te halen. -/
@[artikel "1:299a" 5]
def art1_299a_lid5_verhuizingGeblokkeerd (verzoekLoopt : Bool) : Bool := verzoekLoopt

/-- Art. 1:301: wanneer de ambtenaar van de burgerlijke stand de rechtbank bericht: een overledene met minderjarige kinderen, of een geboorte waarbij de moeder niet van rechtswege het gezag heeft. Lid 2: was de overledene gescheiden en leeft de andere ouder, dan
meldt hij dat ook. -/
@[artikel "1:301" 1, artikel "1:301" 2]
def art1_301_melden (overlijdenMetMinderjarigeKinderen geboorteMoederZonderGezag : Bool) : Bool := overlijdenMetMinderjarigeKinderen || geboorteMoederZonderGezag

/-- **Bevalt een meisje van zeventien, dan gaat er bericht naar de rechtbank; bevalt een volwassene, dan niet.** -/
theorem art1_301_jongeMoeder (o : Datum) (g : Datum) :
    art1_301_melden false (({ relatie := .eenOuder false, moederOnbevoegd := art1_246_onbevoegd g o } : Gezin).gezag.isEmpty) = art1_246_onbevoegd g o := by
  cases h : art1_246_onbevoegd g o <;> simp [art1_301_melden, Gezin.gezag, Ouderrelatie.dragers]

/-- Wie voogd kan worden over een kind. -/
@[artikel "1:302" 1, artikel "1:302" 2]
inductive Voogdsoort where
  | natuurlijkPersoon
  | gecertificeerdeInstelling
  | aanvaardeRechtspersoon
  deriving DecidableEq, Repr

/-- Art. 1:302 lid 1 en 2: van de rechtspersonen een gecertificeerde instelling, maar voor een asielzoekend kind of een aangewezen groep uitsluitend de aanvaarde rechtspersoon. Een natuurlijk persoon kan altijd. -/
@[artikel "1:302" 1, artikel "1:302" 2]
def Voogdsoort.benoembaar (v : Voogdsoort) (asielkindOfAangewezen : Bool) : Bool := match v with
  | .natuurlijkPersoon => true
  | .gecertificeerdeInstelling => !asielkindOfAangewezen
  | .aanvaardeRechtspersoon => asielkindOfAangewezen

/-- **Na de asielprocedure verandert de bevoegde voogd niet vanzelf, maar een nieuwe benoeming wel**: per kind is er steeds precies één soort rechtspersoon die voogd kan worden. -/
theorem art1_302_eenSoort (a : Bool) : Voogdsoort.gecertificeerdeInstelling.benoembaar a ≠ Voogdsoort.aanvaardeRechtspersoon.benoembaar a := by cases a <;> decide

/-- Art. 1:303 en 1:304 (en 1:302 lid 4): de instelling heeft de bevoegdheden van een gewone voogd. Voor schade door slechte voogdij zijn naast haar de bestuurders hoofdelijk aansprakelijk, tenzij een bestuurder bewijst dat hij geen schuld heeft. -/
@[artikel "1:302" 4, artikel "1:303", artikel "1:304" 1, artikel "1:304" 2]
def art1_304_bestuurderAansprakelijk (schadeDoorSlechteVoogdij bewijstGeenSchuld : Bool) : Bool := schadeDoorSlechteVoogdij && !bewijstGeenSchuld

/-- Art. 1:306: een instelling plaatst het kind alleen met toestemming van de rechtbank buiten Nederland; die geeft haar alleen als de plaatsing wenselijk is. -/
@[artikel "1:306" 1, artikel "1:306" 2]
def art1_306_buitenlandPlaatsing (wenselijk : Bool) : Bool := Gezagstoets.alleenIndienWenselijk.toewijzen { wenselijk, verzet := false, vreesVerwaarlozing := false }

/-- Art. 1:306a: deze afdeling geldt niet voor voorlopige voogdij (art. 1:241, 1:268 en 1:331). -/
@[artikel "1:306a"]
def art1_306a_vanToepassing (voorlopig : Bool) : Bool := !voorlopig

/-! ## Ontslag, onbevoegdheid en beëindiging (art. 1:322–1:335) -/

/-- Art. 1:322 lid 1: wanneer een voogd ontslag kan krijgen. -/
@[artikel "1:322" 1]
inductive Ontslaggrond where
  | gebrekSindsAanvang
  | pensioenleeftijd
  /-- Een ander is schriftelijk bereid, en de rechtbank vindt de overneming in het belang van het kind. -/
  | overname (bevoegd inBelangKind : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:322: het ontslag. Lid 2: twee voogden samen alleen als zij allebei weg willen. -/
@[artikel "1:322" 1, artikel "1:322" 2]
def Ontslaggrond.mogelijk (o : Ontslaggrond) (gezamenlijk beidenWillen : Bool) : Bool :=
  (!gezamenlijk || beidenWillen) && match o with
    | .gebrekSindsAanvang | .pensioenleeftijd => true
    | .overname bevoegd belang => bevoegd && belang

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Ontslaggrond omdat "art. 1:322 lid 1 b: de pensioengerechtigde leeftijd"

/-- Art. 1:324 lid 1: een onbevoegde voogd (art. 1:246) wordt ontslagen en vervangen, ook als de grond later wegvalt. Een ouder verliest het gezag dan niet, maar kan het niet uitoefenen (art. 1:253q). -/
@[artikel "1:324" 1]
def art1_324_ontslag (onbevoegd gezamenlijk : Bool) : Bool := onbevoegd && !gezamenlijk

/-- Art. 1:326: ook een kind onder voogdij van een natuurlijk persoon kan onder toezicht komen; de voogd mag dat zelf vragen en laten verlengen. Bij een rechtspersoon als voogd kan het niet. -/
@[artikel "1:326" 1, artikel "1:326" 2]
def art1_326_mogelijk (voogd : Voogdsoort) (f : Toezichtsfeiten) : Bool := voogd == .natuurlijkPersoon && f.grond

/-- De feiten bij beëindiging van de voogdij van een rechtspersoon. -/
@[artikel "1:328"]
structure Rechtspersoonsfeiten where
  ernstigBedreigd : Bool
  /-- Onder a: geen verantwoorde hulp naar art. 4.1.1 lid 2 Jeugdwet. -/
  nietVerantwoord : Bool
  /-- Onder b: de raad niet "overeenkomstig artikel 305" op de hoogte gehouden. Art. 1:305 is vervallen. -/
  raadNietIngelicht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:328, naar de letter. -/
@[artikel "1:328"]
def art1_328_letterlijk (f : Rechtspersoonsfeiten) : Bool := f.ernstigBedreigd && (f.nietVerantwoord || f.raadNietIngelicht)

/-- Art. 1:328 zoals het nu kan werken: onder b verwijst naar een plicht die niet meer bestaat, dus alleen onder a blijft over. -/
@[artikel "1:328"]
def art1_328_werkzaam (f : Rechtspersoonsfeiten) : Bool := f.ernstigBedreigd && f.nietVerantwoord

/-- **Art. 1:328 onder b is leeg**: de lezingen verschillen precies als een instelling de raad niet inlicht en verder verantwoord werkt. -/
theorem art1_328_verschil (f : Rechtspersoonsfeiten) :
    art1_328_letterlijk f ≠ art1_328_werkzaam f ↔ f.ernstigBedreigd = true ∧ f.nietVerantwoord = false ∧ f.raadNietIngelicht = true := by
  obtain ⟨a, b, c⟩ := f; cases a <;> cases b <;> cases c <;> decide

vereist Jeugdwet art "4.1.1" lid 2 voor art1_328_werkzaam omdat "art. 1:328 onder a: verantwoorde hulp"
vereist WetOpnemingBuitenlandseKinderenTerAdoptie art "2" voor Beeindigingsfeiten omdat "art. 1:327 onder c: de beginseltoestemming"

/-- Wie beëindiging of schorsing van de voogdij kan vragen. -/
@[artikel "1:329" 1, artikel "1:329" 2, artikel "1:331" 3]
inductive VerzoekerVoogdijeinde where
  | raad
  | openbaarMinisterie
  | verwant (v : Verwantschap)
  /-- Verzorgers in het gezin; `naWeigering`: de voogd heeft hun toestemming naar art. 1:336a moeten vragen. -/
  | verzorger (naWeigering : Bool)
  | voogdZelf
  deriving DecidableEq, Repr

/-- Art. 1:329 lid 1 en 2: de raad, het openbaar ministerie en bloed- of aanverwanten tot en met de vierde graad; verzorgers alleen als art. 1:336a is toegepast. -/
@[artikel "1:329" 1, artikel "1:329" 2, artikel "1:331" 3]
def VerzoekerVoogdijeinde.bevoegd : VerzoekerVoogdijeinde → Bool
  | .raad | .openbaarMinisterie => true
  | .verwant v => v.totEnMet 4
  | .verzorger naWeigering => naWeigering
  | .voogdZelf => false

/-- **Een neef kan de voogdij laten beëindigen, maar het gezag van een ouder niet.** Bij ouders noemt art. 1:267 geen familie. -/
theorem art1_329_familie : (VerzoekerVoogdijeinde.verwant ⟨2, 2⟩).bevoegd = true ∧ (VerzoekerVoogdijeinde.verwant ⟨3, 2⟩).bevoegd = false ∧
    ([Jeugdpartij.gecertificeerdeInstelling, .ouderZonderGezag, .omgangsgerechtigde, .minderjarige].any (Kinderrechtbesluit.beeindigingGezag.magVerzoeken · true)) = false := by decide

/-- Art. 1:329 lid 3: na een melding van de kantonrechter over het bewind (art. 1:367) kan de rechtbank de voogdij ook ambtshalve beëindigen. -/
@[artikel "1:329" 3]
def art1_329_ambtshalve (naMelding367 : Bool) : Bool := naMelding367

/-- Art. 1:331 lid 1: schorsing van een natuurlijk persoon als voogd, op dezelfde gronden als bij een ouder (art. 1:268). Lid 4: na drie maanden vervalt zij, zie `art1_241_lid4_geldt`. -/
@[artikel "1:331" 1, artikel "1:331" 4]
def art1_331_kanSchorsen (voogd : Voogdsoort) (ernstigVermoeden acuutEnErnstig : Bool) (leeftijd : Nat) (kanBelangenWaarderen gevaar geweigerd : Bool) : Bool :=
  voogd == .natuurlijkPersoon && art1_268_kanSchorsen ernstigVermoeden acuutEnErnstig leeftijd kanBelangenWaarderen gevaar geweigerd

/-- Art. 1:331 lid 2: bij gezamenlijke voogdij gaat de ander alleen door, tenzij een instelling de voorlopige voogdij krijgt. -/
@[artikel "1:331" 2]
def art1_331_opvolger (gezamenlijk instellingBelast : Bool) : Opvolger := if gezamenlijk && !instellingBelast then .voogd else .voorlopigeVoogdijInstelling

/-- Art. 1:331a en 1:332a: in plaats van schorsing, of na afwijzing van beëindiging, kan de rechtbank onder toezicht stellen. Anders dan bij ouders (art. 1:267a en 1:269) staat er niet bij dat de grond van art. 1:255 vervuld moet zijn; omdat zij naar dat artikel verwijzen is die hier
wel gevraagd. -/
@[artikel "1:331a", artikel "1:332a"]
def art1_331a_toezicht (f : Toezichtsfeiten) : Bool := f.grond

/-- Art. 1:334: bij beëindiging voorziet de rechtbank meteen in het gezag, tenzij de andere voogd alleen verdergaat; wie bevoegd is, kan erom vragen. -/
@[artikel "1:334" 1, artikel "1:334" 2, artikel "1:334" 3]
def art1_334_rechtbankVoorziet (gezamenlijk slechtsEenVoogd : Bool) : Bool := !(gezamenlijk && slechtsEenVoogd)

/-- Art. 1:335: wie de voogdij door beëindiging verloor, kan nooit meer voogd over dit kind worden. ("Artikel 327, eerste lid": art. 1:327 heeft geen leden.) -/
@[artikel "1:335"]
def art1_335_herbenoembaar (beeindigdOpGrondVan327 : Bool) : Bool := !beeindigdOpGrondVan327

/-- **Een ouder kan in zijn gezag worden hersteld, een voogd nooit.** -/
theorem art1_335_onherstelbaar : art1_277_herstel true true false false false = true ∧ art1_335_herbenoembaar true = false := ⟨rfl, rfl⟩

/-! ## Verblijf bij pleegouders (art. 1:336a) -/

/-- Hoe de rechter over het weghalen van een kind uit een pleeggezin beslist, als de verzorgers weigeren en zij het kind een jaar hebben. -/
@[artikel "1:253s" 2, artikel "1:265i" 2, artikel "1:336a" 2]
inductive Weghaler where
  | ouders
  | gecertificeerdeInstelling
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:253s lid 2 en 1:265i lid 2: toestemming tenzij weigering noodzakelijk is voor het kind. Art. 1:336a lid 2: geen toestemming tenzij het weghalen noodzakelijk is. -/
@[artikel "1:253s" 2, artikel "1:265i" 2, artikel "1:336a" 1, artikel "1:336a" 2]
def Weghaler.toestemming (w : Weghaler) (blijvenNoodzakelijk weghalenNoodzakelijk : Bool) : Bool := match w with
  | .ouders | .gecertificeerdeInstelling => !blijvenNoodzakelijk
  | .voogd => weghalenNoodzakelijk

/-- **Bij twijfel gaat het kind mee met zijn ouders, maar blijft het tegen zijn voogd bij de pleegouders.** De uitgangspunten van art. 1:253s en 1:336a zijn elkaars omgekeerde. -/
theorem art1_336a_omgekeerd : Weghaler.ouders.toestemming false false = true ∧ Weghaler.voogd.toestemming false false = false := ⟨rfl, rfl⟩

/-- Art. 1:336a lid 1, 3 en 4: met instemming van de voogd (bij twee: van allebei) geplaatst en een jaar verzorgd. De afwijzing geldt als in `art1_253s_afwijzingTot`; ook een verzoek naar art. 1:299a verlengt haar. -/
@[artikel "1:336a" 1, artikel "1:336a" 3, artikel "1:336a" 4]
def art1_336a_toestemmingNodig (instemmingAlleVoogden : Bool) (sinds op : Datum) : Bool := instemmingAlleVoogden && pleegjaar sinds op

vereist Vreemdelingenwet2000 art "28" voor Voogdsoort.benoembaar omdat "art. 1:302 lid 2: de aanvraag van een asielvergunning"

end Wetgeving.BurgerlijkWetboek
