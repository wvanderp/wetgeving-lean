import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorZaken
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag
import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid

/-!
# Burgerlijk Wetboek Boek 6: gevaarlijke stoffen, stortplaatsen en mijnbouw (art. 6:175–6:178)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De verjaring van deze vorderingen staat bij art. 3:310 (`Vordering.milieuschade` en `Schadegebeurtenis`). De regels van Boek 8 over gevaarlijke stoffen op schepen, wegen, sporen en in de lucht zijn nog niet uitgewerkt; dat zij gelden, is hier invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Gevaarlijke stoffen (art. 6:175) -/

/-- Waarom een stof bijzonder gevaarlijk is (art. 6:175 lid 1 en 6). -/
@[artikel "6:175" 1, artikel "6:175" 6]
inductive Stofgevaar where
  /-- Bekend is dat zij een bijzonder gevaar van ernstige aard oplevert (oordeel). -/
  | bekend
  /-- Ingedeeld volgens Verordening (EG) nr. 1272/2008 als ontplofbaar, oxiderend, ontvlambaar of vergiftig. -/
  | ingedeeld
  /-- Lid 6: aangewezen bij algemene maatregel van bestuur. `binnenBeperking`: de aanwijzing is beperkt tot concentraties, gevaren of situaties, en dit geval valt daarbinnen. -/
  | aangewezen (binnenBeperking : Bool)
  | geen
  deriving DecidableEq, Repr

@[artikel "6:175" 1, artikel "6:175" 6]
def Stofgevaar.bijzonder : Stofgevaar → Bool
  | .bekend | .ingedeeld => true
  | .aangewezen b => b
  | .geen => false

/-- Wie de stof heeft (art. 6:175 lid 1–3). -/
@[artikel "6:175" 1, artikel "6:175" 2, artikel "6:175" 3]
inductive Stofhouder where
  /-- Lid 1: wie de stof in beroep of bedrijf gebruikt of onder zich heeft, of een rechtspersoon die dat in de uitoefening van zijn taak doet. -/
  | gebruiker (beroepBedrijfOfTaakRechtspersoon : Bool)
  /-- Lid 2: een bewaarder die van het bewaren van zulke stoffen zijn bedrijf maakt. -/
  | bewaarbedrijf
  /-- Lid 2: een vervoerder, expediteur, stuwadoor of soortgelijke ondernemer die de stof ten vervoer ontving. `boek8Geldt`: een van de regelingen van Boek 8 is van toepassing. -/
  | vervoerder (boek8Geldt : Bool)
  /-- Lid 3: de stof zit in een leiding. `voorDitGebouw`: in een gebouw of werk, alleen voor de toe- of afvoer daarvan. -/
  | leidingbeheerder (voorDitGebouw : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:175 lid 1–3: rust de aansprakelijkheid op deze houder als het gevaar zich verwezenlijkt? -/
@[artikel "6:175" 1, artikel "6:175" 2, artikel "6:175" 3]
def Stofhouder.aansprakelijk (h : Stofhouder) (g : Stofgevaar) (verwezenlijkt : Bool) : Bool := g.bijzonder && verwezenlijkt && match h with
  | .gebruiker b => b
  | .bewaarbedrijf => true
  | .vervoerder b => !b
  | .leidingbeheerder gebouw => !gebouw

/-- **Een vat zuur bij een galvanisch bedrijf en bij een hobbyist.** Alleen wie de stof beroepsmatig heeft, is zonder schuld aansprakelijk. Een ziekenhuisstichting telt mee, ook zonder bedrijf. Tijdens het vervoer over de weg geldt Boek 8 in plaats van
dit artikel. -/
theorem art6_175_wie : (Stofhouder.gebruiker true).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.gebruiker false).aansprakelijk .ingedeeld true = false ∧ (Stofhouder.vervoerder true).aansprakelijk .ingedeeld true = false ∧
    (Stofhouder.vervoerder false).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.bewaarbedrijf).aansprakelijk (.aangewezen false) true = false := by decide

/-- Art. 6:175 lid 4: bij verontreiniging van lucht, water of bodem telt wie de stof had toen de gebeurtenis begon die ertoe leidde. Kwam zij verpakt in de grond of het water, dan geldt die gebeurtenis als begonnen toen dat gebeurde, niet toen het vat ging
lekken. -/
@[artikel "6:175" 4]
def art6_175_lid4_beginGebeurtenis (lek : Dag) (verpaktAchtergelaten : Option Dag) : Dag := verpaktAchtergelaten.elim lek (min lek)

/-- **Wie vaten begraaft, blijft aansprakelijk, ook als zij pas onder een volgende eigenaar gaan lekken.** -/
theorem art6_175_lid4_vaten (oud nieuw : String) (b o l : Dag) (h1 : b < o) (h2 : o ≤ l) : let p : List Gebruiksperiode := [⟨oud, b⟩, ⟨nieuw, o⟩]
    gebruikerOp p (art6_175_lid4_beginGebeurtenis l (some b)) = some oud ∧ gebruikerOp p (art6_175_lid4_beginGebeurtenis l none) = some nieuw := by
  have hb : b ≤ l := Nat.le_trans (Nat.le_of_lt h1) h2
  constructor
  · have h3 : min l b = b := Nat.min_eq_right hb
    simp [gebruikerOp, art6_175_lid4_beginGebeurtenis, h3, Nat.not_le.2 h1]
  · simp [gebruikerOp, art6_175_lid4_beginGebeurtenis, hb, h2]

/-- Art. 6:175 lid 5: hoort de aansprakelijkheid voor een roerende zaak of een opstal (art. 6:173 en 6:174) bij wie voor de stof aansprakelijk is? Als de stof die zaak vormt, erin is verpakt of in een daarvoor bestemd gebouw of werk is opgeslagen, en de
schade door het gevaar van de stof kwam. -/
@[artikel "6:175" 5]
def art6_175_lid5_wie {α : Type} (drager stofhouder : α) (stofInOfVanDeZaak schadeDoorStofgevaar : Bool) : α := if stofInOfVanDeZaak && schadeDoorStofgevaar then stofhouder else drager

/-- Art. 6:181 lid 3: stelt een bedrijf de stof ter beschikking voor gebruik in het beroep of bedrijf van een ander, dan is die ander aansprakelijk. -/
@[artikel "6:181" 3]
def art6_181_lid3_wie {α : Type} (verstrekker gebruiker : α) (inBedrijfVanAnder : Bool) : α := if inBedrijfVanAnder then gebruiker else verstrekker

/-- **Eén adres voor de schade.** Lekt gif uit een verroeste tank, dan betaalt wie het gif heeft, niet de eigenaar van de tank; valt de tank om en breekt zij een muur, dan wel de eigenaar. Verhuurt een bedrijf gasflessen aan een lasser, dan is de lasser aan
zet. -/
theorem art6_175_lid5_tank : art6_175_lid5_wie "tankeigenaar" "chemiebedrijf" true true = "chemiebedrijf" ∧ art6_175_lid5_wie "tankeigenaar" "chemiebedrijf" true false = "tankeigenaar" ∧
    art6_181_lid3_wie "verhuurder" "lasser" true = "lasser" ∧ art6_181_lid3_wie "winkel" "klant" false = "winkel" := by decide

/-! ## Stortplaatsen (art. 6:176) -/

/-- Een terrein dat de exploitant bestemde om stoffen, geheel of ten dele van anderen, op of in de bodem te brengen om zich ervan te ontdoen (art. 6:176 lid 6). -/
@[artikel "6:176" 6]
def art6_176_lid6_stortplaats (bestemdVoorStorten deelsVanAnderen omZichTeOntdoen opOfInBodem : Bool) : Bool := bestemdVoorStorten && deelsVanAnderen && omZichTeOntdoen && opOfInBodem

/-- Wie een stortplaats exploiteert (art. 6:176 lid 2). -/
@[artikel "6:176" 2]
inductive Stortexploitant where
  /-- Onder a: voor hem geldt de omgevingsvergunning. -/
  | vergunninghouder
  /-- Onder b: hij exploiteert zonder dat voor hem een vergunning geldt. -/
  | zonderVergunning
  /-- Hij heeft geen vergunning en exploiteert ook niet, zoals wie alleen afval brengt. -/
  | nietExploitant
  deriving DecidableEq, Repr

/-- Art. 6:176 lid 2. -/
@[artikel "6:176" 2]
def Stortexploitant.geldt : Stortexploitant → Bool
  | .nietExploitant => false
  | _ => true

/-- Art. 6:176 lid 2 met art. 5.1 lid 2 onder b van de Omgevingswet: welke positie iemand heeft. `aangewezen`: deze milieubelastende activiteit is als vergunningplichtig aangewezen; `heeftVergunning`: voor hem geldt een omgevingsvergunning om de stortplaats op te
richten, te veranderen of in werking te hebben. -/
@[artikel "6:176" 2]
def stortpositie (aangewezen heeftVergunning exploiteert : Bool) : Stortexploitant :=
  if Omgevingswet.art5_1_vergunningplicht .milieubelastend aangewezen && heeftVergunning then .vergunninghouder else if exploiteert then .zonderVergunning else .nietExploitant

/-- **Zonder vergunning storten maakt de exploitant niet minder aansprakelijk, en wie de vergunning heeft is het ook als een ander het werk doet.** -/
theorem art6_176_lid2_vergunning (a v : Bool) : (stortpositie a v true).geldt = true ∧ (stortpositie true true false).geldt = true ∧ (stortpositie a false false).geldt = false := by cases a <;> cases v <;> decide

/-- Schade door verontreiniging vanaf een stortplaats (art. 6:176 lid 1, 3 en 4). -/
@[artikel "6:176" 1, artikel "6:176" 3, artikel "6:176" 4]
structure Stortschade where
  exploitanten : List Gebruiksperiode
  bekendOp : Dag
  /-- De verontreiniging komt van stoffen die voor de sluiting zijn gestort. -/
  gestortVoorSluiting : Bool := true
  /-- De dag van sluiting volgens de geldende overheidsvoorschriften; `none`: nog open, of niet volgens de voorschriften gesloten. -/
  volgensRegelsGesloten : Option Dag := none
  /-- De schade is het gevolg van gebruik in strijd met wat voor de gesloten stortplaats is voorgeschreven. -/
  verbodenGebruikNaSluiting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:176 lid 1, 3 en 4: welke exploitant betaalt? `none`: niemand op grond van dit artikel. Meer dan twintig jaar na een sluiting volgens de regels houdt het op. -/
@[artikel "6:176" 1, artikel "6:176" 3, artikel "6:176" 4]
def Stortschade.aansprakelijke (s : Stortschade) : Option String :=
  if !s.gestortVoorSluiting || s.volgensRegelsGesloten.any (jarenLater · 20 < s.bekendOp) || s.verbodenGebruikNaSluiting then none else gebruikerOp s.exploitanten s.bekendOp

/-- **Twintig jaar na een nette sluiting is de exploitant vrij, na een slordige sluiting nooit.** -/
theorem art6_176_lid4_twintig : let s : Stortschade := { exploitanten := [⟨"stort", 0⟩], bekendOp := Datum.nr ⟨2026, 5, 1⟩, volgensRegelsGesloten := some (Datum.nr ⟨2006, 5, 1⟩) }
    s.aansprakelijke = some "stort" ∧ ({ s with bekendOp := Datum.nr ⟨2026, 5, 2⟩ } : Stortschade).aansprakelijke = none ∧ ({ s with bekendOp := Datum.nr ⟨2126, 5, 1⟩, volgensRegelsGesloten := none } : Stortschade).aansprakelijke = some "stort" := by decide +kernel

/-- Art. 6:176 lid 5: kan wie de stoffen stortte of liet storten nog op grond van art. 6:175 of Boek 8 worden aangesproken? Niet als de exploitatie wettelijk was toegelaten. Ook de aansprakelijkheid voor een gestorte gevaarlijke zaak of stof (art. 6:173 en
6:175) rust dan bij de exploitant. -/
@[artikel "6:176" 5]
def art6_176_lid5_storterAansprakelijk (houder : Stofhouder) (g : Stofgevaar) (verwezenlijkt stortWettelijkToegelaten : Bool) : Bool := houder.aansprakelijk g verwezenlijkt && !stortWettelijkToegelaten

/-- **Wie zijn afval naar een legale stort brengt, is ervan af; wie een illegale stort gebruikt niet.** Zelf wordt hij geen exploitant. -/
theorem art6_176_lid5_legaal (g : Stofgevaar) : art6_176_lid5_storterAansprakelijk (.gebruiker true) g true true = false ∧ art6_176_lid5_storterAansprakelijk (.gebruiker true) .ingedeeld true false = true ∧ Stortexploitant.nietExploitant.geldt = false ∧
    Stortexploitant.zonderVergunning.geldt = true ∧ art6_176_lid6_stortplaats true false true true = false := by
  simp [art6_176_lid5_storterAansprakelijk, Stofhouder.aansprakelijk, Stofgevaar.bijzonder, Stortexploitant.geldt, art6_176_lid6_stortplaats]

/-! ## Mijnbouw (art. 6:177 en 6:177a) -/

/-- Wie een mijnbouwwerk aanlegt, laat aanleggen of gebruikt (art. 6:177 lid 2). -/
@[artikel "6:177" 2]
inductive Mijnbouwer where
  /-- Onder a: de houder van een vergunning volgens de Mijnbouwwet. -/
  | vergunninghouder
  | ondergeschikte
  /-- Hij werkt in opdracht van een ander. `opdrachtgeverHeeftVergunning`; zo niet: `wistOfBehoordeTeWeten` dat die ontbrak. -/
  | inOpdracht (opdrachtgeverHeeftVergunning wistOfBehoordeTeWeten : Bool)
  /-- Voor zichzelf, zonder vergunning. -/
  | zonderVergunning
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 2: is hij exploitant? Leeskeuze: "daarmee niet bekend was of behoorde te zijn" slaat op het ontbreken van de vergunning bij de opdrachtgever. -/
@[artikel "6:177" 2]
def Mijnbouwer.exploitant : Mijnbouwer → Bool
  | .vergunninghouder | .zonderVergunning => true
  | .ondergeschikte => false
  | .inOpdracht v w => !v && w

vereist Mijnbouwwet art "1" voor Mijnbouwer omdat "art. 6:177 lid 1: wat een mijnbouwwerk is en wat delfstoffen zijn"
vereist Mijnbouwwet art "6" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor opsporen of winnen"
vereist Mijnbouwwet art "24b" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor aardwarmte"
vereist Mijnbouwwet art "25" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor het opslaan van stoffen"

/-- **Een boorbedrijf dat voor een vergunninghouder werkt, is geen exploitant.** Werkt het voor iemand zonder vergunning en had het dat moeten weten, dan wel. -/
theorem art6_177_boorbedrijf (w : Bool) : (Mijnbouwer.inOpdracht true w).exploitant = false ∧ (Mijnbouwer.inOpdracht false w).exploitant = w ∧ Mijnbouwer.zonderVergunning.exploitant = true := by cases w <;> decide

/-- Schade door mijnbouw (art. 6:177 lid 1). -/
@[artikel "6:177" 1, artikel "6:177" 3, artikel "6:177" 4]
inductive Mijnbouwschade where
  /-- Onder a: uitstroming van delfstoffen doordat de ontketende ondergrondse natuurkrachten niet zijn beheerst. `verlatenOp`: het werk is op die dag volgens de voorschriften verlaten. -/
  | uitstroming (gebeurtenis : Dag) (verlatenOp : Option Dag)
  /-- Onder b: beweging van de bodem. -/
  | bodembeweging (bekendOp : Dag)
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 3 en 4: welke exploitant betaalt? Bij uitstroming telt wie het was toen het gebeurde, bij bodembeweging wie het was toen de schade bekend werd; na het verlaten of sluiten de laatste. Meer dan vijf jaar na het verlaten volgens de regels
is niemand meer aansprakelijk voor uitstroming; voor bodembeweging geldt zo'n grens niet. -/
@[artikel "6:177" 1, artikel "6:177" 3, artikel "6:177" 4]
def Mijnbouwschade.aansprakelijke (m : Mijnbouwschade) (exploitanten : List Gebruiksperiode) : Option String := match m with
  | .uitstroming g v => if v.any (jarenLater · 5 < g) then none else gebruikerOp exploitanten g
  | .bodembeweging b => gebruikerOp exploitanten b

/-- **Een gasveld dat al vijftig jaar dicht is, kan de laatste exploitant nog verzakkingsschade kosten, maar geen schade door een lek.** -/
theorem art6_177_naSluiting : let e : List Gebruiksperiode := [⟨"eerste", 0⟩, ⟨"laatste", 10⟩]
    (Mijnbouwschade.bodembeweging (Datum.nr ⟨2076, 1, 1⟩)).aansprakelijke e = some "laatste" ∧ (Mijnbouwschade.uitstroming (Datum.nr ⟨2076, 1, 1⟩) (some (Datum.nr ⟨2026, 1, 1⟩))).aansprakelijke e = none ∧
    (Mijnbouwschade.uitstroming (Datum.nr ⟨2031, 1, 1⟩) (some (Datum.nr ⟨2026, 1, 1⟩))).aansprakelijke e = some "laatste" := by decide +kernel

/-- **Voor de verjaring telt een andere dag dan voor de vraag wie betaalt**: de dertig jaar van art. 3:310 lid 2 lopen vanaf de gebeurtenis, niet vanaf het bekend worden. -/
theorem art6_177_metVerjaring (g b : Dag) (e : List Gebruiksperiode) : (Mijnbouwschade.bodembeweging b).aansprakelijke e = gebruikerOp e b ∧ (Vordering.milieuschade none g).laatsteDag = some (termijnEinde g 30) := ⟨rfl, rfl⟩

/-- Art. 6:177 lid 5: kan voor dezelfde gebeurtenis ook art. 6:173, 6:174 of 6:175 worden ingeroepen, dan rust ook die aansprakelijkheid op de exploitant, voor de schade door de uitstroming of bodembeweging. -/
@[artikel "6:177" 5]
def art6_177_lid5_wie {α : Type} (anders exploitant : α) (schadeDoorUitstromingOfBeweging : Bool) : α := if schadeDoorUitstromingOfBeweging then exploitant else anders

/-- Informatie over exploitatie, bodemstructuur en bodembeweging (art. 6:177 lid 6 en 7). -/
@[artikel "6:177" 6, artikel "6:177" 7]
structure Mijnbouwinformatie where
  /-- Nodig om te beoordelen of het verweer van de exploitant gegrond is. -/
  nodigVoorVerweer : Bool
  opVerzoek : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 6: moet de exploitant de wederpartij de informatie geven? Niet bij gewichtige redenen. -/
@[artikel "6:177" 6]
def Mijnbouwinformatie.vanExploitant (i : Mijnbouwinformatie) (gewichtigeRedenen : Bool) : Bool := i.nodigVoorVerweer && i.opVerzoek && !gewichtigeRedenen

/-- Art. 6:177 lid 7: staat informatie van een overheid of haar adviseurs ter beschikking van de wederpartij? "Onverminderd de artikelen 5.1 en 5.2" Woo: een passage die daarvoor gesloten moet blijven, komt er niet bij. Het verzoek komt volgens de tekst van de
exploitant. -/
@[artikel "6:177" 7]
def Mijnbouwinformatie.vanOverheid (i : Mijnbouwinformatie) (p : WetOpenOverheid.Passage) : Bool := i.nodigVoorVerweer && i.opVerzoek && p.moetOpenbaar

/-- **Wat de overheid over de bodem weet, krijgt de gedupeerde alleen als de Woo het toelaat.** Voor de exploitant zelf gelden die uitzonderingen niet. -/
theorem art6_177_lid7_woo (p : WetOpenOverheid.Passage) (h : p.moetOpenbaar = false) : (Mijnbouwinformatie.mk true true).vanOverheid p = false ∧ (Mijnbouwinformatie.mk true true).vanOverheid {} = true ∧ (Mijnbouwinformatie.mk true true).vanExploitant false = true ∧
    (Mijnbouwinformatie.mk true true).vanExploitant true = false := by
  refine ⟨by simp [Mijnbouwinformatie.vanOverheid, h], by decide, rfl, rfl⟩

/-- **Zakt een schuur door gaswinning scheef en valt er een pan af, dan betaalt de exploitant ook die**, niet de eigenaar van de schuur. -/
theorem art6_177_lid5_schuur : art6_177_lid5_wie "eigenaar schuur" "exploitant" true = "exploitant" ∧ art6_177_lid5_wie "eigenaar schuur" "exploitant" false = "eigenaar schuur" := by decide

/-- Schade in Groningen (art. 6:177a). -/
@[artikel "6:177a" 1, artikel "6:177a" 2, artikel "6:177a" 3]
structure Groningenschade where
  fysiekeSchadeAanGebouwOfWerk : Bool
  /-- Naar haar aard zou zij redelijkerwijs schade door bodembeweging door het Groningenveld, Norg of Grijpskerk kunnen zijn. -/
  kanBodembewegingZijn : Bool
  /-- Lid 3: zij ligt in een gebied dat bij algemene maatregel van bestuur is vastgesteld. -/
  inVastgesteldGebied : Bool := false
  /-- Lid 2: de exploitant vroeg om stukken die de benadeelde heeft, en kreeg geen inzage. -/
  stukkenGeweigerd : Bool := false
  /-- Lid 2: de exploitant kreeg genoeg gelegenheid om de schade te onderzoeken. -/
  onderzoekToegestaan : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:177a: kan de benadeelde zich beroepen op het vermoeden dat de mijnbouw de schade veroorzaakte? Leeskeuze: in een vastgesteld gebied (lid 3) hoeft niet meer te worden getoetst of de schade naar haar aard door bodembeweging kan zijn ontstaan; de
medewerking van lid 2 blijft nodig. -/
@[artikel "6:177a" 1, artikel "6:177a" 2, artikel "6:177a" 3]
def Groningenschade.vermoeden (s : Groningenschade) : Bool := s.fysiekeSchadeAanGebouwOfWerk && (s.kanBodembewegingZijn || s.inVastgesteldGebied) && !s.stukkenGeweigerd && s.onderzoekToegestaan

/-- Of de oorzaak vaststaat: het vermoeden, zolang de exploitant het niet weerlegt, of gewoon bewijs. -/
@[artikel "6:177a" 1]
def Groningenschade.oorzaakVast (s : Groningenschade) (bewezen weerlegd : Bool) : Bool := bewezen || (s.vermoeden && !weerlegd)

/-- **In Groningen moet de exploitant aantonen dat de scheur niet van de gaswinning komt; bij een ander gasveld moet de bewoner het omgekeerde bewijzen.** Wie de deskundige niet binnenlaat, verliest dat voordeel. -/
theorem art6_177a_scheur : let s : Groningenschade := ⟨true, true, false, false, true⟩
    s.oorzaakVast false false = true ∧ ({ s with kanBodembewegingZijn := false } : Groningenschade).oorzaakVast false false = false ∧ ({ s with onderzoekToegestaan := false } : Groningenschade).oorzaakVast false false = false ∧
    ({ s with onderzoekToegestaan := false } : Groningenschade).oorzaakVast true false = true := by decide

/-! ## Uitzonderingen (art. 6:178) -/

/-- Wat aansprakelijkheid volgens art. 6:175–6:177 uitsluit (art. 6:178). -/
@[artikel "6:178"]
inductive Uitsluitingsgrond where
  /-- a: gewapend conflict, burgeroorlog, opstand, onlusten, oproer of muiterij. -/
  | conflict
  /-- b: een uitzonderlijk, onvermijdelijk en onweerstaanbaar natuurgebeuren. `ondergrondseKrachten`: het zijn de ondergrondse natuurkrachten van art. 6:177 lid 1. -/
  | natuurgebeuren (ondergrondseKrachten : Bool)
  /-- c -/
  | overheidsbevel (uitsluitendDaardoor : Bool)
  /-- d: een handeling met een gevaarlijke stof in het belang van de benadeelde zelf, waarbij het redelijk was hem aan het gevaar bloot te stellen. -/
  | belangBenadeelde (redelijkBlootgesteld : Bool)
  /-- e: uitsluitend door een derde met het opzet schade te veroorzaken. `ondergeschikteOfOpdrachtnemer`: voor deze derde is men volgens art. 6:170 of 6:171 aansprakelijk. -/
  | opzetDerde (uitsluitendDaardoor ondergeschikteOfOpdrachtnemer : Bool)
  /-- f: hinder, verontreiniging of andere gevolgen waarvoor ook bij bewust veroorzaken geen aansprakelijkheid volgens art. 6:162 was geweest. -/
  | toelaatbareHinder
  deriving DecidableEq, Repr

/-- De drie bronnen waarvoor art. 6:178 geldt. -/
@[artikel "6:178"]
inductive Milieubron where
  | gevaarlijkeStof | stortplaats | mijnbouw
  deriving DecidableEq, Repr

/-- Art. 6:178: vervalt de aansprakelijkheid? -/
@[artikel "6:178"]
def Uitsluitingsgrond.sluitUit (u : Uitsluitingsgrond) (b : Milieubron) : Bool := match u with
  | .conflict | .toelaatbareHinder => true
  | .natuurgebeuren o => !(o && b == .mijnbouw)
  | .overheidsbevel x => x
  | .belangBenadeelde r => r && b == .gevaarlijkeStof
  | .opzetDerde x o => x && !o

/-- **Een aardbeving is voor een chemisch bedrijf overmacht, voor een gaswinner niet als zij uit zijn eigen boring komt.** Sabotage door een buitenstaander bevrijdt, sabotage door eigen personeel niet. -/
theorem art6_178_aardbeving : (Uitsluitingsgrond.natuurgebeuren true).sluitUit .gevaarlijkeStof = true ∧ (Uitsluitingsgrond.natuurgebeuren true).sluitUit .mijnbouw = false ∧ (Uitsluitingsgrond.natuurgebeuren false).sluitUit .mijnbouw = true ∧
    (Uitsluitingsgrond.opzetDerde true false).sluitUit .stortplaats = true ∧ (Uitsluitingsgrond.opzetDerde true true).sluitUit .stortplaats = false := by decide

/-- **Voor een dakpan of een hond geldt deze lijst niet**: art. 6:178 noemt alleen art. 6:175–6:177. Bij storm kan de eigenaar van een gebrekkig dak zich dus alleen op art. 6:174 zelf beroepen. -/
theorem art6_178_stofVanEenArts (k : Bool) : (Uitsluitingsgrond.belangBenadeelde true).sluitUit .gevaarlijkeStof = true ∧ (Uitsluitingsgrond.belangBenadeelde true).sluitUit .mijnbouw = false ∧ (Risicobron.opstal true true k).vestigt true = k := by
  refine ⟨rfl, rfl, ?_⟩; cases k <;> decide

/-- **Een gasleiding onder de straat is van de leidingbeheerder, de leiding in huis niet** (art. 6:175 lid 3). -/
theorem art6_175_lid3_leiding : (Stofhouder.leidingbeheerder false).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.leidingbeheerder true).aansprakelijk .ingedeeld true = false := by decide

/-- **Vijf jaar na het verlaten is de laatste dag voor schade door uitstroming**; een dag later is niemand meer aansprakelijk (art. 6:177 lid 3). -/
theorem art6_177_lid3_grens : let u (g : Datum) : Mijnbouwschade := .uitstroming g.nr (some (Datum.nr ⟨2026, 1, 1⟩))
    (u ⟨2031, 1, 1⟩).aansprakelijke [⟨"laatste", 0⟩] = some "laatste" ∧ (u ⟨2031, 1, 2⟩).aansprakelijke [⟨"laatste", 0⟩] = none := by decide +kernel

end Wetgeving.BurgerlijkWetboek
