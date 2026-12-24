import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen

/-!
# Burgerlijk Wetboek Boek 1, titel 14: het bewind van de voogd (art. 1:337–1:377)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

`Voogdhandeling` zet naast elkaar voor welke handelingen de voogd de kantonrechter nodig heeft en wat er gebeurt als hij die overslaat. Een groot deel hiervan geldt ook voor ouders (art. 1:253k), de curator (art. 1:386) en de bewindvoerder bij afwezigheid
(art. 1:410). Bedragen in euro.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:337 en 1:337a: de voogd vertegenwoordigt het kind en voert het bewind als een goed voogd, op straffe van schadevergoeding. Van twee voogden mag ieder alleen handelen zolang van bezwaar niet blijkt; de plichten rusten op allebei. -/
@[artikel "1:337" 1, artikel "1:337" 2, artikel "1:337a" 1, artikel "1:337a" 2]
def art1_337a_alleenBevoegd (tweeVoogden bezwaarAnder : Bool) : Bool := !tweeVoogden || !bezwaarAnder

/-- Art. 1:337 lid 3: over een schenkings- of testamentair bewind kan de voogd rekening vragen; vervalt het, dan komen de goederen bij hem. -/
@[artikel "1:337" 3]
def art1_337_onderVoogd (anderBewind anderBewindVervallen : Bool) : Bool := !anderBewind || anderBewindVervallen

/-! ## De boedelbeschrijving (art. 1:338–1:342) -/

/-- Wat de voogd na het begin moet inleveren. -/
@[artikel "1:338" 2, artikel "1:338" 3, artikel "1:338" 4]
inductive Voogdopgave where
  /-- Gerede gelden, effecten aan toonder en spaarbankboekjes. -/
  | geldenEnEffecten
  /-- De ondertekende beschrijving van het hele vermogen, bijgewerkt tot het moment van opmaken. -/
  | boedelbeschrijving
  deriving DecidableEq, Repr

/-- Art. 1:338: de uiterste dag: acht weken voor de gelden, acht maanden voor de boedelbeschrijving; de inventarisatie zelf zo spoedig mogelijk. Art. 1:340 lid 1: de kantonrechter kan voor de beschrijving een langere termijn geven. -/
@[artikel "1:338" 1, artikel "1:338" 2, artikel "1:338" 3, artikel "1:340" 1]
def Voogdopgave.uiterlijk (o : Voogdopgave) (begin' : Dag) (verlengdTot : Option Dag := none) : Option Dag := match o with
  | .geldenEnEffecten => AlgemeneTermijnenwet.einddag begin' (.weken 8)
  | .boedelbeschrijving => match verlengdTot with
    | some d => some d
    | none => AlgemeneTermijnenwet.einddag begin' (.maanden 8)

/-- Art. 1:339 lid 1: een eenvoudige verklaring volstaat tot € 11.250 per kind; bij meer kinderen van dezelfde ouders mogen zij samen niet boven € 22.500 komen. Lid 2: de kantonrechter kan altijd alsnog een beschrijving vragen. -/
@[artikel "1:339" 1, artikel "1:339" 2]
def art1_339_verklaringVolstaat (vermogens : List Nat) (rechterVraagtBeschrijving : Bool := false) : Bool :=
  vermogens.all (· ≤ 11250) && (vermogens.length ≤ 1 || decide (vermogens.sum ≤ 22500)) && !rechterVraagtBeschrijving

/-- **Twee kinderen halen de gezamenlijke grens nooit als elk onder de zijne blijft; vanaf drie kinderen telt zij pas.** -/
theorem art1_339_tweeKinderen (a b : Nat) : art1_339_verklaringVolstaat [a, b] = (decide (a ≤ 11250) && decide (b ≤ 11250)) ∧ art1_339_verklaringVolstaat [8000, 8000, 8000] = false := by
  constructor
  · rw [Bool.eq_iff_iff]
    simp [art1_339_verklaringVolstaat]
    exact fun ha hb => decide_eq_true (by omega)
  · decide

/-- Art. 1:340 lid 2: is er na de termijn niets ingeleverd, dan roept de kantonrechter de voogd binnen tien dagen op. -/
@[artikel "1:340" 2]
def art1_340_oproepenVoor (eindeTermijn : Dag) : Option Dag := AlgemeneTermijnenwet.einddag eindeTermijn (.dagen 10)

/-- Art. 1:341: een vordering van de voogd op het kind die niet is opgegeven, kan hij pas na diens meerderjarigheid innen, en zolang loopt er geen rente. -/
@[artikel "1:341" 1, artikel "1:341" 2]
def art1_341_vorderingOpeisbaar (opgegeven kindMeerderjarig : Bool) : Bool := opgegeven || kindMeerderjarig

/-- Art. 1:342: hetzelfde als het kind tijdens de voogdij iets erft of krijgt. De inspecteur die dat ambtshalve weet, licht de kantonrechter in; dat geldt ook bij ouders (art. 1:253k). -/
@[artikel "1:342" 1, artikel "1:342" 2]
inductive Vermogensaanwas where
  | schenking
  | erfopvolging
  | making
  deriving DecidableEq, Repr

/-! ## Handelingen en de kantonrechter (art. 1:343–1:353) -/

/-- Wat een voogd voor het kind wil doen. -/
@[artikel "1:343", artikel "1:345" 1, artikel "1:345" 2, artikel "1:345" 3, artikel "1:346" 1, artikel "1:348" 1, artikel "1:349" 1, artikel "1:349" 2, artikel "1:349" 3, artikel "1:350" 2, artikel "1:351" 1,
  artikel "1:351" 2, artikel "1:353"]
inductive Voogdhandeling where
  /-- Art. 1:345 lid 1 a: verkopen of bezwaren van goederen; `gewoon`: het gaat om geld, een gewone beheersdaad of een rechterlijk bevel. -/
  | beschikken (gewoon : Bool)
  /-- Onder b. -/
  | gift (gebruikelijk : Bool)
  /-- Onder c: een erfenis of gift met lasten of voorwaarden aannemen. -/
  | aannemenMetLast
  /-- Onder d: lenen, borg staan. -/
  | lenenOfBorg
  /-- Onder e: afspreken een boedel voor bepaalde tijd niet te verdelen. -/
  | onverdeeldAfspreken
  /-- Lid 2: een vordering innen of over een banksaldo beschikken; `aangewezen`: de kantonrechter heeft dat van zijn machtiging afhankelijk gemaakt. -/
  | innen (aangewezen : Bool)
  /-- Lid 3: een schikking; `ofBeheer`: naar art. 87 Rv of een beheersdaad. -/
  | schikken (waarde : Nat) (ofBeheer : Bool)
  /-- Art. 1:346: zelf goederen van het kind kopen, huren of pachten. -/
  | zelfKopenOfHuren
  /-- Art. 1:348: zelf een vordering op het kind of een beperkt recht op zijn goed van een derde overnemen. -/
  | inschuldOvernemen
  /-- Art. 1:349 lid 1: als eiser procederen of in beroep gaan. `onderhoud394`: een verzoek naar art. 1:394, dat art. 1:406a vrijstelt. -/
  | procederen (onderhoud394 : Bool)
  /-- Art. 1:349 lid 2: berusten. -/
  | berusten (onderhoud394 : Bool)
  /-- Art. 1:349 lid 3: verweer voeren of verzet doen. -/
  | verweer
  /-- Art. 1:350 lid 2: beleggen; `geblokkeerd`: op een rekening voor minderjarigen bij een bank, met terugbetaling alleen na machtiging. -/
  | beleggen (geblokkeerd : Bool)
  /-- Art. 1:351 lid 1: een onderneming voortzetten waarin het vermogen zit. -/
  | ondernemingVoortzetten
  /-- Art. 1:351 lid 2: een boedel onverdeeld laten. -/
  | boedelOnverdeeldLaten
  /-- Art. 1:353: afstand doen van een aandeel in een ontbonden huwelijksgemeenschap. -/
  | afstandGemeenschap
  | overig
  deriving DecidableEq, Repr

/-- Heeft de voogd een machtiging of goedkeuring van de kantonrechter nodig? Art. 1:343: in beginsel niet. -/
@[artikel "1:343", artikel "1:345" 1, artikel "1:345" 2, artikel "1:345" 3, artikel "1:346" 1, artikel "1:348" 1, artikel "1:349" 1, artikel "1:349" 2, artikel "1:349" 3, artikel "1:350" 2, artikel "1:351" 1,
  artikel "1:351" 2, artikel "1:353", artikel "1:406a"]
def Voogdhandeling.kantonrechterNodig : Voogdhandeling → Bool
  | .beschikken gewoon => !gewoon
  | .gift gebruikelijk => !gebruikelijk
  | .innen aangewezen => aangewezen
  | .schikken waarde ofBeheer => !(ofBeheer || decide (waarde ≤ 700))
  | .procederen onderhoud | .berusten onderhoud => !onderhoud
  | .beleggen geblokkeerd => !geblokkeerd
  | .verweer | .overig => false
  | .aannemenMetLast | .lenenOfBorg | .onverdeeldAfspreken | .zelfKopenOfHuren | .inschuldOvernemen | .ondernemingVoortzetten | .boedelOnverdeeldLaten | .afstandGemeenschap => true

/-- Wat er gebeurt met een handeling zonder de vereiste machtiging. -/
@[artikel "1:347" 1, artikel "1:348" 2, artikel "1:349" 1, artikel "1:352"]
inductive GevolgZonderMachtiging where
  /-- Art. 1:347: alleen van de kant van het kind. -/
  | vernietigbaar
  /-- Art. 1:348 lid 2. -/
  | nietig
  /-- Art. 1:349 lid 1. -/
  | nietOntvankelijk
  /-- Art. 1:352: de voogd is wel aansprakelijk. -/
  | geldig
  /-- De wet zegt het niet: berusting en afstand. -/
  | onbepaald
  deriving DecidableEq, Repr

/-- Het gevolg per handeling; `none` als er geen machtiging nodig was. -/
@[artikel "1:347" 1, artikel "1:348" 2, artikel "1:349" 1, artikel "1:349" 2, artikel "1:352", artikel "1:353"]
def Voogdhandeling.gevolg (h : Voogdhandeling) : Option GevolgZonderMachtiging := if !h.kantonrechterNodig then none else match h with
  | .inschuldOvernemen => some .nietig
  | .procederen _ => some .nietOntvankelijk
  | .beleggen _ | .ondernemingVoortzetten | .boedelOnverdeeldLaten => some .geldig
  | .berusten _ | .afstandGemeenschap => some .onbepaald
  | _ => some .vernietigbaar

/-- **Een huis verkopen zonder machtiging is aantastbaar, het hele vermogen riskant beleggen niet.** Art. 1:352 laat belegging, voortzetting van een onderneming en onverdeeldheid in stand; het kind kan daarna alleen de voogd aanspreken. -/
theorem art1_352_belegging : (Voogdhandeling.beschikken false).gevolg = some .vernietigbaar ∧ (Voogdhandeling.beleggen false).gevolg = some .geldig ∧
    Voogdhandeling.ondernemingVoortzetten.gevolg = some .geldig := by decide

/-- **Een boedel onverdeeld laten is geldig, dat voor een bepaalde tijd afspreken is vernietigbaar.** Beide vragen dezelfde machtiging. -/
theorem art1_351_onverdeeld : Voogdhandeling.boedelOnverdeeldLaten.gevolg = some .geldig ∧ Voogdhandeling.onverdeeldAfspreken.gevolg = some .vernietigbaar := by decide

/-- Art. 1:347 lid 2: geen vernietiging tegenover een wederpartij te goeder trouw die iets heeft betaald, of als het kind geen nadeel heeft. -/
@[artikel "1:347" 1, artikel "1:347" 2]
def art1_347_vernietigbaar (h : Voogdhandeling) (doorDeMinderjarige goedeTrouw omNiet nadeel : Bool) : Bool :=
  h.gevolg == some .vernietigbaar && doorDeMinderjarige && !(goedeTrouw && !omNiet) && nadeel

/-- Een gift uit het vermogen van het kind is altijd terug te draaien, ook tegenover een ontvanger te goeder trouw. -/
theorem art1_347_gift (g : Bool) : art1_347_vernietigbaar (.gift false) true g true true = true := by cases g <;> decide

/-- Art. 1:346 lid 2: bij een openbare verkoping vraagt de voogd de goedkeuring binnen een maand daarna. -/
@[artikel "1:346" 2]
def art1_346_goedkeuringVragenTot (verkoop : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verkoop (.maanden 1)

/-- Art. 1:349 lid 1: zonder machtiging is de voogd die voor het kind procedeert niet-ontvankelijk. Lid 3: bij verweer mag hij een machtiging vragen om zichzelf te dekken. Art. 8:21 lid 1 van de Algemene wet bestuursrecht stelt hem daarvan vrij. -/
@[artikel "1:349" 1, artikel "1:349" 3]
def art1_349_ontvankelijk (gemachtigd onderhoud394 : Bool) : Bool := gemachtigd || !(Voogdhandeling.procederen onderhoud394).kantonrechterNodig

/-- Art. 1:344: effecten aan toonder gaan in bewaring bij De Nederlandsche Bank of een bank met vergunning, tenzij de kantonrechter anders bepaalt; ook als het kind ze met anderen heeft en de voogd ze onder zich heeft (lid 3). -/
@[artikel "1:344" 1, artikel "1:344" 2, artikel "1:344" 3]
inductive Bewaarplaats where
  | nederlandscheBank
  | bankInNederland
  | anders
  deriving DecidableEq, Repr

@[artikel "1:344" 1, artikel "1:344" 2]
def Bewaarplaats.toegestaan (b : Bewaarplaats) (kantonrechterBepaaltAnders : Bool) : Bool := b != .anders || kantonrechterBepaaltAnders

vereist WetOpHetFinancieelToezicht art "1:1" voor Bewaarplaats omdat "art. 1:344 lid 1 en 1:345 lid 2: het begrip bank"

/-- Art. 1:350 lid 1: de voogd belegt doelmatig. Art. 1:356: een machtiging of aanwijzing alleen als zij noodzakelijk, nuttig of wenselijk is voor het kind; de rechter kan voorwaarden stellen en haar altijd intrekken. -/
@[artikel "1:350" 1, artikel "1:356" 1, artikel "1:356" 2]
def art1_356_machtigen (noodzakelijk nuttig wenselijk : Bool) : Bool := noodzakelijk || nuttig || wenselijk

/-- Art. 1:357: legt een rechter kosten van een maatregel bij het kind, dan vervangt zijn aanwijzing van de te verkopen goederen de machtiging. -/
@[artikel "1:357"]
def art1_357_aanwijzingVolstaat (kostenTenLasteVanKind aangewezen : Bool) : Bool := kostenTenLasteVanKind && aangewezen

/-! ## Toezicht en rekening (art. 1:354, 1:355 en 1:358–1:370) -/

/-- Art. 1:354 en 1:355: de kantonrechter kan de voogd altijd horen, en een ouder met gezag of bewind die weer gaat trouwen een beschrijving van het vermogen van de kinderen laten maken. -/
@[artikel "1:354", artikel "1:355" 1, artikel "1:355" 2]
def art1_355_beschrijvingBijHuwelijk (gezagOfBewind aangifteHuwelijk opgedragen : Bool) : Bool := gezagOfBewind && aangifteHuwelijk && opgedragen

/-- Art. 1:358: wat de voogd ten laste van het kind mag brengen. -/
@[artikel "1:358" 1, artikel "1:358" 2, artikel "1:358" 3]
inductive Voogduitgave where
  /-- Noodzakelijk, betamelijk en behoorlijk gerechtvaardigd. -/
  | verantwoord
  /-- Binnen het jaarbedrag van de kantonrechter; hoeft niet te worden gespecificeerd. -/
  | binnenJaarbedrag
  /-- Loon, toegekend door de kantonrechter of in de akte waarin een ouder hem benoemde. -/
  | loon (toegekend : Bool)
  | anders
  deriving DecidableEq, Repr

@[artikel "1:358" 1, artikel "1:358" 2, artikel "1:358" 3]
def Voogduitgave.mag : Voogduitgave → Bool
  | .verantwoord | .binnenJaarbedrag => true
  | .loon toegekend => toegekend
  | .anders => false

/-- Art. 1:359 lid 1 en 2 en 1:361: een periodieke rekening, eens per een, twee of drie jaar, alleen als de kantonrechter haar oplegt; zij blijft op de griffie. -/
@[artikel "1:359" 1, artikel "1:359" 2, artikel "1:361"]
def art1_359_periodeGeldig (jaren : Nat) : Bool := decide (1 ≤ jaren) && decide (jaren ≤ 3)

/-- Art. 1:359 lid 3: deed een van twee voogden de rekening alleen, dan heeft de ander twee maanden voor bezwaren. -/
@[artikel "1:359" 3]
def art1_359_bezwaarTot (afschriftOntvangen : Dag) : Option Dag := AlgemeneTermijnenwet.einddag afschriftOntvangen (.maanden 2)

/-- Art. 1:360 en 1:362: de kantonrechter kan de rekening laten verbeteren en door deskundigen laten onderzoeken; de kosten en de schade komen bij slecht bewind voor rekening van de voogd. -/
@[artikel "1:360" 1, artikel "1:360" 2, artikel "1:360" 3, artikel "1:360" 4, artikel "1:360" 5, artikel "1:362"]
def art1_360_kostenVoorVoogd (slechtBewind : Bool) : Bool := slechtBewind

/-- Art. 1:363 en 1:364: zekerheid op bevel van de kantonrechter. Zij eindigt als de rekening is goedgekeurd of als de vorderingen over het bewind zijn verjaard. -/
@[artikel "1:363" 1, artikel "1:363" 2, artikel "1:363" 3, artikel "1:364" 1, artikel "1:364" 2]
def art1_364_zekerheidLoopt (rekeningGoedgekeurd vorderingenVerjaard : Bool) : Bool := !(rekeningGoedgekeurd || vorderingenVerjaard)

/-- Art. 1:365 en 1:366: waarover de kantonrechter de raad kan inlichten. -/
@[artikel "1:365", artikel "1:366"]
inductive Bewindsverzuim where
  | verschijntNiet
  | geenBoedelbeschrijving
  | geenRekening
  | bewaartNietZoalsVoorgeschreven
  | toontZekerheidNietAan
  | betaaltSchadeNiet
  | handeltZonderMachtiging
  | ontrouwOfMisbruik
  deriving DecidableEq, Repr

/-- Art. 1:367: na zo'n melding legt de raad binnen zes weken aan de rechtbank voor of de voogdij moet eindigen. Hij heeft daarin geen keus. -/
@[artikel "1:367"]
def art1_367_voorleggenVoor (dagtekeningMelding : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekeningMelding (.weken 6)

/-- Art. 1:369 en 1:370: wanneer een ander dan de voogd het bewind voert. -/
@[artikel "1:369" 1, artikel "1:369" 2, artikel "1:369" 3, artikel "1:370" 1, artikel "1:370" 2, artikel "1:370" 3, artikel "1:370" 9]
inductive AnderBewind where
  /-- Art. 1:369: gemeenschappelijke goederen van kinderen onder verschillende voogden, tot de verdeling. -/
  | gemeenschappelijk
  /-- Art. 1:370: op verzoek van de voogd (bij twee: samen) of ambtshalve, voor de duur van de minderjarigheid. -/
  | belangKind
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 1: kan de kantonrechter het vermogen onder bewind stellen? Bij gezamenlijke voogdij alleen op verzoek van beide voogden, dus ook niet ambtshalve. -/
@[artikel "1:370" 1]
def art1_370_magInstellen (nodigVoorKind gezamenlijk verzoekVanAlleVoogden : Bool) : Bool := nodigVoorKind && (!gezamenlijk || verzoekVanAlleVoogden)

/-- Art. 1:370 lid 4–8: wat de bewindvoerder moet: uitkeren wat de rechter bepaalt, inlichtingen geven, en elk jaar en aan het einde rekening afleggen ten overstaan van de kantonrechter. -/
@[artikel "1:370" 4, artikel "1:370" 5, artikel "1:370" 6, artikel "1:370" 7, artikel "1:370" 8]
inductive BewindvoerderPlicht where
  | uitkerenVoorVerzorging
  | inlichtingen
  | jaarlijkseRekening
  | eindrekening
  deriving DecidableEq, Repr

/-- Art. 1:371 en 1:371a: de voogd meldt zijn verhuizing; bij een voogd in een ander arrondissement gaan de stukken naar de griffier daar. -/
@[artikel "1:371", artikel "1:371a" 1, artikel "1:371a" 2]
def art1_371a_stukkenDoorzenden (arrondissementStukken arrondissementVoogd : String) : Bool := arrondissementStukken != arrondissementVoogd

/-! ## Het einde (art. 1:372–1:377) -/

/-- Wie de kosten van de eindrekening draagt. -/
@[artikel "1:372"]
inductive Kostendrager where
  | minderjarige
  | ouders
  | staat
  deriving DecidableEq, Repr

/-- Art. 1:372: de voogd schiet voor; dan het kind, dan de ouders, dan de Staat. -/
@[artikel "1:372"]
def art1_372_kosten (verhaalbaarOpKind verhaalbaarOpOuders : Bool) : Kostendrager := if verhaalbaarOpKind then .minderjarige else if verhaalbaarOpOuders then .ouders else .staat

/-- Aan wie de voogd rekening aflegt. -/
@[artikel "1:373" 1, artikel "1:373" 2, artikel "1:374" 1]
inductive Rekeningontvanger where
  | meerderjarigGewordene
  | erfgenamen
  | opvolger
  | overblijvendeVoogd
  deriving DecidableEq, Repr

/-- Art. 1:373: de eindrekening gaat naar het meerderjarig geworden kind, zijn erfgenamen, de opvolger of de voogd die alleen verdergaat; ten overstaan van de kantonrechter van de woonplaats van de voogd, die ook geschillen beslist (art. 1:374). -/
@[artikel "1:373" 1, artikel "1:373" 2, artikel "1:374" 1, artikel "1:374" 2, artikel "1:374" 3]
def art1_373_aan (kindOverleden kindMeerderjarig medevoogdGaatDoor : Bool) : Rekeningontvanger :=
  if kindOverleden then .erfgenamen else if kindMeerderjarig then .meerderjarigGewordene else if medevoogdGaatDoor then .overblijvendeVoogd else .opvolger

/-- Art. 1:375: een kwijting of andere afspraak met de gewezen voogd over de voogdij is vernietigbaar zolang er geen rekening is afgelegd. -/
@[artikel "1:375"]
def art1_375_vernietigbaar (betreftVoogdij rekeningAfgelegd doorMeerderjarigGewordene : Bool) : Bool := betreftVoogdij && !rekeningAfgelegd && doorMeerderjarigGewordene

/-- Art. 1:376: het kind betaalt over wat het de voogd schuldig is pas rente als het na het sluiten van de rekening in verzuim is. -/
@[artikel "1:376"]
def art1_376_rente (rekeningGesloten inVerzuim : Bool) : Bool := rekeningGesloten && inVerzuim

/-- Art. 1:377: vorderingen over het bewind verjaren vijf jaar na het einde van de voogdij, van beide kanten. -/
@[artikel "1:377"]
def art1_377_verjaard (eindeVoogdij op : Dag) : Bool := decide (Kalender.jarenLater eindeVoogdij 5 < op)

/-- **Een kwijting blijft langer aantastbaar dan de vordering zelf bestaat**: art. 1:375 kent geen termijn, de vordering verjaart na vijf jaar. Wie zonder rekening kwijting gaf en zes jaar wacht, kan de kwijting nog aanvechten maar heeft niets meer te vorderen. De vernietiging
zelf verjaart drie jaar nadat zij ten dienste kwam (art. 3:52 lid 1 onder d); als verweer blijft zij mogelijk (art. 3:51 lid 3). -/
theorem art1_377_teLaat : art1_375_vernietigbaar true false true = true ∧ art1_377_verjaard (Datum.nr ⟨2018, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) = true := by decide +kernel

/-- **Zonder rekening kwijting gegeven op de dag dat je achttien werd? Als verweer helpt art. 1:375 altijd, als aanval drie jaar.** -/
theorem art1_375_termijn (kwijting op : Dag) (h : Kalender.jarenLater kwijting 3 < op) :
    Vernietigingspoging.slaagt { weg := .verklaring true, grond := .andere (some kwijting), op := op } = false ∧ Vernietigingspoging.slaagt { weg := .verweer, grond := .andere (some kwijting), op := op } = true :=
  ⟨(art3_51_schild _ op _ rfl h (by simp)).2.1, (art3_51_schild _ op _ rfl h (by simp)).2.2⟩

vereist WetboekVanBurgerlijkeRechtsvordering art "771" voor art1_373_aan omdat "art. 1:374 lid 3 en 1:370 lid 8: de rekenprocedure"
vereist WetboekVanBurgerlijkeRechtsvordering art "87" voor Voogdhandeling.kantonrechterNodig omdat "art. 1:345 lid 3: de schikking ter zitting"

end Wetgeving.BurgerlijkWetboek
