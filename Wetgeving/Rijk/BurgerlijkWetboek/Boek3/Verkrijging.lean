import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel4.Verpandingsverboden

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 1 en 2: verkrijging, overdracht en levering (art. 3:80–3:85 en 3:89–3:98)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Goed.levering` geeft voor elk goed de vereiste levering, ook voor een beperkt recht of aandeel daarop (art. 3:96 en 3:98). `Overdracht.geldig` telt de drie eisen van art. 3:84 op: titel, beschikkingsbevoegdheid en levering. Wat er gebeurt als de vervreemder
onbevoegd was, staat in `Derdenbescherming.lean`. Art. 3:92a is vervallen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Verkrijgen en verliezen (art. 3:80–3:82) -/

/-- Manieren om een goed te verkrijgen (art. 3:80 lid 2 en 3). -/
@[artikel "3:80" 1, artikel "3:80" 2, artikel "3:80" 3]
inductive Verkrijgingswijze where
  | erfopvolging
  /-- Door te trouwen in gemeenschap van goederen. -/
  | boedelmenging
  /-- Art. 2:309. -/
  | fusie
  /-- Art. 2:334a. -/
  | splitsing
  /-- Een besluit tot overgang of een afwikkelingsinstrument bij een bank, verzekeraar of centrale tegenpartij (Wet op het financieel toezicht). -/
  | financieleAfwikkeling
  | overdracht
  | verjaring
  | onteigening
  /-- Een andere wijze die de wet voor een soort goed noemt, zoals natrekking of vinderschap (Boek 5). -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 3:80 lid 2: onder algemene titel volgt iemand een ander op in een heel vermogen of een deel daarvan, met de schulden. -/
@[artikel "3:80" 2, artikel "3:80" 3]
def Verkrijgingswijze.algemeneTitel : Verkrijgingswijze → Bool
  | .erfopvolging | .boedelmenging | .fusie | .splitsing | .financieleAfwikkeling => true
  | .overdracht | .verjaring | .onteigening | .overig => false

vereist WetOpHetFinancieelToezicht art "3a:1" voor Verkrijgingswijze omdat "art. 3:80 lid 2: de afwikkelingsinstrumenten"

/-- Art. 3:81 lid 1: wie een zelfstandig en overdraagbaar recht heeft, kan er de beperkte rechten op vestigen die de wet kent, of het onder voorbehoud van zo'n recht overdragen als de vormen van overdracht én vestiging zijn gevolgd. -/
@[artikel "3:81" 1]
def art3_81_kanVestigen (zelfstandigEnOverdraagbaar inWetGenoemd : Bool) (voorbehoudVormen : Option (Bool × Bool)) : Bool :=
  zelfstandigEnOverdraagbaar && inWetGenoemd && voorbehoudVormen.all fun (overdracht, vestiging) => overdracht && vestiging

/-- Hoe een beperkt recht tenietgaat (art. 3:81 lid 2). -/
@[artikel "3:80" 4, artikel "3:81" 2]
inductive Tenietgaan where
  /-- a: het moederrecht gaat teniet. -/
  | moederrecht
  /-- b -/
  | tijdOfOntbindendeVoorwaarde
  /-- c -/
  | afstand
  /-- d: opzegging, als de wet of de vestigingsakte dat toelaat. -/
  | opzegging (toegekend : Bool)
  /-- e: het moederrecht en het beperkte recht komen in één hand. -/
  | vermenging
  deriving DecidableEq, Repr

/-- Wie er last of voordeel van heeft dat een beperkt recht wegvalt. -/
@[artikel "3:81" 3]
inductive DerdeBijTenietgaan where
  /-- Heeft een recht op het tenietgaande recht, zoals een hypotheek op de erfpacht. -/
  | rechtOpBeperktRecht
  /-- Heeft een later recht op het bezwaarde goed zelf en moest het tenietgaande recht eerbiedigen. -/
  | lagerOpBezwaardGoed
  deriving DecidableEq, Repr

/-- Art. 3:81 lid 2 en 3: is het beperkte recht tegenover deze derde verdwenen? Afstand en vermenging werken niet in het nadeel van wie er zelf een recht op had, en vermenging niet in het voordeel van lagere gerechtigden. -/
@[artikel "3:81" 2, artikel "3:81" 3]
def Tenietgaan.werktTegenover (t : Tenietgaan) (d : DerdeBijTenietgaan) : Bool := match t, d with
  | .opzegging b, _ => b
  | .afstand, .rechtOpBeperktRecht | .vermenging, _ => false
  | _, _ => true

/-- **Koopt de erfpachter de grond, dan houdt de bank haar hypotheek op de erfpacht. Zegt de eigenaar de erfpacht op, dan is ook de hypotheek weg.** Art. 3:81 lid 3 noemt opzegging niet. -/
theorem art3_81_bank : Tenietgaan.vermenging.werktTegenover .rechtOpBeperktRecht = false ∧ (Tenietgaan.opzegging true).werktTegenover .rechtOpBeperktRecht = true := by decide

/-- **Afstand geeft een lagere hypotheekhouder voordeel, vermenging niet.** -/
theorem art3_81_afstandOfVermenging : Tenietgaan.afstand.werktTegenover .lagerOpBezwaardGoed = true ∧ Tenietgaan.vermenging.werktTegenover .lagerOpBezwaardGoed = false := by decide

/-- Art. 3:82: een afhankelijk recht gaat mee met het recht waar het aan vastzit: wie de vordering krijgt, krijgt het pand- of hypotheekrecht. `afhankelijkVan`: het recht waarvan een opstalrecht afhankelijk is gemaakt (art. 5:101 lid 2). -/
@[artikel "3:82"]
def art3_82_gaatMee (r : Recht) (hoofdrechtGaatOver : Bool) (afhankelijkVan : Option Recht := none) : Bool := art3_7_afhankelijk r afhankelijkVan && hoofdrechtGaatOver

/-! ## Overdraagbaarheid en titel (art. 3:83–3:85) -/

/-- Geldvorderingen uit beroep of bedrijf waarvoor een verbod op overdracht wel mag (art. 3:83 lid 4). -/
@[artikel "3:83" 4]
inductive VerbodToegestaan where
  /-- a -/
  | betaalOfSpaarrekening
  /-- b: een krediet of lening met meer partijen aan de kant van de kredietgever, nu of later. -/
  | kredietMeerdereKredietgevers
  /-- c: van of op een clearinginstelling, centrale tegenpartij, afwikkelende instantie, verrekeningsinstituut of centrale bank. -/
  | clearingOfCentraleBank
  /-- d: volgens afspraak te betalen op een rekening voor loonbelasting, omzetbelasting en premies (Invorderingswet 1990). -/
  | geblokkeerdeRekening
  deriving DecidableEq, Repr

/-- Wat voor vordering het is, voor het verbod op verpandingsverboden (art. 3:83 lid 3 en 4). -/
@[artikel "3:83" 3, artikel "3:83" 4]
inductive Vorderingssoort where
  /-- Geen geldvordering op naam uit beroep of bedrijf, zoals een vordering van een particulier of een recht op levering. -/
  | gewoon
  /-- Een geldvordering op naam uit de uitoefening van een beroep of bedrijf, eventueel met een uitzondering van lid 4. -/
  | handel (uitzondering : Option VerbodToegestaan)
  deriving DecidableEq, Repr

/-- Lid 3 geldt, en lid 4 niet. -/
@[artikel "3:83" 3, artikel "3:83" 4]
def Vorderingssoort.lid3Geldt : Vorderingssoort → Bool
  | .handel none => true
  | _ => false

/-- Art. 3:94 lid 5 en 3:239 lid 5: bij een handelsvordering gebeurt de mededeling aan de schuldenaar schriftelijk. Leeskeuze: een mondelinge mededeling telt dan niet (art. 3:39). Andere lezing: een ordevoorschrift, zodat zij wel werkt. -/
@[artikel "3:94" 5, artikel "3:239" 5]
def Vorderingssoort.mededelingTelt (s : Vorderingssoort) (schriftelijk : Bool) : Bool := !s.lid3Geldt || schriftelijk

vereist WetOpHetFinancieelToezicht art "1:1" voor VerbodToegestaan omdat "art. 3:83 lid 4 onder c: clearinginstelling"
vereist Faillissementswet art "212a" voor VerbodToegestaan omdat "art. 3:83 lid 4 onder c: centrale tegenpartij, afwikkelende instantie, verrekeningsinstituut en centrale bank"
vereist Invorderingswet1990 art "34" lid 3 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"
vereist Invorderingswet1990 art "35" lid 5 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"
vereist Invorderingswet1990 art "35a" lid 4 voor VerbodToegestaan omdat "art. 3:83 lid 4 onder d: de geblokkeerde rekening"

/-- Een afspraak tussen schuldeiser en schuldenaar die overdracht of verpanding uitsluit (art. 3:83 lid 2). -/
@[artikel "3:83" 2, artikel "3:83" 3]
structure Overdrachtsverbod where
  gemaaktOp : Dag
  soort : Vorderingssoort := .gewoon
  deriving DecidableEq, Repr

/-- Art. 3:83 lid 3 met art. 85a van de Overgangswet: is het verbod op dag `op` nietig? Ook een beding dat overdracht alleen tegengaat, zoals met een boete, is dat. -/
@[artikel "3:83" 3, artikel "3:83" 4]
def Overdrachtsverbod.nietig (b : Overdrachtsverbod) (op : Dag) : Bool :=
  b.soort.lid3Geldt && decide (OvergangswetNieuwBurgerlijkWetboek.art85a_nietigVanaf b.gemaaktOp ≤ op)

/-- Een recht en wat zich tegen overdracht kan verzetten (art. 3:83). -/
@[artikel "3:83" 1, artikel "3:83" 2, artikel "3:83" 5]
inductive Overdraagbaarheid where
  /-- Lid 1: eigendom of een beperkt recht; `verzet`: de wet of de aard van het recht staat overdracht in de weg. -/
  | eigendomOfBeperktRecht (verzet : Bool)
  /-- Lid 1–4: een vordering; `verbod`: schuldeiser en schuldenaar hebben overdracht uitgesloten. -/
  | vordering (verzet : Bool) (verbod : Option Overdrachtsverbod)
  /-- Lid 5: elk ander recht; `wetBepaalt`: de wet zegt dat het overdraagbaar is. -/
  | ander (wetBepaalt : Bool)
  deriving DecidableEq, Repr

/-- Is het recht op dag `op` over te dragen? Lid 3 zet alleen een afspraak opzij; de wet of de aard van het recht (lid 1) kan ook een handelsvordering nog onoverdraagbaar maken. -/
@[artikel "3:83" 1, artikel "3:83" 2, artikel "3:83" 3, artikel "3:83" 5]
def Overdraagbaarheid.overdraagbaar (o : Overdraagbaarheid) (op : Dag) : Bool := match o with
  | .eigendomOfBeperktRecht verzet => !verzet
  | .vordering verzet verbod => !verzet && verbod.all (·.nietig op)
  | .ander wet => wet

/-- **Een particulier kan zijn vordering bij afspraak onoverdraagbaar maken, een huis niet**: art. 3:83 lid 2 geldt alleen voor vorderingen. Een verbod om het huis door te verkopen bindt alleen de koper zelf. -/
theorem art3_83_beding (d op : Dag) : (Overdraagbaarheid.vordering false (some { gemaaktOp := d })).overdraagbaar op = false ∧ (Overdraagbaarheid.eigendomOfBeperktRecht false).overdraagbaar op = true := ⟨rfl, rfl⟩

/-- **Sinds 1 oktober 2025 maakt een verpandingsverbod voor een handelsvordering niets meer uit, hoe oud de afspraak ook is.** -/
theorem art3_83_lid3_zonderGevolg (v : Bool) (b : Overdrachtsverbod) (op : Dag) (h : b.soort.lid3Geldt = true) (hg : b.gemaaktOp ≤ op) (ho : Datum.nr ⟨2025, 10, 1⟩ ≤ op) :
    (Overdraagbaarheid.vordering v (some b)).overdraagbaar op = (Overdraagbaarheid.vordering v none).overdraagbaar op := by
  simp [Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.nietig, h, OvergangswetNieuwBurgerlijkWetboek.art85a_uitgewerkt _ _ hg ho]

/-- **Een oud verbod hield de overdracht nog tot en met 30 september 2025 tegen.** Een cessie van die dag mislukt dus, een van de dag erna niet. -/
theorem art3_83_lid3_overgang : let v : Overdraagbaarheid := .vordering false (some { gemaaktOp := Datum.nr ⟨2024, 2, 9⟩, soort := .handel none })
    v.overdraagbaar (Datum.nr ⟨2025, 9, 30⟩) = false ∧ v.overdraagbaar (Datum.nr ⟨2025, 10, 1⟩) = true := by decide +kernel

/-- **Een bank kan nog wel afspreken dat een tegoed op een zakelijke rekening niet mag worden verpand**, en hetzelfde geldt voor de andere uitzonderingen van lid 4. -/
theorem art3_83_lid4_uitzondering (u : VerbodToegestaan) (d op : Dag) : (Overdraagbaarheid.vordering false (some { gemaaktOp := d, soort := .handel (some u) })).overdraagbaar op = false := rfl

/-- De titel: de rechtsverhouding die tot overdracht verplicht, zoals koop of schenking (art. 3:84 lid 1–3). -/
@[artikel "3:84" 1, artikel "3:84" 2, artikel "3:84" 3]
structure Overdrachtstitel where
  geldigheid : Geldigheid := .geldig
  /-- Lid 2: het goed is voldoende bepaald omschreven. -/
  voldoendeBepaald : Bool := true
  /-- Lid 3: bedoeld als zekerheid, of zonder de strekking dat het goed in het vermogen van de verkrijger valt. -/
  totZekerheidOfZonderVermogensstrekking : Bool := false
  deriving DecidableEq, Repr

/-- Een vernietigbare titel is geldig zolang hij niet is vernietigd; wordt hij dat, dan met terugwerkende kracht (`vernietigd`, art. 3:53). -/
@[artikel "3:84" 1, artikel "3:84" 2, artikel "3:84" 3]
def Overdrachtstitel.geldig (t : Overdrachtstitel) (vernietigd : Bool := false) : Bool :=
  t.geldigheid != .nietig && !(t.geldigheid == .vernietigbaar && vernietigd) && t.voldoendeBepaald && !t.totZekerheidOfZonderVermogensstrekking

/-- Hoe een verbintenis tot overdracht voor een tijd wordt gelezen (art. 3:85). -/
@[artikel "3:85" 1, artikel "3:85" 2]
inductive TijdelijkeOverdracht where
  /-- Lid 1: voor een bepaalde tijd. -/
  | voorBepaaldeTijd
  /-- Lid 2: pas vanaf een later moment. -/
  | vanafLater
  deriving DecidableEq, Repr

/-- De verbintenis na de omzetting: wie vruchtgebruiker wordt en wie meteen eigenaar is. -/
inductive Omgezet where
  /-- De verkrijger krijgt alleen vruchtgebruik voor de tijd. -/
  | vruchtgebruikVerkrijger
  /-- De verkrijger wordt meteen eigenaar, de vervreemder houdt vruchtgebruik voor de tijd. -/
  | eigendomMetVruchtgebruikVervreemder
  deriving DecidableEq, Repr

@[artikel "3:85" 1, artikel "3:85" 2]
def TijdelijkeOverdracht.gelezenAls : TijdelijkeOverdracht → Omgezet
  | .voorBepaaldeTijd => .vruchtgebruikVerkrijger
  | .vanafLater => .eigendomMetVruchtgebruikVervreemder

/-! ## Levering (art. 3:89–3:98) -/

/-- De leveringen die de wet kent. -/
@[artikel "3:89" 1, artikel "3:90" 1, artikel "3:91", artikel "3:93", artikel "3:94" 1, artikel "3:94" 3, artikel "3:95"]
inductive Levering where
  /-- Art. 3:89: een notariële leveringsakte tussen partijen met inschrijving; elk van beiden kan laten inschrijven. -/
  | akteEnInschrijving
  /-- Art. 3:90: het bezit verschaffen. -/
  | bezitsverschaffing
  /-- Art. 3:91: de macht over de zaak verschaffen, bij een opschortende voorwaarde (eigendomsvoorbehoud). -/
  | machtsverschaffing
  /-- Art. 3:93: het toonderpapier leveren als een zaak. -/
  | papier
  /-- Art. 3:93: het orderpapier leveren, met endossement. -/
  | papierMetEndossement
  /-- Art. 3:94 lid 1: een akte en mededeling aan de schuldenaar, door vervreemder of verkrijger. -/
  | akteEnMededeling
  /-- Art. 3:94 lid 3: stille cessie, met een authentieke of geregistreerde akte. -/
  | authentiekeOfGeregistreerdeAkte
  /-- Art. 3:95: een akte, voor al het andere. -/
  | akte
  deriving DecidableEq, Repr

/-- De omstandigheden die de vorm van de levering bepalen. -/
structure Leveringsomstandigheden where
  /-- De zaak of het papier is in de macht van de vervreemder. -/
  inMachtVervreemder : Bool := true
  /-- Er wordt geleverd om een verbintenis onder opschortende voorwaarde uit te voeren (art. 3:91). -/
  opschortendeVoorwaarde : Bool := false
  /-- Art. 3:94 lid 3: de vordering bestaat al of volgt rechtstreeks uit een bestaande rechtsverhouding. -/
  bestaatOfUitBestaandeVerhouding : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:89–3:98: de leveringen die voor dit goed volstaan. Een beperkt recht (art. 3:98) en een aandeel (art. 3:96) volgen het goed waar zij op rusten. Huur, pacht en bruikleen zijn rechten tegen een bepaalde persoon en gaan als een vordering op naam (art. 3:94); de hele overeenkomst overdragen is iets anders (art. 6:159). Rust pand, hypotheek of een ander recht op een vordering, dan volgt ook dat de vordering. Voor het vestigen van pand
geven art. 3:236 en 3:237 nog eigen vormen. -/
@[artikel "3:89" 1, artikel "3:89" 4, artikel "3:90" 1, artikel "3:91", artikel "3:93", artikel "3:94" 1, artikel "3:94" 3, artikel "3:95", artikel "3:96", artikel "3:98"]
def Goed.levering (o : Leveringsomstandigheden) : Goed → List Levering
  | .zaak z teboekgesteld =>
    if art3_3_onroerend z || teboekgesteld then [.akteEnInschrijving]
    else if o.inMachtVervreemder then [if o.opschortendeVoorwaarde then .machtsverschaffing else .bezitsverschaffing] else [.akte]
  | .vordering .aanToonder => if o.inMachtVervreemder then [.papier] else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .vordering .aanOrder => if o.inMachtVervreemder then [.papierMetEndossement] else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .vordering .opNaam => .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .beperktRecht r g => if r.soort == .zakelijk then g.levering o else .akteEnMededeling :: if o.bestaatOfUitBestaandeVerhouding then [.authentiekeOfGeregistreerdeAkte] else []
  | .aandeel g => g.levering o
  | .anderRecht inschrijving => [if inschrijving then .akteEnInschrijving else .akte]

/-- **Voor elk registergoed is er precies één weg: notaris en register.** Voor andere goederen komt die weg nooit voor. -/
theorem art3_89_registergoed (g : Goed) (o : Leveringsomstandigheden) : g.registergoed = true ↔ g.levering o = [.akteEnInschrijving] := by
  induction g with
  | zaak z t =>
    simp only [Goed.registergoed, Goed.levering]
    split
    · simp_all
    · obtain ⟨a, b, c⟩ := o
      cases a <;> cases b <;> simp_all
  | vordering v =>
    obtain ⟨a, b, c⟩ := o
    cases v <;> cases a <;> cases c <;> simp [Goed.registergoed, Goed.levering]
  | beperktRecht r _ ih =>
    obtain ⟨a, b, c⟩ := o
    cases r <;> cases c <;> simp [Goed.registergoed, Goed.levering, Recht.soort, ih]
  | aandeel _ ih => simpa [Goed.registergoed, Goed.levering] using ih
  | anderRecht i => cases i <;> simp [Goed.registergoed, Goed.levering]

/-- **Huur, pacht en bruikleen gaan over als een vordering op naam, wat het verhuurde goed ook is**: de huur van een huis niet langs de notaris, die van een fiets niet door de fiets te geven (art. 3:94). -/
theorem art3_94_huur (g : Goed) (o : Leveringsomstandigheden) : (Goed.beperktRecht .huur g).levering o = (Goed.vordering .opNaam).levering o ∧ (Goed.beperktRecht .pacht g).levering o = (Goed.vordering .opNaam).levering o ∧
    (Goed.beperktRecht .bruikleen g).levering o = (Goed.vordering .opNaam).levering o ∧ .akteEnMededeling ∈ (Goed.vordering .opNaam).levering o ∧ .akte ∉ (Goed.vordering .opNaam).levering o := by
  obtain ⟨a, b, c⟩ := o
  cases c <;> simp [Goed.levering, Recht.soort]

/-- Art. 3:89 lid 2 en 3: de leveringsakte vermeldt nauwkeurig de titel en een volmacht; bijkomende bedingen mogen weg. -/
@[artikel "3:89" 2, artikel "3:89" 3]
def art3_89_akteVoldoet (titelNauwkeurig gevolmachtigdeTreedtOp volmachtNauwkeurig : Bool) : Bool := titelNauwkeurig && (!gevolmachtigdeTreedtOp || volmachtNauwkeurig)

/-- Art. 3:84 lid 1: de overdracht. `bevoegd`: de vervreemder is bevoegd over het goed te beschikken. -/
@[artikel "3:84" 1]
structure Overdracht where
  goed : Goed
  titel : Overdrachtstitel := {}
  bevoegd : Bool := true
  levering : Levering
  omstandigheden : Leveringsomstandigheden := {}
  deriving DecidableEq, Repr

def Overdracht.geleverd (o : Overdracht) : Bool := (o.goed.levering o.omstandigheden).contains o.levering

/-- De drie vereisten samen, bij een bevoegde vervreemder. -/
@[artikel "3:84" 1]
def Overdracht.geldig (o : Overdracht) (titelVernietigd : Bool := false) : Bool := o.titel.geldig titelVernietigd && o.bevoegd && o.geleverd

/-- **Betalen maakt je geen eigenaar, en de sleutel van een huis krijgen ook niet**: wie een woning onderhands koopt, betaalt en betrekt, heeft nog geen eigendom. -/
theorem art3_84_sleutel (t : Overdrachtstitel) (o : Leveringsomstandigheden) (l : Levering) (h : l ≠ .akteEnInschrijving) : Overdracht.geldig { goed := voorbeeldGrond, titel := t, levering := l, omstandigheden := o } = false := by
  have : voorbeeldGrond.levering o = [.akteEnInschrijving] := (art3_89_registergoed _ o).1 rfl
  simp [Overdracht.geldig, Overdracht.geleverd, this, h]

/-- **De vernietiging van de koop neemt ook de eigendom weg.** Nederland kent het causale stelsel: zonder geldige titel geen overdracht, ook niet na een goede levering. -/
theorem art3_84_causaal (o : Overdracht) (h : o.titel.geldigheid = .vernietigbaar) : o.geldig true = false := by simp [Overdracht.geldig, Overdrachtstitel.geldig, h]

/-- **Een auto overdragen "tot zekerheid" werkt niet**: daarvoor zijn pand en hypotheek. -/
theorem art3_84_zekerheid (o : Overdracht) (h : o.titel.totZekerheidOfZonderVermogensstrekking = true) (v : Bool) : o.geldig v = false := by simp [Overdracht.geldig, Overdrachtstitel.geldig, h]

/-- Art. 3:84 lid 4: is geleverd om een voorwaardelijke verbintenis uit te voeren, dan is het verkregen recht aan dezelfde voorwaarde onderworpen. -/
@[artikel "3:84" 4]
def art3_84_lid4_isRechthebbende (v : Option Voorwaarde) (vervuld : Option Dag) (op : Dag) : Bool := v.elim true (·.werkt vervuld op)

/-- Art. 3:90 lid 2: blijft de zaak na levering bij de vervreemder, dan werkt de levering tegen een ouder gerechtigde pas als de zaak bij de verkrijger is, tenzij die ouder gerechtigde met de vervreemding instemde. -/
@[artikel "3:90" 2]
def art3_90_lid2_werktTegenOudere (inHandenVerkrijger ingestemd : Bool) : Bool := inHandenVerkrijger || ingestemd

/-! ## Eigendomsvoorbehoud (art. 3:92) -/

/-- Waarvoor een eigendomsvoorbehoud wordt bedongen (art. 3:92 lid 2). -/
@[artikel "3:92" 2]
inductive Voorbehoudvordering where
  /-- De tegenprestatie voor geleverde of te leveren zaken. -/
  | geleverdeZaken
  /-- Werkzaamheden voor de verkrijger krachtens zo'n overeenkomst. -/
  | bijbehorendeWerkzaamheden
  /-- Tekortschieten in de nakoming van zo'n overeenkomst. -/
  | tekortkoming
  /-- Iets anders, zoals een geldlening. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:92 lid 2: het voorbehoud geldt alleen voor deze vorderingen; voor de rest wordt het voor ongeschreven gehouden. -/
@[artikel "3:92" 2]
def Voorbehoudvordering.geldig (v : Voorbehoudvordering) : Bool := v != .anders

/-- Een leverancier mag zijn voorbehoud laten doorlopen voor alle onbetaalde leveringen, maar niet voor een lening. De geldige delen blijven staan. -/
theorem art3_92_lening : [Voorbehoudvordering.geleverdeZaken, .anders].filter (·.geldig) = [.geleverdeZaken] := by decide

/-- Hoe de voorwaarde van een eigendomsvoorbehoud is afgelopen (art. 3:92 lid 1 en 3). -/
@[artikel "3:92" 1, artikel "3:92" 3]
inductive Voorbehoudafloop where
  | openstaand
  | betaald
  /-- De vervreemder is op een andere manier bevredigd. -/
  | andersBevredigd
  /-- Art. 6:60: de verkrijger is van zijn verplichting bevrijd. -/
  | bevrijd
  /-- De vordering tot betaling is verjaard. -/
  | vorderingVerjaard
  /-- Afstand van de tegenprestatie; `afwijkendBeding`: afgesproken dat dit niet telt. -/
  | afstand (afwijkendBeding : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:92 lid 1 en 3: gaat de eigendom over op de verkrijger? De overeenkomst wordt vermoed een overdracht onder opschortende voorwaarde van voldoening te zijn. -/
@[artikel "3:92" 1, artikel "3:92" 3]
def Voorbehoudafloop.eigendomOver : Voorbehoudafloop → Bool
  | .openstaand => false
  | .betaald | .andersBevredigd | .bevrijd | .vorderingVerjaard => true
  | .afstand beding => !beding

/-- **Een verkoper die zijn rekening laat verjaren, verliest ook de spullen waarvan hij de eigendom had voorbehouden.** -/
theorem art3_92_verjaard : Voorbehoudafloop.vorderingVerjaard.eigendomOver = true := rfl

/-! ## Vorderingen en toekomstige goederen (art. 3:94 en 3:97) -/

/-- Een cessie: de levering van een vordering op naam (art. 3:94). -/
@[artikel "3:94" 1, artikel "3:94" 2, artikel "3:94" 3]
structure Cessie where
  akteOp : Dag
  /-- Authentiek of geregistreerd (lid 3); anders een gewone akte (lid 1). -/
  stil : Bool := false
  /-- De dag waarop aan de schuldenaar is meegedeeld. -/
  meegedeeldOp : Option Dag := none
  /-- Lid 2: de schuldenaar was op de dag van de akte onbekend, en is met bekwame spoed ingelicht nadat hij bekend werd. -/
  schuldenaarOnbekendEnSpoedigMeegedeeld : Bool := false
  soort : Vorderingssoort := .gewoon
  /-- De mededeling is op schrift gedaan (lid 5). -/
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- De dag van een mededeling die telt (lid 5). -/
@[artikel "3:94" 5]
def Cessie.mededeling (c : Cessie) : Option Dag := if c.soort.mededelingTelt c.schriftelijk then c.meegedeeldOp else none

/-- Vanaf welke dag de verkrijger rechthebbende is. -/
@[artikel "3:94" 1, artikel "3:94" 2, artikel "3:94" 3]
def Cessie.overgegaanOp (c : Cessie) : Option Dag :=
  if c.stil then some c.akteOp else if c.schuldenaarOnbekendEnSpoedigMeegedeeld then c.mededeling.map fun _ => c.akteOp else c.mededeling.map (max c.akteOp)

/-- Art. 3:94 lid 3: tegen de schuldenaar werkt ook een stille cessie pas na mededeling. -/
@[artikel "3:94" 3]
def Cessie.schuldenaarMoetAanVerkrijgerBetalen (c : Cessie) (op : Dag) : Bool := c.mededeling.any (· ≤ op) && c.overgegaanOp.any (· ≤ op)

/-- **Bij een stille cessie is de nieuwe schuldeiser meteen rechthebbende, maar wie niets hoorde betaalt bevrijdend aan de oude.** -/
theorem art3_94_stil (d op : Dag) : Cessie.overgegaanOp { akteOp := d, stil := true } = some d ∧ Cessie.schuldenaarMoetAanVerkrijgerBetalen { akteOp := d, stil := true } op = false := ⟨rfl, rfl⟩

/-- **Een telefoontje aan de klant is niet genoeg om een factuur over te dragen.** Bij een openbare cessie van een handelsvordering gaat er dan niets over; bij een stille cessie wel, maar de klant betaalt nog bevrijdend aan de oude schuldeiser. -/
theorem art3_94_lid5_mondeling (c : Cessie) (h : c.soort.lid3Geldt = true) (hs : c.schriftelijk = false) (op : Dag) :
    c.schuldenaarMoetAanVerkrijgerBetalen op = false ∧ c.overgegaanOp = if c.stil then some c.akteOp else none := by
  simp [Cessie.schuldenaarMoetAanVerkrijgerBetalen, Cessie.overgegaanOp, Cessie.mededeling, Vorderingssoort.mededelingTelt, h, hs]

/-- Art. 3:94 lid 4: de schuldenaar kan een gewaarmerkt uittreksel van de akte en de titel vragen; wat hem niet aangaat, mag eruit. Is er geen akte van de titel, dan krijgt hij de inhoud op schrift. -/
@[artikel "3:94" 4]
inductive BewijsVoorSchuldenaar where
  | gewaarmerktUittreksel
  | schriftelijkeMededeling
  deriving DecidableEq, Repr

@[artikel "3:94" 4]
def art3_94_bewijs (titelOpAkte : Bool) : BewijsVoorSchuldenaar := if titelOpAkte then .gewaarmerktUittreksel else .schriftelijkeMededeling

/-- Art. 3:97 lid 1: toekomstige goederen zijn bij voorbaat te leveren, behalve registergoederen en wat niet het onderwerp van een overeenkomst mag zijn. -/
@[artikel "3:97" 1]
def art3_97_bijVoorbaat (g : Goed) (overeenkomstVerboden : Bool) : Bool := !g.registergoed && !overeenkomstVerboden

/-- Een huis dat men nog moet kopen, kan niet alvast worden doorgeleverd. -/
theorem art3_97_huis (b : Bool) : art3_97_bijVoorbaat voorbeeldGrond b = false := rfl

/-- Art. 3:97 lid 2: van twee leveringen bij voorbaat gaat de eerste voor. Bij een roerende zaak werkt de tweede tegen de eerste verkrijger zodra de zaak in handen van de tweede is. -/
@[artikel "3:97" 2]
def art3_97_tweedeWerktTegenEerste (roerendeZaak inHandenVanTweede : Bool) : Bool := roerendeZaak && inHandenVanTweede

end Wetgeving.BurgerlijkWetboek
