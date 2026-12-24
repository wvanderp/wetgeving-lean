import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Algemeen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting

/-!
# Wet op de rechterlijke organisatie, afdeling 5 (art. 72–83): de Hoge Raad

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>

Jurisdictiegeschillen (art. 77) staan in `H02/Jurisdictiegeschil.lean`, de klachtregeling (art. 75 lid 6) in `H02/Klachten.lean`.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-! ## Samenstelling (art. 72 en 73) -/

/-- Een lid van de Hoge Raad of het parket bij de Hoge Raad, voor het maximum van art. 72 lid 1 en 113 lid 1. -/
@[artikel "72" 5, artikel "72" 6, artikel "113" 3, artikel "113" 4]
structure Bezettingslid where
  ambt : Ambt
  /-- De arbeidsduur in procenten van een volledige. -/
  procent : Nat := 100
  /-- Buitengewoon verlof zonder behoud van bezoldiging: eerste en laatste dag. -/
  verlof : Option (Dag × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 72 lid 5 en 113 lid 3: wie met zo'n verlof is, telt niet mee tijdens het verlof en ten hoogste een jaar daarna. Voor ambten in
buitengewone dienst geldt die regel niet. -/
@[artikel "72" 5, artikel "113" 3]
def Bezettingslid.teltNiet (l : Bezettingslid) (dag : Dag) : Bool :=
  l.ambt != .raadsheerBuitengewoneDienstHR && l.ambt != .advocaatGeneraalBuitengewoneDienstHR &&
    l.verlof.any fun (van, tot) => decide (van ≤ dag) && decide (dag ≤ Kalender.jarenLater tot 1)

/-- Hoeveel procent van een plaats de leden met dit ambt samen bezetten. -/
@[artikel "72" 5, artikel "72" 6, artikel "113" 3, artikel "113" 4]
def bezetting (l : List Bezettingslid) (a : Ambt) (dag : Dag) : Nat :=
  ((l.filter fun x => x.ambt == a && !x.teltNiet dag).map (·.procent)).sum

/-- Art. 72 lid 1 en 113 lid 1: het grootste aantal plaatsen. -/
@[artikel "72" 1, artikel "113" 1]
def Ambt.maximumHR : Ambt → Option Nat
  | .presidentHR | .procureurGeneraalHR | .plvProcureurGeneraalHR => some 1
  | .vicePresidentHR => some 7
  | .raadsheerHR => some 30
  | .raadsheerBuitengewoneDienstHR => some 20
  | .advocaatGeneraalHR => some 22
  | .advocaatGeneraalBuitengewoneDienstHR => some 11
  | _ => none

/-- Art. 72 lid 1 en 113 lid 1: niet meer leden dan de wet toelaat. -/
@[artikel "72" 1, artikel "72" 5, artikel "72" 6, artikel "113" 1, artikel "113" 3, artikel "113" 4]
def bezettingToegestaan (l : List Bezettingslid) (dag : Dag) : Bool :=
  Ambt.alle.all fun a => a.maximumHR.all fun m => decide (bezetting l a dag ≤ 100 * m)

/-- **Het maximum telt plaatsen, geen personen**: zestig raadsheren in halve dienst mag, eenendertig in volle dienst niet. -/
example : bezettingToegestaan (List.replicate 60 { ambt := .raadsheerHR, procent := 50 }) 0 = true ∧
    bezettingToegestaan (List.replicate 31 { ambt := .raadsheerHR }) 0 = false := by decide +kernel

/-- Art. 72 lid 2 en 113 lid 2: raadsheren en advocaten-generaal in buitengewone dienst werken alleen als de president of de
procureur-generaal hen oproept. -/
@[artikel "72" 2, artikel "113" 2]
def magWerkenHR (a : Ambt) (opgeroepen : Bool) : Bool :=
  (a != .raadsheerBuitengewoneDienstHR && a != .advocaatGeneraalBuitengewoneDienstHR) || opgeroepen

/-- Art. 72 lid 3 en 4: een griffier is er altijd; gerechtsauditeurs en een substituut-griffier kunnen er zijn. Senior-gerechtsauditeurs noemt lid 4 niet. -/
@[artikel "72" 3, artikel "72" 4]
def griffieHR : Ambt → Option Bool
  | .griffierHR => some true
  | .substituutGriffierHR | .gerechtsauditeur => some false
  | _ => none

/-- Art. 73 lid 1 en 2: wie vervangt bij ziekte of verhindering de president of de griffier? -/
@[artikel "73" 1, artikel "73" 2]
def vervangerHR (a : Ambt) (substituutBeschikbaar : Bool) : Option Functionaris :=
  match a with
  | .presidentHR => some (.rechterlijk .vicePresidentHR)
  | .griffierHR => some (if substituutBeschikbaar then .rechterlijk .substituutGriffierHR else .waarnemendGriffierHR)
  | _ => none

/-- Art. 73 lid 3: een waarnemend griffier wordt op aanbeveling van de Hoge Raad aangewezen en legt vóór de eerste oproep de eed of belofte
af. Art. 14 lid 4 eist de eed ook van een buitengriffier. -/
@[artikel "73" 3, artikel "14" 4]
def waarnemerOproepbaar (aangewezen eedAfgelegd : Bool) : Bool := aangewezen && eedAfgelegd

/-- Waarom een buitengriffier of waarnemend griffier kan worden ontslagen. -/
@[artikel "14" 5, artikel "14" 6, artikel "73" 4, artikel "73" 5]
inductive Griffierontslag where
  | eigenVerzoek
  /-- De laatste dag waarop hij griffierswerk deed. -/
  | geenWerk (laatste : Dag)
  | ongeschikt (doorZiekte : Bool)
  /-- Doen of nalaten wat iemand die voor een gerecht werkt, niet behoort te doen of na te laten. -/
  | onbehoorlijk
  deriving DecidableEq, Repr

/-- Art. 14 lid 5 en 6 en 73 lid 4 en 5: `some true`: er moet ontslag volgen; `some false`: het kan. Bij stilzitten pas na drie jaar. -/
@[artikel "14" 5, artikel "14" 6, artikel "73" 4, artikel "73" 5]
def Griffierontslag.gevolg (dag : Dag) : Griffierontslag → Option Bool
  | .eigenVerzoek => some true
  | .geenWerk laatste => if Kalender.jarenLater laatste 3 ≤ dag then some false else none
  | .ongeschikt doorZiekte => if doorZiekte then none else some false
  | .onbehoorlijk => some false

/-! ## Taken buiten de rechtspraak (art. 74, 82 en 83) -/

/-- Art. 74: de Hoge Raad adviseert de regering alleen op verzoek. Voor het parket geldt hetzelfde (art. 120 lid 1). -/
@[artikel "74", artikel "120" 1]
def art74_advies (gevraagdVanwegeRegering : Bool) : Bool := gevraagdVanwegeRegering

/-- Art. 82: beëdiging door de president, op vordering van de procureur-generaal, van wie de wet dat bepaalt. -/
@[artikel "82" 1, artikel "82" 2]
def art82_beedigd (bijOfKrachtensWetBepaald doorPresident opVorderingPG : Bool) : Bool :=
  bijOfKrachtensWetBepaald && doorPresident && opVorderingPG

/-- Art. 83: gerechten geven de Hoge Raad de inlichtingen die hij voor een zaak nodig vindt. Voor de taken van art. 111 lid 2 heeft de
procureur-generaal hetzelfde recht (art. 120 lid 2). -/
@[artikel "83", artikel "120" 2]
def art83_inlichtingenplicht (gevraagdDoorHogeRaad gevraagdDoorPG voorTaakArt111 : Bool) : Bool :=
  gevraagdDoorHogeRaad || (gevraagdDoorPG && voorTaakArt111)

/-! ## Met hoeveel leden (art. 75, 76, 80a en 81) -/

/-- Waarover de Hoge Raad beslist, voor het aantal leden. -/
@[artikel "75" 2, artikel "75" 3, artikel "13d", artikel "76" 4, artikel "80a" 3, artikel "81" 2]
inductive HRZaak where
  /-- Art. 75 lid 2 en 3. `geschiktVoorDrie`: oordeel van de voorzitter. `lidVindtOngeschikt`: een van de drie leden denkt er anders over. -/
  | gewoon (geschiktVoorDrie lidVindtOngeschikt : Bool)
  /-- Art. 80a: niet-ontvankelijk wegens onvoldoende belang of kansloze klachten. -/
  | nietOntvankelijk80a
  /-- Art. 81: verworpen zonder nadere motivering. -/
  | verkort81
  /-- Art. 13d: een vordering over het gedrag van een rechter. -/
  | klacht
  /-- Art. 76: ambtsmisdrijven. -/
  | ambtsmisdrijf
  /-- Art. 75 lid 1: een enkelvoudige kamer, als de wet die voorschrijft. -/
  | enkelvoudig
  deriving DecidableEq, Repr

/-- **Met hoeveel leden beslist de Hoge Raad?** Vijf is de regel. Interpretatiekeuze: art. 80a lid 3 en 81 lid 2 ("Het beroep in cassatie wordt
behandeld en beslist door drie leden") gelden alleen als de Hoge Raad dat artikel toepast. Naar de letter staat die beperking er niet, en zou
elk cassatieberoep door drie leden worden beslist. -/
@[artikel "75" 1, artikel "75" 2, artikel "75" 3, artikel "13d", artikel "76" 4, artikel "80a" 3, artikel "81" 2]
def HRZaak.leden : HRZaak → Nat
  | .gewoon geschikt ongeschikt => if geschikt && !ongeschikt then 3 else 5
  | .nietOntvankelijk80a | .verkort81 | .klacht => 3
  | .ambtsmisdrijf => 10
  | .enkelvoudig => 1

/-- **Eén lid kan een zaak terugbrengen naar vijf.** De voorzitter kan dat niet tegenhouden. -/
theorem art75_lid3_eenLid (g : Bool) : (HRZaak.gewoon g true).leden = 5 := by cases g <;> rfl

/-- Alleen bij ambtsmisdrijven kunnen de stemmen staken: dan zijn er tien raadsheren. -/
theorem staking_alleenAmbtsmisdrijf (z : HRZaak) : z.leden % 2 = 0 ↔ z = .ambtsmisdrijf := by
  cases z with
  | gewoon a b => cases a <;> cases b <;> decide
  | _ => decide

/-- Art. 75 lid 4 en 5: het reglement van inwendige dienst, met de indeling in kamers, wordt vastgesteld op voorstel van de president en staat in
de Staatscourant. -/
@[artikel "75" 4, artikel "75" 5]
def art75_reglementInOrde (opVoorstelPresident indelingInKamers inStaatscourant : Bool) : Bool :=
  opVoorstelPresident && indelingInKamers && inStaatscourant

/-! ## Ambtsmisdrijven (art. 76) -/

/-- Wie voor de Hoge Raad terechtstaat (art. 76 lid 1). -/
@[artikel "76" 1]
inductive Ambtsdrager where
  | lidStatenGeneraal | minister | staatssecretaris | ander
  deriving DecidableEq, Repr

/-- Art. 76 lid 1 en 2: de Hoge Raad oordeelt als eerste en enige rechter over ambtsmisdrijven en ambtsovertredingen. Daaronder valt ook elk ander
strafbaar feit onder een verzwarende omstandigheid van art. 44 Wetboek van Strafrecht. -/
@[artikel "76" 1, artikel "76" 2]
def art76_bevoegd (d : Ambtsdrager) (ambtsfeit bijzonderePlichtOfAmbtsmiddel : Bool) : Bool :=
  d != .ander && (ambtsfeit || bijzonderePlichtOfAmbtsmiddel)

/-- **Wie dankzij zijn ambt een gewoon misdrijf pleegt, riskeert een derde meer straf én verliest hoger beroep en cassatie.** De verhoging is die
van art. 44 Wetboek van Strafrecht. -/
theorem art76_verzwaring (d : Ambtsdrager) (h : d ≠ .ander) (s : WetboekVanStrafrecht.Strafbedreiging) :
    art76_bevoegd d false true = true ∧ WetboekVanStrafrecht.art44_straf s true true = s.vrijheidsstrafDerdeHoger .ambtsplicht := by
  refine ⟨?_, rfl⟩
  cases d <;> first | rfl | exact absurd rfl h

/-- Art. 76 lid 3: de Hoge Raad oordeelt dan ook over de vordering van de benadeelde partij. -/
@[artikel "76" 3]
def art76_lid3_benadeeldePartij (bevoegd : Bool) : Bool := bevoegd

/-- Art. 76 lid 4: tien raadsheren; staken de stemmen, dan valt de uitspraak uit ten voordele van de verdachte. -/
@[artikel "76" 4]
def art76_lid4_veroordeling (stemmenVoor : Nat) : Bool := decide (10 - stemmenVoor < stemmenVoor)

/-- Voor een veroordeling zijn dus zes van de tien stemmen nodig. -/
theorem art76_zesStemmen (n : Nat) (h : n ≤ 10) : art76_lid4_veroordeling n = decide (6 ≤ n) := by
  simp only [art76_lid4_veroordeling]
  congr 1
  apply propext
  omega

/-! ## Wanneer cassatie openstaat (art. 78) -/

/-- Van wie de bestreden beslissing komt (art. 78 lid 1–5). -/
@[artikel "78" 1, artikel "78" 2, artikel "78" 3, artikel "78" 4, artikel "78" 5]
inductive BestredenBeslissing where
  /-- Een rechtbank of gerechtshof in een burgerlijke zaak of strafzaak. -/
  | rechtbankOfHof
  /-- Lid 2 en 4: een bestuursrechter. `bijWetBepaald`: een wet opent cassatie, zoals art. 28 Algemene wet inzake rijksbelastingen. -/
  | bestuursrechter (bijWetBepaald : Bool)
  /-- Lid 3: een verkeersboete (Wet administratiefrechtelijke handhaving verkeersvoorschriften) of een boete van art. 154b Gemeentewet. -/
  | verkeersOfOverlastboete
  /-- Lid 5: de Raad voor strafrechtstoepassing en jeugdbescherming. -/
  | raadStrafrechtstoepassing
  deriving DecidableEq, Repr

vereist AlgemeneWetInzakeRijksbelastingen art "28" voor BestredenBeslissing omdat "art. 78 lid 4: cassatie in belastingzaken"
vereist InstellingswetRaadStrafrechtstoepassing art "33" voor BestredenBeslissing
  omdat "art. 78 lid 5: cassatie in het belang der wet; de wettekst noemt art. 32"

/-- Wie cassatie instelt. -/
@[artikel "78" 1]
inductive Cassatieweg where
  /-- Een partij. `anderRechtsmiddel`: voor haar staat of stond een ander gewoon rechtsmiddel open (lid 6). -/
  | partij (anderRechtsmiddel : Bool)
  /-- De procureur-generaal, in het belang der wet. `gewoonRechtsmiddelOpen`: voor partijen staat nog een gewoon rechtsmiddel open (lid 7). -/
  | belangDerWet (gewoonRechtsmiddelOpen : Bool)
  deriving DecidableEq, Repr

/-- **Art. 78: neemt de Hoge Raad kennis van het beroep in cassatie?** -/
@[artikel "78" 1, artikel "78" 2, artikel "78" 3, artikel "78" 4, artikel "78" 5, artikel "78" 6, artikel "78" 7]
def cassatieOpen (b : BestredenBeslissing) (w : Cassatieweg) : Bool :=
  match w with
  | .partij ander => !ander && (match b with
    | .rechtbankOfHof => true
    | .bestuursrechter bijWet => bijWet
    | _ => false)
  | .belangDerWet open_ => !open_ && (match b with
    | .bestuursrechter bijWet => bijWet
    | _ => true)

/-- **Wie hoger beroep liet lopen, kan niet alsnog in cassatie.** -/
theorem art78_lid6 (b : BestredenBeslissing) : cassatieOpen b (.partij true) = false := rfl

/-- **Over een verkeersboete kan een burger nooit naar de Hoge Raad, de procureur-generaal wel.** Bij de rechtbank als gewone bestuursrechter
kan ook dat niet, tenzij een wet het opent. -/
theorem art78_lid3 : (∀ a, cassatieOpen .verkeersOfOverlastboete (.partij a) = false) ∧
    cassatieOpen .verkeersOfOverlastboete (.belangDerWet false) = true ∧
    cassatieOpen (.bestuursrechter false) (.belangDerWet false) = false := by decide

/-- Art. 78 lid 7: cassatie in het belang der wet verandert niets aan de rechten van partijen. -/
@[artikel "78" 7]
def art78_lid7_uitkomstVoorPartijen {U : Type} (bestreden naVernietiging : U) : Cassatieweg → U
  | .belangDerWet _ => bestreden
  | .partij _ => naVernietiging

/-! ## Cassatiegronden (art. 79 en 80) -/

/-- Een klacht tegen een uitspraak. -/
@[artikel "79" 1, artikel "80" 1, artikel "80" 2]
inductive Cassatieklacht where
  /-- Art. 79 lid 1 onder a: een vormfout. `nietigheid`: er is uitdrukkelijk nietigheid op gesteld, of die volgt uit de aard van de vorm. -/
  | vormverzuim (nietigheid : Bool)
  /-- Art. 79 lid 1 onder b. `vreemdRecht`: het recht van een vreemde staat. -/
  | rechtsschending (vreemdRecht : Bool)
  /-- De rechter heeft de feiten verkeerd vastgesteld. -/
  | feiten
  /-- Art. 80 lid 1 onder a, en lid 2 onder a: de gronden ontbreken. -/
  | zonderGronden
  /-- Art. 80 lid 1 onder b en lid 2 onder d. `vereist`: openbaarheid is rechtens vereist. -/
  | nietOpenbaar (vereist_ : Bool)
  /-- Art. 80 lid 1 onder c. -/
  | onbevoegdheid
  /-- Art. 80 lid 1 onder d. -/
  | overschrijdingRechtsmacht
  /-- Art. 80 lid 2 onder a: het tenlastegelegde staat niet in het vonnis. -/
  | zonderTenlastelegging
  /-- Art. 80 lid 2 onder b. -/
  | nietOpGrondslagTenlastelegging
  /-- Art. 80 lid 2 onder c: geen (gemotiveerde) beslissing over een verweer als bedoeld in art. 358 lid 3 Wetboek van Strafvordering. -/
  | verweerNietBeslist
  deriving DecidableEq, Repr

/-- Is de klacht een vormverzuim? Art. 80 lid 2 beperkt alleen die. -/
@[artikel "80" 2]
def Cassatieklacht.isVormverzuim : Cassatieklacht → Bool
  | .rechtsschending _ | .feiten | .onbevoegdheid | .overschrijdingRechtsmacht => false
  | _ => true

/-- Art. 79 lid 1: vernietigt de Hoge Raad? Alleen wegens een vormverzuim dat nietigheid meebrengt en wegens schending van het recht. Een
gebrek dat art. 80 noemt, valt daar ook onder. -/
@[artikel "79" 1]
def Cassatieklacht.gewoneGrond : Cassatieklacht → Bool
  | .vormverzuim n => n
  | .rechtsschending vreemd => !vreemd
  | .feiten => false
  | .nietOpenbaar v => v
  | _ => true

/-- De uitspraak waartegen de klacht is gericht. -/
@[artikel "79" 1, artikel "80" 1, artikel "80" 2]
inductive Cassatiezaak where
  | gewoon
  /-- Art. 80 lid 1: de kantonrechter in een burgerlijke zaak zonder hoger beroep. -/
  | kantonBurgerlijk
  /-- Art. 80 lid 2: de kantonrechter in een strafzaak. -/
  | kantonStraf
  deriving DecidableEq, Repr

/-- **Art. 79 en 80: is dit een grond voor cassatie?** `belangDerWet`: ingesteld door de procureur-generaal; art. 80 beperkt alleen een partij
(lid 1) of maakt voor hem een uitzondering (lid 2). -/
@[artikel "79" 1, artikel "80" 1, artikel "80" 2]
def Cassatieklacht.grond (k : Cassatieklacht) (z : Cassatiezaak) (belangDerWet : Bool := false) : Bool :=
  match z, belangDerWet with
  | .gewoon, _ | _, true => k.gewoneGrond
  | .kantonBurgerlijk, false => match k with
    | .zonderGronden | .onbevoegdheid | .overschrijdingRechtsmacht => true
    | .nietOpenbaar v => v
    | _ => false
  | .kantonStraf, false => match k with
    | .zonderGronden | .zonderTenlastelegging | .nietOpGrondslagTenlastelegging | .verweerNietBeslist | .nietOpenbaar _ => true
    | k => !k.isVormverzuim && k.gewoneGrond

/-- **In een kleine civiele zaak is een verkeerde toepassing van de wet geen grond voor cassatie, in een kleine strafzaak wel.** De verliezer van
een zaak tot en met € 1.750 kan de Hoge Raad niet vragen of de kantonrechter het recht juist toepaste; alleen de procureur-generaal kan dat. -/
theorem art80_rechtsschending :
    (Cassatieklacht.rechtsschending false).grond .kantonBurgerlijk = false ∧
    (Cassatieklacht.rechtsschending false).grond .kantonStraf = true ∧
    (Cassatieklacht.rechtsschending false).grond .kantonBurgerlijk true = true := by decide

/-- Art. 80 verruimt niets: wat bij de kantonrechter een grond is, is het ook volgens art. 79. De enige uitzondering is een strafvonnis dat niet
in het openbaar is gewezen: art. 80 lid 2 onder d noemt dat zonder voorbehoud. -/
theorem art80_beperkt (k : Cassatieklacht) (z : Cassatiezaak) (h : k.grond z = true) :
    k.gewoneGrond = true ∨ (z = .kantonStraf ∧ k = .nietOpenbaar false) := by
  cases z <;> cases k <;> simp_all [Cassatieklacht.grond, Cassatieklacht.gewoneGrond, Cassatieklacht.isVormverzuim]

/-- **De feiten zijn nooit een grond.** Zij staan na het hof vast. -/
theorem feiten_nooit (z : Cassatiezaak) (b : Bool) : Cassatieklacht.feiten.grond z b = false := by cases z <;> cases b <;> rfl

/-- Een zitting die ten onrechte achter gesloten deuren was, is wegens art. 4 lid 1 een cassatiegrond; ontbrekende redenen in het proces-verbaal
zijn dat niet uitdrukkelijk. -/
def Zitting.cassatieklacht (z : Zitting) : Cassatieklacht := .vormverzuim z.nietig

example : (Zitting.cassatieklacht ⟨.gesloten, false, false, false, true⟩).grond .gewoon = true := by decide

/-- Art. 79 lid 2: feiten waaruit een regel van gewoonterecht volgt en die bewijs behoeven, moeten in de bestreden beslissing staan. -/
@[artikel "79" 2]
def art79_lid2_vaststaand (behoeftBewijs inBestredenBeslissing : Bool) : Bool := !behoeftBewijs || inBestredenBeslissing

/-! ## Snel en kort afdoen (art. 80a–81a) -/

/-- De stukken die de Hoge Raad gezien moet hebben (art. 80a lid 2). `burgerlijk`: ook het verweerschrift, als dat er is. -/
@[artikel "80a" 2]
structure Cassatiestukken where
  /-- Procesinleiding, schriftuur of beroepschrift. -/
  stukIndiener : Bool
  zaak : Zaaksoort
  verweerschriftIngediend : Bool
  verweerschriftGezien : Bool
  deriving DecidableEq, Repr

/-- Art. 80a lid 2: in strafzaken noemt de wet alleen de schriftuur, in burgerlijke zaken en belastingzaken ook het verweerschrift. -/
@[artikel "80a" 2]
def Cassatiestukken.gezien (s : Cassatiestukken) : Bool :=
  s.stukIndiener && (s.zaak == .straf || !s.verweerschriftIngediend || s.verweerschriftGezien)

/-- Art. 80a lid 1 en 2: mag de Hoge Raad het beroep meteen niet-ontvankelijk verklaren? -/
@[artikel "80a" 1, artikel "80a" 2]
def art80a_magAfdoen (pgGehoord klaarblijkelijkOnvoldoendeBelang klaarblijkelijkKansloos : Bool) (s : Cassatiestukken) : Bool :=
  pgGehoord && (klaarblijkelijkOnvoldoendeBelang || klaarblijkelijkKansloos) && s.gezien

/-- Hoe uitvoerig de Hoge Raad motiveert. -/
@[artikel "80a" 4, artikel "81" 1]
inductive Motivering where
  | volledig
  /-- Alleen het oordeel zelf. -/
  | alleenOordeel
  deriving DecidableEq, Repr

/-- Art. 80a lid 4 en 81 lid 1: wanneer hij met het oordeel mag volstaan. Bij art. 81: de klacht leidt niet tot cassatie en roept geen vraag op die
voor de rechtseenheid of rechtsontwikkeling beantwoording vraagt. -/
@[artikel "80a" 4, artikel "81" 1]
def lichtsteMotivering (toepassing80a leidtNietTotCassatie rechtsvraagVanBelang : Bool) : Motivering :=
  if toepassing80a || (leidtNietTotCassatie && !rechtsvraagVanBelang) then .alleenOordeel else .volledig

/-- **Een arrest dat vernietigt, moet volledig zijn gemotiveerd.** -/
theorem vernietiging_volledig (r : Bool) : lichtsteMotivering false false r = .volledig := rfl

/-- Art. 81a: rechtbanken en hoven kunnen prejudiciële vragen stellen. Andere gerechten noemt het artikel niet. -/
@[artikel "81a"]
def art81a_vraagsteller (g : Gerecht) : Bool := g != .hogeRaad

end Wetgeving.WetOpDeRechterlijkeOrganisatie
