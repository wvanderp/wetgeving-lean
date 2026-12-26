import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H02.Verkeer

/-!
# Gemeentewet, hoofdstuk II: de vergadering van de raad (art. 9 en 17–33)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Drie tellingen lopen door elkaar:

* art. 20 telt **aanwezigen** (presentielijst) tegen zitting hebbende leden, voor het openen van de vergadering;
* art. 29 telt **deelnemers** aan de stemming tegen zitting hebbende leden die mogen meestemmen, voor de geldigheid;
* art. 30 telt **uitgebrachte stemmen**, voor de meerderheid.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 9 en 17–21: voorzitter, oproeping en opening -/

/-- Art. 9: de burgemeester is voorzitter van de raad. Lid is hij niet (art. 13 lid 1 onder k). -/
@[artikel "9"]
def art9_voorzitter : Orgaan := .burgemeester

/-- Art. 17: waarom de raad vergadert. -/
@[artikel "17"]
inductive Art17_Aanleiding where
  /-- Lid 1. -/
  | eigenBesluit
  /-- Lid 2: de burgemeester oordeelt het nodig. -/
  | burgemeester
  /-- Lid 2: zoveel leden verzoeken erom, schriftelijk en met redenen. -/
  | verzoek (leden : Nat) (schriftelijkMetRedenen : Bool)
  deriving DecidableEq, Repr

/-- Art. 17: moet de raad vergaderen? Een vijfde wordt gerekend over "het aantal leden waaruit de raad bestaat", dus met de lege
zetels mee. -/
@[artikel "17" 1, artikel "17" 2]
def art17_vergadert (raadsleden : Nat) : Art17_Aanleiding → Bool
  | .eigenBesluit | .burgemeester => true
  | .verzoek n vorm => vorm && decide (raadsleden ≤ 5 * n)

/-- In een raad van 37 leden zijn er acht nodig, in een raad van negen twee. -/
example : art17_vergadert 37 (.verzoek 8 true) = true ∧ art17_vergadert 37 (.verzoek 7 true) = false ∧
    art17_vergadert 9 (.verzoek 2 true) = true := by decide

/-- Art. 18: de eerste vergadering in nieuwe samenstelling is op de dag waarop de oude leden aftreden. -/
@[artikel "18"]
def art18_eersteVergadering (aftredenOudeLeden : Dag) : Dag := aftredenOudeLeden

/-- De oproeping voor een vergadering (art. 19). -/
@[artikel "19"]
structure Oproeping where
  /-- Lid 1: elk lid is schriftelijk opgeroepen. -/
  schriftelijk : Bool
  /-- Lid 2: dag, tijdstip en plaats zijn tegelijk openbaar gemaakt. -/
  openbaarGemaakt : Bool
  /-- Lid 2: de agenda en de voorstellen liggen tegelijk ter inzage. -/
  stukkenTerInzage : Bool
  /-- Onder de stukken is geheime informatie. -/
  geheimeInformatie : Bool := false
  /-- Die is niet ter inzage gelegd. -/
  geheimWeggelaten : Bool := true
  deriving DecidableEq, Repr

@[inherit_doc Oproeping, artikel "19" 1, artikel "19" 2]
def Oproeping.inOrde (o : Oproeping) : Bool :=
  o.schriftelijk && o.openbaarGemaakt && o.stukkenTerInzage && (!o.geheimeInformatie || o.geheimWeggelaten)

/-- Art. 20 lid 1: "meer dan de helft van het aantal zitting hebbende leden". Lege zetels tellen niet mee. -/
@[artikel "20" 1]
def art20_quorum (zitting aanwezig : Nat) : Bool := decide (zitting < 2 * aanwezig)

/-- Dezelfde telling als in art. 67 lid 1 Grondwet voor de Staten-Generaal. -/
theorem art20_gelijkAanGrondwet (s : Grondwet.Stemming) :
    art20_quorum s.zitting s.aanwezig = Grondwet.art67_lid1_quorum s := rfl

/-- Art. 20 lid 2: de nieuwe vergadering is ten minste vierentwintig uur na het bezorgen van de oproeping, die naar art. 20 verwijst.
Tijden in uren. -/
@[artikel "20" 2]
def art20_lid2_nieuweVergadering (bezorgd aanvang : Nat) (verwijstNaarArt20 : Bool) : Bool :=
  verwijstNaarArt20 && decide (bezorgd + 24 ≤ aanvang)

/-- Art. 20 lid 1 en 3: mag over een onderwerp worden beraadslaagd en besloten? In de tweede vergadering vervalt het quorum, maar
alleen voor onderwerpen waarvoor de eerste was belegd. -/
@[artikel "20" 1, artikel "20" 3]
def art20_magBehandelen (tweedeVergadering onderwerpVanEerste : Bool) (zitting aanwezig : Nat) : Bool :=
  (tweedeVergadering && onderwerpVanEerste) || art20_quorum zitting aanwezig

/-- In de tweede vergadering kan één lid volstaan voor de agenda van de eerste. -/
example : art20_magBehandelen true true 37 1 = true ∧ art20_magBehandelen true false 37 18 = false := by decide

/-- Art. 21: wie in de raad mee mag praten zonder raadslid te zijn. Meestemmen kan geen van beiden. -/
@[artikel "21" 1, artikel "21" 2, artikel "21" 3]
def art21_magBeraadslagen : Orgaan → Bool
  | .burgemeester => true
  /-  Lid 2: elke wethouder heeft toegang; lid 3: de raad kan een wethouder uitnodigen, niet verplichten. -/
  | .college => true
  | .raad => true

/-! ## Art. 22: onschendbaarheid -/

/-- Waar iemand iets heeft gezegd of schriftelijk overgelegd (art. 22 en 57). -/
@[artikel "22", artikel "57"]
inductive Uitlatingsplaats where
  /-- In de vergadering van de raad, een raadscommissie (art. 82 lid 5) of een door de raad ingestelde bestuurscommissie (art. 83
  lid 4), of schriftelijk daaraan overgelegd. -/
  | raad
  /-- Hetzelfde voor het college. -/
  | college
  | elders
  deriving DecidableEq, Repr

/-- Waartegen art. 22 beschermt. -/
@[artikel "22", artikel "57"]
inductive Aanspraak where
  | strafvervolging | civieleAansprakelijkheid
  /-- Getuigen in een burgerlijke zaak (art. 165 lid 1 Rv). -/
  | getuigenis
  deriving DecidableEq, Repr

/-- Art. 22 en 57: is iemand die aan de beraadslaging deelneemt beschermd? Voor het college noemt art. 57 het getuigenis niet. -/
@[artikel "22", artikel "57"]
def onschendbaar (neemtDeelAanBeraadslaging : Bool) : Uitlatingsplaats → Aanspraak → Bool
  | .raad, _ => neemtDeelAanBeraadslaging
  | .college, .getuigenis => false
  | .college, _ => neemtDeelAanBeraadslaging
  | .elders, _ => false

vereist WetboekVanBurgerlijkeRechtsvordering art "165" lid 1 voor onschendbaar omdat "de plicht om te getuigen"

/-- Over wat een wethouder in de raad zei, kan hij niet worden gedwongen te getuigen. Over wat hij in het college zei wel. -/
theorem onschendbaar_verschil :
    onschendbaar true .raad .getuigenis = true ∧ onschendbaar true .college .getuigenis = false := by decide

/-! ## Art. 23–26: openbaarheid en orde -/

/-- Art. 23 lid 2: de deuren gaan dicht als een vijfde van wie de presentielijst tekende het vraagt, of als de voorzitter het nodig
vindt. Anders dan in art. 17 tellen hier alleen de aanwezigen. -/
@[artikel "23" 2]
def art23_lid2_deurenDicht (getekend verzoekers : Nat) (voorzitterOordeeltNodig : Bool) : Bool :=
  decide (getekend ≤ 5 * verzoekers) && decide (0 < verzoekers) || voorzitterOordeeltNodig

/-- Art. 23 lid 1–3: is de vergadering besloten? Dat beslist de raad zelf, pas nadat de deuren dicht zijn. -/
@[artikel "23" 1, artikel "23" 2, artikel "23" 3]
def art23_besloten (deurenDicht raadBeslistBesloten : Bool) : Bool := deurenDicht && raadBeslistBesloten

/-- Art. 23 lid 4: geheimhouding over een besloten vergadering geldt van rechtswege, tot de raad haar opheft. -/
@[artikel "23" 4]
def art23_lid4_geheimhouding (besloten opgeheven : Bool) : Bool := besloten && !opgeheven

/-- Art. 23 lid 5: het verslag van een besloten vergadering is apart en pas openbaar als de geheimhouding is opgeheven. -/
@[artikel "23" 5]
def art23_lid5_verslagOpenbaar (besloten opgeheven : Bool) : Bool := !art23_lid4_geheimhouding besloten opgeheven

/-- Art. 23 lid 6 en 60 lid 3: de besluitenlijst wordt openbaar gemaakt, behalve bij geheimhouding of strijd met het openbaar
belang. -/
@[artikel "23" 6, artikel "60" 3]
def besluitenlijstOpenbaar (geheimhouding strijdMetOpenbaarBelang : Bool) : Bool := !geheimhouding && !strijdMetOpenbaarBelang

/-- Art. 24: de onderwerpen waarover nooit in besloten vergadering mag worden beraadslaagd of besloten. -/
@[artikel "24"]
inductive Art24_Onderwerp where
  /-- a -/
  | toelatingNieuweLeden
  /-- b -/
  | begrotingOfJaarrekening
  /-- c -/
  | invoerenWijzigenAfschaffenBelasting
  /-- d -/
  | benoemingOfOntslagWethouder
  | ander
  deriving DecidableEq, Repr

@[inherit_doc Art24_Onderwerp, artikel "24"]
def art24_magBesloten (o : Art24_Onderwerp) : Bool := o == .ander

/-- Art. 26 lid 1 en 2: de voorzitter mag toehoorders laten vertrekken en bij herhaling ten hoogste drie maanden weren. -/
@[artikel "26" 1, artikel "26" 2]
def art26_toehoorderGeweerdTot (verstoord herhaald : Bool) (vanaf : Dag) (maanden : Nat) : Option Dag :=
  if verstoord && herhaald && decide (maanden ≤ 3) then some (Kalender.maandenLater vanaf maanden) else none

/-- Art. 26 lid 3: een raadslid kan alleen door de raad worden verwijderd, op voorstel van de voorzitter en zonder beraadslaging. Voor
drie maanden kan hij pas bij herhaling worden geweerd. -/
@[artikel "26" 3]
def art26_lid3_lidGeweerd (belemmert voorstelVoorzitter raadNeemtAan zonderBeraadslaging herhaald : Bool) (maanden : Nat) : Bool :=
  belemmert && voorstelVoorzitter && raadNeemtAan && zonderBeraadslaging && (maanden == 0 || (herhaald && decide (maanden ≤ 3)))

/-! ## Art. 19a: vergaderen langs elektronische weg (vanaf 1 januari 2027)

De wet staat in Stb. 2026, 409; volgens Stb. 2026, 475 gaat zij in op 1 januari 2027. Lees dan ook art. 20 en verder opnieuw: dezelfde wet voegt daar eisen voor de opening en de stemming toe. -/

/-- De dag waarop art. 19a in werking treedt; `none`: nog niet bepaald. -/
@[artikel "19a"]
def art19a_inwerking : Option Datum := some ⟨2027, 1, 1⟩

/-- Wat een elektronische vergadering niet kan behandelen (art. 19a lid 4), en al het andere. -/
@[artikel "19a" 4]
inductive Art19a_Onderwerp where
  /-- a: benoeming, herbenoeming of ontslag van de burgemeester (art. 61–61b). -/
  | burgemeestersbenoeming
  /-- b: het afleggen van een eed of belofte. -/
  | eedOfBelofte
  /-- c: de eerste vergadering in nieuwe samenstelling (art. 18, en art. 56 lid 3 van de Wet algemene regels herindeling). -/
  | eersteVergadering
  | ander
  deriving DecidableEq, Repr

vereist WetAlgemeneRegelsHerindeling art "56" lid 3 voor Art19a_Onderwerp omdat "onder c: de eerste vergadering na een herindeling"

/-- Een vergadering van de raad langs elektronische weg (art. 19a). Tijden in uren vanaf een vast begin. -/
@[artikel "19a"]
structure ElektronischeVergadering where
  /-- Lid 1: bijzondere omstandigheden verhinderen in ernstige mate een fysieke vergadering. -/
  fysiekVerhinderd : Bool
  /-- Lid 1: een zwaarwegend openbaar belang verzet zich tegen uitstel. -/
  nietUitTeStellen : Bool
  /-- Lid 2: wanneer openbaar is gemaakt dat de vergadering elektronisch is. -/
  aangekondigd : Nat
  aanvang : Nat
  /-- Lid 3: het publiek kan gelijktijdig in beeld en geluid meekijken. -/
  teVolgen : Bool
  onderwerpen : List Art19a_Onderwerp
  deriving DecidableEq, Repr

/-- Art. 19a lid 1–4: voldoet de vergadering aan de eisen? De aankondiging komt uiterlijk zes uur vooraf. -/
@[artikel "19a" 1, artikel "19a" 2, artikel "19a" 3, artikel "19a" 4]
def ElektronischeVergadering.voldoet (v : ElektronischeVergadering) : Bool :=
  v.fysiekVerhinderd && v.nietUitTeStellen && decide (v.aangekondigd + 6 ≤ v.aanvang) && v.teVolgen &&
    v.onderwerpen.all (· == .ander)

/-- Art. 19a: mag de raad op deze dag zo vergaderen? Alleen als het artikel dan geldt. -/
@[artikel "19a" 1]
def ElektronischeVergadering.toegestaan (v : ElektronischeVergadering) (op : Datum) : Bool :=
  art19a_inwerking.any (·.nr ≤ op.nr) && v.voldoet

/-- **De raad kan nu nog niet elektronisch vergaderen**, ook niet als aan alle eisen van art. 19a is voldaan: het artikel staat in de wet,
maar geldt nog niet. -/
theorem art19a_nogNiet (v : ElektronischeVergadering) : v.toegestaan peildatum = false := by
  have : art19a_inwerking.any (·.nr ≤ peildatum.nr) = false := by decide +kernel
  simp [ElektronischeVergadering.toegestaan, this]

/-- Vanaf 1 januari 2027 beslissen alleen nog de eisen van het artikel zelf; op oudejaarsdag 2026 kan het nog niet. -/
theorem art19a_vanaf2027 (v : ElektronischeVergadering) : v.toegestaan ⟨2027, 1, 1⟩ = v.voldoet ∧ v.toegestaan ⟨2026, 12, 31⟩ = false := by
  have h1 : art19a_inwerking.any (·.nr ≤ (⟨2027, 1, 1⟩ : Datum).nr) = true := by decide +kernel
  have h2 : art19a_inwerking.any (·.nr ≤ (⟨2026, 12, 31⟩ : Datum).nr) = false := by decide +kernel
  simp [ElektronischeVergadering.toegestaan, h1, h2]

/-- Art. 19a lid 3: art. 23 lid 2 en 3 gelden niet, dus een elektronische vergadering kan niet besloten worden. -/
@[artikel "19a" 3]
def vergaderingBesloten (elektronisch deurenDicht raadBeslistBesloten : Bool) : Bool :=
  !elektronisch && art23_besloten deurenDicht raadBeslistBesloten

/-- **Langs elektronische weg kan de raad niets geheims bespreken.** Zonder besloten vergadering ontstaat ook geen geheimhouding van
rechtswege (art. 23 lid 4). -/
theorem art19a_nietsGeheim (deurenDicht raadBeslist opgeheven : Bool) :
    art23_lid4_geheimhouding (vergaderingBesloten true deurenDicht raadBeslist) opgeheven = false := by
  simp [vergaderingBesloten, art23_lid4_geheimhouding]

/-- Een nieuwe raad kan ook onder art. 19a niet elektronisch beginnen, hoe ernstig de omstandigheden ook zijn. -/
theorem art19a_nieuweRaad (v : ElektronischeVergadering) (h : .eersteVergadering ∈ v.onderwerpen) : v.voldoet = false := by
  have : v.onderwerpen.all (· == .ander) = false := List.all_eq_false.2 ⟨_, h, by decide⟩
  simp [ElektronischeVergadering.voldoet, this]

/-! ## Art. 28: niet meestemmen -/

/-- De band van een lid met het onderwerp (art. 28 lid 1, 4 en 5). -/
@[artikel "28"]
structure Art28_Band where
  /-- Lid 1 onder a: de zaak gaat hem rechtstreeks of middellijk persoonlijk aan. -/
  persoonlijk : Bool := false
  /-- Lid 1 onder a: hij is er als vertegenwoordiger bij betrokken. -/
  vertegenwoordiger : Bool := false
  /-- Lid 1 onder b: het gaat om de rekening van een lichaam waaraan hij rekenplichtig is of dat hij mee bestuurt. -/
  rekeningVanEigenLichaam : Bool := false
  /-- Lid 4: hij staat op een voordracht of in een herstemming waartoe de keuze is beperkt. -/
  kandidaatOpVoordracht : Bool := false
  /-- Lid 5: het gaat om de toelating van leden na een periodieke verkiezing. -/
  toelatingNaPeriodiekeVerkiezing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 lid 1, 4 en 5: moet het lid zich onthouden van beraadslaging en stemming? -/
@[artikel "28" 1, artikel "28" 4, artikel "28" 5]
def Art28_Band.moetOnthouden (b : Art28_Band) : Bool :=
  (b.persoonlijk || b.kandidaatOpVoordracht || b.vertegenwoordiger || b.rekeningVanEigenLichaam) &&
    !b.toelatingNaPeriodiekeVerkiezing

/-- Na de verkiezing stemt ieder nieuw lid ook over de eigen toelating. -/
example : ({ persoonlijk := true, toelatingNaPeriodiekeVerkiezing := true : Art28_Band }).moetOnthouden = false := by decide

/-- Art. 28 lid 2: art. 2:4 Awb geldt niet voor beraadslaging en stemming. Een raadslid met een persoonlijk belang dat niet onder lid 1
valt, mag dus meestemmen, ook al zou art. 2:4 Awb dat bezwaarlijk maken. -/
@[artikel "28" 2]
def art28_lid2_magMeestemmen (b : Art28_Band) (_awb : Awb.Art2_4_Medewerker) : Bool := !b.moetOnthouden

theorem art28_lid2_awbNietVanBelang : ∃ m : Awb.Art2_4_Medewerker,
    Awb.art2_4_nageleefd false [m] = false ∧ art28_lid2_magMeestemmen {} m = true :=
  ⟨⟨true, true⟩, by decide⟩

/-! ## Art. 29–32: stemmen -/

/-- Een stemming in de raad. -/
@[artikel "29", artikel "30", artikel "32"]
structure Stemming where
  /-- Het aantal leden waaruit de raad bestaat (art. 8). -/
  leden : Nat
  /-- Zitting hebbende leden: zonder de lege zetels. -/
  zitting : Nat
  /-- Zitting hebbende leden die zich volgens art. 28 moeten onthouden. -/
  onthouden : Nat := 0
  voor : Nat
  tegen : Nat
  /-- Art. 28 lid 3 en 30 lid 2: ingeleverde stembriefjes die niet behoorlijk zijn ingevuld, zoals blanco. Zij tellen als deelneming,
  niet als stem. Bij hoofdelijke oproeping bestaan zij niet (art. 32 lid 2). -/
  onbehoorlijk : Nat := 0
  deriving DecidableEq, Repr

/-- Klopt de telling? -/
def Stemming.klopt (s : Stemming) : Bool :=
  decide (s.zitting ≤ s.leden) && decide (s.voor + s.tegen + s.onbehoorlijk + s.onthouden ≤ s.zitting)

/-- Art. 28 lid 3: wie een stembriefje inlevert, neemt deel. -/
@[artikel "28" 3]
def Stemming.deelgenomen (s : Stemming) : Nat := s.voor + s.tegen + s.onbehoorlijk

/-- Art. 29 lid 2: waarom het quorum bij een stemming niet geldt. -/
@[artikel "29" 2]
inductive Art29_Uitzondering where
  /-- a: in een vorige vergadering was de stemming hierover ongeldig. -/
  | eerderOngeldig
  /-- b: tweede vergadering van art. 20 lid 2, over een onderwerp van de eerste. -/
  | tweedeVergadering
  deriving DecidableEq, Repr

/-- Art. 29: de stemming is geldig als meer dan de helft van de leden die mogen meestemmen, heeft deelgenomen. -/
@[artikel "29" 1, artikel "29" 2]
def art29_geldig (s : Stemming) (uitzondering : Option Art29_Uitzondering := none) : Bool :=
  uitzondering.isSome || decide (s.zitting - s.onthouden < 2 * s.deelgenomen)

/-- Art. 30 lid 1 en 2: de volstrekte meerderheid "van hen die een stem hebben uitgebracht". Blanco briefjes tellen niet. -/
@[artikel "30" 1, artikel "30" 2]
def art30_meerderheid (s : Stemming) : Bool := decide (s.voor + s.tegen < 2 * s.voor)

/-- Meer voor dan tegen, niets meer en niets minder. -/
theorem art30_meerderheid_iff (s : Stemming) : art30_meerderheid s = true ↔ s.tegen < s.voor := by
  simp only [art30_meerderheid, decide_eq_true_eq]; omega

/-- Art. 32 lid 6: voltallig is de vergadering als alle leden "waaruit de raad bestaat", behalve wie zich moest onthouden, een stem
hebben uitgebracht. Met een lege zetel is geen vergadering voltallig. -/
@[artikel "32" 6]
def art32_lid6_voltallig (s : Stemming) : Bool := s.voor + s.tegen + s.onthouden == s.leden

/-- De uitkomst van een stemming over een voorstel. -/
@[artikel "32" 4, artikel "32" 5]
inductive Uitkomst where
  | aangenomen | nietAangenomen
  /-- Art. 32 lid 4: uitgesteld tot een volgende vergadering. -/
  | uitgesteld
  /-- Art. 29. -/
  | ongeldig
  deriving DecidableEq, Repr

/-- Art. 29–32: de uitkomst van een stemming over een zaak. `opnieuwBelegd`: de vergadering volgt op uitstel wegens staking (lid 4). -/
@[artikel "29" 1, artikel "30" 1, artikel "32" 4, artikel "32" 5]
def art32_uitkomst (s : Stemming) (opnieuwBelegd : Bool := false) (uitzondering : Option Art29_Uitzondering := none) : Uitkomst :=
  if !art29_geldig s uitzondering then .ongeldig
  else if art30_meerderheid s then .aangenomen
  else if s.voor == s.tegen && !opnieuwBelegd && !art32_lid6_voltallig s then .uitgesteld
  else .nietAangenomen

/-- Art. 32 lid 3: "Indien over een voorstel geen stemming wordt gevraagd, is het aangenomen." -/
@[artikel "32" 3]
def art32_lid3_uitkomst (stemmingGevraagd : Option Stemming) : Uitkomst :=
  match stemmingGevraagd with
  | none => .aangenomen
  | some s => art32_uitkomst s

/-- Art. 32 lid 1 en 2: vraagt de voorzitter of één lid erom, dan is de stemming hoofdelijk en mondeling, en moet ieder aanwezig lid
dat mag stemmen voor of tegen stemmen. -/
@[artikel "32" 1, artikel "32" 2]
def art32_moetStemmen (voorzitterOfLidVerlangtHoofdelijk aanwezig moetOnthouden : Bool) : Bool :=
  voorzitterOfLidVerlangtHoofdelijk && aanwezig && !moetOnthouden

/-- Met een voltallige raad en zonder onthoudingen kunnen de stemmen niet staken, omdat art. 8 altijd een oneven aantal leden geeft. -/
theorem art32_voltalligGeenStaking (s : Stemming) (inwoners : Nat) (h : s.leden = art8_lid1_raadsleden inwoners)
    (hv : art32_lid6_voltallig s = true) (ho : s.onthouden = 0) : s.voor ≠ s.tegen := by
  have h8 := art8_oneven inwoners
  simp only [art32_lid6_voltallig, beq_iff_eq] at hv
  omega

/-- Staken de stemmen ook in de opnieuw belegde vergadering, dan is het voorstel van de baan: uitstel kan maar één keer. -/
theorem art32_uitstelEenmalig (s : Stemming) (u : Option Art29_Uitzondering) : art32_uitkomst s true u ≠ .uitgesteld := by
  unfold art32_uitkomst
  split
  · simp
  · split <;> simp

/-- Hoeveel voorstanders minstens nodig zijn: meer dan een kwart van de leden die mogen meestemmen. De rest kan wegblijven. -/
theorem art29_30_minimum (s : Stemming) (hb : s.onbehoorlijk = 0) (h : art32_uitkomst s = .aangenomen) :
    s.zitting - s.onthouden < 4 * s.voor := by
  have hg : art29_geldig s none = true := by
    cases hc : art29_geldig s none <;> simp_all [art32_uitkomst]
  have hm : art30_meerderheid s = true := by
    cases hc : art30_meerderheid s
    · simp only [art32_uitkomst, hg, hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
      split at h <;> exact absurd h (by decide)
    · rfl
  rw [art30_meerderheid_iff] at hm
  have hg' : s.zitting - s.onthouden < 2 * s.deelgenomen := by simpa [art29_geldig] using hg
  unfold Stemming.deelgenomen at hg'
  omega

/-- In een raad van 37 leden kunnen tien stemmen genoeg zijn (10 tegen 9). Negentien blanco briefjes maken een stemming geldig, waarna
één stem voor beslist. -/
example : art32_uitkomst { leden := 37, zitting := 37, voor := 10, tegen := 9 } = .aangenomen ∧
    art32_uitkomst { leden := 37, zitting := 37, voor := 10, tegen := 8 } = .ongeldig ∧
    art32_uitkomst { leden := 37, zitting := 37, voor := 1, tegen := 0, onbehoorlijk := 18 } = .aangenomen ∧
    art32_uitkomst { leden := 37, zitting := 36, voor := 18, tegen := 18 } = .uitgesteld := by decide

/-! ## Art. 31: personen -/

/-- Art. 31 lid 1: stemmen over personen is geheim. -/
@[artikel "31" 1]
def art31_lid1_geheim (overPersonen : Bool) : Bool := overPersonen

/-- Hoe een stemming tussen personen afloopt (art. 31 lid 2 en 3). -/
@[artikel "31" 2, artikel "31" 3]
inductive Personenuitkomst where
  | gekozen
  /-- Lid 2: in dezelfde vergadering opnieuw. -/
  | herstemming
  /-- Lid 3: "dan beslist terstond het lot". -/
  | lot
  deriving DecidableEq, Repr

/-- Art. 31 lid 2 en 3: wat er gebeurt bij een keuze die door een voordracht of herstemming tot bepaalde personen is beperkt. -/
@[artikel "31" 2, artikel "31" 3]
def art31_vervolg (stemmenStaken isHerstemming : Bool) : Personenuitkomst :=
  if !stemmenStaken then .gekozen else if isHerstemming then .lot else .herstemming

/-! ## Art. 32a en 33: stukken en ondersteuning -/

/-- De ondertekening van een stuk dat van de raad uitgaat (art. 32a). -/
@[artikel "32a"]
inductive Raadsondertekening where
  /-- Lid 1: door de burgemeester, of bij zijn verhindering door wie hem volgens art. 77 als voorzitter vervangt. -/
  | burgemeesterOfVervanger (medeondertekendDoorGriffier : Bool)
  /-- Lid 2: opgedragen aan de griffier of een andere ambtenaar van de griffie. -/
  | opgedragen (raadStondToe aanGriffie : Bool)
  deriving DecidableEq, Repr

/-- Art. 32a: is het stuk goed ondertekend? Bij opdracht aan de griffie blijft medeondertekening achterwege. -/
@[artikel "32a" 1, artikel "32a" 2]
def Raadsondertekening.geldig : Raadsondertekening → Bool
  | .burgemeesterOfVervanger mede => mede
  | .opgedragen toe griffie => toe && griffie

/-- Waar raadsleden en fracties recht op hebben (art. 33 lid 1 en 2). -/
@[artikel "33" 1, artikel "33" 2]
inductive Hulp where
  | ambtelijkeBijstand | ondersteuning
  deriving DecidableEq, Repr

/-- Wie er recht op heeft. -/
@[artikel "33" 1, artikel "33" 2]
inductive Hulpvrager where
  | raad | raadslid | groepering
  deriving DecidableEq, Repr

/-- Art. 33 lid 1 en 2: ambtelijke bijstand voor de raad en ieder lid, ondersteuning voor de groeperingen in de raad. -/
@[artikel "33" 1, artikel "33" 2]
def art33_recht : Hulpvrager → Hulp → Bool
  | .raad, .ambtelijkeBijstand | .raadslid, .ambtelijkeBijstand | .groepering, .ondersteuning => true
  | _, _ => false

/-- Art. 33 lid 3: de verplichte verordening regelt beide, en voor ondersteuning ook besteding en verantwoording. -/
@[artikel "33" 3]
def art33_lid3_verordeningVolledig (bijstand ondersteuning besteding verantwoording : Bool) : Bool :=
  bijstand && ondersteuning && besteding && verantwoording

end Wetgeving.Gemeentewet
