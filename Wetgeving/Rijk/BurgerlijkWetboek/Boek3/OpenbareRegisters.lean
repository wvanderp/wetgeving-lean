import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Verzet

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 2: de openbare registers (art. 3:16–3:31)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De rangorde (art. 3:21) en de bescherming van wie op de registers afgaat (art. 3:24–3:26). `Inschrijving.gaatVoor` is ook te gebruiken bij hypotheek en beslag. Hoe de registers worden gehouden, regelt de Kadasterwet
(art. 3:16 lid 2). Termijnen van dagen, weken en drie maanden schuiven door de Algemene termijnenwet zo nodig op.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat kan worden ingeschreven (art. 3:16 en 3:17) -/

/-- Feiten die voor de rechtstoestand van een registergoed van belang zijn (art. 3:16 lid 1 en 3:17). -/
@[artikel "3:16" 1, artikel "3:17" 1, artikel "3:17" 2]
inductive InschrijfbaarFeit where
  /-- a -/
  | rechtshandeling
  /-- b -/
  | erfopvolging
  /-- c -/
  | voorwaardeVervuldOfDoodVruchtgebruiker
  /-- d -/
  | reglementMedegerechtigden
  /-- e: `vast`: uitvoerbaar bij voorraad, of met een verklaring van de griffier. -/
  | uitspraak (vast : Bool)
  /-- f -/
  | instellingRechtsvordering
  /-- g -/
  | beslag
  /-- h -/
  | naamsverandering
  /-- i -/
  | verjaring
  /-- j -/
  | wijzigingIngeschrevenBeschikking
  /-- k -/
  | aanlegOfVerwijderingNet
  /-- Lid 2: huur, pacht en andere feiten die alleen persoonlijke rechten geven. -/
  | persoonlijkRecht
  deriving DecidableEq, Repr

/-- Art. 3:17: kan het feit worden ingeschreven? Een andere wet kan inschrijving ook mogelijk maken (lid 1, aanhef); voor persoonlijke rechten is zo'n bepaling altijd nodig (lid 2). -/
@[artikel "3:17" 1, artikel "3:17" 2]
def InschrijfbaarFeit.inschrijfbaar (f : InschrijfbaarFeit) (bijzondereBepaling : Bool) : Bool := bijzondereBepaling || match f with
  | .persoonlijkRecht => false
  | .uitspraak vast => vast
  | _ => true

/-- **Een koper ziet de huurder niet in het register staan**: huur is niet inschrijfbaar, dus de regel van art. 3:24 over niet-ingeschreven feiten beschermt hem daar niet tegen. -/
theorem art3_17_huur : InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false := rfl

vereist Kadasterwet voor InschrijfbaarFeit.inschrijfbaar omdat "art. 3:16 lid 2: welke registers er zijn en hoe een inschrijving wordt verkregen"
attribute [artikel "3:16" 2] InschrijfbaarFeit.inschrijfbaar

/-! ## Aanbieden, inschrijven en weigeren (art. 3:18–3:20) -/

/-- Een aanbieding van stukken. Het tijdstip telt in minuten; het ontvangstbewijs vermeldt dag, uur en minuut (art. 3:18). -/
@[artikel "3:18", artikel "3:19" 1]
structure Aanbieding where
  dag : Dag
  /-- Minuten na middernacht, zie `klok`. -/
  minuut : Nat
  stukkenVolledig : Bool
  andereVereistenVervuld : Bool
  deriving DecidableEq, Repr

/-- Dag en minuut als één getal, zodat tijdstippen te vergelijken zijn. -/
def Aanbieding.tijdstip (a : Aanbieding) : Nat := a.dag * 1440 + a.minuut

/-- Art. 3:19 lid 1 en 3:20 lid 1: de bewaarder schrijft terstond in als aan de eisen is voldaan, en weigert anders; hij heeft daarin geen keuze. Een geweigerd stuk komt met de bedenkingen in het register van voorlopige aantekeningen. -/
@[artikel "3:19" 1, artikel "3:20" 1]
def Aanbieding.inschrijven (a : Aanbieding) : Bool := a.stukkenVolledig && a.andereVereistenVervuld

/-- Art. 3:19 lid 2: het tijdstip van inschrijving is dat van de aanbieding, niet dat van de verwerking. Lid 3: de bewaarder bevestigt de inschrijving op verlangen. -/
@[artikel "3:19" 2, artikel "3:19" 3]
def Aanbieding.inschrijvingstijdstip (a : Aanbieding) : Option Nat := if a.inschrijven then some a.tijdstip else none

/-- **Wie zijn stukken een minuut eerder aanbiedt, gaat voor, ook als de bewaarder ze pas later verwerkt.** Een onvolledig stuk krijgt geen tijdstip, hoe vroeg het ook kwam. -/
theorem art3_19_lid2_minuut (d m : Nat) (h : m + 1 < 1440) : let a (m : Nat) : Aanbieding := ⟨d, m, true, true⟩
    (a m).inschrijvingstijdstip = some (d * 1440 + m) ∧ (∀ v : Bool, (Aanbieding.mk d m v false).inschrijvingstijdstip = none ∧ (Aanbieding.mk d m false v).inschrijvingstijdstip = none) ∧ (a (m + 1)).tijdstip < (Aanbieding.mk (d + 1) 0 true true).tijdstip := by
  refine ⟨rfl, fun v => by cases v <;> exact ⟨rfl, rfl⟩, ?_⟩
  simp only [Aanbieding.tijdstip]; omega

/-- Vermoedens die de bewaarder mag melden (art. 3:19 lid 4). -/
@[artikel "3:19" 4]
inductive BewaarderVermoeden where
  | kenmerkenKloppenNiet
  | verrichtDoorOnbevoegde
  | onverenigbaarMetAndereAanbieding
  deriving DecidableEq, Repr

/-- **Wie vermoedt dat een onbevoegde verkoopt, moet toch inschrijven**: een vermoeden van art. 3:19 lid 4 geeft de bewaarder het recht te waarschuwen, niet om te weigeren. -/
theorem art3_19_lid4_geenWeigering (a : Aanbieding) (_v : BewaarderVermoeden) (h1 : a.stukkenVolledig = true) (h2 : a.andereVereistenVervuld = true) : a.inschrijven = true := by
  simp [Aanbieding.inschrijven, h1, h2]

/-- Na een weigering (art. 3:20 lid 2–4). -/
@[artikel "3:20" 2, artikel "3:20" 3, artikel "3:20" 4]
inductive Hernieuwing where
  /-- Lid 4, eerste zin: kort geding met een bevel tot inschrijving. -/
  | naBevel (dagvaarding bevel hernieuwd : Dag)
  /-- Lid 4, tweede zin: de bewaarder schrijft alsnog in, zonder of tijdens een kort geding in eerste aanleg. -/
  | alsnog (dagvaarding : Option Dag) (inschrijving : Dag) (gedingLooptNog : Bool)
  deriving DecidableEq, Repr

private def binnenWeken (vanaf : Dag) (n : Nat) (op : Dag) : Bool := (AlgemeneTermijnenwet.einddag vanaf (.weken n)).any (op ≤ ·)

/-- Art. 3:20 lid 4: telt de inschrijving vanaf de oorspronkelijke aanbieding? Zij moet dan zijn verkregen op dezelfde stukken, met een dagvaarding binnen twee weken en een hernieuwde aanbieding binnen een week na het bevel, of doordat de
bewaarder binnen twee weken alsnog overgaat. Lid 6: kan dit niet meer, dan wordt de voorlopige aantekening doorgehaald. -/
@[artikel "3:20" 4, artikel "3:20" 6]
def Hernieuwing.werktTerug (h : Hernieuwing) (oorspronkelijk : Dag) (zelfdeStukken : Bool) : Bool := zelfdeStukken && match h with
  | .naBevel dv bevel hernieuwd => binnenWeken oorspronkelijk 2 dv && binnenWeken bevel 1 hernieuwd
  | .alsnog dv op loopt => binnenWeken oorspronkelijk 2 op || (loopt && dv.any fun d => binnenWeken oorspronkelijk 2 d && binnenWeken d 2 op)

/-- Art. 3:20 lid 5: een feit dat alleen uit een voorlopige aantekening blijkt, geldt als niet kenbaar uit de registers, tenzij de inschrijving terugwerkt. -/
@[artikel "3:20" 5]
def art3_20_lid5_kenbaar (alleenVoorlopig werktTerug : Bool) : Bool := !alleenVoorlopig || werktTerug

/-- Drie weken wachten met dagvaarden kost de rang, ook als de weigering onterecht was: aangeboden op 1 maart 2024, gedagvaard op 22 maart, bevel op 2 april en de volgende dag opnieuw aangeboden. -/
theorem art3_20_teLaat :
    (Hernieuwing.naBevel (Datum.nr ⟨2024, 3, 22⟩) (Datum.nr ⟨2024, 4, 2⟩) (Datum.nr ⟨2024, 4, 3⟩)).werktTerug (Datum.nr ⟨2024, 3, 1⟩) true = false ∧
      (Hernieuwing.naBevel (Datum.nr ⟨2024, 3, 15⟩) (Datum.nr ⟨2024, 4, 2⟩) (Datum.nr ⟨2024, 4, 3⟩)).werktTerug (Datum.nr ⟨2024, 3, 1⟩) true = true := by decide +kernel

/-! ## Rangorde (art. 3:21 en 3:22) -/

/-- Een verrichte inschrijving met de akte waarop zij rust. -/
@[artikel "3:21" 1, artikel "3:21" 2]
structure Inschrijving where
  /-- Dag en minuut, zie `Aanbieding.tijdstip`. -/
  tijdstip : Nat
  akteDag : Dag
  /-- Een notariële akte of verklaring. -/
  notarieel : Bool := true
  /-- Het tijdstip waarop de akte die dag is opgemaakt. -/
  akteMinuut : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3:21: gaat `a` voor `b`? Eerst telt het tijdstip van inschrijving; bij gelijktijdige, onverenigbare inschrijvingen de dag van de akte en op dezelfde dag, bij notariële akten, het tijdstip daarvan. `none`: deze regels beslissen het
niet. Een andere wet kan een andere rangorde geven, zoals art. 3:261 en 3:262. -/
@[artikel "3:21" 1, artikel "3:21" 2]
def Inschrijving.gaatVoor (a b : Inschrijving) : Option Bool :=
  if a.tijdstip != b.tijdstip then some (decide (a.tijdstip < b.tijdstip))
  else if a.akteDag != b.akteDag then some (decide (a.akteDag < b.akteDag))
  else if a.notarieel && b.notarieel && a.akteMinuut != b.akteMinuut then some (decide (a.akteMinuut < b.akteMinuut))
  else none

/-- Zij kunnen niet allebei voorgaan. -/
theorem Inschrijving.gaatVoor_asymmetrisch (a b : Inschrijving) (h : a.gaatVoor b = some true) : b.gaatVoor a = some false := by
  obtain ⟨t, d, n, m⟩ := a
  obtain ⟨t', d', n', m'⟩ := b
  simp only [gaatVoor] at *
  rcases Nat.lt_trichotomy t t' with h1 | rfl | h1
  · simp [Nat.ne_of_gt h1, Nat.lt_asymm h1]
  · rcases Nat.lt_trichotomy d d' with h2 | rfl | h2
    · simp [Nat.ne_of_gt h2, Nat.lt_asymm h2]
    · rcases Nat.lt_trichotomy m m' with h3 | rfl | h3
      · cases n <;> cases n' <;> simp_all [Nat.ne_of_gt h3, Nat.ne_of_lt h3, Nat.lt_asymm h3]
      · simp at h
      · cases n <;> cases n' <;> simp_all [Nat.ne_of_gt h3, Nat.lt_asymm h3]
    · simp [Nat.ne_of_gt h2, Nat.lt_asymm h2] at h
  · simp [Nat.ne_of_gt h1, Nat.lt_asymm h1] at h

/-- **Twee beslagen op dezelfde minuut hebben soms geen rangorde**: zijn de stukken van dezelfde dag en is er één niet notarieel, dan zwijgt art. 3:21 lid 2. -/
theorem art3_21_gat (t d m n : Nat) (b : Bool) : Inschrijving.gaatVoor ⟨t, d, false, m⟩ ⟨t, d, b, n⟩ = none := by simp [Inschrijving.gaatVoor]

/-- Art. 3:22: na inschrijving is een beroep op een fout in de formaliteiten van die inschrijving niet meer mogelijk. Gebreken in de rechtshandeling zelf blijven aan te voeren. -/
@[artikel "3:22"]
def art3_22_betwistbaar (ingeschreven alleenFormaliteit : Bool) : Bool := !(ingeschreven && alleenFormaliteit)

/-! ## Afgaan op het register (art. 3:23–3:26) -/

/-- Art. 3:23: de goede trouw van een verkrijger van een registergoed. Wat uit het register blijkt, moet hij kennen; anders gelden de gewone regels van art. 3:11. -/
@[artikel "3:23"]
def art3_23_teGoederTrouw (w : Wetenschap) (feitBlijktUitRegister : Bool) : Bool := w.teGoederTrouw && !feitBlijktUitRegister

/-- Feiten die niet in het register stonden toen de verkrijger inschreef (art. 3:24). -/
@[artikel "3:24" 1, artikel "3:24" 2, artikel "3:24" 3]
inductive VerzwegenFeit where
  /-- Lid 2 a: naar zijn aard voor de burgerlijke stand, het huwelijksgoederen- of het boedelregister. -/
  | persoonlijkeStaat
  /-- Lid 2 b, ingeschreven in het curatele- en bewindregister. -/
  | curatele
  /-- Lid 2 c, ingeschreven in het insolventieregister. -/
  | faillissementOfSurseance
  /-- Lid 2 d. -/
  | aanvaardingOfVerwerping
  /-- Lid 2 e. -/
  | verjaring
  /-- Lid 3: erfopvolging of testament, met de dag van overlijden en de latere inschrijving. -/
  | erfopvolging (overlijden : Dag) (alsnogIngeschreven : Option Dag)
  /-- Elk ander inschrijfbaar feit. -/
  | anderInschrijfbaar
  /-- Een feit dat niet kan worden ingeschreven, zoals huur. -/
  | nietInschrijfbaar
  deriving DecidableEq, Repr

/-- Art. 3:24: kan het niet-ingeschreven feit aan de verkrijger onder bijzondere titel worden tegengeworpen? In beginsel niet, tenzij hij het kende. Bij de uitzonderingen van lid 2 en 3 en bij niet-inschrijfbare feiten geldt de bescherming niet.
Erfopvolging valt binnen drie maanden na de dood nog met terugwerking in te schrijven (lid 3). -/
@[artikel "3:24" 1, artikel "3:24" 2, artikel "3:24" 3]
def art3_24_tegenwerpbaar (f : VerzwegenFeit) (verkrijgerKende : Bool) : Bool := verkrijgerKende || match f with
  | .anderInschrijfbaar => false
  | .erfopvolging dood alsnog => alsnog.any fun d => (AlgemeneTermijnenwet.einddag dood (.maanden 3)).any (d ≤ ·)
  | _ => true

/-- **Wie het feit alleen had moeten kennen, is hier beschermd**: art. 3:24 lid 1 noemt alleen "kende". Art. 3:11 stelt behoren te weten gelijk met weten, maar dat geldt voor goede trouw, en dat woord staat hier niet.
`feit` stond niet in het register en was wel in te schrijven. -/
theorem art3_24_behoordeTeKennen (w : Wetenschap) (h : w.behoordeTeKennen = true) (hk : w.kende = false) :
    w.teGoederTrouw = false ∧ art3_24_tegenwerpbaar .anderInschrijfbaar w.kende = false := by
  simp [Wetenschap.teGoederTrouw, h, hk, art3_24_tegenwerpbaar]

/-- **Verkrijgende verjaring blijft buiten het register en werkt toch tegen de koper.** Wie een strook grond koopt waarop de buurman al door verjaring eigenaar is, verliest haar. -/
theorem art3_24_verjaring (k : Bool) : art3_24_tegenwerpbaar .verjaring k = true := by simp [art3_24_tegenwerpbaar]

/-- De verborgen erfgenaam heeft drie maanden: overlijden 1 december 2023, ingeschreven op 1 maart 2024 is op tijd, 4 maart te laat. -/
theorem art3_24_erfgenaam : art3_24_tegenwerpbaar (.erfopvolging (Datum.nr ⟨2023, 12, 1⟩) (some (Datum.nr ⟨2024, 3, 1⟩))) false = true ∧
    art3_24_tegenwerpbaar (.erfopvolging (Datum.nr ⟨2023, 12, 1⟩) (some (Datum.nr ⟨2024, 3, 4⟩))) false = false := by decide +kernel

/-- Een feit dat verkeerd in het register staat, en wie zich daarop tegenover de verkrijger wil beroepen (art. 3:25 en 3:26). -/
@[artikel "3:25", artikel "3:26"]
structure OnjuisteInschrijving where
  /-- Art. 3:25: ingeschreven krachtens een authentieke akte waarin een ambtenaar het feit met kracht van authenticiteit vaststelde. -/
  authentiekVastgesteld : Bool
  /-- Art. 3:26: wie zich op de onjuistheid beroept, had redelijkerwijs voor een juist register kunnen zorgen. -/
  konZorgenVoorOvereenstemming : Bool
  verkrijgerKende : Bool := false
  /-- De mogelijkheid van de fout bleek uit het register zelf. -/
  mogelijkheidBleekUitRegister : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:25 en 3:26: kan de onjuistheid aan de verkrijger onder bijzondere titel worden tegengeworpen? -/
@[artikel "3:25", artikel "3:26"]
def OnjuisteInschrijving.tegenwerpbaar (o : OnjuisteInschrijving) : Bool :=
  o.verkrijgerKende || o.mogelijkheidBleekUitRegister || !(o.authentiekVastgesteld || o.konZorgenVoorOvereenstemming)

/-- **Tegenover een authentiek vastgesteld feit verliest ook wie niets kon doen.** Dat is waar art. 3:30 de Staat aansprakelijk maakt; bij art. 3:26 kon de verliezer het zelf voorkomen, en daar noemt art. 3:30 hem niet. -/
theorem art3_25_zonderVerwijt : OnjuisteInschrijving.tegenwerpbaar ⟨true, false, false, false⟩ = false ∧ OnjuisteInschrijving.tegenwerpbaar ⟨false, false, false, false⟩ = true := by decide

/-! ## Verklaring van recht, waardeloosheid en aansprakelijkheid (art. 3:27–3:31) -/

/-- Wat er met een belanghebbende gebeurt in het geding van art. 3:27, waarin iemand tegen iedereen laat vaststellen dat hij een recht heeft. -/
@[artikel "3:27" 1, artikel "3:27" 2, artikel "3:27" 3]
inductive Belanghebbende where
  | verschenen
  /-- Stond ingeschreven, is bij name gedagvaard en kwam niet. -/
  | bijNameNietVerschenen
  /-- Alleen bij openbare oproeping. -/
  | openbaarOpgeroepen
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 2: verzet is er niet, hoger beroep staat voor ieder open en cassatie alleen voor wie verscheen. -/
@[artikel "3:27" 2]
def Belanghebbende.cassatie (b : Belanghebbende) : Bool := b == .verschenen

/-- Art. 3:27 lid 3: tegenbewijs staat alleen open voor wie niet bij name was gedagvaard en niet verscheen, en niet tegen een opvolger onder bijzondere titel die de onjuistheid niet kende. -/
@[artikel "3:27" 3]
def Belanghebbende.tegenbewijs (b : Belanghebbende) (tegenOnwetendeOpvolger : Bool) : Bool := b == .openbaarOpgeroepen && !tegenOnwetendeOpvolger

/-- **Wie bij name is gedagvaard en wegblijft, staat het slechtst**: geen cassatie en ook geen tegenbewijs. Wie alleen in de krant werd opgeroepen, mag later nog bewijzen dat het vonnis niet klopt, maar niet tegen een koper die van niets wist. -/
theorem art3_27_wegblijven (o : Bool) : [Belanghebbende.verschenen, .bijNameNietVerschenen, .openbaarOpgeroepen].map (·.cassatie) = [true, false, false] ∧ Belanghebbende.bijNameNietVerschenen.tegenbewijs o = false ∧ Belanghebbende.verschenen.tegenbewijs o = false ∧
    Belanghebbende.openbaarOpgeroepen.tegenbewijs o = !o := by cases o <;> decide

/-- Art. 3:27 lid 1 en 4 en 3:29 lid 2 en 4: na openbare oproeping en dagvaarding van de ingeschrevenen kan de rechter eerst maatregelen en bewijs bevelen. Het vonnis gaat het register pas in als het in kracht van gewijsde is. -/
@[artikel "3:27" 1, artikel "3:27" 4, artikel "3:29" 2, artikel "3:29" 4]
def art3_27_inschrijfbaar (toegewezen inKrachtVanGewijsde : Bool) : Bool := toegewezen && inKrachtVanGewijsde

/-- Art. 3:27 lid 2, 3:29 lid 3 en 3:301 lid 2: een rechtsmiddel moet binnen acht dagen in het rechtsmiddelenregister (art. 433 Rv) staan, op straffe van niet-ontvankelijkheid. -/
@[artikel "3:27" 2, artikel "3:29" 3, artikel "3:301" 2]
def rechtsmiddelIngeschrevenTot (ingesteld : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ingesteld (.dagen 8)

vereist WetboekVanBurgerlijkeRechtsvordering art "433" voor rechtsmiddelIngeschrevenTot omdat "art. 3:27, 3:29 en 3:301: het register van rechtsmiddelen"
vereist WetboekVanBurgerlijkeRechtsvordering art "54" voor art3_27_inschrijfbaar omdat "art. 3:27 lid 4: de openbare oproeping"

/-- Art. 3:29 lid 3 en 3:301 lid 2: de laatste dag voor verzet na een betekening. "In afwijking van artikel 143" Rv begint de termijn ook als niet in persoon
is betekend. De duur blijft die van art. 143 Rv. -/
@[artikel "3:29" 3, artikel "3:301" 2]
def verzetNaBetekening (_inPersoon : Bool) (betekend : Dag) (alleenBuitenlandBekend : Bool := false) : Option Dag :=
  WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.betekendInPersoon.uiterlijk betekend alleenBuitenlandBekend

/-- **Bij een huis is een vonnis in de brievenbus wel genoeg.** Gewoon loopt de verzettermijn dan niet (art. 143 lid 2 Rv), hier wel: zo kan het register
snel worden bijgewerkt. -/
theorem art3_29_brievenbus (d : Dag) (b : Bool) : (verzetNaBetekening false d b).isSome = true ∧
    WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.betekendAnders.uiterlijk d b = none := by
  constructor
  · cases b <;> simp [verzetNaBetekening, WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.uiterlijk,
      WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.begint, AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag]
  · rfl

/-- Een waardeloze inschrijving opruimen (art. 3:28 en 3:29). -/
@[artikel "3:28" 1, artikel "3:29" 1]
inductive Waardeloosheid where
  /-- Alle vroegere gerechtigden geven op verzoek een schriftelijke verklaring. -/
  | verklaringen
  /-- Zij weigeren; de rechtbank verklaart de inschrijving waardeloos. -/
  | vonnis (inKrachtVanGewijsde : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:28 lid 2 en 3:29 lid 4: de bewaarder haalt na inschrijving alleen een hypotheek of beslag echt door. Bij iets anders blijft de oude inschrijving staan, met de verklaring of het vonnis ernaast. -/
@[artikel "3:28" 1, artikel "3:28" 2, artikel "3:29" 1, artikel "3:29" 4]
def Waardeloosheid.doorhalen (w : Waardeloosheid) (hypotheekOfBeslag : Bool) : Bool := hypotheekOfBeslag && match w with
  | .verklaringen => true
  | .vonnis g => g

/-- Een waardeloze erfdienstbaarheid wordt nooit doorgehaald. -/
theorem art3_28_erfdienstbaarheid (w : Waardeloosheid) : w.doorhalen false = false := rfl

/-- Door welk artikel iemand zijn recht verliest. -/
@[artikel "3:30"]
inductive Verliesgrond where
  | art24 | art25 | art26 | art27
  deriving DecidableEq, Repr

/-- Art. 3:30: de Staat is aansprakelijk voor wie buiten eigen risico zijn recht verliest door art. 3:24, 3:25 of 3:27; daarnaast blijft de Dienst voor het kadaster aansprakelijk. -/
@[artikel "3:30"]
def Verliesgrond.staatAansprakelijk (g : Verliesgrond) (komtVoorEigenRekening : Bool) : Bool := g != .art26 && !komtVoorEigenRekening

vereist Kadasterwet art "117" lid 1 voor Verliesgrond.staatAansprakelijk omdat "art. 3:30: de aansprakelijkheid van de Dienst voor het kadaster"

/-- Art. 3:31: schrijft de wet voor een registergoed een notariële akte voor, dan moet de notaris een Nederlandse zijn. -/
@[artikel "3:31"]
def art3_31_akteVoldoet (g : Goed) (notarieel nederlandseNotaris : Bool) : Bool := notarieel && (!g.registergoed || nederlandseNotaris)

end Wetgeving.BurgerlijkWetboek
