import Bronnen.Ministeries.H01.Geschiedenis
import Wetgeving.Rijk.BesluitServicekosten.Bijlage
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurAfwijken
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: woonruimte, algemeen (art. 7:232–7:245)

Bron: BWBR0005290, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0005290/2027-01-01>

`Verhuurobject.woonruimte` en `Woning.zelfstandig` (art. 7:233 en 7:234) staan in `Verhuurobject.lean`, kleine herstellingen en onderverhuur (art. 7:217, 7:240 en 7:244) in `HuurHuurder.lean`, en aangewezen gebreken (art. 7:241) in `HuurGebreken.lean`. Bedragen in centen.

Afdeling 5 geldt niet voor gebruik dat naar zijn aard kort is (art. 7:232 lid 2). `Woonhuur` weet dat; een regel die alleen een `Verhuurobject` krijgt, gaat ervan uit dat de afdeling geldt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Termijnen in maanden -/

/-- De laatste dag van een termijn uit titel 4 die begint op de dag ná dag `d` ("binnen … na"). Zoals `huurtermijnEinde`, maar een termijn in maanden telt als `termijnEindeMaanden`: na 28 februari lopen drie maanden tot en met 31 mei. -/
@[artikel "7:253" 2, artikel "7:267" 1]
def huurtermijnNa (d : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) : Dag := match duur with
  | .maanden n => let einde := termijnEindeMaanden d n
    if AlgemeneTermijnenwet.art4_uitgesloten duur .overig then einde else AlgemeneTermijnenwet.art1_2_einddag AlgemeneTermijnenwet.teltMee (einde - d) (d + 1) einde
  | _ => huurtermijnEinde d duur

/-- De eerste dag nadat `maanden` maanden om zijn die op dag `d` zelf beginnen, zoals bij de ingang van een huur. Zo'n termijn is dezelfde als een termijn na de dag ervoor (vergelijk `Verjaringstermijn.laatsteDag`). -/
@[artikel "7:232" 3, artikel "7:301" 2]
def naMaandenVanaf (d : Dag) (maanden : Nat) : Dag := termijnEindeMaanden (d - 1) maanden + 1

/-- **Wie op 29 februari 2024 begint te huren, heeft op 28 februari 2026 twee jaar vol, en het derde jaar begint op 1 maart.** Op andere dagen begint het op dezelfde datum. Drie maanden ná 28 februari 2027 eindigen op 31 mei. Valt de laatste dag in een weekend, dan schuift hij op,
behalve bij meer dan drie maanden. -/
theorem huurtermijnen_korteMaand (d : Dag) (n : Nat) : naMaandenVanaf (Datum.nr ⟨2024, 2, 29⟩) 24 = Datum.nr ⟨2026, 3, 1⟩ ∧ naMaandenVanaf (Datum.nr ⟨2026, 1, 1⟩) 24 = Datum.nr ⟨2028, 1, 1⟩ ∧ naMaandenVanaf (Datum.nr ⟨2026, 3, 1⟩) 24 = Datum.nr ⟨2028, 3, 1⟩ ∧
    huurtermijnNa (Datum.nr ⟨2027, 2, 28⟩) (.maanden 3) = Datum.nr ⟨2027, 5, 31⟩ ∧ huurtermijnNa (Datum.nr ⟨2026, 2, 28⟩) (.maanden 3) = Datum.nr ⟨2026, 6, 1⟩ ∧ huurtermijnNa (Datum.nr ⟨2027, 2, 28⟩) (.maanden 4) = Datum.nr ⟨2027, 6, 30⟩ ∧
    huurtermijnNa (Datum.nr ⟨2025, 8, 28⟩) (.maanden 6) = Datum.nr ⟨2026, 2, 28⟩ ∧ huurtermijnNa d (.weken n) = huurtermijnEinde d (.weken n) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-! ## Woonwagen, standplaats en ligplaats (art. 7:235–7:236a) -/

/-- Hoe het met de bouwregels voor een woonwagen staat (art. 7:235). -/
@[artikel "7:235"]
inductive Bouwmelding where
  | geen
  /-- De omgevingsvergunning voor de bouwactiviteit is verleend (art. 5.1 lid 2 onder a Omgevingswet). -/
  | vergunning
  /-- Het in gebruik nemen is gemeld. `verplicht`: zonder melding is het op grond van art. 4.3 lid 1 onder a Omgevingswet verboden. -/
  | melding (verplicht : Bool)
  deriving DecidableEq, Repr

@[artikel "7:235"]
def Bouwmelding.voldoet : Bouwmelding → Bool
  | .geen => false
  | .vergunning => true
  | .melding verplicht => verplicht

/-- Een plek om te wonen die geen gewoon huis is. -/
@[artikel "7:235", artikel "7:236", artikel "7:236a"]
inductive Woonplek where
  /-- Art. 7:235: een voor bewoning bestemd gebouw. -/
  | wagen (opStandplaats verplaatsbaar : Bool) (bouw : Bouwmelding)
  /-- Art. 7:236: een kavel. `aansluitbaar`: er zijn voorzieningen die op het leidingnet kunnen worden aangesloten. -/
  | kavel (voorWoonwagen aansluitbaar : Bool)
  /-- Art. 7:236a: een plaats in het water. -/
  | water (omAfTeMeren objectVoorBewoning : Bool)
  /-- De woonboot zelf. -/
  | woonboot
  deriving DecidableEq, Repr

/-- Art. 7:235, 7:236 en 7:236a: wat er in de zin van de huurtitel wordt verhuurd; `none`: geen van de drie. Dan kan het nog een gebouwde onroerende zaak zijn (art. 7:233, `Verhuurobject.zaak`). -/
@[artikel "7:235", artikel "7:236", artikel "7:236a"]
def Woonplek.object : Woonplek → Option Verhuurobject
  | .wagen op verplaatsbaar bouw => if op && verplaatsbaar && bouw.voldoet then some .woonwagen else none
  | .kavel voorWagen aansluitbaar => if voorWagen && aansluitbaar then some .standplaats else none
  | .water afmeren bewoning => if afmeren && bewoning then some .ligplaats else none
  | .woonboot => none

vereist Omgevingswet art "5.1" lid 2 voor Bouwmelding.voldoet omdat "de vergunning voor de bouwactiviteit maakt van een wagen een woonwagen"
vereist Omgevingswet art "4.3" lid 1 voor Bouwmelding.voldoet omdat "de rijksregels verbieden het in gebruik nemen zonder melding"

/-- **Een illegaal geplaatste woonwagen is voor de huurtitel geen woonwagen.** Een melding telt alleen als zij verplicht was; wie voor niets meldt, valt erbuiten. Of de huurder dan geen bescherming heeft, is niet gezegd: staat de wagen vast als een gebouw, dan kan hij gewoon als woning woonruimte zijn (art. 7:233). -/
theorem art7_235_illegaal (w : Woning) : (Omgevingswet.art5_1_vergunningplicht .bouw true = true ∧ Bouwmelding.geen.voldoet = false) ∧ (Woonplek.wagen true true .geen).object = none ∧ (Woonplek.wagen true true .vergunning).object = some .woonwagen ∧
    (Woonplek.wagen true true (.melding true)).object = some .woonwagen ∧ (Woonplek.wagen true true (.melding false)).object = none ∧ (Woonplek.wagen false true .vergunning).object = none ∧ (Woonplek.wagen true false .vergunning).object = none ∧
    (Verhuurobject.zaak voorbeeldWoning (.wonen w) false).woonruimte = true :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie een ligplaats huurt, is beschermd; wie een woonboot huurt, niet.** Een drijvende boot is niet onroerend en dus geen woonruimte. Een kavel zonder aansluitingen is geen standplaats. -/
theorem art7_236a_woonboot (w : Woning) : (Woonplek.water true true).object = some .ligplaats ∧ Verhuurobject.ligplaats.woonruimte = true ∧ Woonplek.woonboot.object = none ∧ (Verhuurobject.zaak { gebouwOfWerk := true } (.wonen w) false).woonruimte = false ∧
    (Woonplek.kavel true false).object = none ∧ (Woonplek.kavel true true).object = some .standplaats ∧ (Woonplek.water true false).object = none ∧ (Woonplek.kavel false true).object = none ∧ (Woonplek.water false true).object = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een kamer in een huis, en een heel huis. -/
def voorbeeldKamer : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨false, true⟩) false
def voorbeeldHuis : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false

/-- Art. 7:233, slot: is dit bijbehorende object, zoals een schuur of tuin, ook woonruimte? Als het een onroerende aanhorigheid van woonruimte is. `hoortErbij`: het is een aanhorigheid. -/
@[artikel "7:233"]
def Verhuurobject.aanhorigheidWoonruimte (hoofdzaak : Verhuurobject) (o : Object) (hoortErbij : Bool) : Bool := hoofdzaak.woonruimte && hoortErbij && art3_3_onroerend o

/-- **Wie een huis met garage en tuin huurt, heeft ook voor de garage en de tuin de regels van woonruimte.** Een losse kast hoort daar niet bij, en de garage bij een kantoor ook niet. -/
theorem art7_233_garage : voorbeeldHuis.aanhorigheidWoonruimte voorbeeldWoning true = true ∧ voorbeeldHuis.aanhorigheidWoonruimte voorbeeldPerceel true = true ∧ voorbeeldHuis.aanhorigheidWoonruimte voorbeeldWoning false = false ∧ voorbeeldHuis.aanhorigheidWoonruimte {} true = false ∧
    voorbeeldKantoor.aanhorigheidWoonruimte voorbeeldWoning true = false ∧ Verhuurobject.ligplaats.aanhorigheidWoonruimte voorbeeldPerceel true = true := by decide

/-! ## Wanneer de afdeling geldt (art. 7:232) -/

/-- De bepalingen die bij een hospita de eerste negen maanden niet gelden (art. 7:232 lid 3), naast de rest. -/
@[artikel "7:232" 3]
inductive Woonhuurbepaling where
  /-- Art. 7:206 lid 3. -/
  | zelfHerstellen
  /-- Art. 7:270. -/
  | woningruil
  /-- Art. 7:271 lid 5: gronden in de opzegging. -/
  | opzeggingsgronden
  /-- Art. 7:272–7:277: de huur loopt door tot de rechter beslist, en alleen op de gronden van de wet. -/
  | beslissingRechter
  /-- Art. 7:281: ontbinding voor een andere functie in het omgevingsplan. -/
  | andereFunctie
  /-- Alles wat lid 3 niet noemt, zoals de opzegtermijn (art. 7:271 lid 6). -/
  | overig
  deriving DecidableEq, Repr

/-- Een huur die onder afdeling 5 kan vallen (art. 7:232). -/
@[artikel "7:232" 1, artikel "7:232" 2, artikel "7:232" 3]
structure Woonhuur where
  object : Verhuurobject
  ingegaan : Dag
  /-- Lid 2: naar zijn aard slechts van korte duur, zoals een vakantiehuis. -/
  naarAardKort : Bool := false
  /-- Lid 3: deel van een woning waarin de verhuurder zijn hoofdverblijf heeft. -/
  bijVerhuurderInHuis : Bool := false
  /-- Lid 3: deze huurder huurde in die woning al eerder. -/
  eerderGehuurd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:232 lid 1 en 2: geldt afdeling 5? -/
@[artikel "7:232" 1, artikel "7:232" 2]
def Woonhuur.afdeling5 (h : Woonhuur) : Bool := h.object.woonruimte && !h.naarAardKort

/-- Art. 7:232 lid 3: loopt op dag `d` de proeftijd van een hospita nog? Ook dit lid hoort bij afdeling 5 en geldt dus niet bij gebruik van korte duur. De dag van ingang telt zelf mee (`naMaandenVanaf`).
Leeskeuze: "gedurende negen maanden na het ingaan" is de tijd vanaf de dag van ingang, terwijl art. 7:249 ("tot uiterlijk zes maanden na het tijdstip waarop … is ingegaan") pas de dag erna begint te tellen. Andere lezing: ook hier begint de termijn de dag erna, en duurt zij een dag langer.
Vóór de ingang loopt zij naar de letter nog niet. Andere lezing, naar de strekking: wie de kamer nog niet heeft betrokken, heeft ook nog geen bescherming. -/
@[artikel "7:232" 3]
def Woonhuur.hospitaproeftijd (h : Woonhuur) (d : Dag) : Bool :=
  h.afdeling5 && !h.object.zelfstandigeWoning && h.bijVerhuurderInHuis && !h.eerderGehuurd && decide (h.ingegaan ≤ d) && decide (d < naMaandenVanaf h.ingegaan 9)

/-- Art. 7:232: geldt deze bepaling op dag `d`? Art. 7:206 lid 3 staat in afdeling 2 en geldt voor elke huur, dus ook voor een kantoor of vakantiehuis; alleen de proeftijd van een hospita zet het opzij. -/
@[artikel "7:232" 1, artikel "7:232" 2, artikel "7:232" 3]
def Woonhuur.geldt (h : Woonhuur) (b : Woonhuurbepaling) (d : Dag) : Bool := (b == .zelfHerstellen || h.afdeling5) && (b == .overig || !h.hospitaproeftijd d)

/-- **De eerste negen maanden kan een hospita van een vervelende huurder af zonder reden**, met de gewone opzegtermijn. Daarna, of als de huurder er al eerder huurde, niet meer. Een hele woning en een kamer in een ander huis kennen geen proeftijd; een vakantiehuis valt
helemaal buiten de afdeling. -/
theorem art7_232_hospita : let h : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true }; let d := Datum.nr ⟨2026, 10, 14⟩
    h.geldt .opzeggingsgronden d = false ∧ h.geldt .overig d = true ∧ h.geldt .opzeggingsgronden (d + 1) = true ∧ Woonhuur.geldt { h with eerderGehuurd := true } .opzeggingsgronden d = true ∧
    Woonhuur.geldt { h with bijVerhuurderInHuis := false } .opzeggingsgronden d = true ∧ Woonhuur.geldt { h with object := voorbeeldHuis } .opzeggingsgronden d = true ∧ Woonhuur.geldt { h with naarAardKort := true } .overig (d + 1) = false ∧
    Woonhuur.geldt { h with object := voorbeeldKantoor } .overig d = false := by decide +kernel

/-- **Bij een lek in een vakantiehuis of kantoor mag de huurder zelf de loodgieter bellen als de verhuurder in verzuim is** (art. 7:206 lid 3): dat recht hangt niet van afdeling 5 af. Alleen wie bij een hospita in huis woont, heeft het de eerste negen maanden niet. -/
theorem art7_232_zelfHerstellen (d : Dag) (k b e : Bool) (i : Dag) : ({ object := voorbeeldHuis, ingegaan := i, naarAardKort := true, bijVerhuurderInHuis := b, eerderGehuurd := e } : Woonhuur).geldt .zelfHerstellen d = true ∧
    ({ object := voorbeeldKamer, ingegaan := i, naarAardKort := true, bijVerhuurderInHuis := b, eerderGehuurd := e } : Woonhuur).geldt .zelfHerstellen d = true ∧ ({ object := voorbeeldKantoor, ingegaan := i, naarAardKort := k, bijVerhuurderInHuis := b, eerderGehuurd := e } : Woonhuur).geldt .zelfHerstellen d = true ∧
    ({ object := voorbeeldHuis, ingegaan := i, naarAardKort := true } : Woonhuur).geldt .woningruil d = false ∧
    (let kamer : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true }
     kamer.geldt .zelfHerstellen (Datum.nr ⟨2026, 10, 14⟩) = false ∧ kamer.geldt .zelfHerstellen (Datum.nr ⟨2026, 10, 15⟩) = true) := by
  have h : voorbeeldKantoor.woonruimte = false := by decide
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel⟩ <;> simp [Woonhuur.geldt, Woonhuur.hospitaproeftijd, Woonhuur.afdeling5, h]

/-- **Wie op 31 mei bij een hospita introk, is pas op 1 maart de proeftijd uit**: de negende maand loopt tot en met 28 februari (art. 7:232 lid 3). Ingetrokken op 15 mei: vanaf 15 februari. -/
theorem art7_232_lid3_eindeMei : let h (dag : Nat) : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 5, dag⟩, bijVerhuurderInHuis := true }; let feb (dag : Nat) := Datum.nr ⟨2027, 2, dag⟩
    (h 31).hospitaproeftijd (feb 28) = true ∧ (h 30).hospitaproeftijd (feb 28) = true ∧ (h 29).hospitaproeftijd (feb 28) = true ∧ (h 28).hospitaproeftijd (feb 28) = false ∧ (h 31).hospitaproeftijd (feb 28 + 1) = false ∧
    (h 15).hospitaproeftijd (feb 14) = true ∧ (h 15).hospitaproeftijd (feb 15) = false := by decide +kernel

/-- **De proeftijd bij een hospita begint op de dag dat de huur ingaat, niet al bij het tekenen** (art. 7:232 lid 3, naar de letter). Ingang 15 januari 2026: zegt zij op 10 januari al op, dan gelden de gewone gronden. -/
theorem art7_232_lid3_voorIngang : let i := Datum.nr ⟨2026, 1, 15⟩; let h : Woonhuur := { object := voorbeeldKamer, ingegaan := i, bijVerhuurderInHuis := true }
    h.hospitaproeftijd (i - 5) = false ∧ h.hospitaproeftijd (i - 1) = false ∧ h.hospitaproeftijd i = true ∧ h.geldt .opzeggingsgronden (i - 5) = true ∧ h.geldt .opzeggingsgronden i = false := by decide +kernel

/-- Art. 7:206 lid 3 met 7:232 lid 3: het beding "de huurder herstelt nooit zelf", bekeken op dag `d`. -/
@[artikel "7:206" 3, artikel "7:232" 3]
def Woonhuur.zelfHerstellenBeding (h : Woonhuur) (d : Dag) : Huurafwijking := { bepaling := .zelfHerstellen, object := h.object, naarAardKort := h.naarAardKort, hospitaproeftijd := h.hospitaproeftijd d }

/-- **"U belt nooit zelf de loodgieter" houdt alleen stand zolang art. 7:206 lid 3 niet geldt**, dus alleen de eerste negen maanden bij een hospita. Daarna kan dezelfde huurder het beding vernietigen. -/
theorem art7_232_hospitabeding (h : Woonhuur) (d : Dag) : (h.zelfHerstellenBeding d).nadelig = if h.geldt .zelfHerstellen d then .vernietigbaar else .geldig := by
  cases hp : h.hospitaproeftijd d <;> simp [Woonhuur.zelfHerstellenBeding, Huurafwijking.nadelig, Huurafwijking.dwang, Woonhuur.geldt, hp] <;> decide

/-- Art. 7:244 met 7:232 lid 2 en 7:221: mag de huurder het gehuurde aan een ander in gebruik geven? Waar afdeling 5 geldt alleen volgens art. 7:244, en anders, ook bij een vakantiehuis, altijd, tenzij hij redelijke bezwaren van de verhuurder moest verwachten. -/
@[artikel "7:244", artikel "7:232" 2]
def Woonhuur.magInGebruikGeven (h : Woonhuur) (deel hoofdverblijf redelijkeBezwarenVerwacht : Bool) : Bool :=
  if h.afdeling5 then (Ingebruikgeving.mk h.object deel hoofdverblijf redelijkeBezwarenVerwacht).bevoegd else !redelijkeBezwarenVerwacht

/-- **Het vakantiehuis dat je huurt, mag je een week aan een vriend geven, je eigen huurwoning niet.** Buiten woonruimte is het gewoon art. 7:221. -/
theorem art7_244_vakantiehuis (d : Dag) (v b : Bool) : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := d }
    Woonhuur.magInGebruikGeven { h with naarAardKort := true } false v false = true ∧ Woonhuur.magInGebruikGeven { h with naarAardKort := true } false v true = false ∧ h.magInGebruikGeven false v b = false ∧ h.magInGebruikGeven true true b = true ∧
    Woonhuur.magInGebruikGeven { h with object := voorbeeldKantoor } false v b = (Ingebruikgeving.mk voorbeeldKantoor false v b).bevoegd := by
  cases v <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Prijs, huurprijs en servicekosten (art. 7:237 en 7:246) -/

/-- Waarvoor de huurder betaalt (art. 7:237). -/
@[artikel "7:237" 1, artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
inductive Huurpost where
  /-- Het enkele gebruik van de woonruimte. -/
  | gebruik
  /-- Elektriciteit, gas of water voor het woongedeelte; `eigenMeter`: op basis van een individuele meter in dat gedeelte. Dat verschil telt alleen nog bij een huurcontract van vóór 2027. -/
  | nutsvoorziening (eigenMeter : Bool)
  /-- Een andere zaak of dienst in verband met de bewoning, zoals meubels of warmte uit een blokketel, met de groep van het Besluit servicekosten. -/
  | dienst (post : BesluitServicekosten.Servicepost)
  /-- Een vergoeding voor een gegarandeerde energieprestatie, door energie besparen én opwekken. -/
  | energieprestatie (schriftelijk : Bool)
  deriving DecidableEq, Repr

/-- De soorten bedragen waarvoor afdeling 5 eigen regels heeft. `nutsvoorzieningen`, energie met een eigen meter, is sinds 2027 geen eigen soort meer; zij komt alleen voor bij oudere huurcontracten (`Servicekosten2026.lean`). -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
inductive Huurkosten where
  | huurprijs | nutsvoorzieningen | servicekosten | energieprestatievergoeding
  deriving DecidableEq, Repr

/-- Art. 7:237 lid 2–4: wat een post is bij een huurcontract vanaf 2027. Servicekosten zijn alleen "de bij algemene maatregel van bestuur aangewezen zaken en diensten"; energie hoort daarbij, met of zonder eigen meter. `none`: een zaak of dienst die niet is aangewezen, of een
energieprestatievergoeding die niet schriftelijk is afgesproken: wel een deel van de prijs, maar geen van de vier soorten. Voor oudere contracten geldt `Huurpost.soort2026`. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
def Huurpost.soort : Huurpost → Option Huurkosten
  | .gebruik => some .huurprijs
  | .nutsvoorziening _ => if BesluitServicekosten.Servicepost.elektriciteitGasWater.aangewezen then some .servicekosten else none
  | .dienst post => if post.aangewezen then some .servicekosten else none
  | .energieprestatie schriftelijk => if schriftelijk then some .energieprestatievergoeding else none

/-- Wat de huurder per maand betaalt. -/
abbrev Huurrekening := List (Huurpost × Nat)

/-- Art. 7:237 lid 1: de prijs, het geheel van de verplichtingen. -/
@[artikel "7:237" 1]
def Huurrekening.prijs (r : Huurrekening) : Nat := (r.map (·.2)).sum

/-- Het deel van één soort. `indeling`: de regel die zegt wat een post is; zonder opgave die voor contracten vanaf 2027. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
def Huurrekening.deel (r : Huurrekening) (s : Huurkosten) (indeling : Huurpost → Option Huurkosten := Huurpost.soort) : Nat := ((r.filter (fun p => indeling p.1 == some s)).map (·.2)).sum

/-- **De "huur" van € 900 op je bankafschrift is meestal niet de huurprijs.** Hier is € 650 huurprijs; alleen daarop zien de huurverhoging en de waarborgsom. Stroom, gas, water en warmte zijn servicekosten, met of zonder eigen meter. -/
theorem art7_237_afschrift : let r : Huurrekening := [(.gebruik, 65000), (.nutsvoorziening true, 12000), (.nutsvoorziening false, 3000), (.dienst .warmteEnKoude, 10000)]
    r.prijs = 90000 ∧ r.deel .huurprijs = 65000 ∧ r.deel .nutsvoorzieningen = 0 ∧ r.deel .servicekosten = 25000 ∧ r.deel .energieprestatievergoeding = 0 := by decide

/-- **Niets op de rekening valt tussen de soorten weg**, behalve wat geen soort heeft: een dienst die niet op de lijst van het besluit staat en een energieprestatievergoeding zonder schriftelijke afspraak. Dit geldt voor elke indeling, dus ook voor die van vóór 2027. -/
theorem art7_237_geheel (indeling : Huurpost → Option Huurkosten) (r : Huurrekening) (h : r.all (indeling ·.1 |>.isSome) = true) :
    r.prijs = r.deel .huurprijs indeling + r.deel .nutsvoorzieningen indeling + r.deel .servicekosten indeling + r.deel .energieprestatievergoeding indeling := by
  have stap (p : Huurpost) (n : Nat) (xs : Huurrekening) (s : Huurkosten) : Huurrekening.deel ((p, n) :: xs) s indeling = (if indeling p == some s then n else 0) + Huurrekening.deel xs s indeling := by
    simp only [Huurrekening.deel, List.filter_cons]; split <;> simp
  induction r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    have hp : Huurrekening.prijs ((p, n) :: xs) = n + Huurrekening.prijs xs := by simp [Huurrekening.prijs]
    rw [hp, stap, stap, stap, stap, ih]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    cases k <;> simp [hk] <;> omega

/-- **Rekent de verhuurder een dienst die niet op de lijst staat, dan is dat geen servicekosten en ook geen huurprijs** (art. 7:237 lid 3). De huurder betaalt haar wel als deel van de prijs, zonder dat de regels over servicekosten of de huurprijs haar begrenzen. -/
theorem art7_237_nietAangewezen (n k : Nat) (post : BesluitServicekosten.Servicepost) : let r : Huurrekening := [(.gebruik, k), (.dienst post, n)]
    r.deel .huurprijs = k ∧ r.deel .servicekosten = (if post = .andere then 0 else n) ∧ r.prijs = k + n := by
  cases post <;> simp [Huurrekening.deel, Huurrekening.prijs, Huurpost.soort, BesluitServicekosten.Servicepost.aangewezen]

/-! ## Onze Minister (art. 7:239) -/

/-- Art. 7:239: "Onze Minister" is de Minister van Binnenlandse Zaken en Koninkrijksrelaties. -/
@[artikel "7:239"]
def art7_239_onzeMinister : Ministeries.Ministerie := .binnenlandseZakenKoninkrijksrelaties

/-- **De minister uit de wet gaat weer over het wonen.** Van 2024 tot 2026 was er een apart ministerie voor volkshuisvesting en klopte art. 7:239 niet met de taakverdeling. -/
theorem art7_239_wonen : (Bronnen.Ministeries.standOp ⟨2026, 12, 30⟩).drager .volkshuisvestingEnRuimte2024 = some (.bij art7_239_onzeMinister) ∧ (Bronnen.Ministeries.standOp ⟨2025, 6, 1⟩).drager .volkshuisvestingEnRuimte2024 ≠ some (.bij art7_239_onzeMinister) := by decide +kernel

/-! ## Isolatie en een nieuwe ketel (art. 7:243) -/

/-- Een verbetering die de huurder wil (art. 7:243 lid 2). -/
@[artikel "7:243" 2]
inductive Woningverbetering where
  /-- a: isolatie van gevel, dak, ramen en andere uitwendige scheidingen. -/
  | isolatieSchil
  /-- b: isolatie van de vloer boven de kruipruimte. -/
  | isolatieKruipruimte
  /-- c: een verwarmingsketel met dit opwekkingsrendement in procenten, voor een ketel van zoveel jaar oud. -/
  | ketel (rendement leeftijdOude : Nat)
  /-- Bijvoorbeeld zonnepanelen of een warmtepomp. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:243 lid 2: is dit een voorziening waar de huurder om kan vragen? -/
@[artikel "7:243" 2]
def Woningverbetering.voorziening : Woningverbetering → Bool
  | .isolatieSchil | .isolatieKruipruimte => true
  | .ketel rendement leeftijd => decide (80 ≤ rendement) && decide (10 ≤ leeftijd)
  | .anders => false

/-- Art. 7:243 lid 1: kan de rechter de verhuurder verplichten de verbetering op eigen kosten aan te brengen? Alleen in een gebouw dat haar "behoeft" (`nodig`, een open norm: bij een gevel die al goed is geïsoleerd niet), en als de huurder een redelijke huurverhoging wil betalen. -/
@[artikel "7:243" 1]
def art7_243_verplichten (v : Verhuurobject) (w : Woningverbetering) (nodig bereidTotVerhoging : Bool) : Bool := v.woonruimte && (match v with | .zaak .. => true | _ => false) && w.voorziening && nodig && bereidTotVerhoging

/-- Art. 7:243 lid 1, slot: hiervan kan niet ten nadele van de huurder worden afgeweken. -/
@[artikel "7:243" 1]
def art7_243_dwang : Huurdwang := .halfdwingend

/-- **De huurder kan dubbel glas afdwingen, maar geen zonnepanelen of warmtepomp**, en een nieuwe ketel pas als de oude tien jaar is. Is het glas al dubbel, dan valt er niets af te dwingen, en bij een woonwagen nooit. Tekent hij dat hij van dit recht afziet, dan kan hij dat vernietigen. -/
theorem art7_243_dubbelGlas (w : Woningverbetering) : art7_243_verplichten voorbeeldHuis .isolatieSchil true true = true ∧ art7_243_verplichten voorbeeldHuis .isolatieKruipruimte true true = true ∧ art7_243_verplichten voorbeeldHuis .isolatieSchil true false = false ∧ art7_243_verplichten voorbeeldHuis .anders true true = false ∧
    art7_243_verplichten voorbeeldHuis (.ketel 80 10) true true = true ∧ art7_243_verplichten voorbeeldHuis (.ketel 95 9) true true = false ∧ art7_243_verplichten voorbeeldHuis (.ketel 79 20) true true = false ∧ art7_243_verplichten .woonwagen w true true = false ∧
    art7_243_verplichten voorbeeldHuis .isolatieSchil false true = false ∧ art7_243_dwang.beding true = .vernietigbaar := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
