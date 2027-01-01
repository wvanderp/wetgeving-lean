import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurOvergang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Kredietbescherming

/-!
# Burgerlijk Wetboek Boek 7, titel 2B, afdeling 1: goederenkrediet, koop op afbetaling en huurkoop (art. 7:84–7:100)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Deze afdeling geldt ook tussen bedrijven. Is de kredietnemer een consument, dan geldt titel 2A ernaast en gaat die bij strijd voor (art. 7:85). Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Wat goederenkrediet is (art. 7:84) -/

/-- In welke vorm iemand iets op krediet krijgt (art. 7:84 lid 2 en 3). -/
@[artikel "7:84" 2, artikel "7:84" 3]
inductive Goederenkredietvorm where
  /-- Koop met betaling in termijnen. -/ | koop (eigendomsvoorbehoud : Bool)
  /-- Huur; `strekkingVanKrediet`: zij heeft dezelfde strekking als goederenkrediet, zoals lease waarna de zaak van de huurder wordt. -/ | huur (strekkingVanKrediet : Bool)
  /-- Een lening die met de koop een commerciële eenheid vormt (art. 7:57 lid 5). -/ | samenstel (financiering : Aankoopfinanciering)
  /-- Een andere overeenkomst, naar haar strekking. -/ | anders (strekkingVanKrediet : Bool)
  deriving DecidableEq, Repr

/-- Een overeenkomst waarbij iemand een zaak op krediet krijgt. -/
@[artikel "7:84" 1, artikel "7:84" 3]
structure Goederenkrediet where
  kredietgever : Partij := ⟨false, true⟩
  nemer : Partij := ⟨true, false⟩
  vorm : Goederenkredietvorm := .koop true
  goed : Goed
  /-- De dag waarop de zaak is afgeleverd of het genot begon. -/
  begin' : Dag
  /-- De dag van de laatste termijn. -/
  laatsteTermijn : Dag
  contantePrijs : Nat
  contantBetaald : Nat := 0
  /-- Lid 3 onder d: doorlopend, met deze kredietlimiet. -/
  limiet : Option Nat := none
  /-- Lid 3 onder a: de koopprijs wordt "in termijnen" betaald, en niet in één keer achteraf. -/
  inTermijnen : Bool := true
  /-- Art. 7:86 lid 3: bij een andere vorm dan koop, zoals een samenstel, houdt de verkoper of kredietgever de eigendom van de zaak voor. Bij koop staat dat in de vorm zelf. -/
  eigendomVoorbehouden : Bool := false
  /-- Art. 7:58 lid 2: waarom titel 2A niet geldt, zoals krediet zonder rente en kosten (onder e). Voor huur volgt onder c al uit de vorm. -/
  uitzonderingen2A : List Kredietuitzondering := []
  deriving DecidableEq, Repr

namespace Goederenkrediet

/-- Art. 7:84 lid 1 en 3 onder a: loopt de betaling langer dan drie maanden na het begin? -/
@[artikel "7:84" 1, artikel "7:84" 3]
def langerDanDrieMaanden (k : Goederenkrediet) : Bool := decide (maandenLater k.begin' 3 < k.laatsteTermijn)

/-- Art. 7:84 lid 1 en 2: is het goederenkrediet? De naam die partijen eraan geven, telt niet. -/
@[artikel "7:84" 1, artikel "7:84" 2]
def isGoederenkrediet (k : Goederenkrediet) : Bool := k.goed.gewoneRoerendeZaak && k.langerDanDrieMaanden && match k.vorm with
  | .koop _ => true
  | .huur strekking | .anders strekking => strekking
  | .samenstel f => f.commercieleEenheid

/-- Art. 7:84 lid 3 onder a: koop op afbetaling: de prijs wordt betaald in termijnen, waarvan ten minste een later dan drie maanden na de aflevering verschijnt. Wie de hele prijs na een half jaar ineens betaalt, heeft wel goederenkrediet (lid 1) maar geen koop op afbetaling. -/
@[artikel "7:84" 3]
def koopOpAfbetaling (k : Goederenkrediet) : Bool := k.isGoederenkrediet && k.inTermijnen && match k.vorm with
  | .koop _ => true
  | _ => false

/-- Art. 7:84 lid 3 onder b: huurkoop: koop op afbetaling met eigendomsvoorbehoud. -/
@[artikel "7:84" 3]
def huurkoop (k : Goederenkrediet) : Bool := k.koopOpAfbetaling && k.vorm == .koop true

/-- Art. 7:86 lid 3: is er "een eigendomsvoorbehoud met betrekking tot de zaak", in welke vorm ook? -/
@[artikel "7:86" 3]
def metVoorbehoud (k : Goederenkrediet) : Bool := match k.vorm with
  | .koop voorbehoud => voorbehoud
  | _ => k.eigendomVoorbehouden

/-- Art. 7:84 lid 3 onder e: de kredietsom, dezelfde als die van art. 7:74 onder e. -/
@[artikel "7:84" 3]
def kredietsom (k : Goederenkrediet) : Nat := ({ soort := .goederen k.goed, kredietlimiet := k.limiet, geldsomOfPrijs := k.contantePrijs, contantBetaald := k.contantBetaald } : Kredietbedragen).kredietsom

/-- Art. 7:97: is het tussen een bedrijf en een consument gesloten? Dan is de afdeling dwingend in zijn voordeel. -/
@[artikel "7:97"]
def metConsument (k : Goederenkrediet) : Bool := k.isGoederenkrediet && k.kredietgever.inBeroepOfBedrijf && k.nemer.consument

end Goederenkrediet

/-- Een fiets van € 1.200, op 2 maart 2026 geleverd en in een jaar te betalen, voor de stellingen hieronder. -/
def voorbeeldAfbetaling : Goederenkrediet := { goed := voorbeeldFiets, begin' := Datum.nr ⟨2026, 3, 2⟩, laatsteTermijn := Datum.nr ⟨2027, 3, 2⟩, contantePrijs := 120000, contantBetaald := 20000 }

/-- **Hoe je het ook noemt: wie een zaak meekrijgt en haar langer dan drie maanden afbetaalt, heeft goederenkrediet.** Een laatste termijn op 2 juni valt erbuiten, op 3 juni erbinnen. Gewone huur is het niet, en een huis of een schip kan het niet zijn. -/
theorem art7_84_drieMaanden : let k := voorbeeldAfbetaling
    k.isGoederenkrediet = true ∧ k.huurkoop = true ∧ k.kredietsom = 100000 ∧ { k with vorm := .koop false }.koopOpAfbetaling = true ∧ { k with vorm := .koop false }.huurkoop = false ∧ { k with laatsteTermijn := Datum.nr ⟨2026, 6, 2⟩ }.isGoederenkrediet = false ∧ { k with laatsteTermijn := Datum.nr ⟨2026, 6, 3⟩ }.isGoederenkrediet = true ∧
    { k with vorm := .huur false }.isGoederenkrediet = false ∧ { k with vorm := .huur true }.isGoederenkrediet = true ∧ { k with vorm := .huur true }.koopOpAfbetaling = false ∧ { k with vorm := .samenstel { viaLeverancier := true } }.isGoederenkrediet = true ∧ { k with vorm := .samenstel {} }.isGoederenkrediet = false ∧
    { k with vorm := .anders true }.isGoederenkrediet = true ∧ { k with goed := voorbeeldGrond }.isGoederenkrediet = false ∧ { k with goed := .zaak {} true }.isGoederenkrediet = false ∧ { k with limiet := some 300000 }.kredietsom = 300000 := by decide +kernel

/-- **"Nu kopen, over een half jaar alles ineens betalen" is goederenkrediet maar geen koop op afbetaling of huurkoop**, ook niet als de winkel de eigendom voorbehoudt: daarvoor zijn termijnen nodig. -/
theorem art7_84_ineens : let k := { voorbeeldAfbetaling with laatsteTermijn := Datum.nr ⟨2026, 9, 2⟩, inTermijnen := false }
    k.isGoederenkrediet = true ∧ k.koopOpAfbetaling = false ∧ k.huurkoop = false ∧ { k with inTermijnen := true }.koopOpAfbetaling = true ∧ { k with inTermijnen := true }.huurkoop = true := by decide +kernel

/-- Art. 7:58 lid 2 onder c en 7:84: private lease met de strekking van goederenkrediet blijft onder titel 2A, ook zonder koopplicht. De andere uitzonderingen van lid 2 staan in `uitzonderingen2A`. -/
@[artikel "7:58" 2]
def Goederenkrediet.alsKrediet (k : Goederenkrediet) (aankoopplicht : Bool) : Krediet :=
  { kredietgever := k.kredietgever, nemer := k.nemer, gesloten := k.begin', terugUiterlijk := some k.laatsteTermijn, uitzonderingen := k.uitzonderingen2A ++ match k.vorm with | .huur _ => [.huurOfLease aankoopplicht k.isGoederenkrediet] | _ => [] }

/-- Art. 7:85 en 7:129a: welke regels gelden als twee titels op dezelfde overeenkomst van toepassing zijn: allebei, en bij strijd die van titel 2A (of voor geldlening titel 2A of 2B). -/
@[artikel "7:85", artikel "7:129a"]
def kredietVoorrang {α : Type} (voorrang gewoon : α) (strijd : Bool) : List α := if strijd then [voorrang] else [voorrang, gewoon]

/-- **Een leaseauto die na vier jaar vanzelf van jou wordt, is consumentenkrediet**; gewone autohuur niet. Bij strijd gaat de bescherming van titel 2A voor, zoals bij consumentenkoop de koopregels (art. 7:5 lid 4). -/
theorem art7_85_lease (α : Type) (a b : α) (s : Bool) : let k := voorbeeldAfbetaling
    ({ k with vorm := .huur true }.alsKrediet false).regime = .volledig ∧ ({ k with vorm := .huur false }.alsKrediet false).regime = .geen ∧ ({ k with vorm := .huur false }.alsKrediet true).regime = .volledig ∧ (k.alsKrediet false).regime = .volledig ∧ ({ k with nemer := ⟨false, true⟩ }.alsKrediet false).regime = .geen ∧
    kredietVoorrang a b true = [a] ∧ kredietVoorrang a b false = [a, b] ∧ kredietVoorrang a b s = art6_230i_lid4_plichten a b s := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, by cases s <;> rfl⟩

/-- Art. 1:88 lid 1 onder d: goederenkrediet als handeling waarvoor een echtgenoot toestemming nodig heeft, behalve voor zaken die hoofdzakelijk voor zijn eigen bedrijf zijn. -/
@[artikel "1:88" 1]
def Goederenkrediet.alsHandeling88 (k : Goederenkrediet) (hoofdzakelijkVoorEigenBedrijf : Bool) : Handeling88 := if k.isGoederenkrediet then .goederenkrediet hoofdzakelijkVoorEigenBedrijf else .andere

/-- **Een bank op afbetaling kopen vraagt de handtekening van je echtgenoot; in één keer betalen of binnen drie maanden niet.** -/
theorem art1_88_opAfbetaling : let k := voorbeeldAfbetaling
    (k.alsHandeling88 false).toestemmingNodig .gehuwd none = true ∧ ({ k with laatsteTermijn := Datum.nr ⟨2026, 6, 2⟩ }.alsHandeling88 false).toestemmingNodig .gehuwd none = false ∧ (k.alsHandeling88 true).toestemmingNodig .gehuwd none = false ∧
    art1_89_vernietigbaar .gehuwd none {} false true (k.alsHandeling88 false) = true := by decide +kernel

/-! ## Vorm en inhoud (art. 7:86) -/

/-- Hoe een overeenkomst van goederenkrediet is vastgelegd (art. 7:86). -/
@[artikel "7:86" 1, artikel "7:86" 2, artikel "7:86" 3, artikel "7:86" 4]
structure Goederenkredietakte where
  /-- Lid 1: op papier of een andere duurzame drager; de volmacht om haar aan te gaan ook, als die er is. -/
  duurzameDrager : Bool := true
  volmachtOpDuurzameDrager : Option Bool := none
  /-- Lid 2: beide partijen hebben een exemplaar (bij een samenstel van alle overeenkomsten). -/
  exemplaren : Bool := true
  /-- Lid 3: de hele kredietsom en een plan van regelmatige afbetaling. -/
  kredietsomVermeld : Bool := true
  afbetalingsplan : Bool := true
  /-- Lid 3: de bedingen over het voorbehoud en de overgang van de eigendom. -/
  voorbehoudVermeld : Bool := true
  /-- Lid 4: de hele koopprijs, bij koop op afbetaling. -/
  koopprijsVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:86 lid 1 met art. 3:39: het gevolg als de vorm ontbreekt. De titel noemt geen ander gevolg, dus nietigheid. -/
@[artikel "7:86" 1]
def Goederenkredietakte.geldigheid (a : Goederenkredietakte) : Geldigheid := ({ zijdigheid := .meerzijdig, gebreken := if a.duurzameDrager && a.volmachtOpDuurzameDrager.getD true then [] else [.vorm none] } : Rechtshandeling).geldigheid

/-- Art. 7:86 lid 2–4: staat alles erin wat erin moet en heeft de kredietnemer zijn exemplaar? -/
@[artikel "7:86" 2, artikel "7:86" 3, artikel "7:86" 4]
def Goederenkredietakte.volledig (a : Goederenkredietakte) (k : Goederenkrediet) : Bool :=
  a.exemplaren && a.kredietsomVermeld && a.afbetalingsplan && (!k.metVoorbehoud || a.voorbehoudVermeld) && (!k.koopOpAfbetaling || a.koopprijsVermeld)

/-- Art. 7:86 lid 5: wat de overeenkomst waard is als de bedingen over het voorbehoud ontbreken: huurkoop wordt koop op afbetaling zonder voorbehoud. -/
@[artikel "7:86" 5]
def Goederenkrediet.volgensAkte (k : Goederenkrediet) (a : Goederenkredietakte) : Goederenkrediet := if k.huurkoop && !a.voorbehoudVermeld then { k with vorm := .koop false } else k

/-- **Vergeet de winkel het eigendomsvoorbehoud op te schrijven, dan is de fiets meteen van de koper.** De koop zelf blijft geldig. Een mondelinge afbetaling is dat niet, ook niet als alleen de volmacht mondeling was. -/
theorem art7_86_lid5_vergeten : let k := voorbeeldAfbetaling; let a : Goederenkredietakte := { voorbehoudVermeld := false }
    (k.volgensAkte a).huurkoop = false ∧ (k.volgensAkte a).koopOpAfbetaling = true ∧ (k.volgensAkte {}).huurkoop = true ∧ a.geldigheid = .geldig ∧ a.volledig k = false ∧ a.volledig (k.volgensAkte a) = true ∧ ({ duurzameDrager := false } : Goederenkredietakte).geldigheid = .nietig ∧
    ({ volmachtOpDuurzameDrager := some false } : Goederenkredietakte).geldigheid = .nietig ∧ ({ volmachtOpDuurzameDrager := some true } : Goederenkredietakte).geldigheid = .geldig ∧ ({ koopprijsVermeld := false } : Goederenkredietakte).volledig k = false ∧ ({ koopprijsVermeld := false } : Goederenkredietakte).volledig { k with vorm := .huur true } = true ∧
    ({} : Goederenkredietakte).volledig k = true ∧ [({ exemplaren := false } : Goederenkredietakte), { kredietsomVermeld := false }, { afbetalingsplan := false }].any (·.volledig k) = false := by decide +kernel

/-- **Ook als de winkel verkoopt en de bank leent, moet het eigendomsvoorbehoud in het contract staan.** Zonder voorbehoud hoeft er niets over in. De omzetting van art. 7:86 lid 5 geldt alleen voor huurkoop. -/
theorem art7_86_lid3_samenstel : let k := { voorbeeldAfbetaling with vorm := .samenstel { viaLeverancier := true }, eigendomVoorbehouden := true }; let a : Goederenkredietakte := { voorbehoudVermeld := false }
    a.volledig k = false ∧ ({} : Goederenkredietakte).volledig k = true ∧ a.volledig { k with eigendomVoorbehouden := false } = true ∧ a.volledig { k with vorm := .huur true } = false ∧ k.volgensAkte a = k ∧ a.volledig { voorbeeldAfbetaling with vorm := .koop false } = true := by decide +kernel

/-! ## Gebruiken, verkopen en eigenaar worden (art. 7:87–7:89) -/

/-- Wat de kredietnemer of huurkoper met de zaak wil doen (art. 7:87 en 7:106). -/
@[artikel "7:87" 1, artikel "7:87" 2, artikel "7:87" 3, artikel "7:106" 1, artikel "7:106" 2, artikel "7:106" 3]
inductive Kredietzaakgebruik where
  /-- Gebruiken; `volgensBestemming`: zoals zij bedoeld is. -/ | gebruiken (volgensBestemming : Bool)
  /-- De inrichting of gedaante veranderen. -/ | veranderen
  /-- Het genot aan een ander afstaan, zoals verhuren of uitlenen. -/ | afstaan
  deriving DecidableEq, Repr

/-- Art. 7:87: mag het? Veranderen en afstaan pas als hij eigenaar is. -/
@[artikel "7:87" 1, artikel "7:87" 2, artikel "7:87" 3]
def Kredietzaakgebruik.mag (g : Kredietzaakgebruik) (eigenaar : Bool) : Bool := eigenaar || match g with
  | .gebruiken b => b
  | _ => false

/-- **Een auto op huurkoop mag je rijden, maar niet verhuren of ombouwen.** Na de laatste termijn, of als de verkoper zijn voorbehoud laat verjaren (art. 3:92), wel. -/
theorem art7_87_auto (g : Kredietzaakgebruik) : (Kredietzaakgebruik.gebruiken true).mag false = true ∧ (Kredietzaakgebruik.gebruiken false).mag false = false ∧ Kredietzaakgebruik.veranderen.mag false = false ∧ Kredietzaakgebruik.afstaan.mag Voorbehoudafloop.openstaand.eigendomOver = false ∧
    g.mag Voorbehoudafloop.betaald.eigendomOver = true ∧ g.mag Voorbehoudafloop.vorderingVerjaard.eigendomOver = true := by cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wat met de zaak gebeurt terwijl de kredietnemer haar heeft (art. 7:88). -/
@[artikel "7:88" 1, artikel "7:88" 2, artikel "7:88" 3]
structure Kredietzaakvervreemding where
  /-- Lid 2: de overeenkomst is huur. -/
  huur : Bool := false
  handeling : Huurhandeling := .overdracht
  door : Vervreemder := .verhuurder
  deriving DecidableEq, Repr

/-- Art. 7:88 lid 1 en 2: wie na de vervreemding de wederpartij van de kredietnemer is. `verkrijgerWordtPartij`: false. De verbintenis blijft tussen de oude partijen, en de huurregel dat de verkrijger verhuurder wordt (art. 7:226), geldt niet. -/
@[artikel "7:88" 1, artikel "7:88" 2]
def Kredietzaakvervreemding.verkrijgerWordtPartij (v : Kredietzaakvervreemding) (goederenkrediet : Bool) : Bool := !goederenkrediet && v.huur && v.handeling.huurGaatOver v.door

/-- Art. 7:88 lid 1: kan de verkrijger de zaak van de kredietnemer opeisen? -/
@[artikel "7:88" 1]
def Kredietzaakvervreemding.magOpeisen (v : Kredietzaakvervreemding) (goederenkrediet : Bool) : Bool := !goederenkrediet && !v.verkrijgerWordtPartij goederenkrediet

/-- **Verkoopt de leasemaatschappij je auto door, dan merk je daar niets van**: de koper kan hem niet opeisen en wordt je wederpartij niet. Bij gewone huur wordt hij dat wel. Je contract zelf kan de maatschappij wel overdragen, met behoud van je verweren (art. 7:69). -/
theorem art7_88_doorverkocht (v : Verweermiddel) (p : Bool) : let k : Kredietzaakvervreemding := { huur := true }
    k.verkrijgerWordtPartij true = false ∧ k.verkrijgerWordtPartij false = true ∧ k.magOpeisen true = false ∧ k.magOpeisen false = false ∧ ({} : Kredietzaakvervreemding).magOpeisen true = false ∧ ({} : Kredietzaakvervreemding).magOpeisen false = true ∧ v.tegenKredietverkrijger true p = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Verweermiddel.tegenKredietverkrijger]⟩

/-- Een zaak binnen een doorlopend krediet (art. 7:89): de contante prijs en wat er contant op is betaald. -/
@[artikel "7:89" 1]
structure Doorlopendezaak where
  contantePrijs : Nat
  contantBetaald : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:89 lid 1: hoeveel er op deze zaak moet zijn afgelost voordat zij vrij is. -/
@[artikel "7:89" 1]
def Doorlopendezaak.teLossen (z : Doorlopendezaak) : Nat := z.contantePrijs - z.contantBetaald

/-- Art. 7:89 lid 1 en 2: welke zaken zijn vrij: van de kredietnemer, zonder pand? De aflossingen tellen eerst voor de oudste zaak; de zaken staan op volgorde. -/
@[artikel "7:89" 1, artikel "7:89" 2]
def zakenVrij (afgelost : Nat) : List Doorlopendezaak → List Bool
  | [] => []
  | z :: rest => decide (z.teLossen ≤ afgelost) :: zakenVrij (afgelost - z.teLossen) rest

/-- **Wie bij een postorderbedrijf eerst een wasmachine van € 500 en dan een tv van € 800 koopt en € 600 aflost, is eigenaar van de wasmachine en nog niet van de tv.** -/
theorem art7_89_postorder : let was : Doorlopendezaak := ⟨50000, 0⟩; let tv : Doorlopendezaak := ⟨80000, 0⟩
    zakenVrij 60000 [was, tv] = [true, false] ∧ zakenVrij 60000 [tv, was] = [false, false] ∧ zakenVrij 50000 [was, tv] = [true, false] ∧ zakenVrij 49999 [was, tv] = [false, false] ∧ zakenVrij 130000 [was, tv] = [true, true] ∧ zakenVrij 60000 [was, ⟨80000, 70000⟩] = [true, true] := by decide

/-! ## Terugnemen, ontbinden en inlossen (art. 7:90–7:95) -/

/-- De kredietgever neemt de zaak terug (art. 7:90). -/
@[artikel "7:90" 1]
structure Terugneming where
  /-- Een schriftelijke verklaring dat hij terugvordert wegens niet-nakoming. -/
  schriftelijk : Bool := true
  /-- De dag van afgifte. -/
  afgegeven : Option Dag
  /-- Hij is volgens de voor de overeenkomst geldende regels tot terugvordering bevoegd; bij een consument volgens art. 7:81. -/
  bevoegd : Bool
  deriving DecidableEq, Repr

/-- Art. 7:90 lid 1: de dag waarop de overeenkomsten door de afgifte zijn ontbonden. -/
@[artikel "7:90" 1]
def Terugneming.ontbondenOp (t : Terugneming) : Option Dag := if t.schriftelijk && t.bevoegd then t.afgegeven else none

/-- **Je auto inleveren na een brief van de bank beëindigt het krediet, zonder rechter** (art. 7:82), maar alleen als de bank hem mocht terugvragen. Had je al meer dan driekwart betaald, dan bestaat het krediet nog. -/
theorem art7_90_inleveren (d : Dag) (w : Verklaringsvorm) (b : Bezorging) : let z : Zaakopeising := { gronden := [.insolvent], kredietsom := 1000000, afgelost := 700000 }
    art7_82_ontbondenOp true (.verklaring w b) ({ afgegeven := some d, bevoegd := z.mogelijk d } : Terugneming).ontbondenOp = some d ∧ art7_82_ontbondenOp true (.verklaring w b) ({ afgegeven := some d, bevoegd := { z with afgelost := 800000 }.mogelijk d } : Terugneming).ontbondenOp = none ∧
    ({ afgegeven := some d, bevoegd := true, schriftelijk := false } : Terugneming).ontbondenOp = none ∧ ({ afgegeven := none, bevoegd := true } : Terugneming).ontbondenOp = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 7:90 lid 2: de regels van Boek 6 die ook bij het terugnemen gelden: art. 6:265 lid 2 (eerst verzuim), 6:266 (verzuim van de schuldeiser) en 6:267 lid 1 (schriftelijk). Mag de kredietgever op dag `d` zo ontbinden? -/
@[artikel "7:90" 2]
def Terugneming.volgensBoek6 (t : Terugneming) (tekort : Tekortkoming) (d : Dag) : Bool := t.ontbondenOp == some d && tekort.magOntbinden d true

/-- **Wie nog niet in verzuim is, kan zijn auto ook niet door afgifte kwijtraken.** Vervallen op dag 100, geen aanmaning: niets. Met een vaste betaaldag is hij de dag erna in verzuim. -/
theorem art7_90_lid2_verzuim : let t (d : Dag) : Terugneming := { afgegeven := some d, bevoegd := true }; let schuld (g : List Verzuimgrond) : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := g }
    (t 101).volgensBoek6 (schuld []) 101 = false ∧ (t 101).volgensBoek6 (schuld [.termijn 100]) 101 = true ∧ (t 100).volgensBoek6 (schuld [.termijn 100]) 100 = false ∧ (t 101).volgensBoek6 (schuld [.termijn 100]) 102 = false := by decide

/-- Art. 7:91: kan de kredietgever een voorlopig bevel tot teruggave krijgen? Als hij ontbinding of teruggave vordert en voldoende belang heeft bij spoed. Dat is meteen een grond voor afgifte (art. 7:81). -/
@[artikel "7:91"]
def art7_91_bevel (vordertOntbindingOfTeruggave belangBijSpoed : Bool) : Bool := vordertOntbindingOfTeruggave && belangBijSpoed

/-- Dreigt de zaak te verdwijnen, dan kan de rechter haar alvast laten teruggeven, ook als geen van de gronden van art. 7:77 er is. -/
theorem art7_91_spoed (d : Dag) (b : Bool) : let z (v s : Bool) : Zaakopeising := { bevelArt91 := art7_91_bevel v s, kredietsom := 100, afgelost := 10 }
    (z true true).mogelijk d = true ∧ (z true false).mogelijk d = false ∧ (z false b).mogelijk d = false := by cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- Art. 7:92 lid 1 en 7:108 lid 1: wat een partij na ontbinding moet verrekenen: alles waarmee zij beter af is dan bij nakoming. -/
@[artikel "7:92" 1, artikel "7:108" 1]
def verrekeningNaOntbinding (bijInStandBlijven naOntbinding : Nat) : Nat := naOntbinding - bijInStandBlijven

/-- Art. 7:92 lid 2 en 7:108 lid 2: de waarde van de teruggenomen zaak: die van de rechter, als de wederpartij daarom vraagt, ook als is bedongen dat de kredietgever haar bepaalt. -/
@[artikel "7:92" 2, artikel "7:108" 2]
def waardeTerugontvangen (doorKredietgever : Nat) (doorRechter : Option Nat) : Nat := doorRechter.getD doorKredietgever

/-- **De leasemaatschappij mag niet beter worden van jouw wanbetaling.** Stond er nog € 4.000 open en is de teruggehaalde auto € 5.500 waard, dan krijg je € 1.500. Taxeert zij hem zelf op € 3.000, dan kan de rechter dat corrigeren. Omgekeerd vult de schadevergoeding van art. 6:277 een tekort aan, zodat zij precies uitkomt. -/
theorem art7_92_auto (n o : Nat) : verrekeningNaOntbinding 400000 (waardeTerugontvangen 300000 (some 550000)) = 150000 ∧ verrekeningNaOntbinding 400000 (waardeTerugontvangen 300000 none) = 0 ∧ o - verrekeningNaOntbinding n o + art6_277_vergoeding true n o 0 = n := by
  refine ⟨by decide, by decide, ?_⟩
  simp [verrekeningNaOntbinding, art6_277_vergoeding, art6_78_vergoeding]; omega

/-- Wat er in het vonnis komt (art. 7:93). -/
@[artikel "7:93" 1, artikel "7:93" 2]
structure Teruggavevonnis where
  /-- Het vonnis stelt de teruggave vast of ontbindt de overeenkomst. -/
  teruggaveOfOntbinding : Bool := true
  /-- Lid 1: de kredietgever vordert een bevel. -/
  bevelGevorderd : Bool := true
  /-- Lid 2: een partij vordert vaststelling van de geldswaarde, en die waarde. -/
  waarde : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:93 lid 1: komt er een bevel tot teruggave in? -/
@[artikel "7:93" 1]
def Teruggavevonnis.bevel (v : Teruggavevonnis) : Bool := v.teruggaveOfOntbinding && v.bevelGevorderd

/-- Art. 7:93 lid 2: voor welk bedrag kan het vonnis ook in geld worden uitgevoerd? -/
@[artikel "7:93" 2]
def Teruggavevonnis.inGeld (v : Teruggavevonnis) : Option Nat := if v.bevel then v.waarde else none

/-- **Is de zaak zoek, dan kan de deurwaarder ook haar waarde innen**, als iemand de rechter vroeg die vast te stellen. -/
theorem art7_93_zoek (w : Nat) : ({ waarde := some w } : Teruggavevonnis).inGeld = some w ∧ ({} : Teruggavevonnis).inGeld = none ∧ ({ waarde := some w, bevelGevorderd := false } : Teruggavevonnis).inGeld = none ∧ ({ teruggaveOfOntbinding := false } : Teruggavevonnis).bevel = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 7:94 en 7:109: mag de kredietnemer de zaak bij zich houden tot hij krijgt waar hij na de ontbinding recht op heeft? Een retentierecht (art. 3:290), dat eindigt bij betaling of voldoende zekerheid. -/
@[artikel "7:94", artikel "7:109"]
def kredietnemerHoudtZaak (r : Retentie) (zekerheidGesteld : Bool) : Bool := r.magOpschorten && !zekerheidGesteld

/-- **Krijg je nog geld terug, dan hoef je de auto niet eerst in te leveren.** Is er niets meer te vorderen, is er zekerheid gesteld of is de auto al weg, dan wel. -/
theorem art7_94_houden (d : Dag) (z : Bool) : kredietnemerHoudtZaak { openstaand := 150000, vorderingOntstaan := d, inMachtSinds := d } false = true ∧ kredietnemerHoudtZaak { openstaand := 0, vorderingOntstaan := d, inMachtSinds := d } z = false ∧
    kredietnemerHoudtZaak { openstaand := 150000, vorderingOntstaan := d, inMachtSinds := d } true = false ∧ kredietnemerHoudtZaak { openstaand := 150000, inMacht := false, vorderingOntstaan := d, inMachtSinds := d } z = false := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- De kredietnemer wil de ingeleverde zaak terug (art. 7:95). -/
@[artikel "7:95" 1, artikel "7:95" 3, artikel "7:95" 4]
structure Inlossing where
  afgegeven : Dag
  betaaldOp : Dag
  betaald : Nat
  /-- Lid 1: het hele opeisbare, achterstallige bedrag op het moment van inlossen. -/
  achterstallig : Nat
  /-- Lid 3: de zaak was al eens eerder afgegeven. -/
  herhaald : Bool := false
  /-- Lid 3: het restant van de kredietsom, of bij doorlopend krediet van de aflossingen op deze zaak (art. 7:89), en de verschuldigde kredietvergoeding. -/
  restant : Nat := 0
  vergoeding : Nat := 0
  /-- Lid 4: de rechter sluit het recht uit wegens een redelijk belang van de kredietgever. -/
  doorRechterUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:95 lid 1 en 3: wat hij moet betalen: de eerste keer de achterstand, daarna alles. -/
@[artikel "7:95" 1, artikel "7:95" 3]
def Inlossing.teBetalen (i : Inlossing) : Nat := i.achterstallig + if i.herhaald then i.restant + i.vergoeding else 0

/-- Art. 7:95 lid 1–4: krijgt hij de zaak terug, en is daarmee de ontbinding ongedaan? Bij betaling binnen veertien dagen na de afgifte (met de Algemene termijnenwet).
Leeskeuze: die veertien dagen gelden ook na een herhaalde afgifte. Lid 3 beperkt het recht van lid 1 ("slechts … na betaling") en verhoogt alleen het bedrag. Andere lezing: lid 3 noemt zelf geen termijn, dus dan kan het ook later. -/
@[artikel "7:95" 1, artikel "7:95" 2, artikel "7:95" 3, artikel "7:95" 4]
def Inlossing.slaagt (i : Inlossing) : Bool := decide (i.teBetalen ≤ i.betaald) && (AlgemeneTermijnenwet.einddag i.afgegeven (.dagen 14)).any (i.betaaldOp ≤ ·) && !i.doorRechterUitgesloten

/-- Art. 7:95 lid 2: de dag van de ontbinding na een eventuele inlossing. -/
@[artikel "7:95" 2]
def Terugneming.naInlossing (t : Terugneming) (i : Inlossing) : Option Dag := if i.slaagt then none else t.ontbondenOp

/-- **Wie binnen veertien dagen de achterstand betaalt, krijgt de auto en het contract terug; de tweede keer moet alles worden betaald.** Afgegeven op maandag 2 maart 2026: betalen kan tot en met 16 maart. -/
theorem art7_95_tweedeKans : let i : Inlossing := { afgegeven := Datum.nr ⟨2026, 3, 2⟩, betaaldOp := Datum.nr ⟨2026, 3, 16⟩, betaald := 40000, achterstallig := 40000, restant := 500000, vergoeding := 20000 }; let t : Terugneming := { afgegeven := some (Datum.nr ⟨2026, 3, 2⟩), bevoegd := true }
    t.naInlossing i = none ∧ t.naInlossing { i with betaaldOp := Datum.nr ⟨2026, 3, 17⟩ } = some (Datum.nr ⟨2026, 3, 2⟩) ∧ { i with betaald := 39999 }.slaagt = false ∧ { i with herhaald := true }.slaagt = false ∧ { i with herhaald := true, betaald := 560000 }.slaagt = true ∧ { i with herhaald := true, betaald := 559999 }.slaagt = false ∧ { i with herhaald := true, betaald := 560000, betaaldOp := Datum.nr ⟨2026, 3, 17⟩ }.slaagt = false ∧
    { i with doorRechterUitgesloten := true }.slaagt = false := by decide +kernel

/-- Art. 7:95 lid 3: bij doorlopend krediet hoeft voor de tweede inlossing alleen wat nog op deze zaak rust te worden betaald (art. 7:89), niet het hele krediet. -/
theorem art7_95_lid3_doorlopend : let tv : Doorlopendezaak := ⟨80000, 0⟩; let i : Inlossing := { afgegeven := 100, betaaldOp := 101, betaald := 75000, achterstallig := 5000, herhaald := true, restant := tv.teLossen - 10000 }
    i.teBetalen = 75000 ∧ zakenVrij (10000 + i.restant) [tv] = [true] := by decide

/-! ## Samenhang en afwijken (art. 7:96–7:100) -/

/-- Een gebrek in een van de overeenkomsten die samen een eenheid vormen (art. 7:96). -/
@[artikel "7:96"]
structure Verbondengebrek where
  financiering : Aankoopfinanciering
  /-- De kredietnemer kan de eerste overeenkomst ontbinden of vernietigen. -/
  eersteAantastbaar : Bool := true
  /-- Uit de wet of de aard van de rechtsverhouding volgt iets anders. -/
  andersVolgt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:96: kan de kredietnemer ook de andere overeenkomst ontbinden of vernietigen? Op dezelfde wijze en binnen dezelfde termijn: `laatsteDag` van de eerste overeenkomst. -/
@[artikel "7:96"]
def Verbondengebrek.andereAantastbaar (v : Verbondengebrek) (laatsteDag : Option Dag) (d : Dag) : Bool := v.financiering.commercieleEenheid && v.eersteAantastbaar && !v.andersVolgt && laatsteDag.all (d ≤ ·)

/-- **Bedrogen bij de aankoop? Dan kan ook de lening van tafel**, binnen dezelfde drie jaar (art. 3:52). Anders dan bij art. 7:67 hoeft het krediet niet alleen voor de aankoop te dienen en geldt elke grond. Heeft hij het bedrog nog niet ontdekt, dan loopt er geen termijn, ook niet voor de lening. -/
theorem art7_96_bedrog : let v : Verbondengebrek := { financiering := { viaLeverancier := true, uitsluitendDaarvoor := false } }; let g : Vernietigingsgrond := .bedrogDwalingOfBenadeling (some (Datum.nr ⟨2026, 3, 2⟩))
    v.andereAantastbaar g.laatsteDag (Datum.nr ⟨2029, 3, 2⟩) = true ∧ v.andereAantastbaar g.laatsteDag (Datum.nr ⟨2029, 3, 3⟩) = false ∧ ({ financiering := {} } : Verbondengebrek).andereAantastbaar g.laatsteDag (Datum.nr ⟨2026, 3, 3⟩) = false ∧ { v with andersVolgt := true }.andereAantastbaar g.laatsteDag (Datum.nr ⟨2026, 3, 3⟩) = false ∧
    { v with eersteAantastbaar := false }.andereAantastbaar g.laatsteDag (Datum.nr ⟨2026, 3, 3⟩) = false ∧ v.financiering.gelieerd = false ∧
    v.andereAantastbaar (Vernietigingsgrond.bedrogDwalingOfBenadeling none).laatsteDag (Datum.nr ⟨2029, 3, 3⟩) = true := by decide +kernel

/-- Art. 7:97 en 7:98: het gevolg van een beding ten nadele van de kredietnemer. Tegenover een consument is alles beschermd, tussen anderen alleen de verrekening van art. 7:92. -/
@[artikel "7:97", artikel "7:98"]
def Goederenkrediet.beding (k : Goederenkrediet) (over92 tenNadele : Bool) : Geldigheid := if k.metConsument || (k.isGoederenkrediet && over92) then halfdwingend tenNadele false else .geldig

/-- Art. 7:99 en 7:67 lid 2: kan de kredietnemer bij een samenstel van overeenkomsten de kredietgever aanspreken als de leverancier niet levert? Art. 7:99 geldt alleen als de overeenkomst niet tussen een bedrijf en een consument is gesloten (art. 7:97), dus ook als een consument van een particulier leent: dan is een commerciële eenheid genoeg.
Een consument die van een bedrijf leent, heeft alleen art. 7:67 lid 2. Dat geldt als titel 2A van toepassing is (art. 7:58 en 7:85) en vraagt een gelieerd krediet: het dient ook uitsluitend voor deze zaak (art. 7:57 lid 1 onder n). Valt zijn krediet buiten titel 2A, dan geeft geen van beide artikelen hem dit recht. -/
@[artikel "7:67" 2, artikel "7:99"]
def Goederenkrediet.kredietgeverAanspreken (k : Goederenkrediet) (tekort leverancierAangesproken kreeg : Bool) : Bool :=
  k.isGoederenkrediet && (match k.vorm with | .samenstel f => art7_67_kredietgeverAanspreken (if k.metConsument then f.gelieerd && (k.alsKrediet false).regime.geldt "67" else f.commercieleEenheid) tekort leverancierAangesproken kreeg | _ => false)

/-- **Een bakker die een oven least, kan minder afspraken aantasten dan een consument, maar ook hij krijgt terug wat de oven meer waard is.** Levert de ovenfabrikant niet, dan kan hij naar de financier. -/
theorem art7_97_bakker : let c := voorbeeldAfbetaling; let bakker := { c with nemer := ⟨true, true⟩ }
    c.beding false true = .vernietigbaar ∧ bakker.beding false true = .geldig ∧ bakker.beding true true = .vernietigbaar ∧ c.beding true false = .geldig ∧ { c with kredietgever := ⟨true, false⟩ }.beding false true = .geldig ∧ { c with laatsteTermijn := c.begin' }.beding true true = .geldig ∧
    { bakker with vorm := .samenstel { viaLeverancier := true } }.kredietgeverAanspreken true true false = true ∧ bakker.kredietgeverAanspreken true true false = false ∧ { bakker with vorm := .samenstel { viaLeverancier := true } }.kredietgeverAanspreken true false false = false := by decide +kernel

/-- **Met een lening die ook voor andere dingen dient, staat de consument er slechter voor dan de bakker**: de bakker kan via art. 7:99 naar de financier, de consument niet, want zijn krediet is niet gelieerd. Dient de lening alleen voor de oven, dan kunnen beiden het. -/
theorem art7_99_nietVoorConsument : let f : Aankoopfinanciering := { viaLeverancier := true, uitsluitendDaarvoor := false }; let c := { voorbeeldAfbetaling with vorm := .samenstel f }; let bakker := { c with nemer := ⟨true, true⟩ }
    c.metConsument = true ∧ c.kredietgeverAanspreken true true false = false ∧ bakker.kredietgeverAanspreken true true false = true ∧ { c with vorm := .samenstel { f with uitsluitendDaarvoor := true } }.kredietgeverAanspreken true true false = true ∧
    { c with kredietgever := ⟨true, false⟩ }.kredietgeverAanspreken true true false = true := by decide +kernel

/-- **Gratis gespreid betalen kost de consument zijn verhaal op de bank**: zonder rente en kosten geldt titel 2A niet (art. 7:58 lid 2 onder e), dus ook art. 7:67 lid 2 niet, en art. 7:99 slaat hem over. Een bedrijf met hetzelfde krediet kan wel naar de bank, en de consument die rente betaalt ook. -/
theorem art7_99_renteloos : let c := { voorbeeldAfbetaling with vorm := .samenstel { viaLeverancier := true }, uitzonderingen2A := [.kosten true false] }
    (c.alsKrediet false).regime = .geen ∧ c.isGoederenkrediet = true ∧ c.kredietgeverAanspreken true true false = false ∧ { c with uitzonderingen2A := [] }.kredietgeverAanspreken true true false = true ∧ { c with uitzonderingen2A := [.kosten false true] }.kredietgeverAanspreken true true false = true ∧
    { c with nemer := ⟨true, true⟩ }.kredietgeverAanspreken true true false = true := by decide +kernel

/-- Art. 7:100: geldt de afdeling ook voor dit vermogensrecht? Niet bij een registergoed, en alleen voor zover de aard van het recht het toelaat. -/
@[artikel "7:100"]
def art7_100_vanToepassing (g : Goed) (aardLaatToe : Bool) : Bool := !g.registergoed && aardLaatToe && match g with
  | .zaak .. => false
  | _ => true

/-- **Ook een octrooi of vordering kan op afbetaling worden gekocht, een recht van erfpacht niet volgens deze afdeling.** -/
theorem art7_100_octrooi : art7_100_vanToepassing (.anderRecht false) true = true ∧ art7_100_vanToepassing (.vordering .opNaam) true = true ∧ art7_100_vanToepassing (.beperktRecht .erfpacht voorbeeldGrond) true = false ∧ art7_100_vanToepassing (.anderRecht false) false = false ∧ art7_100_vanToepassing voorbeeldFiets true = false := by decide

end Wetgeving.BurgerlijkWetboek
