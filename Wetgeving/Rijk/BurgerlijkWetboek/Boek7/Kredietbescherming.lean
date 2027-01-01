import Wetgeving.Rijk.BesluitKredietvergoeding.H01.Maximum
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KredietOntbinden

/-!
# Burgerlijk Wetboek Boek 7, titel 2A, afdeling 2: maximale rente, verboden bedingen en zekerheid (art. 7:74–7:83)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Deze regels zijn van Nederlandse herkomst en komen boven op de regels van afdeling 1. Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)
open BesluitKredietvergoeding (Vergoedingsvorm art3_magInRekening)

/-! ## Geld, goederen en diensten op krediet (art. 7:74) -/

/-- Art. 7:74 onder b, 7:84 lid 1 en 7:130 lid 1: "een roerende zaak, niet zijnde een registergoed". -/
@[artikel "7:74", artikel "7:84" 1, artikel "7:130" 1]
def Goed.gewoneRoerendeZaak (g : Goed) : Bool := !g.registergoed && match g with
  | .zaak o _ => art3_3_lid2_roerend o
  | _ => false

/-- Een vordering of een octrooi is geen zaak, ook al is zij geen registergoed. -/
theorem art7_74_geenZaak : [Goed.vordering .opNaam, .vordering .aanToonder, .anderRecht false, voorbeeldGrond, .zaak {} true].any (·.gewoneRoerendeZaak) = false ∧ voorbeeldFiets.gewoneRoerendeZaak = true := by decide

/-- Waarvoor krediet wordt gegeven (art. 7:74 onder a–c). -/
@[artikel "7:74"]
inductive Kredietsoort where
  /-- a -/ | geld
  /-- b: het genot van een zaak. -/ | goederen (zaak : Goed)
  /-- c: een dienst; `aangewezen`: bij algemene maatregel van bestuur. -/ | diensten (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:74 onder a–c: valt het onder een van de drie? Bij goederen alleen een roerende zaak die geen registergoed is, bij diensten alleen een aangewezen dienst. -/
@[artikel "7:74"]
def Kredietsoort.telt : Kredietsoort → Bool
  | .geld => true
  | .goederen g => g.gewoneRoerendeZaak
  | .diensten aangewezen => aangewezen

/-- De bedragen van een krediet (art. 7:74 onder d–h). -/
@[artikel "7:74"]
structure Kredietbedragen where
  soort : Kredietsoort := .geld
  /-- f en g: doorlopend: opnemen in delen tot een kredietlimiet. -/
  kredietlimiet : Option Nat := none
  /-- d: de geldsom; e: het totaal van de contante prijzen. -/
  geldsomOfPrijs : Nat
  /-- e: wat al contant is betaald. -/
  contantBetaald : Nat := 0
  /-- h: alles wat de kredietgever of leverancier voor het krediet bedingt, bij goederen en diensten met de prijs erin. -/
  bedongen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:74 onder d en e: de kredietsom. -/
@[artikel "7:74"]
def Kredietbedragen.kredietsom (b : Kredietbedragen) : Nat := b.kredietlimiet.getD (if b.soort == .geld then b.geldsomOfPrijs else b.geldsomOfPrijs - b.contantBetaald)

/-- Art. 7:74 onder h: de kredietvergoeding. -/
@[artikel "7:74"]
def Kredietbedragen.kredietvergoeding (b : Kredietbedragen) : Nat := if b.soort == .geld then b.bedongen else b.bedongen - b.geldsomOfPrijs

/-- **Een tv van € 800 met € 200 aanbetaling en € 700 aan termijnen: de kredietsom is € 600 en het krediet kost € 100.** Bij doorlopend krediet telt de limiet, ook als er niets is opgenomen. -/
theorem art7_74_tv : let tv : Kredietbedragen := { soort := .goederen voorbeeldFiets, geldsomOfPrijs := 80000, contantBetaald := 20000, bedongen := 90000 }
    tv.kredietsom = 60000 ∧ tv.kredietvergoeding = 10000 ∧ { tv with kredietlimiet := some 500000 }.kredietsom = 500000 ∧ ({ geldsomOfPrijs := 100000, contantBetaald := 20000, bedongen := 9000 } : Kredietbedragen).kredietsom = 100000 ∧ ({ geldsomOfPrijs := 100000, bedongen := 9000 } : Kredietbedragen).kredietvergoeding = 9000 ∧
    [Kredietsoort.geld, .goederen voorbeeldFiets, .goederen voorbeeldGrond, .goederen (.zaak {} true), .diensten true, .diensten false].map (·.telt) = [true, true, false, false, true, false] := by decide

/-- Art. 7:74 onder h, slot: telt de vergoeding voor vervroegd aflossen als kredietvergoeding? Alleen die van art. 7:68 lid 2 en 5 is uitgezonderd, niet de hogere van lid 3. -/
@[artikel "7:74"]
def VervroegdeAflossing.alsKredietvergoeding (v : VervroegdeAflossing) : Nat := if v.hogerVerlies then v.vergoeding else 0

/-! ## Welke regels gelden (art. 7:75) -/

/-- De regels van afdeling 2. -/
@[artikel "7:75" 1, artikel "7:75" 2]
inductive Kredietbeschermingsregel where
  | art76
  /-- `verhoogtVergoeding`: het beding gaat over de kredietvergoeding zelf. -/ | art77a (verhoogtVergoeding : Bool)
  | art77b | art77c | art77d | art78 | art79 | art80 | art81 | art82
  deriving DecidableEq, Repr

/-- Art. 7:75: geldt deze regel voor dit krediet? `binnenDrieMaanden`: de betalingen vinden plaats binnen drie maanden nadat het geld, de zaak of de dienst er was. Dat volgt al uit het krediet als het binnen drie maanden na het sluiten terug moet zijn (`Krediet.binnenMaanden`, met de leeskeuze over het tellen); het argument is voor geld dat pas later kwam. Leeskeuze: ook kort rood staan en een overschrijding vallen eronder, want lid 1 geldt "voorts", naast de vorige afdeling, voor alle "daar bedoelde kredietovereenkomsten". Andere lezing: "uitsluitend" in art. 7:58 lid 3 en 4 sluit ook deze afdeling uit. -/
@[artikel "7:75" 1, artikel "7:75" 2, artikel "7:75" 3]
def Kredietbeschermingsregel.geldt (r : Kredietbeschermingsregel) (k : Krediet) (kredietsom : Nat) (binnenDrieMaanden : Bool := false) : Bool :=
  k.regime != .geen && k.vorm != .effectenkrediet && (!(binnenDrieMaanden || k.binnenMaanden 3) || (match r with | .art76 | .art77a _ => true | _ => false)) &&
    (decide (kredietsom ≤ 4000000) || match r with | .art77a verhoogt => verhoogt | .art77c | .art79 | .art80 | .art81 => false | _ => true)

/-- **Boven € 40.000 mag de bank meer afspreken, maar de maximale rente blijft.** Precies € 40.000 valt nog onder alles. Bij kort krediet gelden alleen de maximale rente en het verbod om eenzijdig te verzwaren, bij effectenkrediet niets. -/
theorem art7_75_veertigduizend (d : Dag) : let k : Krediet := { gesloten := d }; let alle : List Kredietbeschermingsregel := [.art76, .art77a true, .art77a false, .art77b, .art77c, .art77d, .art78, .art79, .art80, .art81, .art82]
    alle.all (·.geldt k 4000000) = true ∧ alle.filter (·.geldt k 4000001) = [.art76, .art77a true, .art77b, .art77d, .art78, .art82] ∧ alle.filter (·.geldt k 100000 true) = [.art76, .art77a true, .art77a false] ∧ alle.filter (·.geldt k 4000001 true) = [.art76, .art77a true] ∧
    alle.any (·.geldt { k with vorm := .effectenkrediet } 100000) = false ∧ alle.any (·.geldt { k with nemer := ⟨false, true⟩ } 100000) = false ∧ Kredietbeschermingsregel.art76.geldt { k with vorm := .debetstand true } 100000 = true ∧ Kredietbeschermingsregel.art82.geldt { k with vorm := .overschrijding } 100000 = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## De maximale kredietvergoeding (art. 7:76) -/

/-- Een vergoeding die de kredietgever of leverancier vraagt (art. 7:76 lid 1). -/
@[artikel "7:76" 1]
inductive Vergoedingsgrond where
  /-- a: bij afwikkeling volgens de betalingsregeling. -/ | volgensRegeling
  /-- b: na ingebrekestelling nog steeds niet betaald. -/ | nalatig (naIngebrekestelling : Bool)
  /-- Elke andere vorm, zoals bemiddelingskosten vooraf. -/ | anders
  deriving DecidableEq, Repr

/-- Art. 7:76 lid 1: is deze vorm van vergoeding toegelaten? -/
@[artikel "7:76" 1]
def Vergoedingsgrond.toegelaten : Vergoedingsgrond → Bool
  | .volgensRegeling => true
  | .nalatig na => na
  | .anders => false

/-- Art. 7:76 lid 1–4 met het Besluit kredietvergoeding: mag deze vergoeding volgens de regeling op dag `op` worden gerekend? `percentage`: effectief per jaar; het tijdvak waarover zij loopt moet voorbij zijn. -/
@[artikel "7:76" 1, artikel "7:76" 2, artikel "7:76" 3, artikel "7:76" 4]
def kredietvergoedingMag (g : Vergoedingsgrond) (vorm : Vergoedingsvorm) (percentage : Nat) (laatsteDagTijdvak op : Dag) : Bool :=
  g.toegelaten && decide (percentage ≤ vorm.maximum) && art3_magInRekening laatsteDagTijdvak op

/-- **In 2026 mag een lening hoogstens 12% kosten, en de rente over maart pas in april worden gerekend.** Aparte bemiddelingskosten mogen nooit, en een boete voor te laat betalen pas na een ingebrekestelling. -/
theorem art7_76_twaalfProcent : let v : Vergoedingsvorm := .vast (Datum.nr ⟨2026, 3, 1⟩); let m := Datum.nr ⟨2026, 3, 31⟩; let a := Datum.nr ⟨2026, 4, 1⟩
    kredietvergoedingMag .volgensRegeling v 1200 m a = true ∧ kredietvergoedingMag .volgensRegeling v 1201 m a = false ∧ kredietvergoedingMag .volgensRegeling v 1200 m m = false ∧ kredietvergoedingMag .anders v 100 m a = false ∧
    kredietvergoedingMag (.nalatig false) v 100 m a = false ∧ kredietvergoedingMag (.nalatig true) v 100 m a = true ∧ kredietvergoedingMag .volgensRegeling (.vast (Datum.nr ⟨2025, 3, 1⟩)) 1400 m a = true := by decide +kernel

/-- **De hogere vergoeding bij grote kredieten staat art. 7:68 lid 3 toe, maar art. 7:76 lid 1 verbiedt haar naar de letter.** Art. 7:74 onder h zondert alleen die van lid 2 en 5 uit; lid 3 ontbreekt. De gewone vergoeding van hoogstens 1% telt niet als kredietvergoeding. -/
theorem art7_74_lid3Ontbreekt : let v : VervroegdeAflossing := { bedrag := 1000000, op := Datum.nr ⟨2026, 3, 2⟩, einde := Datum.nr ⟨2030, 3, 2⟩, kosten := 60000, krediet := 8000000, verlies := 60000, resterendeRente := 200000 }
    v.vergoeding = 60000 ∧ v.alsKredietvergoeding = 60000 ∧ Vergoedingsgrond.anders.toegelaten = false ∧ { v with krediet := 7000000 }.vergoeding = 10000 ∧ { v with krediet := 7000000 }.alsKredietvergoeding = 0 := by decide +kernel

/-! ## Bedingen die niet mogen (art. 7:77 en 7:78) -/

/-- Waarom een kredietgever alles ineens mag opeisen (art. 7:77 lid 1 onder c). -/
@[artikel "7:77" 1]
inductive Opeisingsgrond where
  /-- 1°: een vervallen termijn die op deze dag had moeten zijn betaald, en de ingebrekestelling. -/
  | achterstand (vervallen : Dag) (ingebreke : Option Ingebrekestelling)
  /-- 2°: de woonplaats in Nederland is verlaten, of dat gebeurt naar verwachting binnen enkele maanden. -/
  | vertrokken (verlaten binnenkort : Bool)
  /-- 3°: overleden, met gegronde reden om wanbetaling te verwachten. -/
  | overleden (gegrondeReden : Bool)
  /-- 4°: faillissement of schuldsanering. -/
  | insolvent
  /-- 5°: de zaak onder eigendomsvoorbehoud of pand is verduisterd. -/
  | verduisterd
  /-- 6°: bewust onjuiste inlichtingen; `anderBesluit`: anders was er geen of een andere overeenkomst. -/
  | onjuisteInlichtingen (bewust anderBesluit : Bool)
  /-- Iets anders, zoals ontslag of een lagere kredietscore. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:77 lid 1 onder c: doet deze grond zich op dag `op` voor? Bij achterstand ten minste twee maanden, en verzuim na een ingebrekestelling (art. 6:82). -/
@[artikel "7:77" 1]
def Opeisingsgrond.geldt (op : Dag) : Opeisingsgrond → Bool
  | .achterstand vervallen ingebreke => decide (maandenLater vervallen 2 ≤ op) && ingebreke.any fun i => i.verzuimVanaf.any (· ≤ op)
  | .vertrokken verlaten binnenkort => verlaten || binnenkort
  | .overleden reden => reden
  | .insolvent | .verduisterd => true
  | .onjuisteInlichtingen bewust anderBesluit => bewust && anderBesluit
  | .anders => false

/-- **Eén gemiste termijn is niet genoeg om de hele lening op te eisen.** Vervallen op 1 maart 2026: pas vanaf 1 mei, en alleen na een schriftelijke aanmaning waarvan de termijn om is. Ontslag is nooit een grond. -/
theorem art7_77_tweeMaanden (op : Dag) : let brief : Ingebrekestelling := .aanmaning .schriftelijk ⟨some (Datum.nr ⟨2026, 4, 1⟩), Datum.nr ⟨2026, 4, 1⟩, false, none⟩ (Datum.nr ⟨2026, 4, 15⟩) true; let g (i : Option Ingebrekestelling) : Opeisingsgrond := .achterstand (Datum.nr ⟨2026, 3, 1⟩) i
    (g (some brief)).geldt (Datum.nr ⟨2026, 5, 1⟩) = true ∧ (g (some brief)).geldt (Datum.nr ⟨2026, 4, 30⟩) = false ∧ (g none).geldt (Datum.nr ⟨2026, 9, 1⟩) = false ∧ (g (some (.aanmaning .mondeling ⟨some (Datum.nr ⟨2026, 4, 1⟩), Datum.nr ⟨2026, 4, 1⟩, false, none⟩ (Datum.nr ⟨2026, 4, 15⟩) true))).geldt (Datum.nr ⟨2026, 5, 1⟩) = false ∧
    (Opeisingsgrond.achterstand (Datum.nr ⟨2026, 1, 1⟩) (some brief)).geldt (Datum.nr ⟨2026, 4, 15⟩) = false ∧
    Opeisingsgrond.anders.geldt op = false ∧ [Opeisingsgrond.vertrokken true false, .vertrokken false true, .overleden true, .insolvent, .verduisterd, .onjuisteInlichtingen true true].all (·.geldt op) = true ∧
    [Opeisingsgrond.vertrokken false false, .overleden false, .onjuisteInlichtingen false true, .onjuisteInlichtingen true false].any (·.geldt op) = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-- Op de eerste dag van het verzuim kan de kredietgever al opeisen, als de termijn dan twee maanden oud is. -/
theorem art7_77_eersteVerzuimdag : let g : Opeisingsgrond := .achterstand (Datum.nr ⟨2026, 1, 1⟩) (some (.aanmaning .schriftelijk ⟨some (Datum.nr ⟨2026, 4, 1⟩), Datum.nr ⟨2026, 4, 1⟩, false, none⟩ (Datum.nr ⟨2026, 4, 15⟩) true))
    g.geldt (Datum.nr ⟨2026, 4, 16⟩) = true ∧ g.geldt (Datum.nr ⟨2026, 4, 15⟩) = false := by decide +kernel

/-- Het huishouden van wie bij een gemeentelijke kredietbank leent, met het netto maandinkomen (art. 7:77 lid 2 en 7:79 lid 2 onder a). -/
@[artikel "7:77" 2, artikel "7:79" 2]
inductive Kredietbankklant where
  /-- 1°: echtgenoten of partners, met hun gezamenlijke inkomen. -/ | samen (inkomen : Nat)
  /-- 2° -/ | alleenstaandeOuder (inkomen : Nat)
  /-- 3° -/ | alleenstaande (inkomen : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:77 lid 2 onder a en 7:79 lid 2 onder a: is het inkomen laag genoeg? `norm`: de bijstandsnorm voor gehuwden van art. 21 onder b Participatiewet; een ouder alleen 90%, een alleenstaande 70%. -/
@[artikel "7:77" 2, artikel "7:79" 2]
def Kredietbankklant.laagInkomen (norm : Nat) : Kredietbankklant → Bool
  | .samen i => decide (i ≤ norm)
  | .alleenstaandeOuder i => decide (100 * i ≤ 90 * norm)
  | .alleenstaande i => decide (100 * i ≤ 70 * norm)

vereist Participatiewet art "21" voor Kredietbankklant.laagInkomen omdat "art. 7:77 lid 2 en 7:79 lid 2: de norm voor gehuwden (onder b)"
vereist Participatiewet art "3" voor Kredietbankklant omdat "art. 7:77 lid 2 en 7:79 lid 2: echtgenoten en geregistreerde partners"
vereist Participatiewet art "4" voor Kredietbankklant omdat "art. 7:77 lid 2 en 7:79 lid 2: alleenstaande en alleenstaande ouder"

/-- Art. 7:77 lid 2 en 7:79 lid 2: mag een gemeentelijke kredietbank het loon en andere zaken als zekerheid nemen? Bij een laag inkomen of een saneringskrediet. -/
@[artikel "7:77" 2, artikel "7:79" 2]
def kredietbankUitgezonderd (gemeentelijkeKredietbank : Bool) (klant : Kredietbankklant) (norm : Nat) (saneringskrediet : Bool) : Bool := gemeentelijkeKredietbank && (klant.laagInkomen norm || saneringskrediet)

/-- **Alleen de gemeentelijke kredietbank mag beslag op het loon laten afspreken, en alleen bij een laag inkomen of schuldsanering.** Bij een norm van € 2.000 ligt de grens voor een alleenstaande op € 1.400 en voor een alleenstaande ouder op € 1.800. -/
theorem art7_77_lid2_kredietbank (k : Kredietbankklant) (n : Nat) (s : Bool) : kredietbankUitgezonderd false k n s = false ∧ kredietbankUitgezonderd true k n true = true ∧
    [Kredietbankklant.samen 200000, .samen 200001, .alleenstaandeOuder 180000, .alleenstaandeOuder 180001, .alleenstaande 140000, .alleenstaande 140001].map (kredietbankUitgezonderd true · 200000 false) = [true, false, true, false, true, false] := by
  refine ⟨rfl, by simp [kredietbankUitgezonderd], by decide⟩

/-- Een beding in een kredietovereenkomst (art. 7:77 lid 1). -/
@[artikel "7:77" 1]
inductive Consumentenkredietbeding where
  /-- a: eenzijdig de vergoeding verhogen (`vergoeding`) of andere verplichtingen verzwaren. `toegelatenVerhoging`: een verhoging die art. 7:76 toelaat. -/
  | eenzijdigVerzwaren (vergoeding toegelatenVerhoging : Bool)
  /-- b: verplicht een andere overeenkomst sluiten. 1°: de consument kiest uitdrukkelijk zelf met wie; 2°: een betaalrekening bij de kredietgever waardoor de betalingen lopen. -/
  | andereOvereenkomst (kiestZelf betaalrekeningVoorKrediet : Bool)
  /-- c: vervroegd alles opeisen; `buitenDeLijst`: ook in andere gevallen dan die van `Opeisingsgrond`. -/
  | vervroegdOpeisen (buitenDeLijst : Bool)
  /-- d: loon of een uitkering overdragen, bezwaren of onherroepelijk laten innen; `kredietbank`: de uitzondering van lid 2. -/
  | loonOverdragen (kredietbank : Bool)
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "475c" lid 1 voor Consumentenkredietbeding omdat "art. 7:77 lid 1 onder d: de uitkeringen onder b–i"

/-- Bij welke regel van art. 7:75 het beding hoort. -/
@[artikel "7:75" 1, artikel "7:77" 1]
def Consumentenkredietbeding.regel : Consumentenkredietbeding → Kredietbeschermingsregel
  | .eenzijdigVerzwaren v _ => .art77a v
  | .andereOvereenkomst .. => .art77b
  | .vervroegdOpeisen _ => .art77c
  | .loonOverdragen _ => .art77d

/-- Art. 7:77: staat de wet het beding toe? -/
@[artikel "7:77" 1, artikel "7:77" 2]
def Consumentenkredietbeding.toegelaten : Consumentenkredietbeding → Bool
  | .eenzijdigVerzwaren v toegelaten => v && toegelaten
  | .andereOvereenkomst zelf rekening => zelf || rekening
  | .vervroegdOpeisen buiten => !buiten
  | .loonOverdragen kredietbank => kredietbank

/-- Art. 7:77 met 7:75 en 7:83: het gevolg van het beding. De regel beschermt de consument, dus is het vernietigbaar (art. 3:40 lid 2). -/
@[artikel "7:77" 1, artikel "7:83"]
def Consumentenkredietbeding.gevolg (b : Consumentenkredietbeding) (k : Krediet) (kredietsom : Nat) (binnenDrieMaanden : Bool := false) : Geldigheid := if b.regel.geldt k kredietsom binnenDrieMaanden then halfdwingend true b.toegelaten else .geldig

/-- **"U sluit ook onze verzekering af" en "bij ontslag moet u alles terugbetalen" gelden niet**, tenzij je zelf mag kiezen bij wie je je verzekert. Bij een lening van € 50.000 mag de bank wel ruimere gronden om op te eisen afspreken, maar nog steeds geen loon laten overdragen. -/
theorem art7_77_verzekering (d : Dag) (r : Bool) : let k : Krediet := { gesloten := d }
    (Consumentenkredietbeding.andereOvereenkomst false false).gevolg k 100000 = .vernietigbaar ∧ (Consumentenkredietbeding.andereOvereenkomst true false).gevolg k 100000 = .geldig ∧ (Consumentenkredietbeding.andereOvereenkomst false true).gevolg k 100000 = .geldig ∧ (Consumentenkredietbeding.vervroegdOpeisen true).gevolg k 100000 = .vernietigbaar ∧
    (Consumentenkredietbeding.vervroegdOpeisen true).gevolg k 5000000 = .geldig ∧ (Consumentenkredietbeding.vervroegdOpeisen false).gevolg k 100000 = .geldig ∧ (Consumentenkredietbeding.loonOverdragen false).gevolg k 5000000 = .vernietigbaar ∧ (Consumentenkredietbeding.loonOverdragen true).gevolg k 100000 = .geldig ∧
    (Consumentenkredietbeding.eenzijdigVerzwaren true false).gevolg k 5000000 = .vernietigbaar ∧ (Consumentenkredietbeding.eenzijdigVerzwaren true true).gevolg k 100000 = .geldig ∧ (Consumentenkredietbeding.eenzijdigVerzwaren false r).gevolg k 100000 = .vernietigbaar ∧ (Consumentenkredietbeding.eenzijdigVerzwaren false r).gevolg k 5000000 = .geldig ∧
    (Consumentenkredietbeding.loonOverdragen false).gevolg k 100000 true = .geldig := by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Aan wie de consument volmacht geeft om krediet te sluiten (art. 7:78 lid 1). -/
@[artikel "7:78" 1]
inductive Kredietgevolmachtigde where
  | kredietgever | leverancier | kredietbemiddelaar
  /-- Iemand die bij een van hen werkt. -/ | medewerker
  /-- Iemand anders, zoals een partner. -/ | ander
  deriving DecidableEq, Repr

/-- Art. 7:78: is de volmacht mogelijk? -/
@[artikel "7:78" 1, artikel "7:78" 2]
def Kredietgevolmachtigde.volmachtMogelijk (g : Kredietgevolmachtigde) (onherroepelijk : Bool) : Bool := g == .ander && !onherroepelijk

/-- **De autoverkoper kan niet namens jou de lening tekenen, je partner wel**, zolang je de volmacht kunt intrekken. -/
theorem art7_78_verkoper (o : Bool) : [Kredietgevolmachtigde.kredietgever, .leverancier, .kredietbemiddelaar, .medewerker].any (·.volmachtMogelijk o) = false ∧ Kredietgevolmachtigde.ander.volmachtMogelijk false = true ∧ Kredietgevolmachtigde.ander.volmachtMogelijk true = false := by cases o <;> decide

/-- Art. 7:78 met art. 3:40 lid 2: wat een volmacht om krediet te sluiten waard is. Geldt art. 7:78 niet voor dit krediet (art. 7:75), zoals bij effectenkrediet of betaling binnen drie maanden, dan staat het niet aan de volmacht in de weg. Een volmacht verlenen is een eenzijdige handeling, dus is zij nietig, ook al beschermt de bepaling alleen de consument; vernietigbaar is alleen een meerzijdige handeling, zoals een beding (art. 7:77).
Leeskeuze: ook een onherroepelijke volmacht aan een ander is helemaal nietig. Andere lezing: alleen de onherroepelijkheid valt weg, en de consument kan de volmacht intrekken (art. 3:41). -/
@[artikel "7:75" 2, artikel "7:75" 3, artikel "7:78" 1, artikel "7:78" 2]
def Kredietgevolmachtigde.volmacht (g : Kredietgevolmachtigde) (onherroepelijk : Bool) (k : Krediet) (kredietsom : Nat) (binnenDrieMaanden : Bool := false) : Geldigheid :=
  if !Kredietbeschermingsregel.art78.geldt k kredietsom binnenDrieMaanden || g.volmachtMogelijk onherroepelijk then .geldig else ({ beschermtEenPartij := true } : Wetsstrijd).gevolg .eenzijdigGericht

/-- **Een volmacht aan de autoverkoper bestaat niet; de klant hoeft haar niet te vernietigen.** Een verboden beding geldt juist wel, tot de klant het vernietigt. -/
theorem art7_78_nietig (o : Bool) (d : Dag) : let k : Krediet := { gesloten := d }
    [Kredietgevolmachtigde.kredietgever, .leverancier, .kredietbemiddelaar, .medewerker].map (·.volmacht o k 100000) = [.nietig, .nietig, .nietig, .nietig] ∧ Kredietgevolmachtigde.ander.volmacht false k 100000 = .geldig ∧ Kredietgevolmachtigde.ander.volmacht true k 100000 = .nietig ∧
    (Consumentenkredietbeding.loonOverdragen false).gevolg k 100000 = .vernietigbaar := by cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Bij een krediet van twee maanden of bij beleggen met geleend geld verbiedt art. 7:78 de volmacht niet**: van deze afdeling gelden dan alleen art. 7:76 en 7:77 lid 1 onder a, of niets (art. 7:75 lid 2 en 3). Dat het krediet kort is, volgt al uit de dag waarop het terug moet zijn: gesloten op 2 maart 2026, dan tot en met 2 juni; gesloten op 28 februari, dan tot en met 28 mei. Boven € 40.000 geldt het verbod gewoon. -/
theorem art7_78_kortKrediet (g : Kredietgevolmachtigde) (o : Bool) (d : Dag) : let k : Krediet := { gesloten := d }
    g.volmacht o k 100000 true = .geldig ∧ g.volmacht o { k with vorm := .effectenkrediet } 100000 = .geldig ∧ Kredietgevolmachtigde.leverancier.volmacht o k 100000 = .nietig ∧ Kredietgevolmachtigde.leverancier.volmacht o k 5000000 = .nietig ∧
    [Datum.mk 2026 5 2, ⟨2026, 6, 2⟩, ⟨2026, 6, 3⟩].map (fun t => Kredietgevolmachtigde.leverancier.volmacht o { gesloten := Datum.nr ⟨2026, 3, 2⟩, terugUiterlijk := some t.nr } 100000) = [.geldig, .geldig, .nietig] ∧
    [Datum.mk 2026 5 28, ⟨2026, 5, 29⟩, ⟨2026, 5, 31⟩].map (fun t => Kredietgevolmachtigde.leverancier.volmacht o { gesloten := Datum.nr ⟨2026, 2, 28⟩, terugUiterlijk := some t.nr } 100000) = [.geldig, .nietig, .nietig] := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-! ## Zekerheid op spullen (art. 7:79–7:81) -/

/-- De zekerheid die de kredietgever op een zaak wil (art. 7:79 lid 1). -/
@[artikel "7:79" 1]
inductive Kredietzekerheid where
  /-- Een pandrecht, op deze manier gevestigd. -/ | pand (v : Pandvestiging)
  | eigendomsvoorbehoud
  deriving DecidableEq, Repr

/-- Art. 7:79: mag deze zekerheid? Stil pand (art. 3:237) en eigendomsvoorbehoud alleen op de zaak die met het krediet is gekocht of in gebruik gegeven, of bij een kredietbank volgens lid 2. Vuistpand noemt de bepaling niet. Art. 7:80 lid 3: voor zekerheid die een tenietgegane zaak vervangt (`vervangend`), geldt art. 7:79 niet. -/
@[artikel "7:79" 1, artikel "7:79" 2, artikel "7:80" 3]
def Kredietzekerheid.mag (z : Kredietzekerheid) (gefinancierdeZaak kredietbank : Bool) (vervangend : Bool := false) : Bool := match z with
  | .pand .stil | .eigendomsvoorbehoud => gefinancierdeZaak || kredietbank || vervangend
  | .pand _ => true

/-- **De bank mag de auto die zij financiert als zekerheid nemen, niet de inboedel.** Een sieraad afgeven kan wel. En wie alleen geld leent, kan geen eigendom voorbehouden: dat laat ook art. 3:92 lid 2 niet toe. -/
theorem art7_79_inboedel (f k : Bool) : (Kredietzekerheid.pand .stil).mag true false = true ∧ (Kredietzekerheid.pand .stil).mag false false = false ∧ Kredietzekerheid.eigendomsvoorbehoud.mag false false = false ∧ Kredietzekerheid.eigendomsvoorbehoud.mag f true = true ∧
    (Kredietzekerheid.pand (.inMacht false)).mag f k = true ∧ Voorbehoudvordering.anders.geldig = false ∧ Voorbehoudvordering.geleverdeZaken.geldig = true := by cases f <;> cases k <;> decide

/-- De verpande of voorbehouden zaak is beschadigd of weg, en er komt een vergoeding (art. 7:80). -/
@[artikel "7:80" 1, artikel "7:80" 2, artikel "7:80" 4]
structure Kredietvergoedingspand where
  /-- Lid 1: de zaak is geheel tenietgegaan. -/
  geheelWeg : Bool := true
  /-- Lid 2 onder a: de consument stelde gelijkwaardige vervangende zekerheid. -/
  vervangendeZekerheid : Bool := false
  kredietsom : Nat
  afgelost : Nat
  uitkering : Nat
  deriving DecidableEq, Repr

/-- Art. 7:80 lid 1, 2 en 4: rust er pand op de vergoeding? Alleen bij een geheel verloren zaak, tot vervangende zekerheid is gesteld of drie vierde is afgelost. -/
@[artikel "7:80" 1, artikel "7:80" 2, artikel "7:80" 4]
def Kredietvergoedingspand.bestaat (p : Kredietvergoedingspand) : Bool := p.geheelWeg && !p.vervangendeZekerheid && decide (4 * p.afgelost < 3 * p.kredietsom)

/-- Wat de kredietgever van de uitkering krijgt: is er pand, dan volgens art. 3:229, anders niets. -/
@[artikel "7:80" 1]
def Kredietvergoedingspand.voorKredietgever (p : Kredietvergoedingspand) : Nat := if p.bestaat then (art3_229_uitkering p.uitkering (p.kredietsom - p.afgelost) 0).1 else 0

/-- Art. 7:80 lid 3: is het innen goed gemeld? Terstond, schriftelijk en met de mededeling dat vervangende zekerheid mogelijk is. -/
@[artikel "7:80" 3]
def art7_80_lid3_gemeld (terstond schriftelijk zekerheidGenoemd : Bool) : Bool := terstond && schriftelijk && zekerheidGenoemd

/-- **Is de auto total loss, dan gaat de verzekering eerst naar de bank; bij een deuk krijgt de eigenaar het geld.** Zonder deze regel zou de bank ook bij een deuk pand hebben (art. 3:229). -/
theorem art7_80_totalLoss : let p : Kredietvergoedingspand := { kredietsom := 1000000, afgelost := 200000, uitkering := 600000 }
    p.voorKredietgever = 600000 ∧ { p with geheelWeg := false }.voorKredietgever = 0 ∧ (art3_229_uitkering 600000 800000 0).1 = 600000 ∧ { p with vervangendeZekerheid := true }.voorKredietgever = 0 ∧ { p with afgelost := 750000 }.voorKredietgever = 0 ∧ { p with afgelost := 749999 }.voorKredietgever = 250001 ∧
    { p with uitkering := 900000 }.voorKredietgever = 800000 ∧ art7_80_lid3_gemeld true true true = true ∧ art7_80_lid3_gemeld true true false = false ∧ art7_80_lid3_gemeld false true true = false ∧ art7_80_lid3_gemeld true false true = false := by decide

/-- **Is de gefinancierde auto total loss, dan mag de klant zijn inboedel verpanden om de uitkering zelf te krijgen**, ook al had de bank dat pand bij het sluiten niet mogen vragen. -/
theorem art7_80_lid3_vervanging : (Kredietzekerheid.pand .stil).mag false false = false ∧ (Kredietzekerheid.pand .stil).mag false false true = true ∧ Kredietzekerheid.eigendomsvoorbehoud.mag false false true = true ∧
    ({ kredietsom := 1000000, afgelost := 200000, uitkering := 600000, vervangendeZekerheid := (Kredietzekerheid.pand .stil).mag false false true } : Kredietvergoedingspand).voorKredietgever = 0 := by decide

/-- De kredietgever wil de zaak terug (art. 7:81). -/
@[artikel "7:81" 1, artikel "7:81" 2]
structure Zaakopeising where
  gronden : List Opeisingsgrond := []
  /-- Art. 7:91: de rechter beval voorlopige teruggave. -/
  bevelArt91 : Bool := false
  kredietsom : Nat
  afgelost : Nat
  doorlopend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:81: kan hij op dag `op` afgifte vorderen? Niet meer als meer dan drie vierde is afgelost, behalve bij doorlopend krediet. -/
@[artikel "7:81" 1, artikel "7:81" 2]
def Zaakopeising.mogelijk (z : Zaakopeising) (op : Dag) : Bool := (z.bevelArt91 || z.gronden.any (·.geldt op)) && (z.doorlopend || decide (4 * z.afgelost ≤ 3 * z.kredietsom))

/-- **Wie driekwart van zijn auto heeft afbetaald, raakt hem niet meer kwijt.** Bij precies driekwart kan het nog net, terwijl het pand op een verzekeringsuitkering dan al weg is: art. 7:80 zegt "heeft afgelost", art. 7:81 "meer dan". -/
theorem art7_81_driekwart (op : Dag) : let z : Zaakopeising := { gronden := [.insolvent], kredietsom := 1000000, afgelost := 750000 }
    z.mogelijk op = true ∧ { z with afgelost := 750001 }.mogelijk op = false ∧ { z with afgelost := 750001, doorlopend := true }.mogelijk op = true ∧ { z with gronden := [.anders] }.mogelijk op = false ∧ { z with gronden := [], bevelArt91 := true }.mogelijk op = true ∧
    ({ kredietsom := 1000000, afgelost := 750000, uitkering := 1 } : Kredietvergoedingspand).bestaat = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Ontbinden alleen door de rechter (art. 7:82 en 7:83) -/

/-- Art. 7:82: de dag waarop een krediet wegens wanbetaling is ontbonden. Alleen door de rechter, of door terugnemen van de zaak volgens art. 7:90 (`teruggenomen`). Buiten deze afdeling geldt art. 6:267. -/
@[artikel "7:82"]
def art7_82_ontbondenOp (geldt : Bool) (w : Ontbindingswijze) (teruggenomen : Option Dag := none) : Option Dag := if geldt then (match w with | .uitspraak d => some d | _ => teruggenomen) else w.op

/-- Art. 7:83: het gevolg van een beding dat ten nadele van de consument van een regel van deze afdeling afwijkt die voor zijn krediet geldt. `binnenDrieMaanden`: zoals bij `Kredietbeschermingsregel.geldt`; dan gelden alleen art. 7:76 en 7:77 lid 1 onder a (art. 7:75 lid 2). -/
@[artikel "7:75" 2, artikel "7:83"]
def Kredietbeschermingsregel.beding (r : Kredietbeschermingsregel) (k : Krediet) (kredietsom : Nat) (tenNadele : Bool) (binnenDrieMaanden : Bool := false) : Geldigheid := if r.geldt k kredietsom binnenDrieMaanden then halfdwingend tenNadele false else .geldig

/-- **Een brief van de bank beëindigt je lening niet; bij een bedrijf wel** (art. 6:267). Afspreken dat het toch per brief kan, is vernietigbaar. -/
theorem art7_82_brief (d : Dag) : let brief : Ontbindingswijze := .verklaring .schriftelijk ⟨some d, d, false, none⟩
    art7_82_ontbondenOp true brief = none ∧ art7_82_ontbondenOp false brief = some d ∧ art7_82_ontbondenOp true (.uitspraak d) = some d ∧ art7_82_ontbondenOp true brief (some d) = some d ∧
    Kredietbeschermingsregel.art82.beding { gesloten := d } 5000000 true = .vernietigbaar ∧ Kredietbeschermingsregel.art82.beding { gesloten := d } 5000000 false = .geldig ∧ Kredietbeschermingsregel.art81.beding { gesloten := d } 5000000 true = .geldig := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [art7_82_ontbondenOp, Ontbindingswijze.op, Verklaringsvorm.voldoet, Bezorging.werktOp]

/-- **Bij een flitskrediet van twee maanden mag de bank wel afspreken dat zij per brief kan ontbinden**: art. 7:82 geldt daar niet. Van de maximale rente kan zij ook dan niet afwijken. -/
theorem art7_83_kortKrediet (d : Dag) : let k : Krediet := { gesloten := d }
    Kredietbeschermingsregel.art82.beding k 100000 true true = .geldig ∧ Kredietbeschermingsregel.art82.beding k 100000 true = .vernietigbaar ∧ Kredietbeschermingsregel.art76.beding k 100000 true true = .vernietigbaar ∧ (Kredietbeschermingsregel.art77a false).beding k 100000 true true = .vernietigbaar ∧
    [Kredietbeschermingsregel.art77b, .art77c, .art77d, .art78, .art79, .art80, .art81].all (fun r => r.beding k 100000 true true == .geldig) = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
