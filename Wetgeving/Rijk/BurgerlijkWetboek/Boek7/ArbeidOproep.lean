import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidNietWerken

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: oproepwerk en onvoorspelbare werktijden (art. 7:628a en 7:628b)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Een tijdstip is een aantal minuten (`tijdstip`), een arbeidsomvang een aantal minuten per week.

**Lezingen.**
1. *Vier dagen (7:628a lid 2 en 3).* Vier maal 24 uur, geteld vanaf het tijdstip van de bekendmaking, omdat lid 4 de termijn tot 24 uur laat verkorten. Precies vier dagen ervoor is op tijd, ook om in te trekken. Andere lezing: vier hele kalenderdagen tussen de dag
   van de oproep en de dag van het werk.
2. *De vorm van intrekken (lid 3, tweede zin).* Een mondelinge intrekking of wijziging bevrijdt de werkgever niet: het loon van de oproep blijft verschuldigd, ook als zij op tijd was. De werknemer hoeft dan wel niet te komen, want de vorm beschermt hem. De wet noemt geen gevolg. Andere lezing: dan telt alleen of zij op tijd was.
3. *Twaalf maanden (lid 5).* Alleen de tijd waarin een arbeidsovereenkomst liep, telt; de tussenpozen niet ("samengeteld"). Geteld wordt zoals in `ArbeidNietWerken.lean` (lezing 2): zes en zes maanden zijn er twaalf. Overlapt een eerder begonnen overeenkomst de volgende, ook met een dag, dan is er geen tussenpoos en tellen zij samen; een dag telt maar een keer. Andere lezing daarvan: overlappende overeenkomsten volgen elkaar niet op.
   Andere lezing: de tussenpozen tellen mee, zoals in 7:668a lid 1 onder a, maar daar staat dat erbij.
4. *Gemiddelde omvang (lid 5).* De minuten van de twaalf maanden gedeeld door de dagen van de arbeidsovereenkomst in die tijd, per week, naar boven op hele minuten. Een aanbod haalt het gemiddelde precies als het dat aantal haalt (`gemiddeldeWeek_grens`).
5. *Vaste arbeidsomvang (lid 5).* Een omvang die volgens lid 9 onder a geen oproepovereenkomst oplevert. Andere lezing: elk vast aantal uren, ook per jaar zonder gespreid loon.
6. *Niet nagekomen (lid 8).* "Gedurende de periode waarin de werkgever de verplichting … niet is nagekomen": de plicht van elk jaar staat op zichzelf en blijft open tot er een aanbod is dat haar vervult. Het recht begint op de dag na de maand van lid 5. Staan er meer jaren open, dan telt het hoogste gemiddelde; een later jaar met
   minder uren verlaagt dus niets. Een aanbod voor een later jaar vervult ook de oudere plicht als de omvang daarvoor groot genoeg is. Andere lezingen: alleen het laatste jaar telt; of het recht begint op de uiterste ingangsdag. 
   Een aanbod vervult de plicht vanaf de dag waarop het is gedaan, ook als het te laat komt. Gaat de vaste omvang later in dan lid 5 toelaat, dan vervult het de plicht pas vanaf die ingang: tot dan heeft de werknemer nog niet wat hij had moeten hebben. Dat geldt voor elk jaar gelijk. Andere lezingen: zo'n aanbod telt nooit, of
   juist meteen.
   Er is alleen recht op dagen waarop een arbeidsovereenkomst loopt. Wat de werknemer in een week meer werkt dan het gemiddelde, blijft gewoon verschuldigd.
7. *Ten hoogste een maand of een jaar (lid 9).* In dagen: 31 en 366.
8. *Seizoenswerk (lid 11).* De cao zet lid 2, 3 en 5 alle drie opzij. Andere lezing: zij mag ook een deel kiezen. De verwijzing in 7:628b lid 3 naar lid 11 raakt daar alleen lid 2 en 3.
9. *Korter dan 24 uur (lid 4).* Zo'n beding is ook in een cao in zijn geheel vernietigbaar; na vernietiging geldt weer vier dagen. Andere lezing: dan blijft 24 uur over.
10. *Langer de tijd om te aanvaarden (lid 5).* De werkgever mag meer dan een maand geven, want lid 12 verbiedt alleen nadeel. Andere lezing: de maand is vast.
11. *Afwijken van 7:628b.* Lid 3 noemt art. 7:628a lid 12 niet en het artikel zegt zelf niets over afwijken. Wij houden het voor dwingend ten gunste van de werknemer, omdat lid 2 zegt dat hij "slechts" op de opgegeven dagen en uren kan worden verplicht; zie `BEVINDINGEN.md`. Andere lezing: regelend recht.
12. *De loonstrook (7:626 lid 2).* Of het een oproepovereenkomst is, wordt beoordeeld op de dag van de voldoening, want de opgave hoort "bij elke voldoening". Andere lezing: op de dagen waarover het loon is berekend.
13. *Deels buiten de opgegeven uren (7:628b lid 2).* Valt een oproep niet geheel binnen de opgegeven dagen en uren, dan hoeft de werknemer aan die oproep geen gehoor te geven. Andere lezing: alleen niet voor de uren die erbuiten vallen.
14. *Gedeeltelijk intrekken (7:628a lid 3).* Wat blijft staan, is vanaf dan de oproep. Lezing 13 geldt dus voor die delen samen: vielen alleen de ingetrokken uren buiten de opgegeven uren, dan moet hij komen; valt een van de delen erbuiten, dan niet. Andere tijdstippen zijn een nieuwe oproep, die zelf op tijd moet zijn.

**Invoer.** Of de tijdstippen "geheel of grotendeels onvoorspelbaar" zijn, of de werkgevers elkaars opvolger zijn, en wat een maatregel van bestuur volgens lid 10 zegt (niet gezocht). Tot wanneer het loon van een uitzendkracht is uitgesloten (7:691 lid 7), volgt uit `Uitzendgeval.uitzendweg` in `Uitzendovereenkomst.lean`. De dagen en uren van 7:655 lid 1 onder i
staan in `Referentievenster`; de opgave zelf hoort bij 7:655.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer is het een oproepovereenkomst (art. 7:628a lid 9 en 10) -/

/-- De tijdseenheid waarover een aantal uren is afgesproken. -/
@[artikel "7:628a" 9]
inductive Tijdseenheid where
  | dagen (n : Nat) | maanden (n : Nat)
  deriving DecidableEq, Repr

/-- "ten hoogste een maand" (`maanden := 1`, 31 dagen) of "ten hoogste een jaar" (`maanden := 12`, 366 dagen). -/
@[artikel "7:628a" 9]
def Tijdseenheid.tenHoogste (maanden dagen : Nat) : Tijdseenheid → Bool
  | .dagen n => decide (n ≤ dagen)
  | .maanden n => decide (n ≤ maanden)

/-- Hoe de omvang van de arbeid is vastgelegd. -/
@[artikel "7:628a" 9]
inductive Urenvastlegging where
  /-- Niet "als één aantal uren": bijvoorbeeld nul uren, of een minimum en een maximum. -/
  | geenEenAantal
  /-- "één aantal uren per tijdseenheid". `loonGespreid`: "het recht op loon van de werknemer [is] gelijkmatig … gespreid over die tijdseenheid". -/
  | eenAantal (per : Tijdseenheid) (loonGespreid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 9 onder a: is de omvang vastgelegd per ten hoogste een maand, of per ten hoogste een jaar met gelijk gespreid loon? Zo niet, dan is het een oproepovereenkomst. -/
@[artikel "7:628a" 9]
def Urenvastlegging.vast : Urenvastlegging → Bool
  | .geenEenAantal => false
  | .eenAantal per gespreid => per.tenHoogste 1 31 || (per.tenHoogste 12 366 && gespreid)

/-- Een functie die een cao of regeling heeft aangewezen omdat zij van het seizoen afhangt (art. 7:628a lid 11). -/
@[artikel "7:628a" 11]
structure Seizoensfunctie where
  bron : Afspraakbron := .cao
  aangewezen : Bool := true
  /-- "als gevolg van klimatologische of natuurlijke omstandigheden" maar een deel van het jaar mogelijk. -/
  doorKlimaatOfNatuur : Bool := true
  /-- Hoeveel maanden per jaar de functie kan worden uitgeoefend. -/
  maandenPerJaar : Nat
  /-- Hoeveel maanden per jaar dezelfde werknemer zulke functies aansluitend kan uitoefenen. -/
  aansluitendDezelfde : Nat := maandenPerJaar
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 11: kunnen lid 2, 3 en 5 voor deze functie opzij worden gezet? -/
@[artikel "7:628a" 11]
def Seizoensfunctie.uitgezonderd (s : Seizoensfunctie) : Bool := collectieveBronnen.contains s.bron && s.aangewezen && s.doorKlimaatOfNatuur && decide (s.maandenPerJaar ≤ 9) && decide (s.aansluitendDezelfde ≤ 9)

/-- Wat over de werktijd is afgesproken. -/
@[artikel "7:628a" 1, artikel "7:628a" 9, artikel "7:628b" 1]
structure Werktijdafspraak where
  uren : Urenvastlegging := .geenEenAantal
  /-- De overeengekomen arbeidsomvang in minuten per week; `none`: er is geen omvang overeengekomen. -/
  weekminuten : Option Nat := none
  /-- "de tijdstippen waarop de arbeid moet worden verricht" zijn vastgelegd. -/
  tijdstippenVastgelegd : Bool := false
  /-- Een uitsluiting van het loon volgens art. 7:628 lid 5 of 7, of volgens art. 7:691 lid 7. -/
  uitsluiting : Option Loonuitsluitingsweg := none
  /-- Lid 10: wat een maatregel van bestuur over dit geval zegt; `none`: niets. -/
  volgensMaatregel : Option Bool := none
  /-- Art. 7:628b lid 1: de tijdstippen zijn "geheel of grotendeels onvoorspelbaar". -/
  onvoorspelbaar : Bool := false
  seizoen : Option Seizoensfunctie := none
  /-- Lid 4: een afgesproken kortere oproeptermijn in minuten, en waar die staat. -/
  termijnbeding : Option (Nat × Afspraakbron) := none
  /-- De werknemer heeft een vernietigbaar termijnbeding vernietigd. -/
  termijnVernietigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 9 en 10: is er op dag `op` sprake van een oproepovereenkomst? -/
@[artikel "7:628a" 9, artikel "7:628a" 10]
def Werktijdafspraak.oproep (w : Werktijdafspraak) (op : Dag) : Bool :=
  w.volgensMaatregel.getD (!w.uren.vast || w.uitsluiting.any (·.werkt op))

/-- Welk lid van art. 7:628a geldt op dag `op`? Voor onvoorspelbare werktijden alleen lid 2 tot en met 4 en lid 11 (art. 7:628b lid 3). Bij een aangewezen seizoensfunctie niet lid 2, 3 en 5. Lid 1 heeft nog een eigen weg (`art7_628a_lid1_geldt`). -/
@[artikel "7:628a" 2, artikel "7:628a" 3, artikel "7:628a" 5, artikel "7:628a" 11, artikel "7:628b" 1, artikel "7:628b" 3]
def Werktijdafspraak.geldt (w : Werktijdafspraak) (lid : Nat) (op : Dag) : Bool :=
  (w.oproep op || (w.onvoorspelbaar && [2, 3, 4, 11].contains lid)) && !(w.seizoen.any (·.uitgezonderd) && [2, 3, 5].contains lid)

/-- **Een vast aantal uren per week of maand is geen oproepcontract; per jaar alleen niet als het loon elke maand gelijk is.** Een nulurencontract en een min-maxcontract zijn het altijd. -/
theorem art7_628a_lid9_a : let o (u : Urenvastlegging) := ({ uren := u } : Werktijdafspraak).oproep 1
    o (.eenAantal (.dagen 7) false) = false ∧ o (.eenAantal (.maanden 1) false) = false ∧ o (.eenAantal (.dagen 31) false) = false ∧ o (.eenAantal (.dagen 32) false) = true ∧ o (.eenAantal (.maanden 2) false) = true ∧ o (.eenAantal (.maanden 2) true) = false ∧
    o (.eenAantal (.maanden 12) true) = false ∧ o (.eenAantal (.maanden 12) false) = true ∧ o (.eenAantal (.maanden 13) true) = true ∧ o (.eenAantal (.dagen 366) true) = false ∧ o (.eenAantal (.dagen 367) true) = true ∧ o .geenEenAantal = true := by decide

/-- **Is het loon zonder werk uitgesloten, dan is ook een contract voor vaste uren een oproepcontract, maar alleen zolang die uitsluiting werkt.** Na zes maanden houdt het vanzelf op. Een maatregel van bestuur kan anders bepalen. -/
theorem art7_628a_lid9_b : let w : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    w.oproep (Datum.nr ⟨2026, 6, 30⟩) = true ∧ w.oproep (Datum.nr ⟨2026, 7, 1⟩) = false ∧ { w with uitsluiting := none }.oproep (Datum.nr ⟨2026, 6, 30⟩) = false ∧
    { w with uitsluiting := some (.uitzendkracht (Datum.nr ⟨2026, 9, 1⟩)) }.oproep (Datum.nr ⟨2026, 7, 1⟩) = true ∧ { w with volgensMaatregel := some false }.oproep (Datum.nr ⟨2026, 6, 30⟩) = false ∧ { w with volgensMaatregel := some true }.oproep (Datum.nr ⟨2026, 7, 1⟩) = true := by decide +kernel

/-- **Strandpaviljoen: negen maanden per jaar mag, tien niet**, en wie daarna aansluitend ander seizoenswerk doet, valt er ook buiten. Het moet in een cao of regeling staan. Lid 1 blijft gelden. -/
theorem art7_628a_lid11_seizoen : let g (s : Seizoensfunctie) (lid : Nat) := ({ seizoen := some s } : Werktijdafspraak).geldt lid 1; let s : Seizoensfunctie := { maandenPerJaar := 9 }
    [1, 2, 3, 4, 5, 8].map (g s) = [true, false, false, true, false, true] ∧ g { s with maandenPerJaar := 10, aansluitendDezelfde := 9 } 2 = true ∧ g { s with aansluitendDezelfde := 10 } 2 = true ∧ g { s with bron := .schriftelijk } 2 = true ∧ g { s with bron := .bestuursorgaan } 2 = false ∧
    g { s with aangewezen := false } 2 = true ∧ g { s with doorKlimaatOfNatuur := false } 2 = true := by decide

/-- **Wie vaste uren heeft maar onvoorspelbare werktijden, krijgt de bescherming tegen late oproepen, niet het aanbod voor vaste uren en niet het minimum van drie uur.** Ook daar kan een cao seizoenswerk uitzonderen. -/
theorem art7_628b_lid3_leden : let w : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, onvoorspelbaar := true }
    (List.range 13).filter (w.geldt · 1) = [2, 3, 4, 11] ∧ (List.range 13).filter (({ w with seizoen := some { maandenPerJaar := 6 } }).geldt · 1) = [4, 11] ∧ (List.range 13).filter (({ w with onvoorspelbaar := false }).geldt · 1) = [] := by decide

/-- **De loonstrook moet kloppen met art. 7:628a lid 9 en 10, op de dag van betaling.** Staat er bij een nulurencontract dat het geen oproepovereenkomst is, dan voldoet de werkgever niet aan art. 7:626 lid 2. Was alleen het loon zes maanden uitgesloten, dan moet de strook van 30 juni "oproep" zeggen en die van 1 juli niet
(lezing 12). -/
theorem art7_626_lid2_oproep : let strook (oproep : Bool) : Loonstrook := { voorbeeldstrook with oproep := oproep }
    let goed (w : Werktijdafspraak) (voldoening : Dag) (vermeld : Bool) := art7_626_voldaan none (strook (w.oproep voldoening)) (some (strook vermeld, fun _ => true, .schriftelijk))
    let w : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    goed {} 1 false = false ∧ goed {} 1 true = true ∧ goed w (Datum.nr ⟨2026, 6, 30⟩) true = true ∧ goed w (Datum.nr ⟨2026, 7, 1⟩) true = false ∧ goed w (Datum.nr ⟨2026, 7, 1⟩) false = true := by decide +kernel

/-! ## Ten minste drie uur loon per keer (art. 7:628a lid 1) -/

/-- Art. 7:628a lid 1: geldt het minimum van drie uur? Bij minder dan 15 uur per week zonder vaste tijdstippen, "dan wel" bij een oproepovereenkomst. -/
@[artikel "7:628a" 1]
def art7_628a_lid1_geldt (w : Werktijdafspraak) (op : Dag) : Bool := (w.weekminuten.any (· < 15 * 60) && !w.tijdstippenVastgelegd) || w.geldt 1 op

/-- Art. 7:628a lid 1: over hoeveel minuten er loon is voor één periode waarin is gewerkt. Een periode van minder dan drie uur telt als drie uur. -/
@[artikel "7:628a" 1]
def art7_628a_lid1_minuten (geldt : Bool) (gewerkt : Nat) : Nat := if geldt && 0 < gewerkt then max 180 gewerkt else gewerkt

/-- Art. 7:628a lid 1: het loon over alle perioden op dag `op`. `loonVoor`: het loon waarop hij voor zoveel minuten aanspraak heeft, met toeslagen. -/
@[artikel "7:628a" 1]
def art7_628a_lid1_loon (w : Werktijdafspraak) (op : Dag) (loonVoor : Nat → Nat) (perioden : List Nat) : Nat := (perioden.map fun p => loonVoor (art7_628a_lid1_minuten (art7_628a_lid1_geldt w op) p)).sum

/-- **Twee keer een uur komen is zes uur loon.** Drie uur is drie uur, en wie niet komt, krijgt op deze grond niets. -/
theorem art7_628a_lid1_drieUur : let l := art7_628a_lid1_loon {} 1 (· * 25)
    l [60, 60] = 360 * 25 ∧ l [1] = 180 * 25 ∧ l [179] = 180 * 25 ∧ l [180] = 180 * 25 ∧ l [181] = 181 * 25 ∧ l [0] = 0 := by decide

/-- **Veertien uur per week zonder vaste tijden geeft het recht ook, vijftien uur niet.** Staan de tijden vast, dan alleen bij een oproepcontract. -/
theorem art7_628a_lid1_tweeWegen : let w (m : Option Nat) (t : Bool) : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, weekminuten := m, tijdstippenVastgelegd := t }
    art7_628a_lid1_geldt (w (some 899) false) 1 = true ∧ art7_628a_lid1_geldt (w (some 900) false) 1 = false ∧ art7_628a_lid1_geldt (w (some 899) true) 1 = false ∧ art7_628a_lid1_geldt (w none false) 1 = false ∧
    art7_628a_lid1_geldt { w (some 2400) true with uren := .geenEenAantal } 1 = true := by decide

/-! ## Oproepen en intrekken (art. 7:628a lid 2 tot en met 4) -/

/-- Een tijdstip, in minuten. -/
@[artikel "7:628a" 2]
def tijdstip (d : Dag) (uur : Nat) (minuut : Nat := 0) : Nat := d * 1440 + uur * 60 + minuut

/-- Hoe de werkgever iets laat weten. -/
@[artikel "7:628a" 2, artikel "7:628a" 3, artikel "7:628a" 5]
inductive Berichtvorm where
  | mondeling | schriftelijk | elektronisch
  deriving DecidableEq, Repr

/-- Wat de werkgever aan een oproep verandert: "ten dele dan wel volledig intrekt of de tijdstippen wijzigt". -/
@[artikel "7:628a" 3]
inductive Oproepwijziging where
  | geheelIngetrokken
  /-- Alleen deze delen van de oproep blijven staan: vanaf dit tijdstip, zoveel minuten. Bij een ingetrokken middenstuk zijn het er twee. -/
  | ingekort (delen : List (Nat × Nat))
  /-- Het werk is op een andere tijd. Die nieuwe tijd is een nieuwe `Oproep`. -/
  | verplaatst
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 4 en 12: hoe staat een beding over de oproeptermijn ervoor? Korter dan vier dagen mag alleen in een cao of regeling, en nooit korter dan 24 uur, ook niet in een cao (lezing 9). -/
@[artikel "7:628a" 4, artikel "7:628a" 12]
def art7_628a_lid4_beding (minuten : Nat) (bron : Afspraakbron) : Geldigheid :=
  (if 24 * 60 ≤ minuten then Arbeidsdwang.tenNadeleAlleen collectieveBronnen none else .nooitTenNadele).beding bron (decide (minuten < 4 * 1440))

/-- De oproeptermijn in minuten: vier dagen, of wat is afgesproken. Een vernietigbaar beding geldt tot de werknemer het vernietigt. -/
@[artikel "7:628a" 2, artikel "7:628a" 4]
def Werktijdafspraak.oproeptermijn (w : Werktijdafspraak) : Nat := match w.termijnbeding with
  | some (m, bron) => if art7_628a_lid4_beding m bron == .vernietigbaar && w.termijnVernietigd then 4 * 1440 else m
  | none => 4 * 1440

/-- Een oproep om te werken. -/
@[artikel "7:628a" 2, artikel "7:628a" 3]
structure Oproep where
  /-- Wanneer de tijdstippen zijn bekendgemaakt. -/
  bekendOp : Nat
  vorm : Berichtvorm := .elektronisch
  /-- Het tijdstip waarop de arbeid begint. -/
  aanvang : Nat
  /-- Hoe lang de arbeid volgens de oproep duurt, in minuten. -/
  duur : Nat
  /-- Een intrekking of wijziging: wanneer, hoe en wat. -/
  gewijzigd : Option (Nat × Berichtvorm × Oproepwijziging) := none
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 2: is de oproep "ten minste vier dagen van tevoren schriftelijk of elektronisch" bekendgemaakt? -/
@[artikel "7:628a" 2, artikel "7:628a" 4]
def Oproep.opTijd (o : Oproep) (termijn : Nat) : Bool := decide (o.bekendOp + termijn ≤ o.aanvang) && o.vorm != .mondeling

/-- Art. 7:628a lid 2: mag de werknemer de oproep weigeren omdat hij te laat of in de verkeerde vorm kwam? -/
@[artikel "7:628a" 2, artikel "7:628b" 3]
def Oproep.magWeigeren (o : Oproep) (w : Werktijdafspraak) : Bool := w.geldt 2 (o.aanvang / 1440) && !o.opTijd w.oproeptermijn

/-- Art. 7:628a lid 3: moet de werkgever na deze intrekking of wijziging het loon van de oproep betalen? Ja als zij "binnen vier dagen voor de aanvang" kwam, en ook als zij niet schriftelijk of elektronisch was (lezing 2). -/
@[artikel "7:628a" 3, artikel "7:628a" 4, artikel "7:628b" 3]
def Oproep.loonNaWijziging (o : Oproep) (w : Werktijdafspraak) : Bool :=
  w.geldt 3 (o.aanvang / 1440) && o.gewijzigd.any fun (op, vorm, _) => decide (o.aanvang < op + w.oproeptermijn) || vorm == .mondeling

/-- Art. 7:628a lid 3 met lid 1: het loon waarop hij door de gewijzigde oproep recht heeft: dat wat hij zou hebben "indien hij de arbeid overeenkomstig de oproep zou hebben verricht". Wat hij op andere tijden werkte, staat hierbuiten. -/
@[artikel "7:628a" 1, artikel "7:628a" 3]
def Oproep.loon (o : Oproep) (w : Werktijdafspraak) (loonVoor : Nat → Nat) : Nat := if o.loonNaWijziging w then art7_628a_lid1_loon w (o.aanvang / 1440) loonVoor [o.duur] else 0

/-- Een oproep voor dag 10 om 9 uur, voor twee uur, precies vier dagen ervoor. -/
def voorbeeldoproep : Oproep := { bekendOp := tijdstip 6 9, aanvang := tijdstip 10 9, duur := 120 }

/-- **Vier dagen van tevoren, en niet per telefoon.** Een minuut te laat is genoeg om te mogen weigeren. Bij een vast contract met voorspelbare tijden zegt lid 2 niets. -/
theorem art7_628a_lid2_vierDagen : let o := voorbeeldoproep
    o.magWeigeren {} = false ∧ { o with bekendOp := tijdstip 6 9 1 }.magWeigeren {} = true ∧ { o with vorm := .mondeling }.magWeigeren {} = true ∧ { o with vorm := .schriftelijk }.magWeigeren {} = false ∧
    { o with bekendOp := tijdstip 9 9 }.magWeigeren { uren := .eenAantal (.dagen 7) false } = false ∧ { o with bekendOp := tijdstip 9 9 }.magWeigeren { uren := .eenAantal (.dagen 7) false, onvoorspelbaar := true } = true := by decide

/-- **Wie te laat wordt afgebeld, krijgt zijn loon, en dat is ten minste drie uur.** Precies vier dagen ervoor afzeggen kost niets, een minuut later wel. Een telefoontje telt niet, hoe vroeg ook. Bij een vast contract met onvoorspelbare tijden is er geen minimum van drie uur. -/
theorem art7_628a_lid3_afbellen : let na (op : Nat) (v : Berichtvorm) (w : Werktijdafspraak) := ({ voorbeeldoproep with bekendOp := tijdstip 1 9, gewijzigd := some (op, v, .geheelIngetrokken) } : Oproep).loon w (· * 25)
    na (tijdstip 6 9) .elektronisch {} = 0 ∧ na (tijdstip 6 9 1) .elektronisch {} = 180 * 25 ∧ na (tijdstip 6 9 1) .schriftelijk {} = 180 * 25 ∧ na (tijdstip 3 9) .mondeling {} = 180 * 25 ∧ voorbeeldoproep.loon {} (· * 25) = 0 ∧
    na (tijdstip 9 9) .schriftelijk { uren := .eenAantal (.dagen 7) false, onvoorspelbaar := true } = 120 * 25 ∧ na (tijdstip 9 9) .schriftelijk { uren := .eenAantal (.dagen 7) false } = 0 := by decide

/-- **Of er een oproepovereenkomst is, hangt af van de dag van het werk.** Was het loon zes maanden uitgesloten, dan mag de werknemer een late oproep voor 30 juni weigeren en krijgt hij bij afbellen drie uur loon; voor 1 juli geldt art. 7:628a niet meer. Bij seizoenswerk uit de cao
mag late oproepen en afbellen wel. -/
theorem art7_628a_lid2_lid3_dag : let w : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    let o (d : Datum) : Oproep := { bekendOp := tijdstip (d.nr - 1) 9, aanvang := tijdstip d.nr 9, duur := 120, gewijzigd := some (tijdstip (d.nr - 1) 9, .elektronisch, .verplaatst) }; let strand : Werktijdafspraak := { seizoen := some { maandenPerJaar := 8 } }
    (o ⟨2026, 6, 30⟩).magWeigeren w = true ∧ (o ⟨2026, 7, 1⟩).magWeigeren w = false ∧ (o ⟨2026, 6, 30⟩).loon w (· * 25) = 180 * 25 ∧ (o ⟨2026, 7, 1⟩).loon w (· * 25) = 0 ∧
    (o ⟨2026, 6, 30⟩).magWeigeren strand = false ∧ (o ⟨2026, 6, 30⟩).loon strand (· * 25) = 0 := by decide +kernel

/-- **Een cao kan de termijn tot een dag verkorten, niet verder**, en de werkgever en de werknemer zelf kunnen dat niet. Een langere termijn mag altijd. -/
theorem art7_628a_lid4_eenDag : art7_628a_lid4_beding 1440 .cao = .geldig ∧ art7_628a_lid4_beding 1440 .bestuursorgaan = .geldig ∧ art7_628a_lid4_beding 1439 .cao = .vernietigbaar ∧ art7_628a_lid4_beding 1440 .schriftelijk = .vernietigbaar ∧
    art7_628a_lid4_beding 5759 .schriftelijk = .vernietigbaar ∧ art7_628a_lid4_beding 5760 .mondeling = .geldig ∧
    ({ termijnbeding := some (1440, .cao), termijnVernietigd := true } : Werktijdafspraak).oproeptermijn = 1440 ∧ ({ termijnbeding := some (720, .cao), termijnVernietigd := true } : Werktijdafspraak).oproeptermijn = 5760 ∧
    ({ termijnbeding := some (720, .cao) } : Werktijdafspraak).oproeptermijn = 720 ∧ { voorbeeldoproep with bekendOp := tijdstip 9 9 }.magWeigeren { termijnbeding := some (1440, .cao) } = false := by decide

/-! ## Het aanbod voor vaste uren (art. 7:628a lid 5 tot en met 8) -/

/-- Twaalf maanden arbeidsovereenkomst: de laatste dag, en het aantal dagen waarop in die tijd een overeenkomst liep. -/
@[artikel "7:628a" 5]
structure Oproepjaar where
  einde : Dag
  dagen : Nat
  deriving DecidableEq, Repr

/-- De tijd waarin in een reeks overeenkomsten, de oudste eerst, een overeenkomst liep. -/
@[artikel "7:628a" 5]
def contracttijd (reeks : List Dienstverband) : List Tijdstuk := samengevoegd (reeks.map fun d => ⟨d.van, d.totEnMet⟩)

/-- Op hoeveel dagen tot en met dag `tot` er een overeenkomst liep. -/
@[artikel "7:628a" 5]
def contractdagen (stukken : List Tijdstuk) (tot : Dag) : Nat := (stukken.map fun s => min (s.totEnMet.getD tot) tot + 1 - s.van).sum

/-- Art. 7:628a lid 5, laatste zin: de `jaar`-de twaalf maanden in een reeks overeenkomsten, de oudste eerst. `none`: zover is het nog niet. -/
@[artikel "7:628a" 5]
def oproepjaarIn (jaar : Nat) (reeks : List Dienstverband) : Option Oproepjaar :=
  let stukken := contracttijd reeks
  (eindeInStukken (12 * jaar, 0) stukken).map fun einde => ⟨einde, contractdagen stukken einde - ((eindeInStukken (12 * (jaar - 1), 0) stukken).elim 0 (contractdagen stukken))⟩

/-- De gemiddelde omvang in minuten per week, naar boven op hele minuten (lezing 4). -/
@[artikel "7:628a" 5]
def Oproepjaar.gemiddeldeWeek (j : Oproepjaar) (gewerkt : Nat) : Nat := (gewerkt * 7 + j.dagen - 1) / j.dagen

/-- **Een aanbod is precies groot genoeg als het over de hele periode niet onder de gewerkte tijd blijft.** Het afronden verandert dus niets. -/
theorem gemiddeldeWeek_grens (j : Oproepjaar) (gewerkt week : Nat) (h : 0 < j.dagen) : j.gemiddeldeWeek gewerkt ≤ week ↔ gewerkt * 7 ≤ week * j.dagen := by
  unfold Oproepjaar.gemiddeldeWeek
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
  omega

/-- Een aanbod van de werkgever voor een vaste arbeidsomvang. -/
@[artikel "7:628a" 5]
structure Vasturenaanbod where
  op : Dag
  vorm : Berichtvorm := .schriftelijk
  uren : Urenvastlegging := .eenAantal (.dagen 7) false
  /-- De aangeboden omvang in minuten per week. -/
  weekminuten : Nat
  ingang : Dag
  /-- De dag tot en met welke de werknemer volgens het aanbod kan aanvaarden; `none`: niets genoemd. -/
  aanvaardenTot : Option Dag := none
  /-- Het aanbod wijkt op grond van art. 7:628 lid 5 of 7 of art. 7:691 lid 7 af van art. 7:628 lid 1. -/
  loonUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 5: de laatste dag voor het aanbod: "binnen een maand". -/
@[artikel "7:628a" 5]
def Oproepjaar.aanbodUiterlijk (j : Oproepjaar) : Dag := termijnEindeMaanden j.einde 1

/-- Art. 7:628a lid 5, tweede zin: de vaste omvang gaat uiterlijk in "op de eerste dag nadat twee maanden zijn verstreken". -/
@[artikel "7:628a" 5]
def Oproepjaar.ingangUiterlijk (j : Oproepjaar) : Dag := termijnEindeMaanden j.einde 2 + 1

/-- Art. 7:628a lid 5: is het aanbod goed en groot genoeg voor dit jaar, afgezien van de dagen waarop het is gedaan en ingaat? -/
@[artikel "7:628a" 5]
def Vasturenaanbod.grootGenoeg (a : Vasturenaanbod) (j : Oproepjaar) (gewerkt : Nat) : Bool :=
  decide (j.einde < a.op) && a.vorm != .mondeling && a.uren.vast && decide (j.gemiddeldeWeek gewerkt ≤ a.weekminuten) && !a.loonUitgesloten

/-- Art. 7:628a lid 5: voldoet het aanbod, met een ingang die niet te laat is, afgezien van de maand waarin het moet zijn gedaan? -/
@[artikel "7:628a" 5]
def Vasturenaanbod.voldoet (a : Vasturenaanbod) (j : Oproepjaar) (gewerkt : Nat) : Bool := a.grootGenoeg j gewerkt && decide (a.ingang ≤ j.ingangUiterlijk)

/-- Art. 7:628a lid 5 en 8: vanaf welke dag dit aanbod de verplichting van dit jaar vervult; `none`: niet. Vanaf de dag van het aanbod, maar gaat de vaste omvang te laat in, pas vanaf die ingang (lezing 6). -/
@[artikel "7:628a" 5, artikel "7:628a" 8]
def Vasturenaanbod.vervultVanaf (a : Vasturenaanbod) (j : Oproepjaar) (gewerkt : Nat) : Option Dag :=
  if a.voldoet j gewerkt then some a.op else if a.grootGenoeg j gewerkt then some (max a.op a.ingang) else none

/-- Art. 7:628a lid 5, derde zin: de werknemer kan het aanbod een maand lang aanvaarden. Noemt het aanbod een kortere tijd, dan helpt dat de werkgever niet (lid 12); een langere tijd telt wel. -/
@[artikel "7:628a" 5, artikel "7:628a" 12]
def Vasturenaanbod.tijdigAanvaard (a : Vasturenaanbod) (op : Dag) : Bool := decide (a.op ≤ op) && decide (op ≤ max (termijnEindeMaanden a.op 1) (a.aanvaardenTot.getD 0))

/-- Een oproepkracht met zijn overeenkomsten, wat hij werkte en wat hem is aangeboden. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:628a" 8]
structure Oproepverleden where
  afspraak : Werktijdafspraak := {}
  nu : Dienstverband
  /-- Eerdere arbeidsovereenkomsten, de laatste eerst. -/
  eerdere : List Dienstverband := []
  /-- De minuten arbeid in de eerste, tweede, … twaalf maanden. -/
  gewerkt : List Nat
  /-- Elk aanbod, ook uit een eerdere overeenkomst (lid 6). -/
  aanbod : List Vasturenaanbod := []
  deriving DecidableEq, Repr

/-- De overeenkomsten die samentellen, de oudste eerst (lid 5, laatste zin, en lid 7). -/
@[artikel "7:628a" 5, artikel "7:628a" 7]
def Oproepverleden.keten (v : Oproepverleden) : List Dienstverband := (v.nu :: v.nu.voorgangers v.eerdere).reverse

/-- De `jaar`-de twaalf maanden. -/
@[artikel "7:628a" 5]
def Oproepverleden.jaar (v : Oproepverleden) (jaar : Nat) : Option Oproepjaar := oproepjaarIn jaar v.keten

/-- Art. 7:628a lid 5: "steeds": het laatste jaar waarvan de maand voor het aanbod op dag `op` voorbij is; 0 als er nog geen is. -/
@[artikel "7:628a" 5, artikel "7:628a" 8]
def Oproepverleden.laatsteJaar (v : Oproepverleden) (op : Dag) : Nat :=
  ((List.range ((op - (v.keten.head?.elim op (·.van))) / 365 + 1)).filter fun i => (v.jaar (i + 1)).any (·.aanbodUiterlijk < op)).length

/-- De minuten arbeid in de `jaar`-de twaalf maanden. -/
@[artikel "7:628a" 5]
def Oproepverleden.minuten (v : Oproepverleden) (jaar : Nat) : Nat := v.gewerkt.getD (jaar - 1) 0

/-- Art. 7:628a lid 5 en 6: heeft de werkgever op dag `op` de verplichting van dit jaar vervuld? Elk aanbod dat voor dit jaar groot genoeg is, telt, ook als het voor een later jaar is gedaan of uit een eerdere overeenkomst in de keten komt. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:628a" 7]
def Oproepverleden.vervuld (v : Oproepverleden) (jaar : Nat) (op : Dag) : Bool := (v.jaar jaar).any fun j => v.aanbod.any fun a => (a.vervultVanaf j (v.minuten jaar)).any (· ≤ op)

/-- Art. 7:628a lid 8: over welke omvang heeft hij op dag `op` recht op loon omdat de werkgever geen goed aanbod deed? In minuten per week, het hoogste gemiddelde van de jaren waarvan de verplichting openstaat; `none`: er staat niets open, of er loopt op die dag geen arbeidsovereenkomst. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:628a" 8]
def Oproepverleden.nietNagekomen (v : Oproepverleden) (op : Dag) : Option Nat :=
  if v.afspraak.geldt 5 op && v.keten.any (·.loopt op) then
    (((List.range (v.laatsteJaar op)).map (· + 1)).filter fun k => !v.vervuld k op).filterMap (fun k => (v.jaar k).map (·.gemiddeldeWeek (v.minuten k))) |>.max?
  else none

/-- Art. 7:628a lid 8: over hoeveel minuten er in een week loon is, als hij er `werkelijk` werkte. -/
@[artikel "7:628a" 8]
def Oproepverleden.loonminuten (v : Oproepverleden) (op : Dag) (werkelijk : Nat) : Nat := (v.nietNagekomen op).elim werkelijk (max werkelijk)

/-- Een oproepkracht vanaf 1 januari 2026 die in 2026 gemiddeld tien uur per week werkte (365 dagen, 31.286 minuten). -/
def voorbeeldoproepkracht : Oproepverleden := { nu := { van := Datum.nr ⟨2026, 1, 1⟩ }, gewerkt := [31286, 50000] }

/-- Een goed aanbod op 31 januari 2027 voor tien uur per week vanaf 1 maart. -/
def voorbeeldaanbod : Vasturenaanbod := { op := Datum.nr ⟨2027, 1, 31⟩, weekminuten := 601, ingang := Datum.nr ⟨2027, 3, 1⟩ }

/-- **Na een jaar een maand voor het aanbod, en twee maanden later gaat het in.** Wie op 1 januari begon, moet uiterlijk 31 januari van het jaar erna een aanbod krijgen, met ingang uiterlijk 1 maart. Begon hij op 1 december, dan is dat 31 december en 1 februari. -/
theorem art7_628a_lid5_dagen : let j (van : Datum) (n : Nat) := (oproepjaarIn n [{ van := van.nr }]).map fun j => [j.einde, j.aanbodUiterlijk, j.ingangUiterlijk].map Kalender.datumVan
    j ⟨2026, 1, 1⟩ 1 = some [⟨2026, 12, 31⟩, ⟨2027, 1, 31⟩, ⟨2027, 3, 1⟩] ∧ j ⟨2026, 1, 1⟩ 2 = some [⟨2027, 12, 31⟩, ⟨2028, 1, 31⟩, ⟨2028, 3, 1⟩] ∧ j ⟨2026, 12, 1⟩ 1 = some [⟨2027, 11, 30⟩, ⟨2027, 12, 31⟩, ⟨2028, 2, 1⟩] ∧
    (oproepjaarIn 1 [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 12, 30⟩) }]) = none ∧ (oproepjaarIn 1 [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 12, 31⟩) }]).isSome = true := by decide +kernel

/-- **Aan elke eis van het aanbod moet zijn voldaan**: op papier of elektronisch, vaste uren, ten minste het gemiddelde, op tijd ingaand en zonder dat het loon zonder werk is uitgesloten. Een aanbod van voor het einde van het jaar telt niet. -/
theorem art7_628a_lid5_aanbod : let j : Oproepjaar := ⟨Datum.nr ⟨2026, 12, 31⟩, 365⟩; let v (a : Vasturenaanbod) := a.voldoet j 31286; let a := voorbeeldaanbod
    v a = true ∧ v { a with vorm := .elektronisch } = true ∧ v { a with vorm := .mondeling } = false ∧ v { a with uren := .geenEenAantal } = false ∧ v { a with uren := .eenAantal (.maanden 12) false } = false ∧ v { a with weekminuten := 600 } = false ∧
    v { a with ingang := a.ingang + 1 } = false ∧ v { a with loonUitgesloten := true } = false ∧ v { a with op := Datum.nr ⟨2026, 12, 31⟩ } = false ∧ v { a with op := Datum.nr ⟨2027, 1, 1⟩ } = true := by decide +kernel

/-- **De werknemer heeft een maand om ja te zeggen.** Een aanbod van 31 januari kan hij tot en met 28 februari aanvaarden. Geeft de werkgever tot 15 maart, dan geldt dat; geeft hij maar een week, dan blijft het een maand. -/
theorem art7_628a_lid5_aanvaarden : voorbeeldaanbod.tijdigAanvaard (Datum.nr ⟨2027, 2, 28⟩) = true ∧ voorbeeldaanbod.tijdigAanvaard (Datum.nr ⟨2027, 3, 1⟩) = false ∧ voorbeeldaanbod.tijdigAanvaard (Datum.nr ⟨2027, 1, 30⟩) = false ∧ voorbeeldaanbod.tijdigAanvaard (Datum.nr ⟨2027, 1, 31⟩) = true ∧
    (let a (tot : Datum) := { voorbeeldaanbod with aanvaardenTot := some tot.nr }; (a ⟨2027, 3, 15⟩).tijdigAanvaard (Datum.nr ⟨2027, 3, 15⟩) = true ∧ (a ⟨2027, 3, 15⟩).tijdigAanvaard (Datum.nr ⟨2027, 3, 16⟩) = false ∧ (a ⟨2027, 2, 7⟩).tijdigAanvaard (Datum.nr ⟨2027, 2, 28⟩) = true) := by decide +kernel

/-- **Doet de werkgever geen aanbod, dan is er toch loon over de gemiddelde uren**, vanaf 1 februari. Wie in een week vier uur werkte, krijgt ruim tien uur betaald; wie er twintig werkte, twintig. Een aanbod, ook als de werknemer het afwijst, maakt daar een eind aan, en een slecht aanbod niet. -/
theorem art7_628a_lid8_loon : let k := voorbeeldoproepkracht; let feb := Datum.nr ⟨2027, 2, 1⟩; let met (a : Vasturenaanbod) := ({ k with aanbod := [a] } : Oproepverleden).loonminuten feb 240
    k.loonminuten (feb - 1) 240 = 240 ∧ k.loonminuten feb 240 = 601 ∧ k.loonminuten feb 1200 = 1200 ∧ met voorbeeldaanbod = 240 ∧ met { voorbeeldaanbod with weekminuten := 600 } = 601 ∧ met { voorbeeldaanbod with op := feb + 1 } = 601 ∧
    ({ k with aanbod := [{ voorbeeldaanbod with op := feb + 10 }] } : Oproepverleden).loonminuten (feb + 10) 240 = 240 ∧
    ({ k with afspraak := { seizoen := some { maandenPerJaar := 8 } } } : Oproepverleden).loonminuten feb 240 = 240 ∧ ({ k with afspraak := { uren := .eenAantal (.dagen 7) false } } : Oproepverleden).loonminuten feb 240 = 240 := by decide +kernel

/-- **Elk jaar opnieuw.** Het aanbod van het eerste jaar is na het tweede niet meer genoeg, als er geen nieuw komt: vanaf 1 februari 2028 telt het gemiddelde van 2027 (50.000 minuten, 959 per week). Een contract dat voor het einde van het tweede jaar ophoudt, houdt het gemiddelde van het eerste. -/
theorem art7_628a_lid5_steeds : let k : Oproepverleden := { voorbeeldoproepkracht with aanbod := [voorbeeldaanbod] }
    k.nietNagekomen (Datum.nr ⟨2028, 1, 31⟩) = none ∧ k.nietNagekomen (Datum.nr ⟨2028, 2, 1⟩) = some 959 ∧
    { voorbeeldoproepkracht with nu := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2027, 6, 30⟩) } }.nietNagekomen (Datum.nr ⟨2027, 6, 15⟩) = some 601 := by decide +kernel

/-- **Een later jaar met minder uren verlaagt het oude recht niet** (lid 8). Werkte hij in 2026 gemiddeld tien uur en in 2027 vijf (15.643 minuten, 301 per week), en kwam er nooit een aanbod, dan blijft het tien uur. Een aanbod voor vijf uur vervult alleen de plicht van het tweede jaar; een voor tien uur die van
beide, voor het eerste jaar vanaf de ingang op 1 maart. Was er wel een aanbod na het eerste jaar, dan telt het tweede. -/
theorem art7_628a_lid8_ouderJaar : let k (a : List Vasturenaanbod) := ({ voorbeeldoproepkracht with gewerkt := [31286, 15643], aanbod := a } : Oproepverleden).nietNagekomen (Datum.nr ⟨2028, 2, 1⟩)
    let a (m : Nat) : Vasturenaanbod := { op := Datum.nr ⟨2028, 1, 15⟩, weekminuten := m, ingang := Datum.nr ⟨2028, 3, 1⟩ }
    k [] = some 601 ∧ k [a 301] = some 601 ∧ k [a 601] = some 601 ∧ k [{ a 601 with ingang := Datum.nr ⟨2028, 2, 1⟩ }] = none ∧
    ({ voorbeeldoproepkracht with gewerkt := [31286, 15643], aanbod := [a 601] } : Oproepverleden).nietNagekomen (Datum.nr ⟨2028, 3, 1⟩) = none ∧ k [voorbeeldaanbod] = some 301 ∧ k [voorbeeldaanbod, a 301] = none ∧
    ({ voorbeeldoproepkracht with aanbod := [{ a 959 with op := Datum.nr ⟨2028, 1, 1⟩, ingang := Datum.nr ⟨2028, 1, 1⟩ }] } : Oproepverleden).nietNagekomen (Datum.nr ⟨2028, 1, 1⟩) = none := by decide +kernel

/-- **Een te laat aanbod telt vanaf de dag waarop het komt, welk jaar het ook dekt** (lid 8). Een aanbod van 1 juni 2027, maanden te laat, maakt op die dag een eind aan het recht als de vaste uren meteen ingaan. Gaan zij pas op 1 juli in, dan loopt het recht tot die dag door. Een te klein of mondeling
aanbod helpt niet, hoe vroeg het ook ingaat. -/
theorem art7_628a_lid8_teLaat : let juni := Datum.nr ⟨2027, 6, 1⟩; let juli := Datum.nr ⟨2027, 7, 1⟩; let a (ingang : Dag) : Vasturenaanbod := { op := juni, weekminuten := 601, ingang := ingang }
    let k (a : Vasturenaanbod) (op : Dag) := ({ voorbeeldoproepkracht with aanbod := [a] } : Oproepverleden).nietNagekomen op
    k (a juni) (juni - 1) = some 601 ∧ k (a juni) juni = none ∧ k (a juli) (juli - 1) = some 601 ∧ k (a juli) juli = none ∧ k { a juni with weekminuten := 600 } juli = some 601 ∧ k { a juni with vorm := .mondeling } juli = some 601 ∧
    k { a juni with op := Datum.nr ⟨2026, 12, 31⟩ } juli = some 601 ∧ k { a (juni - 200) with op := juni } juni = none := by decide +kernel

/-- **Zonder arbeidsovereenkomst geen loon** (lid 8): niet na het einde, niet in de tijd tussen twee contracten, en niet na een contract van precies een jaar, waar de maand voor het aanbod pas daarna afloopt. Een mondeling aanbod helpt de werkgever ook dan niet. In het volgende contract is het recht er weer. -/
theorem art7_628a_lid8_alleenTijdensContract : let eerst (tot : Datum) : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some tot.nr }
    let een (tot op : Datum) := ({ nu := eerst tot, gewerkt := [31286] } : Oproepverleden).nietNagekomen op.nr; let twee (op : Datum) := ({ nu := { van := Datum.nr ⟨2027, 8, 1⟩ }, eerdere := [eerst ⟨2027, 3, 31⟩], gewerkt := [31286] } : Oproepverleden).nietNagekomen op.nr
    een ⟨2027, 3, 31⟩ ⟨2027, 3, 31⟩ = some 601 ∧ een ⟨2027, 3, 31⟩ ⟨2027, 4, 1⟩ = none ∧ een ⟨2026, 12, 31⟩ ⟨2027, 2, 1⟩ = none ∧
    ({ nu := eerst ⟨2027, 3, 31⟩, gewerkt := [31286], aanbod := [{ voorbeeldaanbod with vorm := .mondeling }] } : Oproepverleden).nietNagekomen (Datum.nr ⟨2027, 3, 31⟩) = some 601 ∧ twee ⟨2027, 3, 31⟩ = some 601 ∧ twee ⟨2027, 5, 1⟩ = none ∧ twee ⟨2027, 8, 1⟩ = some 601 := by decide +kernel

/-- **Het jaar loopt door in een volgend contract, en zes en zes maanden zijn er twaalf** (lid 5, laatste zin, en lid 7), hoe lang die maanden ook zijn; de tussenpoos zelf telt niet mee. Duurt zij meer dan zes maanden, dan begint het opnieuw. Gaat het werk over naar een opvolgende
werkgever, dan loopt het ook door; bij een ander niet. Overlappen de contracten een dag, dan telt die dag een keer. -/
theorem art7_628a_lid5_lid7_keten : let eerst (a b : Datum) : Dienstverband := { van := a.nr, totEnMet := some b.nr }
    let einde (e : Dienstverband) (van : Datum) (w : Nat) (o : List Nat) := ((({ nu := { van := van.nr, werkgever := w, opvolgerVan := o }, eerdere := [e], gewerkt := [] } : Oproepverleden).jaar 1).map fun j => (Kalender.datumVan j.einde, j.dagen)); let jan := eerst ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩
    einde jan ⟨2026, 10, 1⟩ 1 [] = some (⟨2027, 3, 31⟩, 363) ∧ einde (eerst ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩) ⟨2026, 9, 1⟩ 1 [] = some (⟨2027, 2, 28⟩, 362) ∧ einde jan ⟨2027, 1, 2⟩ 1 [] = some (⟨2028, 1, 1⟩, 365) ∧
    einde jan ⟨2026, 10, 1⟩ 2 [] = some (⟨2027, 9, 30⟩, 365) ∧ einde jan ⟨2026, 10, 1⟩ 2 [1] = some (⟨2027, 3, 31⟩, 363) ∧ einde (eerst ⟨2026, 1, 1⟩ ⟨2026, 1, 10⟩) ⟨2026, 3, 1⟩ 1 [] = some (⟨2027, 2, 21⟩, 368) ∧
    einde (eerst ⟨2026, 1, 1⟩ ⟨2026, 12, 30⟩) ⟨2027, 2, 1⟩ 1 [] = some (⟨2027, 2, 1⟩, 365) ∧ einde (eerst ⟨2026, 1, 15⟩ ⟨2026, 2, 28⟩) ⟨2026, 3, 1⟩ 1 [] = some (⟨2027, 1, 14⟩, 365) ∧
    einde (eerst ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩) ⟨2026, 3, 1⟩ 1 [] = some (⟨2027, 2, 28⟩, 366) ∧ einde (eerst ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩) ⟨2026, 12, 31⟩ 1 [] = some (⟨2026, 12, 31⟩, 365) := by decide +kernel

/-- **Na een aanbod in het eerste contract hoeft de werkgever het in het volgende niet te herhalen.** Zonder dat aanbod is er vanaf de eerste dag van het nieuwe contract loon over het gemiddelde. Bij een te lange tussenpoos begint alles opnieuw en is er nog niets verschuldigd. -/
theorem art7_628a_lid6_eerder : let eerst : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2027, 3, 31⟩) }
    let k (van : Datum) (a : List Vasturenaanbod) := ({ nu := { van := van.nr }, eerdere := [eerst], gewerkt := [31286], aanbod := a } : Oproepverleden).nietNagekomen van.nr
    k ⟨2027, 8, 1⟩ [voorbeeldaanbod] = none ∧ k ⟨2027, 8, 1⟩ [] = some 601 ∧ k ⟨2027, 10, 2⟩ [] = none := by decide +kernel

/-- Art. 7:628a lid 12: "Van dit artikel kan niet ten nadele van de werknemer worden afgeweken". Lid 4 en 11 laten zelf iets toe. -/
@[artikel "7:628a" 12]
def art7_628a_dwang : Arbeidsdwang := .nooitTenNadele

/-- **Een minimum van twee uur per oproep kan zelfs niet in een cao**, en is vernietigbaar. Bij art. 7:628 is een nadelig beding nietig. -/
theorem art7_628a_lid12_dwang (b : Afspraakbron) : art7_628a_dwang.beding b true = .vernietigbaar ∧ art7_628a_dwang.beding b false = .geldig ∧ art7_628_lid10_dwang.beding b true = .nietig := by cases b <;> decide

/-! ## Onvoorspelbare werktijden (art. 7:628b) -/

/-- Dagen en uren waarop de werknemer kan worden verplicht om te werken, zoals art. 7:655 lid 1 onder i, onder 2°, ii ze laat opgeven. Is `tot` niet later dan `van`, dan loopt het venster door tot de volgende dag; zijn zij gelijk, dan duurt het 24 uur. -/
@[artikel "7:628b" 2, artikel "7:655" 1]
structure Referentievenster where
  dag : Weekdag
  /-- Minuten vanaf middernacht. -/
  van : Nat
  tot : Nat
  deriving DecidableEq, Repr

/-- Valt deze minuut in het venster, dat eventueel over middernacht loopt? -/
@[artikel "7:628b" 2]
def Referentievenster.bevat (v : Referentievenster) (minuut : Nat) : Bool :=
  let opDag (d : Dag) : Bool := v.dag == Kalender.weekdag d; let d := minuut / 1440; let m := minuut % 1440
  if v.van < v.tot then opDag d && decide (v.van ≤ m) && decide (m < v.tot) else (opDag d && decide (v.van ≤ m)) || (decide (0 < d) && opDag (d - 1) && decide (m < v.tot))

/-- Art. 7:628b lid 2: kan de werknemer worden verplicht vanaf tijdstip `begin_` zoveel minuten te werken? Alleen als elke minuut binnen de opgegeven dagen en uren valt; die mogen op elkaar aansluiten, ook over middernacht. Bij een andere arbeidsovereenkomst dan die van lid 1 zegt dit lid niets. -/
@[artikel "7:628b" 1, artikel "7:628b" 2]
def art7_628b_lid2_kanVerplicht (w : Werktijdafspraak) (vensters : List Referentievenster) (begin_ duur : Nat) : Bool :=
  !w.onvoorspelbaar || (List.range duur).all fun i => vensters.any (·.bevat (begin_ + i))

/-- Art. 7:628a lid 3: welke delen van de oproep na een wijziging nog staan: telkens het tijdstip en de duur. Bij inkorten alleen wat ook al in de oproep zat. -/
@[artikel "7:628a" 3]
def Oproep.blijftStaan (o : Oproep) : List (Nat × Nat) := match o.gewijzigd with
  | none => [(o.aanvang, o.duur)]
  | some (_, _, .ingekort delen) => delen.filterMap fun (a, d) => let van := max o.aanvang a; let tot := min (o.aanvang + o.duur) (a + d); if van < tot then some (van, tot - van) else none
  | some (_, _, .geheelIngetrokken) | some (_, _, .verplaatst) => []

/-- Moet de werknemer aan een oproep gehoor geven, voor zover het van art. 7:628a lid 2 en 3 en 7:628b lid 2 afhangt? Voor wat is ingetrokken of verplaatst niet meer, ook niet als dat te laat of mondeling gebeurde: dat kost de werkgever alleen het loon. Voor de delen die blijven staan wel. -/
@[artikel "7:628a" 2, artikel "7:628a" 3, artikel "7:628b" 2, artikel "7:628b" 3]
def Oproep.moetKomen (o : Oproep) (w : Werktijdafspraak) (vensters : List Referentievenster) : Bool :=
  !o.blijftStaan.isEmpty && !o.magWeigeren w && o.blijftStaan.all fun (aanvang, duur) => art7_628b_lid2_kanVerplicht w vensters aanvang duur

/-- **Wie is afgebeld, hoeft niet te komen**, hoe het hem ook is verteld. Is het op tijd en op papier gebeurd, dan krijgt hij ook geen loon. Is het werk verplaatst, dan is de oude oproep van de baan. -/
theorem art7_628a_lid3_nietKomen : let o (op : Nat) (v : Berichtvorm) : Oproep := { voorbeeldoproep with bekendOp := tijdstip 1 9, gewijzigd := some (op, v, .geheelIngetrokken) }
    { voorbeeldoproep with bekendOp := tijdstip 1 9 }.moetKomen {} [] = true ∧ (o (tijdstip 3 9) .schriftelijk).moetKomen {} [] = false ∧ (o (tijdstip 3 9) .schriftelijk).loon {} (· * 25) = 0 ∧ (o (tijdstip 3 9) .mondeling).moetKomen {} [] = false ∧ (o (tijdstip 9 9) .schriftelijk).moetKomen {} [] = false ∧
    { voorbeeldoproep with gewijzigd := some (tijdstip 9 9, .schriftelijk, .verplaatst) }.moetKomen {} [] = false := by decide

/-- **Wordt een dienst van acht uur een dag van tevoren ingekort tot vier, dan moet de werknemer die vier uur komen en krijgt hij er acht betaald** (lid 3). Kwam de oproep zelf te laat, dan hoeft hij ook voor die vier uur niet. Uren die niet in de oproep zaten, horen er niet bij. Bij onvoorspelbare werktijden telt alleen
of de delen die blijven staan binnen de opgegeven uren vallen. Wordt het middenstuk ingetrokken, dan blijven er twee delen over. -/
theorem art7_628a_lid3_ingekort : let met (bekend : Nat) (delen : List (Nat × Nat)) : Oproep := { bekendOp := bekend, aanvang := tijdstip 10 9, duur := 480, gewijzigd := some (tijdstip 9 9, .schriftelijk, .ingekort delen) }; let o (bekend a d : Nat) := met bekend [(a, d)]
    let goed := o (tijdstip 1 9) (tijdstip 10 9) 240
    goed.moetKomen {} [] = true ∧ goed.loon {} (· * 25) = 480 * 25 ∧ (o (tijdstip 8 9) (tijdstip 10 9) 240).moetKomen {} [] = false ∧ (o (tijdstip 1 9) (tijdstip 10 8) 120).blijftStaan = [(tijdstip 10 9, 60)] ∧ (o (tijdstip 1 9) (tijdstip 10 16) 120).blijftStaan = [(tijdstip 10 16, 60)] ∧
    (o (tijdstip 1 9) (tijdstip 10 17) 60).moetKomen {} [] = false ∧ goed.moetKomen { onvoorspelbaar := true } [⟨.donderdag, 540, 780⟩] = true ∧ goed.moetKomen { onvoorspelbaar := true } [⟨.donderdag, 540, 779⟩] = false ∧
    (let twee := met (tijdstip 1 9) [(tijdstip 10 9, 120), (tijdstip 10 15, 120)]; twee.moetKomen { onvoorspelbaar := true } [⟨.donderdag, 540, 660⟩, ⟨.donderdag, 900, 1020⟩] = true ∧ twee.moetKomen { onvoorspelbaar := true } [⟨.donderdag, 540, 660⟩] = false ∧ twee.loon {} (· * 25) = 480 * 25) := by decide +kernel

/-- **Een venster van donderdag 22 tot 2 uur loopt door in de vrijdag**, en is hetzelfde als twee losse vensters. Van 9 tot 9 uur is een heel etmaal. -/
theorem Referentievenster.overMiddernacht : let n : Referentievenster := ⟨.donderdag, 1320, 120⟩
    [tijdstip 10 21 59, tijdstip 10 22, tijdstip 10 23 59, tijdstip 11 0, tijdstip 11 1 59, tijdstip 11 2, tijdstip 10 1, tijdstip 11 22].map n.bevat = [false, true, true, true, true, false, false, false] ∧ [tijdstip 10 8 59, tijdstip 10 9, tijdstip 11 8 59, tijdstip 11 9].map (Referentievenster.mk .donderdag 540 540).bevat = [false, true, true, false] ∧
    art7_628b_lid2_kanVerplicht { onvoorspelbaar := true } [n] (tijdstip 10 22) 240 = true ∧ art7_628b_lid2_kanVerplicht { onvoorspelbaar := true } [n] (tijdstip 10 22) 241 = false := by decide +kernel

/-- **De opgegeven uren tellen samen.** Werk van 10 tot 14 uur past in 9 tot 12 en 12 tot 17 uur, en nachtwerk van 22 tot 2 uur in donderdag 22 tot 24 en vrijdag 0 tot 2. Zit er een gat van een minuut tussen, dan niet. -/
theorem art7_628b_lid2_samen : let kan := art7_628b_lid2_kanVerplicht { onvoorspelbaar := true }
    kan [⟨.donderdag, 540, 720⟩, ⟨.donderdag, 720, 1020⟩] (tijdstip 10 10) 240 = true ∧ kan [⟨.donderdag, 540, 720⟩, ⟨.donderdag, 721, 1020⟩] (tijdstip 10 10) 240 = false ∧
    kan [⟨.donderdag, 1320, 1440⟩, ⟨.vrijdag, 0, 120⟩] (tijdstip 10 22) 240 = true ∧ kan [⟨.donderdag, 1320, 1440⟩, ⟨.vrijdag, 0, 119⟩] (tijdstip 10 22) 240 = false ∧ kan [⟨.donderdag, 1320, 1440⟩] (tijdstip 10 22) 240 = false := by decide +kernel

/-- **Op tijd opgeroepen is niet genoeg: het moet ook binnen de afgesproken dagen en uren vallen.** Is er niets opgegeven, dan kan de werknemer nergens toe worden verplicht. Dag 10 is een donderdag. -/
theorem art7_628b_lid2_dagenEnUren : let w : Werktijdafspraak := { onvoorspelbaar := true }; let m (v : List Referentievenster) := voorbeeldoproep.moetKomen w v
    m [⟨.donderdag, 540, 660⟩] = true ∧ m [⟨.donderdag, 541, 660⟩] = false ∧ m [⟨.donderdag, 540, 659⟩] = false ∧ m [⟨.vrijdag, 540, 660⟩] = false ∧ m [] = false ∧ voorbeeldoproep.moetKomen {} [] = true ∧
    { voorbeeldoproep with bekendOp := tijdstip 7 9 }.moetKomen w [⟨.donderdag, 540, 660⟩] = false ∧
    (let d := Datum.nr ⟨2026, 6, 30⟩; ({ bekendOp := tijdstip (d - 7) 9, aanvang := tijdstip d 9, duur := 120 } : Oproep).moetKomen w [⟨.dinsdag, 540, 660⟩] = true) := by decide +kernel

/-- Hoe dwingend art. 7:628b is. De wet zegt het niet; zie lezing 11. -/
@[artikel "7:628b"]
def art7_628b_dwang : Arbeidsdwang := .nooitTenNadele

/-- **Dat de werknemer altijd beschikbaar moet zijn, kan in onze lezing ook niet in een cao**, net als bij een oproepovereenkomst (art. 7:628a lid 12). Het beding is vernietigbaar. -/
theorem art7_628b_dwang_als628a (b : Afspraakbron) : art7_628b_dwang.beding b true = .vernietigbaar ∧ art7_628b_dwang.beding b true = art7_628a_dwang.beding b true := by cases b <;> decide

/-- Art. 7:628b lid 4: geen benadeling omdat de werknemer "de in dit artikel aan hem toegekende rechten geldend maakt, ter zake bijstand heeft verleend of een klacht hierover heeft ingediend". -/
@[artikel "7:628b" 4]
def art7_628b_lid4 : Benadelingsverbod := ⟨none, [.beroep, .bijstand, .klacht]⟩

/-- **Wie weigert buiten zijn uren te komen, mag daarvoor niet worden gestraft**, en wie klaagt of een collega helpt ook niet. Bij scholing (art. 7:611a lid 5) beschermt de wet alleen rechten uit twee leden. -/
theorem art7_628b_lid4_bescherming (o : Opkomen) : art7_628b_lid4.overtreden true [o] = true ∧ art7_628b_lid4.overtreden false [o] = false ∧ art7_628b_lid4.overtreden true [] = false ∧ art7_611a_lid5.overtreden true [⟨.beroep, 3, true⟩] = false := by
  rcases o with ⟨_ | _ | _, _, _⟩ <;> exact ⟨rfl, rfl, rfl, by decide⟩

end Wetgeving.BurgerlijkWetboek
