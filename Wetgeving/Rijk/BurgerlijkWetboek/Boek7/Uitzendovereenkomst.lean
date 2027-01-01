import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagStaandeVoet
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Payrollovereenkomst

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 11: uitzenden (art. 7:691 en 7:693)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wat een uitzendovereenkomst is (art. 7:690), staat in `Overeenkomsten.lean`; payrolling (art. 7:692 en 7:692a) in `Payrollovereenkomst.lean`. Hier staat wel hoe art. 7:692a lid 1 art. 7:691 en 7:628 opzijzet.

**Lezingen.**
1. *Weken waarin arbeid is verricht (7:691 lid 1, 3 en 7).* Kalenderweken van maandag tot en met zondag; een week met een beetje werk telt helemaal, een week zonder werk niet. Andere lezing: weken van zeven dagen vanaf de eerste werkdag.
2. *Zodra meer dan 26 weken (7:691 lid 1 en 3).* De eerste dag waarop in de zevenentwintigste week wordt gewerkt. Andere lezing: de dag na de zesentwintigste gewerkte week.
3. *Tussenpozen (7:691 lid 4).* Of werk van voor een overeenkomst meetelt, staat vast op de dag waarop zij ingaat: de laatste werkdag daarvoor moet dan hoogstens zes maanden terug zijn. Dat blijft zo, ook als de eerste werkdag later valt, bijvoorbeeld door ziekte. Was die werkdag op de ingangsdag langer geleden, dan telt het oude werk niet mee. Zo slaat een uitkomst vanaf de ingang nooit terug (`art7_691_lid3_blijftKrachteloos`, `art7_691_lid1_blijftTellen`).
   Binnen een overeenkomst, en tussen werk dat helemaal voor haar ingang ligt, loopt een tussenpoos van werkdag tot werkdag, want de tekst spreekt van "perioden waarin arbeid wordt verricht". Na een langere tussenpoos begint het tellen opnieuw.
   Beperking: of zo'n tussenpoos binnen de overeenkomst ook het werk van voor de ingang afsnijdt, hangt alleen af van de werkdagen voor de eigen werkgever. Werkte hij tijdens de overeenkomst een dag bij een opvolgende werkgever en daarna meer dan zes maanden nergens, dan valt die dag weg, maar blijft het oudere werk meetellen. Andere lezing: ook die dag telt als werkdag (lid 5), zodat de lange tussenpoos erna al het eerdere werk afsnijdt.
   Voor de ingang van de overeenkomst geldt voor het beding de stand van de dag zelf, alsof zij die dag inging: het werk dat dan al is verricht, telt als de laatste werkdag hoogstens zes maanden terug is. Lid 3 kijkt naar arbeid die hij "heeft verricht". Die stand kan voor de ingang nog omslaan, ook terug, als hij daarna meer dan zes maanden niet werkt. Art. 7:668a geldt voor de ingang nog niet voor haar.
   Andere lezing daarvan: voor de ingang staat nog niets vast en werkt het beding altijd, zodat de werknemer ook na meer dan 26 weken werk een contract dat nog moet ingaan, onverwijld kan opzeggen.
   Andere lezing: pas de eerste werkdag in de nieuwe overeenkomst beslist, en tot dan staat niets vast. Wie na 27 weken werk direct een nieuw contract krijgt en ziek wordt, is dan weer onbeschermd. Nog een andere lezing: altijd van werkdag tot werkdag, los van de overeenkomst; dan kan een contract dat als vast gold, door niet te werken weer tijdelijk worden.
4. *De eerste 26 weken zonder loon (7:691 lid 7).* Dat zijn de weken waarin voor deze werkgever is gewerkt, zonder opnieuw te beginnen na een lange tussenpoos en zonder werk bij andere werkgevers: lid 4 en 5 noemen alleen "de termijnen, bedoeld in de leden 1 en 3". Andere lezing: lid 4 en 5 gelden ook hier, zoals lid 8 onder a de drie termijnen gelijk behandelt.
   De periode eindigt met de zesentwintigste gewerkte week. Weken zonder werk daarvoor vallen er dus onder; anders had de uitsluiting van loon bij geen werk weinig zin.
5. *Een beding dat zijn kracht verliest (7:691 lid 3).* Dan geldt ook art. 7:668 weer voor de werkgever. Andere lezing: dat artikel blijft buiten toepassing zolang het beding in de overeenkomst "is opgenomen", want lid 3 noemt alleen de opzegging door de werknemer. Beslissend is de dag waarop de werkgever uiterlijk had moeten aanzeggen.
6. *Art. 7:668 lid 4 onder b geldt wel (7:691 lid 2).* Voor een overeenkomst als bedoeld in art. 7:668 lid 2: korter dan zes maanden of zonder kalenderdatum. Loopt een langer contract met een vaste datum en een uitzendbeding door, dan is er geen regel die de tijd daarna bepaalt. Andere lezing: een uitzendovereenkomst met uitzendbeding heeft altijd een einde zonder kalenderdatum.
7. *Binnen een groep of bij payrolling (7:691 lid 6 en 7:692a lid 1).* Zonder art. 7:691 is er geen wettelijke grond om de overeenkomst op verzoek van de derde te laten eindigen; een uitzendbeding werkt dan niet. Andere lezing: het beding moet aan de gewone regels over ontbindende voorwaarden worden getoetst.
8. *Langer dan 78 weken (7:691 lid 8).* Zo'n afspraak is ongeldig en dan gelden weer 26 weken. Andere lezing: zij geldt tot 78 weken. Voor het loon is zij nietig (art. 7:628 lid 10), voor lid 1, 3 en 5 vernietigbaar (art. 3:40 lid 2).
9. *Zeeschip (7:693).* "ongeacht het … toepasselijke recht" gaat over de aansprakelijkheid, maar art. 7:695 lid 1 noemt een schip onder andere vlag alleen als Nederlands recht de zee-arbeidsovereenkomst beheerst. Voor zo'n schip maakt dat recht dus wel uit. Andere lezing: elk zeeschip.
10. *Eenmaal voorbij blijft voorbij (7:691 lid 1 en 3).* Was op de ingangsdag of op een werkdag in deze overeenkomst de grens overschreden, dan blijft art. 7:668a daarvoor gelden en komt het uitzendbeding daarin niet terug, ook niet na een tussenpoos van meer dan zes maanden. Andere lezing: lid 4 laat ook binnen één overeenkomst de telling opnieuw beginnen.

**Invoer.** Of werkgevers elkaars opvolger zijn. Van afdeling 12 (art. 7:694 tot en met 7:738f) staat alleen hier wat art. 7:693 van art. 7:695 lid 1 nodig heeft.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Groep en dochter (art. 7:691 lid 6) -/

/-- Hoe de werkgever en de derde met elkaar zijn verbonden. Beide hebben een nummer in het concern. -/
@[artikel "7:691" 6]
structure Inleenverband where
  werkgever : Nat := 0
  derde : Nat := 1
  /-- De groep van art. 2:24b waarin elk zit; `none`: geen groep. -/
  groepWerkgever : Option Nat := none
  groepDerde : Option Nat := none
  /-- Wie welke belangen heeft, voor art. 2:24a. -/
  concern : Concern := ⟨[], []⟩
  deriving DecidableEq, Repr

/-- Art. 7:691 lid 6: zijn zij "in een groep … verbonden" of is "de één een dochtermaatschappij … van de ander"? -/
@[artikel "7:691" 6, artikel "2:24a" 1, artikel "2:24b"]
def Inleenverband.verbonden (b : Inleenverband) : Bool :=
  art2_24b_groepsmaatschappijen b.groepWerkgever b.groepDerde || (b.concern.dochters b.werkgever).contains b.derde || (b.concern.dochters b.derde).contains b.werkgever

/-- **Een eigen uitzendbureau van het concern telt niet als uitzendbureau**, of het nu de moeder, de dochter of een zuster is. Met precies de helft van de stemmen is er nog geen dochter. Twee bedrijven zonder groep zijn niet verbonden. -/
theorem art7_691_lid6_verbonden : let belang (houder van stemmen : Nat) : Inleenverband := { concern := { vennootschappen := [⟨0, 100, 0, 0, 0⟩, ⟨1, 100, 0, 0, 0⟩], belangen := [{ houder := houder, van := van, lidOfAandeelhouder := true, stemmen := stemmen }] } }
    (belang 0 1 51).verbonden = true ∧ (belang 1 0 51).verbonden = true ∧ (belang 0 1 50).verbonden = false ∧ (belang 1 0 50).verbonden = false ∧
    ({ groepWerkgever := some 4, groepDerde := some 4 } : Inleenverband).verbonden = true ∧ ({ groepWerkgever := some 4, groepDerde := some 5 } : Inleenverband).verbonden = false ∧ ({} : Inleenverband).verbonden = false := by decide +kernel

/-! ## Afspraken over de 26 weken (art. 7:691 lid 8) -/

/-- De drie termijnen van 26 weken. -/
@[artikel "7:691" 1, artikel "7:691" 3, artikel "7:691" 7, artikel "7:691" 8]
inductive Uitzendtermijn where
  /-- Lid 1: tot art. 7:668a geldt. -/
  | keten
  /-- Lid 3: tot het uitzendbeding zijn kracht verliest. -/
  | beding
  /-- Lid 7: zonder werk geen loon. -/
  | loon
  deriving DecidableEq, Repr

/-- Een afspraak over een van de drie termijnen. -/
@[artikel "7:691" 8]
structure Uitzendtermijnafspraak where
  voor : Uitzendtermijn
  bron : Afspraakbron := .cao
  weken : Nat
  vernietigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:691 lid 8 onder a: hoe dwingend de 26 weken zijn: collectief "tot ten hoogste 78 weken". Te ver gaan over het loon is nietig (art. 7:628 lid 10). -/
@[artikel "7:691" 8]
def Uitzendtermijnafspraak.dwang (a : Uitzendtermijnafspraak) : Arbeidsdwang := .tenNadeleAlleen (if a.weken ≤ 78 then collectieveBronnen else []) (if a.voor == .loon then some .nietig else none)

/-- Het aantal weken dat door deze afspraak geldt. Meer weken is nadelig voor de werknemer. -/
@[artikel "7:691" 8]
def Uitzendtermijnafspraak.geldend (a : Uitzendtermijnafspraak) : Nat := if ketenafspraakWerkt (a.dwang.beding a.bron (decide (26 < a.weken))) a.vernietigd then a.weken else 26

/-- **Een cao kan de eerste fase verlengen tot anderhalf jaar, het uitzendbureau kan dat niet zelf met de uitzendkracht afspreken.** Korter mag altijd. Een te lange termijn voor het loon is nietig, voor de andere twee moet de uitzendkracht haar vernietigen. -/
theorem art7_691_lid8_a (v : Uitzendtermijn) (x : Bool) : let w (b : Afspraakbron) (n : Nat) (x : Bool) := ({ voor := v, bron := b, weken := n, vernietigd := x } : Uitzendtermijnafspraak).geldend
    w .cao 78 x = 78 ∧ w .bestuursorgaan 78 x = 78 ∧ w .cao 79 true = 26 ∧ w .schriftelijk 27 true = 26 ∧ w .mondeling 27 true = 26 ∧ w .mondeling 20 x = 20 ∧
    w .cao 79 false = (if v = .loon then 26 else 79) := by cases v <;> cases x <;> decide

/-! ## Het geval -/

/-- Arbeid op een dag, met de werkgever voor wie. Werkgevers hebben het nummer van `Arbeidscontract.werkgever`; dat is niet de inlener. -/
@[artikel "7:691" 1, artikel "7:691" 5]
structure Uitzendbeurt where
  arbeid : Arbeidsbeurt
  werkgever : Nat := 0
  deriving DecidableEq, Repr

/-- Die dag als een dienstverband van één dag, om te kijken of perioden elkaar opvolgen. -/
@[artikel "7:691" 4]
def Uitzendbeurt.dienst (b : Uitzendbeurt) : Arbeidscontract := { ingang := b.arbeid.op, duur := .totEnMet b.arbeid.op, werkgever := b.werkgever }

/-- De kalenderweek van een dag, als nummer: maandag tot en met zondag hebben hetzelfde nummer. -/
@[artikel "7:691" 1]
def kalenderweekVan (d : Dag) : Nat := d / 7

/-- In hoeveel weken is arbeid verricht? Een week met één minuut werk telt. -/
@[artikel "7:691" 1, artikel "7:691" 3, artikel "7:691" 7]
def gewerkteWeken (beurten : List Uitzendbeurt) : Nat := ((beurten.filter (0 < ·.arbeid.minuten)).map (kalenderweekVan ·.arbeid.op)).eraseDups.length

/-- Een werknemer die door zijn werkgever aan een derde ter beschikking is gesteld. Welke werkgever dat is, staat in de overeenkomst waarmee de regels rekenen (`Arbeidscontract.werkgever`). -/
@[artikel "7:690", artikel "7:691", artikel "7:692"]
structure Uitzendgeval where
  contract : Contract := ⟨.werk .dienst true .bepaald, .geld⟩
  inleen : Terbeschikkingstelling := ⟨true, true, true⟩
  payroll : Payrollkenmerken := {}
  /-- Lid 6. -/
  verband : Inleenverband := {}
  /-- Al het werk van de werknemer, op volgorde van dag. -/
  beurten : List Uitzendbeurt := []
  /-- Lid 5: werkgevers die "ten aanzien van de verrichte arbeid redelijkerwijze geacht moeten worden elkaars opvolger te zijn". -/
  opvolgers : List (Nat × Nat) := []
  /-- Lid 8 onder b: voor deze paren werkgevers geldt lid 5 niet. -/
  afwijkingLid5 : Option Opvolgerafwijking := none
  /-- Lid 8 onder a. -/
  termijnen : List Uitzendtermijnafspraak := []
  /-- Lid 2: waarin het uitzendbeding staat; `none`: er is geen. -/
  uitzendbeding : Option Afspraakbron := none
  /-- Lid 7: waarin staat dat zonder werk geen loon is verschuldigd; `none`: nergens. -/
  loonbeding : Option Afspraakbron := none
  deriving DecidableEq, Repr

/-- Is het een payrollovereenkomst? -/
@[artikel "7:692"]
def Uitzendgeval.isPayroll (g : Uitzendgeval) : Bool := art7_692_payrollovereenkomst g.contract g.inleen g.payroll

/-- Art. 7:691 lid 6 en 7:692a lid 1: is art. 7:691 van toepassing? -/
@[artikel "7:691" 6, artikel "7:692a" 1]
def Uitzendgeval.onder691 (g : Uitzendgeval) : Bool := art7_690_uitzendovereenkomst g.contract g.inleen && !g.isPayroll && !g.verband.verbonden

/-- Art. 7:691 lid 4, 5 en 8 onder b: wanneer perioden van arbeid elkaar opvolgen. -/
@[artikel "7:691" 4, artikel "7:691" 5, artikel "7:691" 8]
def Uitzendgeval.maat (g : Uitzendgeval) : Opvolgmaat :=
  { tussenpoos := 6,
    opvolgers := match g.afwijkingLid5 with
      | none => g.opvolgers
      | some a => if ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen collectieveBronnen none).beding a.bron true) a.vernietigd
          then g.opvolgers.filter fun (x, y) => !(a.paren.contains (x, y) || a.paren.contains (y, x)) else g.opvolgers }

/-- Art. 7:691 lid 4 en 5: uit deze beurten het werk dat zonder te lange tussenpoos tot dag `tot` op elkaar volgt, gezien vanuit deze werkgever. -/
@[artikel "7:691" 4, artikel "7:691" 5]
def Uitzendgeval.aaneengesloten (g : Uitzendgeval) (werkgever : Nat) (beurten : List Uitzendbeurt) (tot : Dag) : List Uitzendbeurt :=
  (g.maat.reeks (·.dienst) (beurten.filter fun b => decide (b.arbeid.op < tot) && decide (0 < b.arbeid.minuten)) { arbeid := { op := tot, minuten := 0 }, werkgever := werkgever }).filter (0 < ·.arbeid.minuten)

/-- Art. 7:691 lid 4 en 5: het werk dat op dag `op` voor de overeenkomst `d` meetelt voor lid 1 en 3. Werk van voor haar ingang telt als de laatste werkdag toen hoogstens zes maanden terug was (lezing 3), en zolang er in de overeenkomst zelf geen langere tussenpoos was. -/
@[artikel "7:691" 4, artikel "7:691" 5]
def Uitzendgeval.tellendWerk (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : List Uitzendbeurt :=
  let erin := g.beurten.filter fun b => decide (d.ingang ≤ b.arbeid.op)
  let nu := g.aaneengesloten d.werkgever erin (op + 1)
  let eigen := erin.filter fun b => b.werkgever == d.werkgever && decide (b.arbeid.op ≤ op) && decide (0 < b.arbeid.minuten)
  if eigen.all nu.contains then g.aaneengesloten d.werkgever g.beurten d.ingang ++ nu else nu

/-- Hoeveel weken deze termijn duurt. -/
@[artikel "7:691" 1, artikel "7:691" 3, artikel "7:691" 7, artikel "7:691" 8]
def Uitzendgeval.termijn (g : Uitzendgeval) (t : Uitzendtermijn) : Nat := ((g.termijnen.find? (·.voor == t)).map (·.geldend)).getD 26

/-! ## Wanneer de ketenregeling begint (art. 7:691 lid 1) -/

/-- Art. 7:691 lid 1: de dag vanaf wanneer art. 7:668a voor de overeenkomst `d` geldt, zoals dat op dag `op` staat. `none`: de werknemer heeft nog niet in genoeg weken gewerkt. -/
@[artikel "7:691" 1]
def Uitzendgeval.ketenVanaf (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Option Dag :=
  let werk := g.tellendWerk d op
  (werk.find? fun b => decide (g.termijn .keten < gewerkteWeken (werk.filter (·.arbeid.op ≤ b.arbeid.op)))).map (·.arbeid.op)

/-- De dagen waarop de stand van de gewerkte weken voor de overeenkomst `d` kan omslaan: de ingangsdag en elke dag waarop daarin voor haar werkgever is gewerkt, telkens alleen tot en met `op`. Ligt `op` voor de ingang, dan is er nog geen. -/
@[artikel "7:691" 1, artikel "7:691" 3]
def Uitzendgeval.teldagen (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : List Dag := (if d.ingang ≤ op then [d.ingang] else []) ++ ((g.beurten.filter fun b => b.werkgever == d.werkgever && decide (0 < b.arbeid.minuten)).map (·.arbeid.op)).filter fun x => decide (d.ingang ≤ x) && decide (x ≤ op)

/-- Wat art. 7:668a op dag `op` moet weten over de overeenkomst `d`. Is dat artikel daarop eenmaal van toepassing, dan blijft het zo, ook als daarna een half jaar niet wordt gewerkt. Payrolling valt onder `uitzendInGroep`: ook dat is een uitzendovereenkomst waarvoor art. 7:691 niet geldt. -/
@[artikel "7:691" 1, artikel "7:691" 6, artikel "7:692a" 1]
def Uitzendgeval.schakelsoort (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Schakelsoort :=
  if g.onder691 then .uitzend ((g.teldagen d op).findSome? (g.ketenVanaf d)) else if art7_690_uitzendovereenkomst g.contract g.inleen then .uitzendInGroep else .gewoon

/-- Eén overeenkomst van de uitzendkracht als schakel voor art. 7:668a, op dag `op` of, als zij dan voorbij is, op haar laatste dag. -/
@[artikel "7:691" 1]
def Uitzendgeval.schakel (g : Uitzendgeval) (op : Dag) (d : Arbeidscontract) : Ketenschakel := { dienst := d, soort := g.schakelsoort d (min op (d.laatsteDag.getD op)) }

/-- De keten van deze overeenkomsten op dag `op`. -/
@[artikel "7:691" 1]
def Uitzendgeval.keten (g : Uitzendgeval) (op : Dag) (eerdere : List Arbeidscontract) (laatste : Arbeidscontract) : Ketengeval := { opvolgers := g.opvolgers, eerdere := eerdere.map (g.schakel op), laatste := g.schakel op laatste }

/-- Werk op de maandag van `n` weken vanaf week `k` na 5 januari 2026, telkens één minuut. -/
def voorbeeldMaandagen (k n : Nat) (werkgever : Nat := 0) : List Uitzendbeurt := (List.range n).map fun w => { arbeid := { op := Datum.nr ⟨2026, 1, 5⟩ + 7 * (k + w), minuten := 1 }, werkgever := werkgever }

/-- **Na 26 gewerkte weken geldt de ketenregeling nog niet, op de eerste werkdag van de zevenentwintigste week wel.** Eén minuut per week is genoeg, en twee dagen in dezelfde week zijn één week, ook maandag en zondag. Een vakantie schuift het moment op. -/
theorem art7_691_lid1_zevenentwintig : let ma (w : Nat) := Datum.nr ⟨2026, 1, 5⟩ + 7 * w; let v (b : List Uitzendbeurt) (op : Dag) := ({ beurten := b } : Uitzendgeval).ketenVanaf { ingang := 0 } op
    let zondag : Uitzendbeurt := { arbeid := { op := ma 25 + 6, minuten := 60 } }; let maandag : Uitzendbeurt := { arbeid := { op := ma 26, minuten := 60 } }
    v (voorbeeldMaandagen 0 26) (ma 30) = none ∧ v (voorbeeldMaandagen 0 27) (ma 25) = none ∧ v (voorbeeldMaandagen 0 27) (ma 30) = some (ma 26) ∧ v (voorbeeldMaandagen 0 26 ++ [zondag]) (ma 30) = none ∧
    v (voorbeeldMaandagen 0 26 ++ [maandag]) (ma 30) = some (ma 26) ∧ v (voorbeeldMaandagen 0 10 ++ voorbeeldMaandagen 13 17) (ma 30) = some (ma 29) ∧
    v (voorbeeldMaandagen 0 26 ++ [{ maandag with arbeid := { maandag.arbeid with minuten := 0 } }]) (ma 30) = none := by decide +kernel

/-- **Ruim een half jaar niet werken, en het tellen begint opnieuw.** Het laatste werk was op 29 juni 2026: wie op 30 december weer begint, was precies zes maanden zonder werk en telt door; wie een dag later begint, niet. Werk bij een ander bureau telt alleen mee als dat de opvolger is, en een cao kan dat uitsluiten. -/
theorem art7_691_lid4_lid5 : let later (d : Datum) : Uitzendbeurt := { arbeid := { op := d.nr, minuten := 480 } }; let n (b : List Uitzendbeurt) (d : Datum) := gewerkteWeken (({ beurten := b } : Uitzendgeval).tellendWerk { ingang := 0 } d.nr)
    let g (o : List (Nat × Nat)) (a : Option Opvolgerafwijking) : Uitzendgeval := { beurten := voorbeeldMaandagen 0 20 1 ++ voorbeeldMaandagen 20 7, opvolgers := o, afwijkingLid5 := a }; let op := Datum.nr ⟨2026, 7, 31⟩; let dag := some (Datum.nr ⟨2026, 7, 6⟩)
    n (voorbeeldMaandagen 0 26 ++ [later ⟨2026, 12, 30⟩]) ⟨2026, 12, 30⟩ = 27 ∧ n (voorbeeldMaandagen 0 26 ++ [later ⟨2026, 12, 31⟩]) ⟨2026, 12, 31⟩ = 1 ∧
    (g [] none).ketenVanaf { ingang := 0 } op = none ∧ (g [(1, 0)] none).ketenVanaf { ingang := 0 } op = dag ∧ (g [(1, 0)] (some { paren := [(0, 1)] })).ketenVanaf { ingang := 0 } op = none ∧
    (g [(1, 0)] (some { paren := [(0, 1)], bron := .bestuursorgaan, vernietigd := true })).ketenVanaf { ingang := 0 } op = none ∧ (g [(1, 0)] (some { paren := [(0, 2)] })).ketenVanaf { ingang := 0 } op = dag ∧
    (g [(1, 0)] (some { paren := [(0, 1)], bron := .schriftelijk, vernietigd := true })).ketenVanaf { ingang := 0 } op = dag := by decide +kernel

/-- **Een dag op het rooster zonder werk overbrugt geen lange tussenpoos**, en de stand is die van de dag zelf: na 29 juni tellen de weken tot en met 29 december mee en op 30 december niet meer, als er dan niet wordt gewerkt. Werk dat nog moet komen, telt niet. -/
theorem art7_691_lid4_stand : let werk := voorbeeldMaandagen 0 26; let n (b : List Uitzendbeurt) (d : Datum) := gewerkteWeken (({ beurten := b } : Uitzendgeval).tellendWerk { ingang := 0 } d.nr); let op (d : Datum) (m : Nat) : Uitzendbeurt := { arbeid := { op := d.nr, minuten := m } }
    n werk ⟨2026, 12, 29⟩ = 26 ∧ n werk ⟨2026, 12, 30⟩ = 0 ∧ n (werk ++ [op ⟨2026, 10, 1⟩ 0, op ⟨2027, 2, 1⟩ 60]) ⟨2027, 2, 1⟩ = 1 ∧ n (werk ++ [op ⟨2026, 10, 1⟩ 60, op ⟨2027, 2, 1⟩ 60]) ⟨2027, 2, 1⟩ = 28 ∧
    (({ beurten := voorbeeldMaandagen 0 45 } : Uitzendgeval).schakel (Datum.nr ⟨2026, 5, 1⟩) { ingang := Datum.nr ⟨2026, 1, 5⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) }).teltVanaf ⟨1990, 1, 1⟩ .aantal = none := by decide +kernel

/-- Maandcontracten van januari tot en met maand `m` van 2026: de eerdere en het laatste. -/
def voorbeeldMaandcontracten (m : Nat) : List Arbeidscontract × Arbeidscontract :=
  let c (k : Nat) : Arbeidscontract := { ingang := Datum.nr ⟨2026, k, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, k, Kalender.maandLengte 2026 k⟩) }
  ((List.range (m - 1)).map (c <| · + 1), c m)

/-- **Een uitzendkracht met maandcontracten heeft in oktober een vaste baan, een payrollkracht in april.** Hij werkt sinds 5 januari elke week. Op 6 juli begint de zevenentwintigste week; het contract van juli is daarom het eerste dat telt, en dat van oktober het vierde. Bij payrolling en binnen een concern telt het eerste contract al.
Verlengt de cao de termijn tot 78 weken, dan is er in oktober nog niets vast. -/
theorem art7_691_lid1_keten : let op (g : Uitzendgeval) (m : Nat) := (g.keten (Datum.nr ⟨2026, 12, 31⟩) (voorbeeldMaandcontracten m).1 (voorbeeldMaandcontracten m).2).omgezetOp; let u : Uitzendgeval := { beurten := voorbeeldMaandagen 0 45 }; let april := some (Datum.nr ⟨2026, 4, 1⟩)
    op u 4 = none ∧ op u 9 = none ∧ op u 10 = some (Datum.nr ⟨2026, 10, 1⟩) ∧ op { u with payroll := ⟨false, true⟩ } 4 = april ∧ op { u with verband := { groepWerkgever := some 1, groepDerde := some 1 } } 4 = april ∧
    op { u with termijnen := [{ voor := .keten, weken := 78 }] } 10 = none := by decide +kernel

/-- **Voor wie art. 7:691 niet geldt, doet het aantal gewerkte weken er niet toe**: elke overeenkomst telt in de keten zoals die van een gewone werknemer. Dat geldt dus meteen voor payrolling en voor uitzenden binnen een groep. -/
theorem art7_692a_lid1_meteen (g : Uitzendgeval) (h : g.onder691 = false) (op : Dag) (d : Arbeidscontract) (geboren : Datum) (o : Ketenonderdeel) : (g.schakel op d).teltVanaf geboren o = ({ dienst := d } : Ketenschakel).teltVanaf geboren o ∧ (g.isPayroll = true → g.onder691 = false) := by
  refine ⟨?_, fun p => by simp [Uitzendgeval.onder691, p]⟩
  unfold Uitzendgeval.schakel Uitzendgeval.schakelsoort
  cases k : art7_690_uitzendovereenkomst g.contract g.inleen <;> simp [h, Ketenschakel.teltVanaf]

/-! ## Het uitzendbeding (art. 7:691 lid 2 en 3) -/

/-- Art. 7:691 lid 2 en 3: werkt het uitzendbeding in de overeenkomst `d` op dag `op`? Het moet "schriftelijk" zijn bedongen, in de uitzendovereenkomst zelf, en het "verliest zijn kracht indien de werknemer in meer dan 26 weken arbeid voor de werkgever heeft verricht". Eenmaal verloren kracht komt binnen dezelfde overeenkomst niet terug. Ligt `op` voor de ingang, dan geldt de stand van die dag, alsof de overeenkomst dan inging (lezing 3). -/
@[artikel "7:691" 2, artikel "7:691" 3]
def Uitzendgeval.bedingWerkt (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Bool := g.onder691 && g.uitzendbeding == some .schriftelijk &&
  let vanaf := { d with ingang := min d.ingang op }
  (g.teldagen vanaf op).all fun x => decide (gewerkteWeken (g.tellendWerk vanaf x) ≤ g.termijn .beding)

/-- Het einde van de terbeschikkingstelling. -/
@[artikel "7:691" 2]
structure Inleeneinde where
  op : Dag
  /-- "op verzoek van die derde" -/
  opVerzoekDerde : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:691 lid 2, eerste zin: het dienstverband nadat de terbeschikkingstelling eindigde. Werkt het beding, dan eindigt de overeenkomst die dag van rechtswege. Was zij al voorbij, dan verandert er niets. -/
@[artikel "7:691" 2]
def Uitzendgeval.naInleeneinde (g : Uitzendgeval) (d : Arbeidscontract) (e : Inleeneinde) : Arbeidscontract :=
  if e.opVerzoekDerde && g.bedingWerkt d e.op && d.loopt e.op then { d with andersGeeindigd := some e.op } else d

/-- Art. 7:691 lid 2 en 3: kan deze partij de overeenkomst op dag `op` "onverwijld opzeggen"? Alleen de werknemer, en alleen zolang het beding werkt. -/
@[artikel "7:691" 2, artikel "7:691" 3]
def Uitzendgeval.onverwijldOpzegbaar (g : Uitzendgeval) (door : Arbeidspartij) (d : Arbeidscontract) (op : Dag) : Bool := door == .werknemer && g.bedingWerkt d op

/-- Art. 7:691 lid 2 met 7:672: de laatste dag van het dienstverband bij een regelmatige opzegging. -/
@[artikel "7:691" 2, artikel "7:672" 1]
def Uitzendgeval.regelmatigEinde (g : Uitzendgeval) (z : Opzegtermijngeval) : Option Dag := if g.onverwijldOpzegbaar z.door z.duur.einde.gesloten z.op then some z.op else z.regelmatigEinde

/-- Art. 7:691 lid 2 met 7:672 lid 11 en 7:677 lid 4: wat de opzegger betaalt omdat hij te vroeg opzegt of een tijdelijk contract afbreekt, in delen van een cent en voor een beslissing van de rechter. `none`: het bedrag is onbekend. -/
@[artikel "7:691" 2, artikel "7:672" 11, artikel "7:677" 4]
def Uitzendgeval.opzegschade (g : Uitzendgeval) (z : Staandevoetzaak) : Option Nat :=
  if g.onverwijldOpzegbaar z.handeling.geval.door z.handeling.geval.duur.einde.gesloten z.handeling.geval.op then some 0 else (z.vergoedingLid4 none).map (· + z.geldendeHandeling.vergoeding (inGeldVastgesteld z.loon))

/-- **Wil de inlener de uitzendkracht niet meer, dan is zijn contract die dag voorbij**, in de eerste 26 gewerkte weken en als dat op papier staat. In de zevenentwintigste week niet meer. Haalt het bureau hem zelf weg, was het beding mondeling of alleen in een cao te vinden, of hoort het bureau bij het concern van de inlener, dan loopt het contract door. -/
theorem art7_691_lid2_lid3_einde : let ma (w : Nat) := Datum.nr ⟨2026, 1, 5⟩ + 7 * w; let d : Arbeidscontract := { ingang := ma 0, duur := .totEnMet (ma 100) }; let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 40, uitzendbeding := some .schriftelijk }
    let laatste (g : Uitzendgeval) (e : Inleeneinde) := (g.naInleeneinde d e).laatsteDag; let uit : Inleeneinde := { op := ma 26 - 1 }; let door := some (ma 100)
    laatste g uit = some (ma 26 - 1) ∧ laatste g { op := ma 26 } = door ∧ laatste g { uit with opVerzoekDerde := false } = door ∧ laatste { g with uitzendbeding := some .mondeling } uit = door ∧ laatste { g with uitzendbeding := some .cao } uit = door ∧ laatste { g with uitzendbeding := none } uit = door ∧
    laatste { g with payroll := ⟨false, true⟩ } uit = door ∧ laatste { g with verband := { groepWerkgever := some 1, groepDerde := some 1 } } uit = door ∧ laatste { g with termijnen := [{ voor := .beding, weken := 30 }] } { op := ma 30 - 1 } = some (ma 30 - 1) ∧
    laatste { g with termijnen := [{ voor := .beding, weken := 30 }] } { op := ma 30 } = door ∧ laatste { g with termijnen := [{ voor := .keten, weken := 78 }, { voor := .loon, weken := 78 }] } { op := ma 26 } = door ∧
    (g.naInleeneinde { d with andersGeeindigd := some (ma 3) } uit).laatsteDag = some (ma 3) := by decide +kernel

/-- **Een beding dat zijn kracht verloor, krijgt die niet terug door een half jaar stilte.** Wie 27 weken werkte en daarna zeven maanden thuis zit, houdt zijn contract als de inlener hem dan niet meer wil, en dat contract blijft meetellen voor de ketenregeling. Ook in een nieuw contract dat binnen zes maanden na de laatste werkdag ingaat, werkt het beding niet, tot en met 7 januari 2027. Gaat het nieuwe contract later in, dan begint alles opnieuw. -/
theorem art7_691_lid3_blijvend : let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 27, uitzendbeding := some .schriftelijk }; let feb := Datum.nr ⟨2027, 2, 1⟩; let d : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 5⟩, duur := .totEnMet (Datum.nr ⟨2027, 2, 28⟩) }
    let na (i : Dag) (op : Dag) := (g.naInleeneinde { d with ingang := i } { op := op }).laatsteDag; let eind := some (Datum.nr ⟨2027, 2, 28⟩)
    gewerkteWeken (g.tellendWerk { d with ingang := feb } feb) = 0 ∧ na d.ingang feb = eind ∧ na feb feb = some feb ∧ na (Datum.nr ⟨2026, 7, 7⟩) feb = eind ∧ na (Datum.nr ⟨2027, 1, 7⟩) feb = eind ∧ na (Datum.nr ⟨2027, 1, 8⟩) feb = some feb ∧
    (g.schakel feb d).teltVanaf ⟨1990, 1, 1⟩ .periode = some (Datum.nr ⟨2026, 7, 6⟩) ∧ (g.schakel feb { d with ingang := feb }).teltVanaf ⟨1990, 1, 1⟩ .periode = none := by decide +kernel

/-- **Op de dag waarop een nieuw contract ingaat, staat vast of het oude werk meetelt.** Wie tot en met 6 juli 2026 in 27 weken werkte, op 7 juli een nieuw contract krijgt en dan ziek wordt, houdt zijn bescherming, hoelang het ook duurt: het beding werkt niet en het contract telt voor de ketenregeling. Dat is zo tot en met een ingang op 7 januari 2027, precies zes maanden na de laatste werkdag, ook als hij pas in februari weer werkt. Gaat het contract een dag later in, dan telt het oude werk niet.
Had hij eerst 20 weken gewerkt en daarna een contract dat op tijd inging, dan maken zeven weken daarin het vol, ook als hij daar pas een half jaar na de ingang mee begint. Zit er binnen dat contract zelf meer dan zes maanden tussen twee werkdagen, dan begint het tellen opnieuw. Een dag op het rooster zonder werk, of een dag bij een ander, is daarvoor geen werkdag. -/
theorem art7_691_lid4_werkdag : let g (n : Nat) (l : List Uitzendbeurt) : Uitzendgeval := { beurten := voorbeeldMaandagen 0 n ++ l, uitzendbeding := some .schriftelijk }; let d (i : Datum) : Arbeidscontract := { ingang := i.nr, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩) }; let feb : Datum := ⟨2027, 2, 1⟩; let eind : Datum := ⟨2027, 12, 31⟩
    let werkt (g : Uitzendgeval) (i op : Datum) := g.bedingWerkt (d i) op.nr; let keten (g : Uitzendgeval) (i op : Datum) := (g.schakel op.nr (d i)).teltVanaf ⟨1990, 1, 1⟩ .aantal; let op (d : Datum) (m : Nat := 480) : Uitzendbeurt := { arbeid := { op := d.nr, minuten := m } }
    werkt (g 27 []) ⟨2026, 7, 7⟩ ⟨2026, 7, 7⟩ = false ∧ werkt (g 27 []) ⟨2026, 7, 7⟩ eind = false ∧ keten (g 27 []) ⟨2026, 7, 7⟩ eind = some (Datum.nr ⟨2026, 7, 7⟩) ∧ werkt (g 26 []) ⟨2026, 7, 7⟩ eind = true ∧
    werkt (g 27 [op feb]) ⟨2027, 1, 7⟩ feb = false ∧ keten (g 27 [op feb]) ⟨2027, 1, 7⟩ feb = some (Datum.nr ⟨2027, 1, 7⟩) ∧ werkt (g 27 [op feb]) ⟨2027, 1, 8⟩ feb = true ∧ keten (g 27 [op feb]) ⟨2027, 1, 8⟩ feb = none ∧
    (let laat := g 20 (voorbeeldMaandagen 73 7); werkt laat ⟨2026, 11, 19⟩ ⟨2027, 7, 11⟩ = true ∧ werkt laat ⟨2026, 11, 19⟩ ⟨2027, 7, 12⟩ = false ∧ keten laat ⟨2026, 11, 19⟩ eind = some (Datum.nr ⟨2027, 7, 12⟩) ∧ werkt laat ⟨2026, 11, 20⟩ eind = true) ∧
    (let gat (x : Datum) := g 20 (op x 1 :: voorbeeldMaandagen 73 7); werkt (gat ⟨2026, 11, 20⟩) ⟨2026, 11, 19⟩ eind = true ∧ werkt (gat ⟨2026, 11, 30⟩) ⟨2026, 11, 19⟩ eind = false) ∧
    (let rooster := g 20 (op ⟨2026, 11, 20⟩ 0 :: voorbeeldMaandagen 73 7); werkt rooster ⟨2026, 11, 19⟩ eind = false) ∧
    (let bijAnder := g 20 ({ op ⟨2026, 11, 20⟩ with werkgever := 1 } :: voorbeeldMaandagen 73 7); werkt bijAnder ⟨2026, 11, 19⟩ eind = false) := by decide +kernel

/-- **Ook voor een contract dat nog moet ingaan, telt het werk dat al is gedaan, en niet wat nog moet komen.** Wie sinds 5 januari 2026 elke week werkt en een nieuw contract per 1 augustus heeft, kan dat op 1 mei, na 17 weken, nog per direct opzeggen. Dat kan tot en met 5 juli, na 26 weken, en vanaf 6 juli niet meer; op 20 juli zijn het er al 29. Voor de ketenregeling telt het contract pas vanaf zijn ingang.
Stopt het werk op 6 juli en gaat het contract pas op 1 maart 2027 in, dan kan hij het tot en met 7 januari niet per direct opzeggen en daarna weer wel. -/
theorem art7_691_lid2_voorIngang : let g (n : Nat) : Uitzendgeval := { beurten := voorbeeldMaandagen 0 n, uitzendbeding := some .schriftelijk }; let d (i : Datum) : Arbeidscontract := { ingang := i.nr, aangegaan := Datum.nr ⟨2026, 4, 20⟩, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩) }; let aug : Datum := ⟨2026, 8, 1⟩; let mrt : Datum := ⟨2027, 3, 1⟩
    let kan (n : Nat) (i op : Datum) := (g n).onverwijldOpzegbaar .werknemer (d i) op.nr; let keten (op : Dag) := ((g 30).schakel op (d aug)).teltVanaf ⟨1990, 1, 1⟩ .aantal
    kan 30 aug ⟨2026, 5, 1⟩ = true ∧ kan 30 aug ⟨2026, 7, 5⟩ = true ∧ kan 30 aug ⟨2026, 7, 6⟩ = false ∧ kan 30 aug ⟨2026, 7, 20⟩ = false ∧ kan 30 aug aug = false ∧
    kan 27 mrt ⟨2027, 1, 7⟩ = false ∧ kan 27 mrt ⟨2027, 1, 8⟩ = true ∧ kan 27 mrt mrt = true ∧
    keten (Datum.nr ⟨2026, 7, 20⟩) = none ∧ keten (aug.nr - 1) = none ∧ keten aug.nr = some aug.nr := by decide +kernel

/-- **Een uitzendbeding dat in een overeenkomst zijn kracht verloor, werkt daarin nooit meer**, wat er daarna ook gebeurt. Dat geldt vanaf de ingang (`hi`); daarvoor kan de stand nog omslaan (`art7_691_lid2_voorIngang`). -/
theorem art7_691_lid3_blijftKrachteloos (g : Uitzendgeval) (d : Arbeidscontract) (op op' : Dag) (hi : d.ingang ≤ op) (h : op ≤ op') (k : g.bedingWerkt d op = false) : g.bedingWerkt d op' = false := by
  cases w : g.bedingWerkt d op' with
  | false => rfl
  | true =>
    have : g.bedingWerkt d op = true := by
      simp only [Uitzendgeval.bedingWerkt, Nat.min_eq_left hi, Nat.min_eq_left (Nat.le_trans hi h), Bool.and_eq_true, List.all_eq_true] at w ⊢
      refine ⟨w.1, fun x hx => w.2 x ?_⟩
      simp only [Uitzendgeval.teldagen, List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      refine hx.imp (fun hx => ?_) fun hx => ⟨hx.1, hx.2.1, Nat.le_trans hx.2.2 h⟩
      rw [ite_eq_left hi] at hx; rw [ite_eq_left (Nat.le_trans hi h)]; exact hx
    rw [this] at k; cases k

/-- Van dagen op volgorde zijn die tot en met `op` het begin van die tot en met een latere dag. -/
theorem dagenTot_begin (van op op' : Dag) (h : op ≤ op') (l : List Dag) (hl : l.Pairwise (· ≤ ·)) : (l.filter fun d => decide (van ≤ d) && decide (d ≤ op)) <+: (l.filter fun d => decide (van ≤ d) && decide (d ≤ op')) := by
  induction l with
  | nil => exact List.prefix_refl _
  | cons x l ih =>
    have hx := List.pairwise_cons.1 hl
    by_cases hv : van ≤ x
    · by_cases ho : x ≤ op
      · simpa [List.filter_cons, hv, ho, Nat.le_trans ho h] using ih hx.2
      · have leeg : ((x :: l).filter fun d => decide (van ≤ d) && decide (d ≤ op)) = [] := by
          simp only [List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro d hd _ hd'
          rcases List.mem_cons.1 hd with e | e
          · exact ho (e ▸ hd')
          · exact ho (Nat.le_trans (hx.1 d e) hd')
        rw [leeg]; exact List.nil_prefix
    · simpa [List.filter_cons, hv] using ih hx.2

/-- **Geldt art. 7:668a eenmaal voor een overeenkomst, dan blijft dat zo, en vanaf dezelfde dag.** Voor haar ingang geldt het nog niet. Zij valt nooit meer uit de keten doordat er daarna niet wordt gewerkt. Het werk staat op volgorde van dag (`hs`). -/
theorem art7_691_lid1_blijftTellen (g : Uitzendgeval) (d : Arbeidscontract) (op op' v : Dag) (geboren : Datum) (o : Ketenonderdeel) (h : op ≤ op') (hs : (g.beurten.map (·.arbeid.op)).Pairwise (· ≤ ·))
    (k : (g.schakel op d).teltVanaf geboren o = some v) : (g.schakel op' d).teltVanaf geboren o = some v := by
  have hm : min op (d.laatsteDag.getD op) ≤ min op' (d.laatsteDag.getD op') := by
    cases d.laatsteDag with
    | none => simpa using h
    | some x => exact Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left ..) h, Nat.min_le_right ..⟩
  have hp := dagenTot_begin d.ingang _ _ hm _ (List.Pairwise.sublist (List.Sublist.map (·.arbeid.op) (List.filter_sublist (p := fun b : Uitzendbeurt => b.werkgever == d.werkgever && decide (0 < b.arbeid.minuten)) (l := g.beurten))) hs)
  have hp' : g.teldagen d (min op (d.laatsteDag.getD op)) <+: g.teldagen d (min op' (d.laatsteDag.getD op')) := by
    unfold Uitzendgeval.teldagen
    by_cases hi : d.ingang ≤ min op (d.laatsteDag.getD op)
    · rw [ite_eq_left hi, ite_eq_left (Nat.le_trans hi hm)]
      exact (List.cons_prefix_cons (a := d.ingang) (b := d.ingang)).2 ⟨rfl, hp⟩
    · rw [ite_eq_right hi, List.nil_append, List.filter_eq_nil_iff.2 fun x _ => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        exact fun a b => hi (Nat.le_trans a b)]
      exact List.nil_prefix
  have gelijk : (g.schakel op' d) = (g.schakel op d) := by
    unfold Uitzendgeval.schakel Uitzendgeval.schakelsoort
    cases u : g.onder691 with
    | false => rfl
    | true =>
      cases f : (g.teldagen d (min op (d.laatsteDag.getD op))).findSome? (g.ketenVanaf d) with
      | none => simp [Uitzendgeval.schakel, Uitzendgeval.schakelsoort, u, f, Ketenschakel.teltVanaf] at k
      | some x =>
        have f' := List.IsPrefix.findSome?_eq_some hp' f
        simp only [ite_true]
        exact congrArg (fun z => ({ dienst := d, soort := .uitzend z } : Ketenschakel)) f'
  rw [gelijk]; exact k

/-- **Met een uitzendbeding kan de uitzendkracht per direct weg, zonder te betalen**, ook uit een contract dat niet tussentijds kan worden opgezegd. Het bureau kan dat niet. Na 26 gewerkte weken kan hij het ook niet meer. Zonder het beding had hij € 9.300 moeten betalen: het loon tot het einde van april. -/
theorem art7_691_lid2_lid3_opzeggen : let d : Arbeidscontract := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 4, 30⟩) }; let z (p : Arbeidspartij) : Staandevoetzaak := { handeling := { geval := { op := Datum.nr ⟨2026, 1, 31⟩, door := p, duur := { einde := { dienst := d } } }, tegen := Datum.nr ⟨2026, 1, 31⟩ }, loon := [(.geld, 310000)] }
    let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 4, uitzendbeding := some .schriftelijk }; let lang : Uitzendgeval := { g with beurten := (List.range 31).map fun w => { arbeid := { op := Datum.nr ⟨2025, 7, 1⟩ + 7 * w, minuten := 480 } } }; let schade := some (930000 * loonnoemer)
    g.opzegschade (z .werknemer) = some 0 ∧ g.opzegschade (z .werkgever) = schade ∧ { g with uitzendbeding := none }.opzegschade (z .werknemer) = schade ∧ lang.opzegschade (z .werknemer) = schade ∧
    g.regelmatigEinde (z .werknemer).handeling.geval = some (Datum.nr ⟨2026, 1, 31⟩) ∧ lang.regelmatigEinde (z .werknemer).handeling.geval = some (Datum.nr ⟨2026, 4, 30⟩) := by decide +kernel

/-- **Ook bij een vast contract hoeft de uitzendkracht geen opzegtermijn in acht te nemen zolang het beding werkt.** Zonder beding betaalt hij het loon van februari als hij op 31 januari per direct weggaat. -/
theorem art7_691_lid2_opzegtermijn : let h : Opzeghandeling := { geval := voorbeeldOpzegging .werknemer ⟨2026, 1, 5⟩ ⟨2026, 1, 31⟩, tegen := Datum.nr ⟨2026, 1, 31⟩ }; let z : Staandevoetzaak := { handeling := h, loon := [(.geld, 310000)] }; let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 4, uitzendbeding := some .schriftelijk }
    g.opzegschade z = some 0 ∧ { g with uitzendbeding := none }.opzegschade z = some (310000 * loonnoemer) := by decide +kernel

/-! ## Aanzeggen en doorwerken met een uitzendbeding (art. 7:691 lid 2 met 7:668) -/

/-- Art. 7:691 lid 2 met 7:668 lid 1 en 2: de uiterste dag om aan te zeggen. `none`: er is geen verplichting, ook omdat het beding op die dag nog werkt. -/
@[artikel "7:691" 2, artikel "7:668" 1]
def Uitzendgeval.aanzegplichtOp (g : Uitzendgeval) (e : Eindegeval) : Option Dag := e.aanzegplichtOp.filter (!g.bedingWerkt e.gesloten ·)

/-- Art. 7:691 lid 2 met 7:668 lid 3: de vergoeding voor niet of te laat aanzeggen. -/
@[artikel "7:691" 2, artikel "7:668" 3]
def Uitzendgeval.aanzegvergoeding (g : Uitzendgeval) (e : Eindegeval) (berichten : List Aanzegging) (maandloon : Nat) : Nat × Nat := if (g.aanzegplichtOp e).isSome then e.aanzegvergoeding berichten maandloon else (0, 1)

/-- Art. 7:691 lid 2 met 7:668 lid 4 en 5: wordt de overeenkomst geacht te zijn voortgezet? Waar de werkgever zonder het beding had moeten aanzeggen, zou lid 4 onder a gelden, en dat is uitgesloten. In de andere gevallen gelden onderdeel b en lid 5 gewoon. -/
@[artikel "7:691" 2, artikel "7:668" 4, artikel "7:668" 5]
def Uitzendgeval.geachtVoortgezet (g : Uitzendgeval) (e : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Bool := e.aanzegplichtOp.all (!g.bedingWerkt e.gesloten ·) && e.geachtVoortgezet berichten v

/-- **Met een werkend uitzendbeding hoeft het bureau niet te laten weten of het contract doorgaat, en zwijgen kost niets.** Het contract wordt dan ook niet vanzelf met een jaar verlengd. Werkte de uitzendkracht op de uiterste dag al in meer dan 26 weken, dan geldt alles weer. -/
theorem art7_691_lid2_aanzeggen : let g (n : Nat) (b : Option Afspraakbron) : Uitzendgeval := { beurten := voorbeeldMaandagen 0 n, uitzendbeding := b }; let e := voorbeeldJaarcontract; let s := some Afspraakbron.schriftelijk; let u := Datum.nr ⟨2026, 11, 30⟩
    (g 26 s).aanzegplichtOp e = none ∧ (g 27 s).aanzegplichtOp e = some u ∧ (g 26 none).aanzegplichtOp e = some u ∧ (g 26 s).aanzegvergoeding e [] 310000 = (0, 1) ∧ (g 27 s).aanzegvergoeding e [] 310000 = (310000, 1) ∧
    (g 26 s).geachtVoortgezet e [] {} = false ∧ (g 27 s).geachtVoortgezet e [] {} = true ∧ (g 26 none).geachtVoortgezet e [] {} = true := by decide +kernel

/-- **Onderdeel b van art. 7:668 lid 4 en lid 5 blijven gelden.** Een kort contract dat zonder bezwaar doorloopt, geldt ook met een uitzendbeding als verlengd. Dat hangt niet af van het beding of het aantal weken. -/
theorem art7_691_lid2_onderB (g : Uitzendgeval) (e : Eindegeval) (l : List Aanzegging) (v : Verstrekentijd) (h : e.aanzegplichtOp = none) : g.geachtVoortgezet e l v = e.geachtVoortgezet l v ∧
    (let kort : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩) } }; kort.aanzegplichtOp = none ∧ kort.geachtVoortgezet [] {} = true) :=
  ⟨by simp [Uitzendgeval.geachtVoortgezet, h], by decide +kernel⟩

/-! ## Geen werk, geen loon (art. 7:691 lid 7 en 7:692a lid 1) -/

/-- Art. 7:691 lid 7: hoeveel weken er voor de werkgever van de overeenkomst `d` is gewerkt in de weken voor die van dag `op`. Alle weken tellen: lid 4 en 5 gelden hier niet (lezing 4). -/
@[artikel "7:691" 7]
def Uitzendgeval.loonwekenVoor (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Nat := gewerkteWeken (g.beurten.filter fun b => b.werkgever == d.werkgever && decide (kalenderweekVan b.arbeid.op < kalenderweekVan op))

/-- Art. 7:691 lid 7: geldt in de overeenkomst `d` op dag `op` het beding dat zonder werk geen loon is verschuldigd? "Bij schriftelijke overeenkomst", en "tot ten hoogste de eerste 26 weken waarin de werknemer arbeid verricht". Gaat het verder, dan is het nietig (art. 7:628 lid 10). Of zij op dag `op` loopt, staat hier niet in. -/
@[artikel "7:691" 7, artikel "7:628" 10]
def Uitzendgeval.zonderWerkGeenLoon (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Bool :=
  g.onder691 && g.loonbeding.any fun b => (Arbeidsdwang.tenNadeleAlleen (if g.loonwekenVoor d op < g.termijn .loon then [.schriftelijk] else []) (some .nietig)).beding b true == .geldig

/-- **In de eerste 26 gewerkte weken kan op papier staan dat geen werk geen loon betekent.** Dat geldt nog de hele zesentwintigste week, en ook in een week zonder werk daarvoor. De week erna is er altijd loon, ook als er dan niet wordt gewerkt: eerder dan de ketenregeling, die op de eerste werkdag wacht. Een cao kan de termijn verlengen, maar is zelf geen schriftelijke overeenkomst. -/
theorem art7_691_lid7_weken : let ma (w : Nat) := Datum.nr ⟨2026, 1, 5⟩ + 7 * w; let g (b : List Uitzendbeurt) : Uitzendgeval := { beurten := b, loonbeding := some .schriftelijk }; let vol := g (voorbeeldMaandagen 0 26)
    vol.zonderWerkGeenLoon { ingang := 0 } (ma 25 + 6) = true ∧ vol.zonderWerkGeenLoon { ingang := 0 } (ma 26) = false ∧ vol.ketenVanaf { ingang := 0 } (ma 28) = none ∧ (g (voorbeeldMaandagen 0 25)).zonderWerkGeenLoon { ingang := 0 } (ma 40) = true ∧ { vol with loonbeding := some .mondeling }.zonderWerkGeenLoon { ingang := 0 } (ma 3) = false ∧
    { vol with loonbeding := some .cao }.zonderWerkGeenLoon { ingang := 0 } (ma 3) = false ∧ { vol with loonbeding := none }.zonderWerkGeenLoon { ingang := 0 } (ma 3) = false ∧ { vol with termijnen := [{ voor := .loon, weken := 78 }] }.zonderWerkGeenLoon { ingang := 0 } (ma 60) = true ∧ { vol with termijnen := [{ voor := .loon, weken := 79 }] }.zonderWerkGeenLoon { ingang := 0 } (ma 26) = false ∧
    { vol with payroll := ⟨false, true⟩ }.zonderWerkGeenLoon { ingang := 0 } (ma 3) = false ∧ { vol with verband := { groepWerkgever := some 1, groepDerde := some 1 } }.zonderWerkGeenLoon { ingang := 0 } (ma 3) = false := by decide +kernel

/-- **Na een lange onderbreking begint de ketenregeling opnieuw te tellen, maar de tijd zonder loon niet.** Lid 4 en 5 noemen alleen de termijnen van lid 1 en 3, terwijl lid 8 onder a die van lid 7 in één adem met die twee noemt. Wie in 2026 in 26 weken werkte en in 2028 terugkomt, heeft voor de ketenregeling één week gewerkt en voor het loon al zijn tijd gehad.
Andersom telt werk bij de vorige werkgever wel voor de ketenregeling en niet voor het loon. -/
theorem art7_691_lid4_lid7_verschil : let terug := Datum.nr ⟨2028, 1, 3⟩; let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 26 ++ [{ arbeid := { op := terug, minuten := 480 } }], loonbeding := some .schriftelijk }
    let ander : Uitzendgeval := { beurten := voorbeeldMaandagen 0 26 1 ++ voorbeeldMaandagen 26 1, opvolgers := [(0, 1)], loonbeding := some .schriftelijk }; let juli := Datum.nr ⟨2026, 7, 6⟩
    gewerkteWeken (g.tellendWerk { ingang := 0 } terug) = 1 ∧ g.zonderWerkGeenLoon { ingang := 0 } terug = false ∧ ander.ketenVanaf { ingang := 0 } juli = some juli ∧ ander.zonderWerkGeenLoon { ingang := 0 } juli = true := by decide +kernel

/-- Art. 7:691 lid 7 als `Loonuitsluitingsweg` voor de overeenkomst `d`, zoals het op dag `op` staat. Alleen zolang zij loopt. Is het loon die dag uitgesloten, dan is het dat de hele kalenderweek, voor zover de overeenkomst dan loopt. -/
@[artikel "7:691" 7]
def Uitzendgeval.uitzendweg (g : Uitzendgeval) (d : Arbeidscontract) (op : Dag) : Option Loonuitsluitingsweg :=
  let week := 7 * kalenderweekVan op + 6
  if d.loopt op && g.zonderWerkGeenLoon d op then some (.uitzendkracht (min week (d.laatsteDag.getD week)) d.ingang) else none

/-- **De uitzendweg van art. 7:628 en 7:628a sluit het loon precies uit op de dagen van de overeenkomst waarop art. 7:691 lid 7 dat toelaat**, en de hele week is gelijk. Op die dagen is het ook een oproepovereenkomst, hoe vast de uren ook zijn. -/
theorem art7_691_lid7_weg (g : Uitzendgeval) (d : Arbeidscontract) (op op' : Dag) (u : Urenvastlegging) (h : u.vast = true) : (g.uitzendweg d op).any (·.sluitLoonUit op) = (d.loopt op && g.zonderWerkGeenLoon d op) ∧ ({ uren := u, uitsluiting := g.uitzendweg d op } : Werktijdafspraak).oproep op = (d.loopt op && g.zonderWerkGeenLoon d op) ∧
    (kalenderweekVan op = kalenderweekVan op' → g.zonderWerkGeenLoon d op = g.zonderWerkGeenLoon d op') := by
  have t : op ≤ 7 * kalenderweekVan op + 6 := by
    have a := Nat.div_add_mod op 7
    have b := Nat.mod_lt op (show 7 > 0 by decide)
    show op ≤ 7 * (op / 7) + 6
    exact Nat.le_trans (Nat.le_of_eq a.symm) (Nat.add_le_add_left (Nat.le_of_lt_succ b) _)
  have w : (g.uitzendweg d op).any (·.sluitLoonUit op) = (d.loopt op && g.zonderWerkGeenLoon d op) := by
    unfold Uitzendgeval.uitzendweg
    cases k : d.loopt op && g.zonderWerkGeenLoon d op
    · simp
    · simp only [Bool.and_eq_true, Arbeidscontract.loopt, decide_eq_true_eq] at k
      have e : op ≤ d.laatsteDag.getD (7 * kalenderweekVan op + 6) := by
        cases l : d.laatsteDag with
        | none => exact t
        | some x => simpa [l] using k.1.2
      simp only [ite_true, Option.any_some, Loonuitsluitingsweg.sluitLoonUit, k.1.1, decide_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.le_min.2 ⟨t, e⟩
  refine ⟨w, ?_, fun e => by unfold Uitzendgeval.zonderWerkGeenLoon Uitzendgeval.loonwekenVoor; rw [e]⟩
  rw [← w]
  unfold Werktijdafspraak.oproep Uitzendgeval.uitzendweg
  cases d.loopt op && g.zonderWerkGeenLoon d op <;> simp [h, Loonuitsluitingsweg.werkt]

/-- **Na het contract en ervoor is er niets uit te sluiten, ook niet halverwege een week.** Het contract loopt van woensdag 7 januari tot en met donderdag 15 januari 2026. -/
theorem art7_691_lid7_looptijd : let g : Uitzendgeval := { loonbeding := some .schriftelijk }; let dag (t : Nat) := Datum.nr ⟨2026, 1, t⟩; let d : Arbeidscontract := { ingang := dag 7, duur := .totEnMet (dag 15) }
    g.uitzendweg d (dag 6) = none ∧ g.uitzendweg d (dag 7) = some (.uitzendkracht (dag 11) (dag 7)) ∧ g.uitzendweg d (dag 15) = some (.uitzendkracht (dag 15) (dag 7)) ∧ g.uitzendweg d (dag 16) = none ∧
    (g.uitzendweg d (dag 8)).any (·.sluitLoonUit (dag 6)) = false ∧ g.uitzendweg { ingang := dag 7 } (dag 15) = some (.uitzendkracht (dag 18) (dag 7)) := by decide +kernel

/-- Art. 7:691 lid 7, tweede zin, en 7:692a lid 1: welke leden van art. 7:628 voor deze overeenkomst "niet van toepassing" zijn. Het zijn de leden die een gewone werkgever toelaten in de eerste zes maanden geen loon te betalen als er geen werk is (lid 5 en 6) en een cao dat te verlengen (lid 7). -/
@[artikel "7:691" 7, artikel "7:692a" 1]
def Uitzendgeval.nietGeldend628 (g : Uitzendgeval) : List Nat := if g.isPayroll then [5, 6] else if g.onder691 then [5, 6, 7] else []

/-- **Bij uitzenden gaan lid 5, 6 en 7 van art. 7:628 opzij, bij payrolling alleen lid 5 en 6.** Lid 7 laat een cao "de periode, bedoeld in lid 5", verlengen. Bij payrolling blijft dat lid dus gelden zonder de periode waar het over gaat. Binnen een groep geldt art. 7:628 helemaal. -/
theorem art7_692a_lid1_628 (g : Uitzendgeval) (h : art7_690_uitzendovereenkomst g.contract g.inleen = true) : (g.isPayroll = true → g.nietGeldend628 = [5, 6]) ∧
    (g.isPayroll = false → g.nietGeldend628 = if g.verband.verbonden then [] else [5, 6, 7]) := by
  refine ⟨fun p => by simp [Uitzendgeval.nietGeldend628, p], fun p => ?_⟩
  cases k : g.verband.verbonden <;> simp [Uitzendgeval.nietGeldend628, Uitzendgeval.onder691, p, h, k]

/-- **Een week waarin de uitzendkracht wel was ingeroosterd maar niet werkte, verbruikt niets van de 26 weken.** Eén gewerkte minuut wel. -/
theorem art7_691_lid7_nietGewerkt : let g (minuten : Nat) : Uitzendgeval := { beurten := voorbeeldMaandagen 0 25 ++ [{ arbeid := { op := Datum.nr ⟨2026, 6, 29⟩, minuten := minuten } }], loonbeding := some .schriftelijk }; let juli := Datum.nr ⟨2026, 7, 6⟩
    (g 0).loonwekenVoor { ingang := 0 } juli = 25 ∧ (g 0).zonderWerkGeenLoon { ingang := 0 } juli = true ∧ (g 1).loonwekenVoor { ingang := 0 } juli = 26 ∧ (g 1).zonderWerkGeenLoon { ingang := 0 } juli = false := by decide +kernel

/-- **Alle regels tellen vanuit de werkgever van de overeenkomst.** Wie in 27 weken voor werkgever 1 werkte, is in zijn contract met werkgever 1 beschermd: de inlener kan het niet beëindigen, zonder werk is er loon, weglopen kost geld, het bureau moet aanzeggen en het contract telt in de keten. In een contract met werkgever 0, die geen opvolger is, geldt dat allemaal niet. -/
theorem art7_691_werkgever : let g : Uitzendgeval := { beurten := voorbeeldMaandagen 0 27 1, uitzendbeding := some .schriftelijk, loonbeding := some .schriftelijk }; let op := Datum.nr ⟨2026, 8, 3⟩; let eind := Datum.nr ⟨2026, 12, 31⟩
    let d (w : Nat) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet eind, werkgever := w }; let z (w : Nat) : Staandevoetzaak := { handeling := { geval := { op := op, door := .werknemer, duur := { einde := { dienst := d w } } }, tegen := op }, loon := [(.geld, 310000)] }
    let uit (w : Nat) := ((g.naInleeneinde (d w) { op := op }).laatsteDag, g.regelmatigEinde (z w).handeling.geval, g.opzegschade (z w) == some 0, (g.uitzendweg (d w) op).isSome); let na (w : Nat) := (g.aanzegplichtOp { dienst := d w }, g.geachtVoortgezet { dienst := d w } [] {}, (g.schakel eind (d w)).teltVanaf ⟨1990, 1, 1⟩ .aantal)
    uit 1 = (some eind, some eind, false, false) ∧ uit 0 = (some op, some op, true, true) ∧ na 1 = (some (Datum.nr ⟨2026, 11, 30⟩), true, some (Datum.nr ⟨2026, 7, 6⟩)) ∧ na 0 = (none, false, none) := by decide +kernel

/-! ## Welke weg geldt (art. 7:628 lid 5, 7:691 lid 6 en 7, 7:692a lid 1 en 2) -/

/-- De weg waarlangs het loon zonder werk voor deze werknemer, met overeenkomst `d`, op dag `op` kan zijn uitgesloten. Zolang lid 5 van art. 7:628 geldt, de gewone weg (`gewoon`); anders die van art. 7:692a lid 2 voor payrolling (`payroll`) of die van art. 7:691 lid 7. -/
@[artikel "7:628" 5, artikel "7:691" 6, artikel "7:691" 7, artikel "7:692a" 1]
def Uitzendgeval.loonuitsluitingsweg (g : Uitzendgeval) (d : Arbeidscontract) (gewoon : Option Loonuitsluiting) (payroll : Option Payrollgeval) (op : Dag) : Option Loonuitsluitingsweg :=
  if !g.nietGeldend628.contains 5 then gewoon.map .gewoon else if g.isPayroll then payroll.bind (·.weg) else g.uitzendweg d op

/-- **Eén beding, drie uitkomsten.** Op 1 juli 2026 heeft de uitzendkracht die in tien weken werkte nog geen recht op loon zonder werk. Werkt hij binnen het concern, dan gelden de gewone zes maanden en heeft hij het wel. Een payrollkracht had het van het begin af als het bij de inlener niet gebruikelijk is, en anders na zes maanden. -/
theorem art7_628_wegen : let i := Datum.nr ⟨2026, 1, 1⟩; let u : Uitzendgeval := { beurten := voorbeeldMaandagen 0 10, loonbeding := some .schriftelijk }; let groep := { u with verband := { groepWerkgever := some 1, groepDerde := some 1 } }; let pay := { u with payroll := ⟨false, true⟩ }
    let p := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩; let loon (g : Uitzendgeval) (p : Payrollschakel) (d : Datum) := ({ op := d.nr, basis := .naarTijdruimte 20000, uitsluiting := g.loonuitsluitingsweg { ingang := i } (some { contract := { van := i } }) (some { laatste := p }) d.nr } : NietGewerkt).loon
    loon u p ⟨2026, 6, 30⟩ = 0 ∧ loon u p ⟨2026, 7, 1⟩ = 0 ∧ loon groep p ⟨2026, 6, 30⟩ = 0 ∧ loon groep p ⟨2026, 7, 1⟩ = 20000 ∧ loon pay p ⟨2026, 6, 30⟩ = 0 ∧ loon pay p ⟨2026, 7, 1⟩ = 20000 ∧ loon pay { p with grond := {} } ⟨2026, 1, 1⟩ = 20000 ∧ loon { u with loonbeding := none } p ⟨2026, 1, 5⟩ = 20000 := by decide +kernel

/-- **Een payrollkracht zonder loongarantie is daardoor geen oproepkracht, een uitzendkracht en een gewone werknemer wel.** Art. 7:628a lid 9 onder b noemt art. 7:628 lid 5 en 7 en art. 7:691 lid 7, maar niet art. 7:692a lid 2. Wie vaste uren heeft op papier en volgens dat lid geen loon zonder werk, mist dus de bescherming van art. 7:628a tegen late oproepen en het aanbod voor vaste uren. -/
theorem art7_628a_lid9_payroll (p : Payrollgeval) (op : Dag) (u : Urenvastlegging) (h : u.vast = true) : ({ uren := u, uitsluiting := p.weg } : Werktijdafspraak).oproep op = false ∧ (let p : Payrollgeval := { laatste := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ }; p.weg.any (·.sluitLoonUit (Datum.nr ⟨2026, 6, 30⟩)) = true ∧ p.weg.any (·.sluitLoonUit (Datum.nr ⟨2026, 7, 1⟩)) = false) ∧
    (let op := Datum.nr ⟨2026, 2, 2⟩; ({ uren := u, uitsluiting := ({ beurten := voorbeeldMaandagen 0 4, loonbeding := some .schriftelijk } : Uitzendgeval).uitzendweg { ingang := op } op } : Werktijdafspraak).oproep op = true ∧ ({ uren := u, uitsluiting := some (.gewoon { contract := { van := op } }) } : Werktijdafspraak).oproep op = true) := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · have w : p.weg.any (·.werkt op) = false := by
      unfold Payrollgeval.weg
      cases p.uitgesloten with
      | none => rfl
      | some t => cases l : t.totEnMet <;> simp [l, Loonuitsluitingsweg.werkt]
    simp [Werktijdafspraak.oproep, h, w]
  · rw [(art7_691_lid7_weg _ _ _ 0 u h).2.1]; decide +kernel
  · have w : (Loonuitsluitingsweg.gewoon { contract := { van := Datum.nr ⟨2026, 2, 2⟩ } }).werkt (Datum.nr ⟨2026, 2, 2⟩) = true := by decide +kernel
    simp [Werktijdafspraak.oproep, w]

/-! ## Werk op een zeeschip (art. 7:693) -/

/-- Of een zeeschip onder afdeling 12 valt (art. 7:695 lid 1). -/
@[artikel "7:695" 1]
structure Zeeschipvlag where
  /-- Gerechtigd "de vlag van het Koninkrijk te voeren", op grond van voor Nederland geldende rechtsregels. -/
  koninkrijk : Bool
  /-- Gerechtigd "een andere vlag te voeren". -/
  andereVlag : Bool := !koninkrijk
  deriving DecidableEq, Repr

/-- Art. 7:695 lid 1: is dit een zeeschip waarop afdeling 12 van toepassing is? `nederlandsRecht`: de zee-arbeidsovereenkomst wordt beheerst door Nederlands recht. -/
@[artikel "7:695" 1]
def Zeeschipvlag.onderAfdeling12 (z : Zeeschipvlag) (nederlandsRecht : Bool) : Bool := z.koninkrijk || (z.andereVlag && nederlandsRecht)

/-- Een verplichting uit een artikel van afdeling 12, met het nummer en de letter van dat artikel. -/
@[artikel "7:693"]
structure Zeearbeidsverplichting where
  nummer : Nat
  letter : Option Char := none
  deriving DecidableEq, Repr

/-- Art. 7:693: vloeit de verplichting voort uit "de artikelen 706 tot en met 709, 717 tot en met 720, 734 tot en met 734l"? -/
@[artikel "7:693"]
def Zeearbeidsverplichting.genoemd (v : Zeearbeidsverplichting) : Bool :=
  (v.letter.isNone && ((decide (706 ≤ v.nummer) && decide (v.nummer ≤ 709)) || (decide (717 ≤ v.nummer) && decide (v.nummer ≤ 720)))) || (v.nummer == 734 && v.letter.all fun c => decide ('a' ≤ c) && decide (c ≤ 'l'))

/-- Werk voor een derde aan boord van een zeeschip. -/
@[artikel "7:693"]
structure Scheepsuitzending where
  contract : Contract := ⟨.werk .dienst true .bepaald, .geld⟩
  inleen : Terbeschikkingstelling := ⟨true, true, true⟩
  /-- Het schip aan boord waarvan "de arbeid … wordt verricht"; `none`: er wordt niet aan boord gewerkt. -/
  schip : Option Zeeschipvlag
  /-- Nederlands recht is van toepassing op de arbeidsovereenkomst. -/
  arbeidsrechtNederlands : Bool := true
  /-- Nederlands recht is van toepassing op "de overeenkomst tussen de werkgever en de derde". -/
  opdrachtrechtNederlands : Bool := true
  /-- De verplichtingen met de nakoming waarvan de werkgever "in gebreke is". -/
  inGebreke : List Zeearbeidsverplichting := []
  deriving DecidableEq, Repr

/-- Art. 7:693: voor welke verplichtingen van de werkgever is de derde aansprakelijk? -/
@[artikel "7:693", artikel "7:695" 1]
def Scheepsuitzending.derdeAansprakelijkVoor (s : Scheepsuitzending) : List Zeearbeidsverplichting :=
  if art7_690_uitzendovereenkomst s.contract s.inleen && s.schip.any (·.onderAfdeling12 s.arbeidsrechtNederlands) then s.inGebreke.filter (·.genoemd) else []

/-- **De reder die een bemanningslid inhuurt, betaalt als het uitzendbureau dat niet doet**, maar alleen voor de genoemde artikelen. Is het bureau niet in gebreke, dan hoeft de derde niets. Aan de wal geldt dit niet. -/
theorem art7_693_artikelen : let a (n : Nat) (c : Option Char := none) : Zeearbeidsverplichting := ⟨n, c⟩; let s (l : List Zeearbeidsverplichting) : Scheepsuitzending := { schip := some { koninkrijk := true }, inGebreke := l }
    let wel := [a 706, a 709, a 717, a 720, a 734, a 734 (some 'a'), a 734 (some 'l')]; let niet := [a 705, a 710, a 716, a 721, a 733, a 735, a 734 (some 'm'), a 738 (some 'a'), a 706 (some 'a')]
    (s (wel ++ niet)).derdeAansprakelijkVoor = wel ∧ (s []).derdeAansprakelijkVoor = [] ∧ { s wel with schip := none }.derdeAansprakelijkVoor = [] ∧ { s wel with inleen := ⟨true, true, false⟩ }.derdeAansprakelijkVoor = [] := by decide

/-- **Onder Nederlandse vlag ontkomt de derde er niet aan door buitenlands recht te kiezen.** Het recht van zijn overeenkomst met het uitzendbureau doet er nooit toe. Vaart het schip onder een andere vlag, dan valt het alleen onder art. 7:695 lid 1 als Nederlands recht de arbeidsovereenkomst beheerst. -/
theorem art7_693_ongeachtRecht (s : Scheepsuitzending) (a o : Bool) : { s with opdrachtrechtNederlands := o }.derdeAansprakelijkVoor = s.derdeAansprakelijkVoor ∧
    (s.schip = some { koninkrijk := true } → { s with arbeidsrechtNederlands := a }.derdeAansprakelijkVoor = s.derdeAansprakelijkVoor) ∧
    (let v : Zeearbeidsverplichting := ⟨706, none⟩; let vreemd (a : Bool) : Scheepsuitzending := { schip := some { koninkrijk := false }, arbeidsrechtNederlands := a, inGebreke := [v] }; (vreemd true).derdeAansprakelijkVoor = [v] ∧ (vreemd false).derdeAansprakelijkVoor = []) := by
  refine ⟨rfl, fun h => ?_, by decide⟩
  simp [Scheepsuitzending.derdeAansprakelijkVoor, h, Zeeschipvlag.onderAfdeling12]

end Wetgeving.BurgerlijkWetboek
