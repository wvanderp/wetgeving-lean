import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidDeskundige
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidZiekteloon

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 6: weer aan het werk na ziekte (art. 7:658a en 7:658b)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De taak van lid 1 en de kern van lid 4 staan in `ZiekteEnOntslag.lean` (`Ziektegeval.taak`, `art7_658a_lid4_passend`); `Ziekteverzuim.ziektegeval` rekent het tijdvak uit. De deskundige van art. 7:658b staat samen met die van art. 7:629a in `ArbeidDeskundige.lean`. Hoe dit past bij de
Arbeidsomstandighedenwet, staat in `Arbeidsomstandighedenwet/Samenhang/BurgerlijkWetboek.lean`.

**Lezingen.**
1. *Het tijdvak (lid 1).* De plicht om bij een ander bedrijf te zoeken, loopt zolang het tijdvak van art. 7:629 loopt, ook op een wachtdag of als de werknemer door art. 7:629 lid 3 even geen loon krijgt. Andere lezing: alleen over dagen waarop hij echt recht op loon heeft (`art7_658a_lid1_zonderLoon`).
2. *Zo tijdig mogelijk (lid 2).* Een stap die te laat kwam, telt niet als nakoming. Andere lezing: dan is de plicht alsnog vervuld, en blijft alleen de schade door het uitstel.
3. *Alleen binnen de taak (lid 2).* Stappen naar een ander bedrijf hoeven alleen als lid 1 dat op die dag vraagt. Andere lezing: de werkgever moet ze al voorbereiden voordat vaststaat dat er in zijn bedrijf niets is.
4. *Wie weigert mee te werken (lid 3).* Het plan moet er zijn "in overeenstemming met" de werknemer, en hij moet meewerken aan de evaluatie. Weigert hij dat zonder deugdelijke grond, hoewel de werkgever het hem vroeg, dan schiet de werkgever niet tekort; het kost de werknemer zijn loon (art. 7:629 lid 3 onder e). Heeft hij een goede
   reden, bijvoorbeeld een slecht voorstel, dan is er nog geen plan. Andere lezing: zonder instemming is er nooit een plan, en blijft de werkgever in gebreke.
5. *Gronden om te weigeren (lid 4).* Alleen redenen van lichamelijke, geestelijke of sociale aard tellen. Andere lezing: ook andere redenen, zoals een veel lager loon, kunnen maken dat het werk niet "voor de krachten en bekwaamheden" is berekend. De redenen wegen samen: ook bezwaren die elk apart te klein zijn, kunnen samen genoeg zijn. Andere lezing: elk bezwaar wordt apart gewogen.
6. *Burgerservicenummer (lid 5).* Dit mag worden gegeven zonder dat de noodzaak apart wordt getoetst ("alsmede"), maar alleen van de persoon om wie het gaat. Andere lezing: "voor zover deze noodzakelijk zijn" hoort ook bij het nummer.
7. *Eigenrisicodrager (lid 6).* De periode waarin hij ziekengeld moet betalen, komt in de plaats van het tijdvak van recht op loon. Andere lezing: dat tijdvak moet daarnaast ook nog lopen.
8. *Alleen lid 2 (7:658b lid 1).* Voor een vordering om een plan van aanpak (7:658a lid 3) is geen verklaring nodig. Andere lezing: het plan hoort bij dezelfde taak, dus wel.
9. *Het plan na het loontijdvak (lid 3).* Het plan hoort bij de taak van lid 1, en die loopt in het eigen bedrijf door na de 104 weken. Andere lezing: dan is er geen plan meer nodig, want art. 71a lid 2 WAO en art. 25 lid 2 WIA gaan over de werkgever "jegens wie" de werknemer recht op loon heeft (`art7_658a_lid3_naLoontijdvak`).
10. *Wie geen arbeidsovereenkomst had (lid 6).* Lid 6 eist dat iemand "een arbeidsovereenkomst" met de eigenrisicodrager is aangegaan. Een betaalde stagiair, wiens arbeidsverhouding alleen als dienstbetrekking geldt, valt er dan buiten, hoewel lid 6 zijn groep (onderdeel a) noemt. De eigenrisicodrager moet hem nog wel begeleiden volgens art. 63a lid 1 Ziektewet. Andere lezing: lid 6 bedoelt elke dienstbetrekking, zoals art. 4 lid 2
   Arbeidsomstandighedenwet. Zie `BEVINDINGEN.md`.
11. *Niet betwist (7:658b lid 2).* Betwist de werkgever niet dat hij tekortschoot, dan staat vast dat hij de nodige stappen niet op tijd zette (art. 149 Rv). Of een stap bij zijn plicht hoort, is een vraag van recht: die beantwoordt de rechter zelf. Andere lezing: wat hij niet betwist, wordt zonder meer toegewezen.

**Invoer.** Wat "redelijkerwijs nodig", "zo tijdig mogelijk", "regelmatig" en "noodzakelijk" is. Binnen welke termijn het plan er moet zijn, staat niet in dit artikel maar in een ministeriële regeling (art. 25 lid 2 WIA), die niet is gezocht. De medewerking van de werknemer (art. 7:660a) staat in `ArbeidWerknemer.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het tijdvak van de taak (art. 7:658a lid 1) -/

/-- **In het eigen bedrijf moet de werkgever blijven helpen, ook na 104 weken en ook als de werknemer AOW krijgt.** Alleen het zoeken bij een ander bedrijf houdt dan op: op dag 728 nog wel, op dag 729 niet, en op de dag van de AOW-leeftijd ook niet meer. -/
theorem art7_658a_lid1_eigenBedrijfBlijft : let t (z : Ziekteverzuim) (d : Dag) := (z.ziektegeval d 1 none (fun _ => false) true true).taak
    t voorbeeldverzuim 728 = [.eigenBedrijf, .andereWerkgever] ∧ t voorbeeldverzuim 729 = [.eigenBedrijf] ∧ t { voorbeeldverzuim with aowOp := some 700 } 699 = [.eigenBedrijf, .andereWerkgever] ∧ t { voorbeeldverzuim with aowOp := some 700 } 700 = [.eigenBedrijf] := by decide +kernel

/-- **Ook bij wie door eigen schuld geen loon krijgt, moet de werkgever verder zoeken** (lezing 1): het tijdvak loopt door. Volgens de andere lezing hoeft dat op die dagen niet. -/
theorem art7_658a_lid1_zonderLoon : let z := { voorbeeldverzuim with verlies := [{ grond := .opzet }] }
    z.recht 10 = false ∧ (z.ziektegeval 10 1 none (fun _ => false) true true).taak = [.eigenBedrijf, .andereWerkgever] := by decide +kernel

/-! ## Maatregelen en aanwijzingen (art. 7:658a lid 2) -/

/-- "maatregelen te treffen en aanwijzingen te verstrekken" -/
@[artikel "7:658a" 2]
inductive Reintegratiesoort where
  | maatregel | aanwijzing
  deriving DecidableEq, Repr

/-- Eén stap om de werknemer weer aan het werk te krijgen. Het nummer onderscheidt stappen van dezelfde soort. -/
@[artikel "7:658a" 2]
structure Reintegratiestap where
  soort : Reintegratiesoort := .maatregel
  spoor : Spoor := .eigenBedrijf
  nummer : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 7:658a lid 2: kwam de werkgever zijn verplichting na? `nodig`: wat redelijkerwijs nodig is "opdat de werknemer … in staat wordt gesteld de eigen of andere passende arbeid te verrichten"; `tijdig`: wat hij "zo tijdig mogelijk" deed. Alleen stappen die bij zijn taak horen, tellen (lezing 3). -/
@[artikel "7:658a" 1, artikel "7:658a" 2]
def art7_658a_lid2_nagekomen (taak : List Spoor) (nodig tijdig : List Reintegratiestap) : Bool := (nodig.filter fun s => taak.contains s.spoor).all tijdig.contains

/-- **Zolang er in het eigen bedrijf passend werk is, hoeft de werkgever geen ander bedrijf te benaderen**; is dat er niet, dan wel. Een maatregel vervangt een nodige aanwijzing niet, en wie niet ziek is, kan niets eisen. -/
theorem art7_658a_lid2_stappen : let n (z : Ziektegeval) := art7_658a_lid2_nagekomen z.taak; let ziek : Ziektegeval := { ziekVoorEigenWerk := true }; let extern := { ziek with eigenWerkUitgesloten := true, geenAnderWerkInBedrijf := true }
    let intern : Reintegratiestap := {}; let buiten : Reintegratiestap := { spoor := .andereWerkgever }
    n ziek [intern, buiten] [intern] = true ∧ n extern [intern, buiten] [intern] = false ∧ n extern [intern, buiten] [intern, buiten] = true ∧ n ziek [intern] [] = false ∧ n ziek [{ intern with soort := .aanwijzing }] [intern] = false ∧ n {ziekVoorEigenWerk := false} [intern] [] = true ∧
    n { extern with aowLeeftijd := true } [buiten] [] = true ∧ n { extern with loontijdvak := false } [buiten] [] = true := by decide

/-! ## Het plan van aanpak (art. 7:658a lid 3) -/

/-- Een plan van aanpak. -/
@[artikel "7:658a" 3]
structure Reintegratieplan where
  /-- "in overeenstemming met de werknemer" opgesteld. -/
  overeenstemming : Bool := true
  /-- "met medewerking van de werknemer regelmatig geëvalueerd". -/
  regelmatigGeevalueerd : Bool := true
  /-- "zo nodig bijgesteld": bijstellen was nodig, en het is gebeurd. -/
  bijstellenNodig : Bool := false
  bijgesteld : Bool := false
  deriving DecidableEq, Repr

/-- Waaraan de werknemer moet meewerken. -/
@[artikel "7:658a" 3]
inductive Planfase where
  | opstellen | evalueren | bijstellen
  deriving DecidableEq, Repr

vereist WetOpDeArbeidsongeschiktheidsverzekering art "71a" lid 2 voor Reintegratieplan omdat "art. 7:658a lid 3: het plan van aanpak dat daar is bedoeld"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "25" lid 2 voor Reintegratieplan omdat "art. 7:658a lid 3: het plan van aanpak dat daar is bedoeld"

/-- Art. 7:658a lid 3: moet er een plan van aanpak zijn? Het hoort bij de taak van lid 1 (lezing 9), en niet meer bij wie de AOW-leeftijd heeft bereikt. -/
@[artikel "7:658a" 3]
def Ziektegeval.planNodig (z : Ziektegeval) : Bool := !z.taak.isEmpty && !z.aowLeeftijd

vereist AlgemeneOuderdomswet art "7" voor Ziektegeval.planNodig omdat "art. 7:658a lid 1 en 3: de leeftijd van onderdeel a"

/-- Art. 7:658a lid 3: heeft de werkgever aan zijn plicht voldaan? `plan := none`: er is geen plan. `weigert`: waaraan de werknemer zonder deugdelijke grond niet wil meewerken, hoewel de werkgever het hem vroeg (lezing 4). -/
@[artikel "7:658a" 3]
def Ziektegeval.planVoldaan (z : Ziektegeval) (plan : Option Reintegratieplan) (weigert : List Planfase := []) : Bool :=
  !z.planNodig || (match plan with
    | none => weigert.contains .opstellen
    | some p => if !p.overeenstemming then weigert.contains .opstellen else (p.regelmatigGeevalueerd || weigert.contains .evalueren) && (!p.bijstellenNodig || p.bijgesteld || weigert.contains .bijstellen))

/-- **Een plan in de la is niet genoeg**: samen gemaakt, regelmatig samen bekeken, en bijgesteld als dat nodig is. -/
theorem art7_658a_lid3_plan (o r n b : Bool) : let z : Ziektegeval := { ziekVoorEigenWerk := true }
    (z.planVoldaan (some ⟨o, r, n, b⟩) = true ↔ o = true ∧ r = true ∧ (n = true → b = true)) ∧ z.planVoldaan none = false := by
  cases o <;> cases r <;> cases n <;> cases b <;> decide

/-- **Weigert de werknemer zonder goede reden mee te werken, dan kan de werkgever daar niets aan doen** (lezing 4), en verliest de werknemer zijn loon (art. 7:629 lid 3 onder e). Een weigering helpt de werkgever alleen voor wat is geweigerd: wie de evaluatie weigert, neemt de plicht om samen een plan te maken niet weg. Weigert hij het opstellen, dan maakt een eigen voorstel de werkgever niet slechter af dan niets doen, wat er met dat voorstel ook gebeurt. -/
theorem art7_658a_lid3_geweigerd (r n b : Bool) : let v (p : Option Reintegratieplan) (weigert : List Planfase) := ({ ziekVoorEigenWerk := true } : Ziektegeval).planVoldaan p weigert
    v (some { regelmatigGeevalueerd := false }) [] = false ∧ v (some { regelmatigGeevalueerd := false }) [.evalueren] = true ∧ v (some { overeenstemming := false }) [.evalueren] = false ∧ v none [.evalueren] = false ∧ v none [.opstellen] = true ∧ v (some ⟨false, r, n, b⟩) [.opstellen] = true ∧ v (some ⟨false, r, n, b⟩) [] = false ∧
    v (some { bijstellenNodig := true }) [.evalueren] = false ∧ v (some { bijstellenNodig := true }) [.bijstellen] = true ∧ (Loonverliesgrond.planVanAanpak false).vervuld false = true ∧ (Loonverliesgrond.planVanAanpak true).vervuld false = false := by
  cases r <;> cases n <;> cases b <;> decide

/-- **De plicht om een plan te maken en het loonverlies van wie er niet aan meewerkt, hebben dezelfde AOW-grens** (art. 7:629 lid 3 onder e). Met de datum erbij: de dag voor die leeftijd is er nog een plan nodig, op de dag zelf niet. Over de rest van het tijdvak zegt dit niets: na 104 weken is er geen loon meer te verliezen. -/
theorem art7_658a_lid3_aowGrens (aow : Bool) : ({ ziekVoorEigenWerk := true, aowLeeftijd := aow } : Ziektegeval).planNodig = (Loonverliesgrond.planVanAanpak false).vervuld aow ∧ ({ ziekVoorEigenWerk := false, aowLeeftijd := aow } : Ziektegeval).planNodig = false ∧
    (let p (d : Dag) := ({ voorbeeldverzuim with aowOp := some 700 }.ziektegeval d 1 none (fun _ => false) false false).planNodig; p 699 = true ∧ p 700 = false) := by
  refine ⟨by cases aow <;> decide, by cases aow <;> decide, by decide +kernel⟩

/-- **Na 104 weken is er geen loon meer, maar in onze lezing nog wel een plan nodig** (lezing 9). Volgens de andere lezing houdt het plan op met het loontijdvak, na dag 728. -/
theorem art7_658a_lid3_naLoontijdvak : let g (d : Dag) := voorbeeldverzuim.ziektegeval d 1 none (fun _ => false) false false
    (g 728).planNodig = true ∧ (g 728).loontijdvak = true ∧ (g 729).planNodig = true ∧ (g 729).loontijdvak = false ∧ voorbeeldverzuim.recht 729 = false := by decide +kernel

/-! ## Passende arbeid (art. 7:658a lid 4) -/

/-- Waarom de werknemer het werk niet wil. -/
@[artikel "7:658a" 4]
inductive Bezwaaraard where
  | lichamelijk | geestelijk | sociaal
  /-- Iets anders, zoals het loon. -/
  | anders
  deriving DecidableEq, Repr

/-- Werk dat de werkgever aanbiedt. -/
@[artikel "7:658a" 4]
structure Arbeidsaanbod where
  voorKrachten : Bool := true
  voorBekwaamheden : Bool := true
  /-- Zijn bezwaren. -/
  bezwaren : List Bezwaaraard := []
  /-- Het oordeel of aanvaarding om deze redenen samen "niet van hem kan worden gevergd". -/
  teZwaar : List Bezwaaraard → Bool := fun _ => false

/-- Art. 7:658a lid 4: kan aanvaarding "om redenen van lichamelijke, geestelijke of sociale aard" niet van hem worden gevergd? Andere redenen tellen niet mee in het oordeel (lezing 5). -/
@[artikel "7:658a" 4]
def Arbeidsaanbod.nietTeVergen (a : Arbeidsaanbod) : Bool := let redenen := a.bezwaren.filter (· != .anders); !redenen.isEmpty && a.teZwaar redenen

/-- Art. 7:658a lid 4: is het passende arbeid? "alle arbeid", dus ook werk van een ander soort of niveau. -/
@[artikel "7:658a" 4]
def Arbeidsaanbod.passend (a : Arbeidsaanbod) : Bool := art7_658a_lid4_passend (a.voorKrachten && a.voorBekwaamheden) a.nietTeVergen

/-- **Te zwaar, te moeilijk, of bezwaren van lichamelijke, geestelijke of sociale aard die samen te zwaar wegen: dan is het geen passend werk.** Twee bezwaren die elk te klein zijn, kunnen samen genoeg zijn. Een bezwaar van een andere soort telt niet mee (lezing 5). -/
theorem art7_658a_lid4_redenen : let p (k b : Bool) (l : List Bezwaaraard) (grens : Nat) := (Arbeidsaanbod.mk k b l fun r => decide (grens ≤ r.length)).passend
    p true true [] 0 = true ∧ p false true [] 1 = false ∧ p true false [] 1 = false ∧ p true true [.lichamelijk] 1 = false ∧ p true true [.geestelijk] 1 = false ∧ p true true [.sociaal] 1 = false ∧ p true true [.anders] 0 = true ∧
    p true true [.lichamelijk] 2 = true ∧ p true true [.lichamelijk, .sociaal] 2 = false ∧ p true true [.lichamelijk, .anders] 2 = true := by decide

/-- **Wie passend werk weigert dat hij kan doen en krijgt aangeboden, verliest zijn loon** (art. 7:629 lid 3 onder c), tenzij hij een deugdelijke grond heeft. Is het geen passend werk in de zin van lid 4, dan houdt hij het. -/
theorem art7_658a_lid4_loon (a : Arbeidsaanbod) (inStaat gelegenheid grond aow : Bool) :
    (Loonverliesgrond.passendeArbeid inStaat (a.voorKrachten && a.voorBekwaamheden) a.nietTeVergen gelegenheid grond).vervuld aow = (inStaat && a.passend && gelegenheid && !grond) := rfl

/-! ## Gegevens voor het re-integratiebedrijf (art. 7:658a lid 5) -/

/-- Wie gegevens over de werknemer heeft. -/
@[artikel "7:658a" 5]
inductive Gegevensverstrekker where
  | werkgever
  /-- Wie hem volgens art. 13 Arbeidsomstandighedenwet bijstaat. -/
  | preventiemedewerker
  /-- Wie hem volgens art. 14 bijstaat, zoals de bedrijfsarts. -/
  | arbodeskundige
  /-- De arbodienst van art. 14a. -/
  | arbodienst
  /-- Iemand anders, zoals een collega. -/
  | ander
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenwet art "13" voor Gegevensverstrekker omdat "art. 7:658a lid 5: wie de werkgever bijstaat"
vereist Arbeidsomstandighedenwet art "14" voor Gegevensverstrekker omdat "art. 7:658a lid 5: wie de werkgever bijstaat"
vereist Arbeidsomstandighedenwet art "14a" voor Gegevensverstrekker omdat "art. 7:658a lid 5: wie de werkgever bijstaat"

/-- Een gegeven over de werknemer. -/
@[artikel "7:658a" 5]
inductive Reintegratiegegeven where
  /-- `vanBetrokkene`: van "de persoon wiens inschakeling in de arbeid door dat re-integratiebedrijf wordt bevorderd". -/
  | burgerservicenummer (vanBetrokkene : Bool)
  /-- `noodzakelijk`: "voor de uitvoering van de door de werkgever aan dit bedrijf opgedragen werkzaamheden". -/
  | overig (noodzakelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:658a lid 5, eerste zin: moet `wie` dit gegeven aan de ontvanger geven? `reintegratiebedrijf`: de ontvanger is een re-integratiebedrijf als bedoeld in art. 1 WIA, aan wie de werkgever het werk opdroeg. -/
@[artikel "7:658a" 5]
def Gegevensverstrekker.verstrekt (wie : Gegevensverstrekker) (reintegratiebedrijf : Bool) (g : Reintegratiegegeven) : Bool := wie != .ander && reintegratiebedrijf && match g with
  | .burgerservicenummer vanBetrokkene => vanBetrokkene
  | .overig noodzakelijk => noodzakelijk

vereist WetWerkEnInkomenNaarArbeidsvermogen art "1" voor Gegevensverstrekker.verstrekt omdat "art. 7:658a lid 5: wat een re-integratiebedrijf is"

/-- Waarvoor het re-integratiebedrijf gegevens gebruikt. -/
@[artikel "7:658a" 5]
inductive Verwerkingsdoel where
  /-- De opgedragen werkzaamheden; `noodzakelijk`: de verwerking is daarvoor nodig. -/
  | opdracht (noodzakelijk : Bool)
  /-- Iets anders, zoals reclame of een ander dossier. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:658a lid 5, tweede zin: mag het re-integratiebedrijf gegevens hiervoor verwerken, ook met het burgerservicenummer? "slechts voor zover dat noodzakelijk is voor deze werkzaamheden", en het nummer "slechts met dat doel". -/
@[artikel "7:658a" 5]
def Verwerkingsdoel.toegestaan : Verwerkingsdoel → Bool
  | .opdracht noodzakelijk => noodzakelijk
  | .anders => false

/-- **De bedrijfsarts en de werkgever geven wat nodig is, en niet meer.** Het burgerservicenummer hoort erbij, maar niet dat van een ander. Een collega valt er niet onder, en een ander bedrijf krijgt niets. Het re-integratiebedrijf mag de gegevens alleen gebruiken voor zover de opdracht dat nodig maakt. -/
theorem art7_658a_lid5_gegevens (wie : Gegevensverstrekker) (n : Bool) : (wie.verstrekt true (.overig n) = true ↔ wie ≠ .ander ∧ n = true) ∧ (wie.verstrekt true (.burgerservicenummer n) = true ↔ wie ≠ .ander ∧ n = true) ∧ wie.verstrekt false (.overig n) = false ∧
    (Verwerkingsdoel.opdracht n).toegestaan = n ∧ Verwerkingsdoel.anders.toegestaan = false := by
  cases wie <;> cases n <;> decide

/-! ## De eigenrisicodrager (art. 7:658a lid 6) -/

/-- Tot welke groep van art. 29 lid 2 Ziektewet iemand hoort. -/
@[artikel "7:658a" 6]
inductive Ziekengeldgroep where
  /-- a: zijn arbeidsverhouding geldt volgens art. 4 of 5 als dienstbetrekking. -/ | a
  /-- b: hij steunt op art. 46. -/ | b
  /-- c: zijn dienstbetrekking eindigde tijdens de ziekte. -/ | c
  /-- Een andere groep, zoals wie een WW-uitkering had. -/ | ander
  deriving DecidableEq, Repr

/-- De laatste band tussen de eigenrisicodrager en deze persoon. -/
@[artikel "7:658a" 6]
inductive Eigenrisicoband where
  /-- "laatstelijk met hem een arbeidsovereenkomst … aangegaan". -/
  | arbeidsovereenkomst
  /-- Een andere dienstbetrekking, of een arbeidsverhouding die volgens art. 4 of 5 Ziektewet als dienstbetrekking wordt beschouwd, zoals die van een betaalde stagiair. -/
  | andereDienstbetrekking
  /-- Hij werkte het laatst voor een ander. -/
  | geen
  deriving DecidableEq, Repr

/-- Iemand die van of via een eigenrisicodrager ziekengeld krijgt. -/
@[artikel "7:658a" 6]
structure Eigenrisicogeval where
  groep : Ziekengeldgroep
  band : Eigenrisicoband := .arbeidsovereenkomst
  /-- De eerste en de laatste dag waarover de eigenrisicodrager hem ziekengeld moet betalen. -/
  ziekengeldVan : Dag
  ziekengeldTotEnMet : Dag
  /-- Hoe hij ervoor staat; `loontijdvak` telt hier niet. -/
  toestand : Ziektegeval := { ziekVoorEigenWerk := true }
  deriving DecidableEq, Repr

vereist Ziektewet art "1" lid 1 voor Eigenrisicogeval omdat "art. 7:658a lid 6: de eigenrisicodrager van onderdeel h"
vereist Ziektewet art "29" lid 2 voor Eigenrisicogeval omdat "art. 7:658a lid 6: de personen van de onderdelen a, b en c"
vereist Ziektewet art "4" lid 1 voor Eigenrisicoband omdat "art. 7:658a lid 6: welke arbeidsverhouding als dienstbetrekking geldt"
vereist Ziektewet art "5" voor Eigenrisicoband omdat "art. 7:658a lid 6: welke arbeidsverhouding als dienstbetrekking geldt"
vereist Ziektewet art "63a" voor Eigenrisicogeval omdat "art. 7:658a lid 6: aan wie de eigenrisicodrager het ziekengeld betaalt"

/-- Art. 7:658a lid 6: valt dag `op` in "de periode dat de eigenrisicodrager aan die personen ziekengeld moet betalen"? -/
@[artikel "7:658a" 6]
def Eigenrisicogeval.inPeriode (e : Eigenrisicogeval) (op : Dag) : Bool := decide (e.ziekengeldVan ≤ op) && decide (op ≤ e.ziekengeldTotEnMet)

/-- Art. 7:658a lid 6: is het artikel op dag `op` van overeenkomstige toepassing (lezing 10)? -/
@[artikel "7:658a" 6]
def Eigenrisicogeval.geldt (e : Eigenrisicogeval) (op : Dag) : Bool := e.groep != .ander && e.band == .arbeidsovereenkomst && e.inPeriode op

/-- Art. 7:658a lid 6: het geval zoals lid 1 tot en met 5 het dan zien. De periode van het ziekengeld komt in de plaats van het tijdvak van het loon (lezing 7); geldt het artikel niet, dan is er geen taak. -/
@[artikel "7:658a" 6]
def Eigenrisicogeval.ziektegeval (e : Eigenrisicogeval) (op : Dag) : Ziektegeval := { e.toestand with ziekVoorEigenWerk := e.toestand.ziekVoorEigenWerk && e.geldt op, loontijdvak := e.geldt op }

/-- Art. 7:658a lid 5 met lid 6: moet `wie` dit gegeven over deze persoon op dag `op` aan de ontvanger geven? De eigenrisicodrager neemt de plaats van de werkgever in. -/
@[artikel "7:658a" 5, artikel "7:658a" 6]
def Eigenrisicogeval.verstrekt (e : Eigenrisicogeval) (op : Dag) (wie : Gegevensverstrekker) (reintegratiebedrijf : Bool) (g : Reintegratiegegeven) : Bool := e.geldt op && wie.verstrekt reintegratiebedrijf g

/-- **Ook de eigenrisicodrager en zijn bedrijfsarts geven het re-integratiebedrijf wat nodig is**, met het burgerservicenummer, maar alleen zolang het ziekengeld loopt. -/
theorem art7_658a_lid6_gegevens : let e : Eigenrisicogeval := { groep := .c, ziekengeldVan := 100, ziekengeldTotEnMet := 500 }
    e.verstrekt 500 .werkgever true (.overig true) = true ∧ e.verstrekt 500 .arbodeskundige true (.burgerservicenummer true) = true ∧ e.verstrekt 501 .werkgever true (.overig true) = false ∧ e.verstrekt 99 .werkgever true (.overig true) = false ∧ e.verstrekt 500 .werkgever true (.overig false) = false ∧
    { e with band := .andereDienstbetrekking }.verstrekt 500 .werkgever true (.overig true) = false := by decide

/-- **Wie ziek uit dienst gaat bij een eigenrisicodrager, houdt zijn hulp bij het zoeken naar werk, zolang het ziekengeld loopt.** Dan hoort er ook een plan van aanpak bij, en zoeken bij een ander bedrijf. Na de laatste dag, voor iemand met een WW-uitkering, of als een ander de laatste werkgever was, is er geen taak. Een betaalde stagiair valt in onze lezing ook buiten lid 6 (lezing 10). -/
theorem art7_658a_lid6_ziekengeld : let e : Eigenrisicogeval := { groep := .c, ziekengeldVan := 100, ziekengeldTotEnMet := 500, toestand := { ziekVoorEigenWerk := true, eigenWerkUitgesloten := true, geenAnderWerkInBedrijf := true, loontijdvak := false } }; let t (e : Eigenrisicogeval) (d : Dag) := (e.ziektegeval d).taak
    t e 99 = [] ∧ t e 100 = [.eigenBedrijf, .andereWerkgever] ∧ t e 500 = [.eigenBedrijf, .andereWerkgever] ∧ t e 501 = [] ∧ t { e with groep := .a } 100 = t e 100 ∧ t { e with groep := .b } 100 = t e 100 ∧ t { e with groep := .ander } 100 = [] ∧ t { e with band := .geen } 100 = [] ∧ t { e with groep := .a, band := .andereDienstbetrekking } 100 = [] ∧
    (e.ziektegeval 500).planVoldaan none = false ∧ (e.ziektegeval 501).planVoldaan none = true ∧ t { e with toestand := { e.toestand with aowLeeftijd := true } } 100 = [.eigenBedrijf] := by decide

/-! ## Naar de rechter (art. 7:658b) -/

/-- Wat de werknemer van de werkgever eist. -/
@[artikel "7:658b" 1]
inductive Reintegratievordering where
  /-- Nakoming van art. 7:658a lid 2. -/
  | maatregelen
  /-- Een plan van aanpak (art. 7:658a lid 3). -/
  | planVanAanpak
  deriving DecidableEq, Repr

/-- Art. 7:658b lid 1: waarover is een verklaring van een deskundige nodig? Alleen bij "de verplichting, bedoeld in artikel 658a lid 2" (lezing 8), en dan over "de nakoming van die verplichting door de werkgever". -/
@[artikel "7:658b" 1]
def Reintegratievordering.punten : Reintegratievordering → List Verklaringspunt
  | .maatregelen => [.nakomingWerkgever]
  | .planVanAanpak => []

/-- Art. 7:658b lid 1, 2 en 7: moet de rechter de vordering afwijzen omdat de verklaring ontbreekt? -/
@[artikel "7:658b" 1, artikel "7:658b" 2, artikel "7:658b" 7]
def Reintegratievordering.afwijzen (v : Reintegratievordering) (e : Werknemerseis) : Bool := e.afwijzen v.punten

/-- Art. 7:658a lid 2 met 7:658b lid 1 en 2: krijgt de werknemer gelijk als hij maatregelen eist? Betwist de werkgever niet dat hij tekortschoot, dan gaat de rechter ervan uit dat hij niets op tijd deed (lezing 11). Er moet altijd een stap zijn die nodig is en bij zijn taak hoort. -/
@[artikel "7:658a" 2, artikel "7:658b" 1, artikel "7:658b" 2]
def art7_658b_toewijsbaar (e : Werknemerseis) (z : Ziektegeval) (nodig tijdig : List Reintegratiestap) : Bool :=
  !Reintegratievordering.maatregelen.afwijzen e && !art7_658a_lid2_nagekomen z.taak nodig (if e.betwist.contains .nakomingWerkgever then tijdig else [])

/-- **Ook hier eerst naar de deskundige van het UWV**, tenzij de werkgever niet betwist dat hij tekortschiet of de verklaring niet van de werknemer is te vergen. Zij moet gaan over wat de werkgever deed; een verklaring dat de werknemer ziek is, zoals bij loon (art. 7:629a), helpt niet. Wijst de cao een ander aan, dan
moet het diens deskundige zijn. -/
theorem art7_658b_lid1_verklaring : let a := Reintegratievordering.maatregelen.afwijzen; let w : Werknemerseis := { betwist := [.nakomingWerkgever] }; let met (d : Deskundigenbenoeming) (p : Verklaringspunt) := { w with verklaring := some (d, [p]) }
    a w = true ∧ a { w with betwist := [] } = false ∧ a { w with nietTeVergen := true } = false ∧ a (met .uwv .nakomingWerkgever) = false ∧ a (met .uwv .verhindering) = true ∧ a (met .uwv .nakomingWerknemer) = true ∧ a (met .overig .nakomingWerkgever) = true ∧
    a { met .genoemdeAnder .nakomingWerkgever with anderIn := some .cao } = false ∧ a { met .genoemdeAnder .nakomingWerkgever with anderIn := some .bestuursorgaan } = false ∧ a { met .genoemdeAnder .nakomingWerkgever with anderIn := some .schriftelijk } = true ∧ a { met .uwv .nakomingWerkgever with anderIn := some .cao } = true ∧
    Reintegratievordering.planVanAanpak.afwijzen w = false ∧ Werknemerseis.afwijzen w art7_629a_punten = false := by decide

/-- **De verklaring opent de deur, maar wint de zaak nog niet.** Deed de werkgever op tijd wat nodig was, dan verliest de werknemer ook mét verklaring. Deed hij het niet, dan verliest de werknemer alleen als de verklaring ontbreekt en de werkgever het betwist. Betwist de werkgever het tekort niet, dan wint de werknemer, tenzij er niets nodig was of de stap buiten de taak valt, zoals een ander bedrijf benaderen terwijl er in het eigen bedrijf werk is (lezing 11). Zonder ziekte is er niets te eisen. -/
theorem art7_658b_uitkomst : let z : Ziektegeval := { ziekVoorEigenWerk := true }; let e (v : Bool) : Werknemerseis := { betwist := [.nakomingWerkgever], verklaring := if v then some (.uwv, [.nakomingWerkgever]) else none }
    art7_658b_toewijsbaar (e true) z [{}] [] = true ∧ art7_658b_toewijsbaar (e true) z [{}] [{}] = false ∧ art7_658b_toewijsbaar (e false) z [{}] [] = false ∧ art7_658b_toewijsbaar { e false with betwist := [] } z [{}] [] = true ∧ art7_658b_toewijsbaar { e false with betwist := [] } z [{}] [{}] = true ∧ art7_658b_toewijsbaar { e false with betwist := [] } z [] [] = false ∧ art7_658b_toewijsbaar { e false with betwist := [] } z [{ spoor := .andereWerkgever }] [] = false ∧ art7_658b_toewijsbaar { e false with betwist := [] } { z with ziekVoorEigenWerk := false } [{}] [] = false ∧
    art7_658b_toewijsbaar (e true) { z with ziekVoorEigenWerk := false } [{}] [] = false := by decide

/-- Art. 7:658b lid 6: de kosten van de werkgever die de werknemer moet betalen. "ter zake van een vordering als bedoeld in het eerste lid", dus bij een andere vordering geldt art. 237 Rv gewoon. -/
@[artikel "7:658b" 6]
def Reintegratievordering.kosten (v : Reintegratievordering) (kennelijkOnredelijk : Bool) (volgens237 : Nat) : Nat := if v == .maatregelen then art7_629a_lid6_kosten kennelijkOnredelijk volgens237 else volgens237

vereist WetboekVanBurgerlijkeRechtsvordering art "237" voor Reintegratievordering.kosten omdat "art. 7:658b lid 6: de kosten van de werkgever"

/-- **Om hulp bij re-integratie vragen en verliezen kost de werknemer niets aan de werkgever**, tenzij hij kennelijk onredelijk procedeerde. Voor een eis om een plan van aanpak staat die bescherming er niet (lezing 8). -/
theorem art7_658b_lid6_verlies (k : Nat) : Reintegratievordering.maatregelen.kosten false k = 0 ∧ Reintegratievordering.maatregelen.kosten true k = k ∧ Reintegratievordering.planVanAanpak.kosten false k = k := ⟨rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
