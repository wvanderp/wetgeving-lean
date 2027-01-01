import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.EindeVanRechtswege

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de ketenregeling (art. 7:668a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Lezingen.**
1. *36 maanden overschreden (lid 1 onder a).* De periode begint bij de ingang van de eerste overeenkomst en is overschreden op de dag na 36 maanden, als de laatste overeenkomst dan nog loopt. Ligt die dag in een tussenpoos, dan geldt de volgende overeenkomst vanaf haar ingang als vast. Eén lang contract is geen keten.
2. *Eerder omgezet.* Lid 1 zegt alleen iets over "de laatste" overeenkomst. Of een eerdere al voor onbepaalde tijd gold, zegt `Ketengeval.eersteOmzetting`. Zij blijft voor de telling een overeenkomst die voor bepaalde tijd is aangegaan. Andere lezing: dan begint de telling opnieuw.
3. *Het artikel is niet van toepassing (lid 8 tot en met 11 en 15).* Zo'n overeenkomst wordt zelf niet omgezet en telt ook niet mee in de keten van een andere. Andere lezing: zij telt wel mee voor een latere gewone overeenkomst.
4. *Achttien worden (lid 11).* Een overeenkomst die op de achttiende verjaardag nog loopt, telt vanaf die dag mee. Andere lezing: dan telt zij vanaf haar ingang.
5. *Onmiddellijk volgt (lid 3).* Er zit geen dag tussen. Andere lezing: een weekend of feestdag ertussen schaadt niet.
6. *Totstandkoming (lid 4).* De dag waarop de eerste overeenkomst is gesloten. Andere lezing: de ingang.
7. *Afwijken (lid 5 tot en met 9 en 13).* Lid 1 en 2 beschermen de werknemer; een nadelige afwijking die het artikel niet toelaat, is vernietigbaar (art. 3:40 lid 2), en dan geldt weer het wettelijke getal. Andere lezing: een te lange periode wordt teruggebracht tot 48 maanden.
8. *Schriftelijke overeenkomst (lid 7).* Een collectieve arbeidsovereenkomst valt daar niet onder (zie `ArbeidAfwijken.lean`). Voor een bestuurder kent lid 7 geen grens aan de periode; het aantal kan alleen volgens lid 5 omhoog.
9. *AOW-leeftijd (lid 12).* Beslissend is of de werknemer die leeftijd heeft op de dag waarop de overeenkomst zou worden omgezet. Een overeenkomst die op de dag van het bereiken is gesloten, telt mee. De wet zelf verlengt tot 48 maanden en zes overeenkomsten; een cao is daarvoor niet nodig. Andere lezing van "na": pas vanaf de dag erna.
10. *Verkort tot ten hoogste drie maanden (lid 13 en 14).* De verkorte tussenpoos is zelf hoogstens drie maanden: vier mag niet, twee wel. Een ondergrens noemt de tekst niet (`art7_668a_lid13_geenOndergrens`). Andere lezing: drie maanden is de grens aan het verkorten, dus vier mag en twee niet.
11. *Lesgebonden of behandeltaken (lid 15).* Die eis geldt voor de onderwijsgevende en de onderwijsondersteunende functie.
12. *Lid 5 en 7 bij wie de AOW-leeftijd heeft (lid 12).* Lid 5 en 7 gaan over de getallen van lid 1. Een afspraak die niets over AOW'ers zegt, verlaagt de 48 maanden en zes overeenkomsten van lid 12 niet; gaat zij verder, zoals bij een bestuurder, dan geldt zij ook na die leeftijd. Geeft een afspraak uitdrukkelijk voor AOW'ers een lager getal, dan is dat in hun voordeel en geldt het, in elke vorm. Een hoger getal kan voor hen alleen zoals lid 5 en 7 toelaten.
13. *De reden van de aanwijzing (lid 8).* Bestendig gebruik en noodzaak zijn de redenen waarom de Minister een functie aanwijst. Is zij aangewezen, dan hoeft de cao dat niet nog eens aan te tonen.
14. *Gedeeltelijk niet van toepassing (lid 9).* Een cao kan voor een educatiecontract ook alleen lid 2 uitsluiten. Zo'n contract en een contract bij een opvolgende werkgever volgen elkaar dan niet op, welke van de twee ook eerder was. Bij dezelfde werkgever telt het gewoon mee.

**Invoer.** De dag waarop de werknemer de AOW-leeftijd bereikt: de tekst noemt art. 7 onder a AOW, de leeftijd staat in art. 7a. Of de Minister een functie heeft aangewezen (lid 8 en 14); naar die regelingen is niet gezocht. Of de school onder art. 1 van de Wet op de expertisecentra valt; die wet staat niet in Lean.
Voor een uitzendovereenkomst vanaf welke dag het artikel geldt (art. 7:691 lid 1): `Uitzendgeval.schakel` in `Uitzendovereenkomst.lean` leidt die dag af uit het gewerkte werk.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Afspraken over de getallen (art. 7:668a lid 5, 7, 12, 13 en 14) -/

/-- Art. 7:668a lid 1 onder a en lid 12: de periode in maanden die de wet noemt. -/
@[artikel "7:668a" 1, artikel "7:668a" 12]
def ketenperiode (aow : Bool) : Nat := if aow then 48 else 36

/-- Art. 7:668a lid 1 onder b en lid 12: het aantal overeenkomsten dat de wet noemt. -/
@[artikel "7:668a" 1, artikel "7:668a" 12]
def ketenaantal (aow : Bool) : Nat := if aow then 6 else 3

/-- Werkt een afspraak? Een vernietigbare afspraak werkt tot zij is vernietigd. -/
@[artikel "3:40" 2]
def ketenafspraakWerkt (g : Geldigheid) (vernietigd : Bool) : Bool := g == .geldig || (g == .vernietigbaar && !vernietigd)

/-- Wat voor overeenkomst het is, voor de bijzondere regels over uitzenden (art. 7:668a lid 8 en 7:691). -/
@[artikel "7:668a" 8, artikel "7:691" 1, artikel "7:691" 6]
inductive Schakelsoort where
  | gewoon
  /-- Een uitzendovereenkomst waarvoor art. 7:691 geldt. `vanaf`: de dag vanaf wanneer art. 7:668a van toepassing is, "zodra de werknemer in meer dan 26 weken arbeid heeft verricht"; `none`: nog niet. -/
  | uitzend (vanaf : Option Dag)
  /-- Een uitzendovereenkomst binnen een groep, waarvoor art. 7:691 niet geldt (lid 6). -/
  | uitzendInGroep
  deriving DecidableEq, Repr

/-- Over wie een afspraak over de periode of het aantal uitdrukkelijk gaat (lezing 12). -/
@[artikel "7:668a" 5, artikel "7:668a" 12]
inductive Ketenbereik where
  /-- Zij wijzigt de getallen van lid 1 en zegt niets over wie de AOW-leeftijd heeft. -/
  | lid1
  /-- Zij geldt uitdrukkelijk ook voor wie de AOW-leeftijd heeft. -/
  | ookAow
  /-- Zij geldt alleen voor wie de AOW-leeftijd heeft. -/
  | alleenAow
  deriving DecidableEq, Repr

/-- Een afspraak over de periode (lid 1 onder a) of het aantal (lid 1 onder b), die over deze werknemer gaat. -/
@[artikel "7:668a" 5, artikel "7:668a" 7]
structure Ketenafspraak where
  bron : Afspraakbron := .cao
  /-- De periode in maanden, of het aantal overeenkomsten. -/
  waarde : Nat
  /-- Lid 5: zij geldt voor daarin bepaalde "functies of functiegroepen". -/
  functiesBepaald : Bool := true
  /-- Lid 5: uit de afspraak "blijkt" dat "de intrinsieke aard van de bedrijfsvoering deze verlenging of verhoging vereist". -/
  aardVereist : Bool := true
  vernietigd : Bool := false
  /-- Geldt zij uitdrukkelijk voor AOW'ers? -/
  bereik : Ketenbereik := .lid1
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 5 en 7:691 lid 8 onder c: kan een cao of regeling verder gaan dan de wet? Bij uitzenden hoeft de aard van de bedrijfsvoering het niet te vereisen. -/
@[artikel "7:668a" 5, artikel "7:691" 8]
def Ketenafspraak.verruimt (a : Ketenafspraak) (s : Schakelsoort) : Bool := (a.functiesBepaald && a.aardVereist) || match s with
  | .uitzend _ => true
  | _ => false

/-- Art. 7:668a lid 5 en 7: hoe dwingend de periode is: collectief tot ten hoogste 48 maanden, en voor "de bestuurder van een rechtspersoon" ook schriftelijk of bij regeling, zonder grens. -/
@[artikel "7:668a" 5, artikel "7:668a" 7]
def Ketenafspraak.periodeDwang (a : Ketenafspraak) (s : Schakelsoort) (bestuurder : Bool) : Arbeidsdwang :=
  .tenNadeleAlleen ((if a.waarde ≤ 48 && a.verruimt s then collectieveBronnen else []) ++ if bestuurder then [.schriftelijk, .bestuursorgaan] else []) none

/-- Art. 7:668a lid 5: hoe dwingend het aantal is: collectief tot ten hoogste zes. -/
@[artikel "7:668a" 5]
def Ketenafspraak.aantalDwang (a : Ketenafspraak) (s : Schakelsoort) : Arbeidsdwang := .tenNadeleAlleen (if a.waarde ≤ 6 && a.verruimt s then collectieveBronnen else []) none

/-- Het getal dat geldt, als de wet `wettelijk` zegt. Meer maanden of meer overeenkomsten is nadelig voor de werknemer. -/
@[artikel "7:668a" 5, artikel "7:668a" 7]
def Ketenafspraak.geldend (a : Ketenafspraak) (d : Arbeidsdwang) (wettelijk : Nat) : Nat := if ketenafspraakWerkt (d.beding a.bron (decide (wettelijk < a.waarde))) a.vernietigd then a.waarde else wettelijk

/-- Art. 7:668a lid 5, 7 en 12: het getal dat voor of na (`aow`) de AOW-leeftijd geldt. `wettelijk`: wat lid 1 en lid 12 zeggen. Een afspraak die niet uitdrukkelijk over AOW'ers gaat, geeft hun nooit minder dan lid 12. -/
@[artikel "7:668a" 5, artikel "7:668a" 7, artikel "7:668a" 12]
def Ketenafspraak.getal (a : Ketenafspraak) (d : Arbeidsdwang) (wettelijk : Bool → Nat) (aow : Bool) : Nat := match aow, a.bereik with
  | false, .alleenAow => wettelijk false
  | false, _ => a.geldend d (wettelijk false)
  | true, .lid1 => max (wettelijk true) (a.geldend d (wettelijk false))
  | true, _ => a.geldend d (wettelijk true)

/-- De functie waarvoor de tussenpozen worden verkort (art. 7:668a lid 13 en 14). -/
@[artikel "7:668a" 13, artikel "7:668a" 14]
structure Seizoensketenfunctie where
  /-- Zij is in de cao of regeling "aangewezen". -/
  aangewezen : Bool := true
  /-- Hoeveel maanden per jaar de functie kan worden uitgeoefend. -/
  maandenPerJaar : Nat
  /-- Hoeveel maanden per jaar dezelfde werknemer haar aansluitend kan uitoefenen. -/
  aansluitend : Nat
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 13 en 14: "gedurende een periode van ten hoogste negen maanden per jaar" en "niet aansluitend door dezelfde werknemer … gedurende een periode van meer dan negen maanden". -/
@[artikel "7:668a" 13, artikel "7:668a" 14]
def Seizoensketenfunctie.voldoet (f : Seizoensketenfunctie) : Bool := f.aangewezen && decide (f.maandenPerJaar ≤ 9) && decide (f.aansluitend ≤ 9)

/-- Waarin de kortere tussenpoos staat. -/
@[artikel "7:668a" 13, artikel "7:668a" 14]
inductive Tussenpoosbron where
  /-- Lid 13, of een andere afspraak. -/
  | afspraak (b : Afspraakbron)
  /-- Lid 14: een regeling van de Minister. `opVerzoek`: "op verzoek van de Stichting van de Arbeid". -/
  | ministerieel (opVerzoek : Bool)
  deriving DecidableEq, Repr

/-- Een andere tussenpoos dan zes maanden. -/
@[artikel "7:668a" 13, artikel "7:668a" 14]
structure Tussenpoosafspraak where
  bron : Tussenpoosbron := .afspraak .cao
  maanden : Nat
  functie : Seizoensketenfunctie
  vernietigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 1, 13 en 14: de langste tussenpoos die nog meetelt. Zij kan worden "verkort tot ten hoogste drie maanden" (lezing 10). Een kortere tussenpoos is nadelig voor de werknemer, want dan is de keten eerder verbroken. -/
@[artikel "7:668a" 1, artikel "7:668a" 13, artikel "7:668a" 14]
def Tussenpoosafspraak.geldend (t : Tussenpoosafspraak) : Nat :=
  let mag := t.functie.voldoet && decide (t.maanden ≤ 3)
  let werkt := match t.bron with
    | .afspraak b => ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen (if mag then collectieveBronnen else []) none).beding b (decide (t.maanden < 6))) t.vernietigd
    | .ministerieel opVerzoek => opVerzoek && mag
  if werkt then t.maanden else 6

/-- **Een cao kan tot 48 maanden en zes contracten gaan, niet verder**, en alleen als het werk dat echt vraagt. De werkgever kan het niet met de werknemer zelf afspreken: die kan het beding vernietigen. Een kortere periode mag altijd. -/
theorem art7_668a_lid5_grenzen : let p (a : Ketenafspraak) := a.geldend (a.periodeDwang .gewoon false) 36; let n (a : Ketenafspraak) := a.geldend (a.aantalDwang .gewoon) 3
    p { waarde := 48, vernietigd := true } = 48 ∧ p { waarde := 49, vernietigd := true } = 36 ∧ p { waarde := 49 } = 49 ∧ p { waarde := 48, bron := .bestuursorgaan, vernietigd := true } = 48 ∧
    p { waarde := 48, bron := .schriftelijk, vernietigd := true } = 36 ∧ p { waarde := 48, aardVereist := false, vernietigd := true } = 36 ∧ p { waarde := 48, functiesBepaald := false, vernietigd := true } = 36 ∧
    p { waarde := 24, bron := .mondeling, vernietigd := true } = 24 ∧ n { waarde := 6, vernietigd := true } = 6 ∧ n { waarde := 7, vernietigd := true } = 3 ∧ n { waarde := 6, bron := .schriftelijk, vernietigd := true } = 3 ∧
    n { waarde := 6, aardVereist := false, vernietigd := true } = 3 ∧ n { waarde := 2, bron := .schriftelijk, vernietigd := true } = 2 := by decide +kernel

/-- **Met een bestuurder kan de werkgever op papier elke periode afspreken**, maar geen groter aantal contracten. Een cao heeft voor hem geen extra ruimte boven lid 5. -/
theorem art7_668a_lid7_bestuurder : let p (b : Afspraakbron) := let a : Ketenafspraak := { bron := b, waarde := 72, vernietigd := true }; a.geldend (a.periodeDwang .gewoon true) 36
    p .schriftelijk = 72 ∧ p .bestuursorgaan = 72 ∧ p .cao = 36 ∧ p .mondeling = 36 ∧
    (let a : Ketenafspraak := { bron := .schriftelijk, waarde := 4, vernietigd := true }; a.geldend (a.aantalDwang .gewoon) 3) = 3 := by decide +kernel

/-- **Voor uitzendkrachten kan een cao zonder verdere reden tot 48 maanden en zes contracten gaan**, behalve binnen een groep; daar geldt de gewone eis. -/
theorem art7_691_lid8_keten (d : Option Dag) : let p (s : Schakelsoort) (w : Nat) := let a : Ketenafspraak := { waarde := w, aardVereist := false, vernietigd := true }; (a.geldend (a.periodeDwang s false) 36, a.geldend (a.aantalDwang s) 3)
    p (.uitzend d) 48 = (48, 3) ∧ p (.uitzend d) 49 = (36, 3) ∧ p (.uitzend d) 6 = (6, 6) ∧ p .uitzendInGroep 48 = (36, 3) ∧ p .uitzendInGroep 6 = (6, 3) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Voor seizoenswerk kan de onderbreking worden verkort tot drie maanden of minder; vier maanden is geen toegelaten verkorting.** Dat kan in een cao of door de Minister op verzoek van de Stichting van de Arbeid. Werk dat tien maanden per jaar kan worden gedaan, valt erbuiten. Een langere tussenpoos helpt de werknemer en mag altijd. -/
theorem art7_668a_lid13_lid14 : let f : Seizoensketenfunctie := { maandenPerJaar := 9, aansluitend := 9 }; let t (b : Tussenpoosbron) (n : Nat) (f : Seizoensketenfunctie) := ({ bron := b, maanden := n, functie := f, vernietigd := true } : Tussenpoosafspraak).geldend
    let cao := Tussenpoosbron.afspraak .cao; let min := Tussenpoosbron.ministerieel true
    t cao 3 f = 3 ∧ t cao 4 f = 6 ∧ t cao 2 f = 2 ∧ t (.afspraak .bestuursorgaan) 3 f = 3 ∧ t (.afspraak .schriftelijk) 3 f = 6 ∧ t (.afspraak .schriftelijk) 9 f = 9 ∧ t min 3 f = 3 ∧ t min 2 f = 2 ∧ t min 4 f = 6 ∧ t min 7 f = 6 ∧ t (.ministerieel false) 3 f = 6 ∧
    t cao 3 { f with maandenPerJaar := 10 } = 6 ∧ t cao 3 { f with aansluitend := 10 } = 6 ∧ t cao 3 { f with aangewezen := false } = 6 ∧ t min 3 { f with maandenPerJaar := 10 } = 6 ∧
    ({ maanden := 4, functie := f } : Tussenpoosafspraak).geldend = 4 := by decide +kernel

/-! ## Waarvoor het artikel niet geldt (art. 7:668a lid 8 tot en met 11 en 15) -/

/-- De delen van art. 7:668a die een cao volgens lid 9 "geheel of gedeeltelijk" opzij kan zetten. -/
@[artikel "7:668a" 9]
inductive Ketenonderdeel where
  /-- Lid 1 onder a. -/
  | periode
  /-- Lid 1 onder b. -/
  | aantal
  /-- Lid 2: opvolgende werkgevers. -/
  | opvolgers
  /-- Lid 4. -/
  | opzegtermijn
  deriving DecidableEq, Repr

/-- Waarom een cao of regeling het artikel voor deze overeenkomst opzij zet. -/
@[artikel "7:668a" 8, artikel "7:668a" 9]
inductive Ketenuitsluitingsgrond where
  /-- Lid 8: een functie in een bedrijfstak. `aangewezen`: door de Minister bij ministeriële regeling, die daarvoor beoordeelt of het bestendig gebruik en noodzakelijk is; `voorwaarden`: aan de nadere voorwaarden van die regeling is voldaan, als zij die stelt. -/
  | functie (aangewezen voorwaarden : Bool)
  /-- Lid 9: `doel`: de overeenkomst is "uitsluitend of overwegend … aangegaan omwille van de educatie van de werknemer"; `delen`: wat opzij is gezet. -/
  | educatie (doel : Bool) (delen : List Ketenonderdeel)
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 8 en 9: laat de wet deze uitsluiting toe? Lid 8 niet voor "uitzendovereenkomsten als bedoeld in artikel 690". -/
@[artikel "7:668a" 8, artikel "7:668a" 9]
def Ketenuitsluitingsgrond.toegelaten (s : Schakelsoort) : Ketenuitsluitingsgrond → Bool
  | .functie aangewezen voorwaarden => aangewezen && voorwaarden && s == .gewoon
  | .educatie doel _ => doel

/-- Een bepaling die deze overeenkomst van art. 7:668a uitzondert. -/
@[artikel "7:668a" 8, artikel "7:668a" 9]
structure Ketenuitsluiting where
  bron : Afspraakbron := .cao
  grond : Ketenuitsluitingsgrond
  vernietigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 8 en 9: geldt dit onderdeel door de uitsluiting niet? Lid 8 zet het hele artikel opzij. -/
@[artikel "7:668a" 8, artikel "7:668a" 9]
def Ketenuitsluiting.treft (u : Ketenuitsluiting) (s : Schakelsoort) (o : Ketenonderdeel) : Bool :=
  ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen (if u.grond.toegelaten s then collectieveBronnen else []) none).beding u.bron true) u.vernietigd && match u.grond with
    | .functie .. => true
    | .educatie _ delen => delen.contains o

/-- Waar de vervanger werkt (art. 7:668a lid 15). -/
@[artikel "7:668a" 15]
inductive Vervangingsschool where
  /-- Art. 1 van de Wet op het primair onderwijs. -/
  | primairOnderwijs
  /-- Art. 1 van de Wet op de expertisecentra. -/
  | expertisecentra
  | andere
  deriving DecidableEq, Repr

/-- De functie van de werknemer die wordt vervangen (art. 7:668a lid 15). -/
@[artikel "7:668a" 15]
inductive Vervangenfunctie where
  | onderwijsgevend | onderwijsondersteunend | andere
  deriving DecidableEq, Repr

/-- Een overeenkomst om iemand op een school te vervangen (art. 7:668a lid 15). -/
@[artikel "7:668a" 15]
structure Schoolvervanging where
  school : Vervangingsschool
  /-- "in verband met vervanging wegens ziekte" -/
  wegensZiekte : Bool := true
  functie : Vervangenfunctie := .onderwijsgevend
  /-- "met lesgebonden of behandeltaken" -/
  lesOfBehandeltaken : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:668a lid 15: is het artikel niet van toepassing? -/
@[artikel "7:668a" 15]
def Schoolvervanging.uitgezonderd (v : Schoolvervanging) : Bool := v.school != .andere && v.wegensZiekte && v.functie != .andere && v.lesOfBehandeltaken

vereist WetOpHetPrimairOnderwijs art "1" voor Vervangingsschool omdat "art. 7:668a lid 15: wat een school is"

/-- Eén overeenkomst in een mogelijke keten. -/
@[artikel "7:668a" 1, artikel "7:668a" 8, artikel "7:668a" 9, artikel "7:668a" 10, artikel "7:668a" 11, artikel "7:668a" 15]
structure Ketenschakel where
  dienst : Arbeidscontract
  soort : Schakelsoort := .gewoon
  /-- Lid 8 en 9. -/
  uitsluiting : Option Ketenuitsluiting := none
  /-- Lid 10: "aangegaan in verband met een beroepsbegeleidende leerweg". -/
  beroepsbegeleidend : Bool := false
  /-- Lid 11: de arbeid die de werknemer in deze overeenkomst verrichtte voordat hij achttien werd. Alleen van belang als hij dat bij de ingang nog niet was. -/
  omvang : Gewerkteomvang := { minuten := 2400, dagen := 7 }
  /-- Lid 15. -/
  vervanging : Option Schoolvervanging := none
  deriving DecidableEq, Repr

vereist WetEducatieEnBeroepsonderwijs art "7.2.2" lid 2 voor Ketenschakel omdat "art. 7:668a lid 10: de beroepsbegeleidende leerweg"

/-- Art. 7:668a lid 8 tot en met 11 en 15 en 7:691 lid 1: de dag vanaf wanneer dit onderdeel van het artikel voor deze overeenkomst geldt. `none`: het geldt niet, of de overeenkomst is niet voor bepaalde tijd. -/
@[artikel "7:668a" 8, artikel "7:668a" 9, artikel "7:668a" 10, artikel "7:668a" 11, artikel "7:668a" 15, artikel "7:691" 1]
def Ketenschakel.teltVanaf (s : Ketenschakel) (geboren : Datum) (o : Ketenonderdeel) : Option Dag :=
  if !s.dienst.bepaaldeTijd || s.beroepsbegeleidend || s.vervanging.any (·.uitgezonderd) || s.uitsluiting.any (·.treft s.soort o) then none else
    let naUitzendfase := match s.soort with
      | .uitzend vanaf => vanaf
      | _ => some s.dienst.ingang
    (naUitzendfase.map fun u => max (max s.dienst.ingang u) (if s.omvang.hoogstensTwaalfUur then dagAchttien geboren else 0)).filter fun van => s.dienst.laatsteDag.all (van ≤ ·)

/-! ## De keten (art. 7:668a lid 1 tot en met 4, 6 en 12) -/

/-- Lid 6: een bepaling die van lid 2 afwijkt: voor deze paren werkgevers geldt lid 2 niet. -/
@[artikel "7:668a" 6]
structure Opvolgerafwijking where
  bron : Afspraakbron := .cao
  paren : List (Nat × Nat)
  vernietigd : Bool := false
  deriving DecidableEq, Repr

/-- De overeenkomsten van een werknemer en wat daarover is afgesproken. -/
@[artikel "7:668a"]
structure Ketengeval where
  geboren : Datum := ⟨1990, 1, 1⟩
  /-- Lid 12: de dag waarop hij de AOW-leeftijd bereikt of bereikte. -/
  aowOp : Option Dag := none
  /-- Lid 7: hij is "de bestuurder van een rechtspersoon". -/
  bestuurder : Bool := false
  /-- Lid 2: werkgevers die "ten aanzien van de verrichte arbeid redelijkerwijze geacht moeten worden elkaars opvolger te zijn". -/
  opvolgers : List (Nat × Nat) := []
  afwijkingLid2 : Option Opvolgerafwijking := none
  periode : Option Ketenafspraak := none
  aantal : Option Ketenafspraak := none
  tussenpoos : Option Tussenpoosafspraak := none
  /-- De eerdere overeenkomsten, op volgorde van ingang. -/
  eerdere : List Ketenschakel := []
  /-- "de laatste arbeidsovereenkomst" -/
  laatste : Ketenschakel
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Ketengeval omdat "art. 7:668a lid 12: de pensioengerechtigde leeftijd"

/-- Art. 7:668a lid 1, 2, 6, 13 en 14: wanneer overeenkomsten elkaar in deze keten opvolgen. -/
@[artikel "7:668a" 1, artikel "7:668a" 2, artikel "7:668a" 6]
def Ketengeval.maat (g : Ketengeval) : Opvolgmaat :=
  { tussenpoos := (g.tussenpoos.map (·.geldend)).getD 6,
    opvolgers := match g.afwijkingLid2 with
      | none => g.opvolgers
      | some a => if ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen collectieveBronnen none).beding a.bron true) a.vernietigd
          then g.opvolgers.filter fun (x, y) => !(a.paren.contains (x, y) || a.paren.contains (y, x)) else g.opvolgers }

/-- Art. 7:668a lid 1, 2 en 9: heeft `later` in deze keten `eerder` opgevolgd? Is lid 2 voor een van beide uitgesloten, dan alleen bij dezelfde werkgever. -/
@[artikel "7:668a" 1, artikel "7:668a" 2, artikel "7:668a" 9]
def Ketengeval.volgtOp (g : Ketengeval) (eerder later : Ketenschakel) : Bool :=
  let zonderLid2 := [eerder, later].any fun s => s.uitsluiting.any (·.treft s.soort .opvolgers)
  Opvolgmaat.volgtOp (if zonderLid2 then { g.maat with opvolgers := [] } else g.maat) eerder.dienst later.dienst

/-- Art. 7:668a lid 1, 2 en 12: de keten die met de laatste overeenkomst eindigt, met van elke schakel de dag vanaf wanneer zij telt. `aow`: volgens lid 12; dan tellen alleen overeenkomsten "die zijn aangegaan na het bereiken van" de AOW-leeftijd. Leeg als het onderdeel niet voor de laatste overeenkomst geldt. -/
@[artikel "7:668a" 1, artikel "7:668a" 2, artikel "7:668a" 12]
def Ketengeval.keten (g : Ketengeval) (o : Ketenonderdeel) (aow : Bool) : List (Ketenschakel × Dag) :=
  let tel (s : Ketenschakel) : Option (Ketenschakel × Dag) := if aow && !g.aowOp.any (· ≤ s.dienst.aangegaan) then none else (s.teltVanaf g.geboren o).map (s, ·)
  match tel g.laatste with
  | none => []
  | some l => (g.eerdere.filterMap tel).foldr (fun v rij => if rij.any fun n => g.volgtOp v.1 n.1 then v :: rij else rij) [l]

/-- Art. 7:668a lid 3: is onderdeel a niet van toepassing? De laatste overeenkomst is "aangegaan voor ten hoogste drie maanden" en volgt "onmiddellijk" op een "tussen dezelfde partijen … voor 36 maanden of langer". -/
@[artikel "7:668a" 3]
def Ketengeval.korteVerlenging (g : Ketengeval) : Bool := g.laatste.dienst.voorHoogstens 3 &&
  g.eerdere.any fun s => s.dienst.werkgever == g.laatste.dienst.werkgever && s.dienst.voorMinstens 36 && s.dienst.laatsteDag == some (g.laatste.dienst.ingang - 1)

/-- Art. 7:668a lid 1 onder a, 5, 7 en 12: de periode in maanden die voor of na de AOW-leeftijd geldt. -/
@[artikel "7:668a" 1, artikel "7:668a" 5, artikel "7:668a" 7, artikel "7:668a" 12]
def Ketengeval.maanden (g : Ketengeval) (aow : Bool) : Nat := match g.periode with
  | none => ketenperiode aow
  | some a => a.getal (a.periodeDwang g.laatste.soort g.bestuurder) ketenperiode aow

/-- Art. 7:668a lid 1 onder b, 5 en 12: het aantal overeenkomsten dat voor of na de AOW-leeftijd mag. -/
@[artikel "7:668a" 1, artikel "7:668a" 5, artikel "7:668a" 12]
def Ketengeval.hoogsteAantal (g : Ketengeval) (aow : Bool) : Nat := match g.aantal with
  | none => ketenaantal aow
  | some a => a.getal (a.aantalDwang g.laatste.soort) ketenaantal aow

/-- Art. 7:668a lid 1 onder a, 3 en 12: de dag waarop de periode "deze tussenpozen inbegrepen" is overschreden, terwijl de laatste overeenkomst loopt. -/
@[artikel "7:668a" 1, artikel "7:668a" 3, artikel "7:668a" 12]
def Ketengeval.doorPeriode (g : Ketengeval) (aow : Bool) : Option Dag :=
  match g.keten .periode aow with
  | (_, begin_) :: volgende :: rest =>
    let dag := max ((volgende :: rest).getLastD volgende).2 (maandenVanaf begin_ (g.maanden aow) + 1)
    if !g.korteVerlenging && g.laatste.dienst.laatsteDag.all (dag ≤ ·) then some dag else none
  | _ => none

/-- Art. 7:668a lid 1 onder b, 5 en 12: de dag waarop "meer dan" het toegestane aantal overeenkomsten elkaar hebben opgevolgd. -/
@[artikel "7:668a" 1, artikel "7:668a" 12]
def Ketengeval.doorAantal (g : Ketengeval) (aow : Bool) : Option Dag :=
  let rij := g.keten .aantal aow
  if g.hoogsteAantal aow < rij.length then rij.getLast?.map (·.2) else none

/-- Elke manier waarop de laatste overeenkomst vast wordt: de dag, en de dag waarop de eerste overeenkomst van die keten tot stand kwam. Voor de AOW-leeftijd geldt lid 1, vanaf die leeftijd lid 12. -/
@[artikel "7:668a" 1, artikel "7:668a" 4, artikel "7:668a" 12]
def Ketengeval.omzettingen (g : Ketengeval) : List (Dag × Dag) :=
  [false, true].flatMap fun aow =>
    let met (dag : Option Dag) (o : Ketenonderdeel) : List (Dag × Dag) := match dag, g.keten o aow with
      | some d, eerste :: _ => if g.aowOp.any (· ≤ d) == aow then [(d, eerste.1.dienst.aangegaan)] else []
      | _, _ => []
    met (g.doorPeriode aow) .periode ++ met (g.doorAantal aow) .aantal

/-- **Art. 7:668a lid 1**: de dag vanaf wanneer de laatste overeenkomst "geldt … als aangegaan voor onbepaalde tijd". -/
@[artikel "7:668a" 1]
def Ketengeval.omgezetOp (g : Ketengeval) : Option Dag := (g.omzettingen.map (·.1)).min?

/-- Art. 7:668a lid 1: de laatste overeenkomst zoals zij op dag `op` geldt. -/
@[artikel "7:668a" 1]
def Ketengeval.dienstOp (g : Ketengeval) (op : Dag) : Arbeidscontract := if g.omgezetOp.any (· ≤ op) then { g.laatste.dienst with duur := .onbepaald } else g.laatste.dienst

/-- Art. 7:668a lid 4: de dag vanaf wanneer de duur voor de opzegtermijn telt: "het tijdstip van totstandkoming van de eerste arbeidsovereenkomst". `none`: lid 4 geldt niet. -/
@[artikel "7:668a" 4]
def Ketengeval.opzegtermijnVanaf (g : Ketengeval) : Option Dag :=
  if (g.laatste.teltVanaf g.geboren .opzegtermijn).isNone then none else ((g.omzettingen.filter fun (d, _) => some d == g.omgezetOp).map (·.2)).min?

/-- De eerste overeenkomst uit de hele geschiedenis die voor onbepaalde tijd is gaan gelden: haar nummer (vanaf 0) en de dag. -/
@[artikel "7:668a" 1]
def Ketengeval.eersteOmzetting (g : Ketengeval) : Option (Nat × Dag) :=
  let alle := g.eerdere ++ [g.laatste]
  (List.range alle.length).findSome? fun n => alle[n]?.bind fun s => ({ g with eerdere := alle.take n, laatste := s } : Ketengeval).omgezetOp.map (n, ·)

/-! ## Wat eruit komt -/

/-- Een overeenkomst van dag `a` tot en met dag `b`, bij werkgever `w`. -/
def schakelVan (a b : Datum) (w : Nat := 0) : Ketenschakel := { dienst := { ingang := a.nr, duur := .totEnMet b.nr, werkgever := w } }

/-- Een keten uit een lijst overeenkomsten, de laatste apart. -/
def ketenVan (eerdere : List Ketenschakel) (laatste : Ketenschakel) : Ketengeval := { eerdere := eerdere, laatste := laatste }

/-- **Drie jaarcontracten mogen, een dag langer niet.** De dag na 36 maanden geldt het laatste als vast, en tussenpozen tellen mee. Eén contract van vier jaar is geen keten. Is de grens in een tussenpoos gepasseerd, dan is het volgende contract meteen vast. -/
theorem art7_668a_lid1_a : let een := schakelVan ⟨2024, 1, 1⟩ ⟨2024, 12, 31⟩; let twee := schakelVan ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩
    (ketenVan [een, twee] (schakelVan ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩)).omgezetOp = none ∧ (ketenVan [een, twee] (schakelVan ⟨2026, 1, 1⟩ ⟨2027, 1, 1⟩)).omgezetOp = some (Datum.nr ⟨2027, 1, 1⟩) ∧
    (ketenVan [een] (schakelVan ⟨2025, 7, 1⟩ ⟨2027, 6, 30⟩)).omgezetOp = some (Datum.nr ⟨2027, 1, 1⟩) ∧ (ketenVan [een] (schakelVan ⟨2025, 7, 2⟩ ⟨2027, 6, 30⟩)).omgezetOp = none ∧
    (ketenVan [] (schakelVan ⟨2024, 1, 1⟩ ⟨2027, 12, 31⟩)).omgezetOp = none ∧ (ketenVan [schakelVan ⟨2024, 1, 1⟩ ⟨2026, 12, 15⟩] (schakelVan ⟨2027, 2, 1⟩ ⟨2027, 6, 30⟩)).omgezetOp = some (Datum.nr ⟨2027, 2, 1⟩) := by decide +kernel

/-- Vier contracten van een maand in 2026, het laatste bij werkgever `w`. -/
def vierMaandcontracten (w : Nat) : Ketengeval := ketenVan [schakelVan ⟨2026, 1, 1⟩ ⟨2026, 1, 31⟩, schakelVan ⟨2026, 2, 1⟩ ⟨2026, 2, 28⟩, schakelVan ⟨2026, 3, 1⟩ ⟨2026, 3, 31⟩] (schakelVan ⟨2026, 4, 1⟩ ⟨2026, 4, 30⟩ w)

/-- **Het vierde contract is vanaf zijn eerste dag vast**, hoe kort alles ook duurde; het derde nog niet. Ruim zes maanden niets doen begint een nieuwe keten. -/
theorem art7_668a_lid1_b : let g := vierMaandcontracten 0
    g.omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧ ({ g with eerdere := g.eerdere.drop 1 } : Ketengeval).omgezetOp = none ∧
    ({ g with laatste := schakelVan ⟨2026, 10, 1⟩ ⟨2026, 10, 31⟩ } : Ketengeval).omgezetOp = some (Datum.nr ⟨2026, 10, 1⟩) ∧ ({ g with laatste := schakelVan ⟨2026, 10, 2⟩ ⟨2026, 10, 31⟩ } : Ketengeval).omgezetOp = none := by decide +kernel

/-- **Een vast contract door de keten loopt niet meer vanzelf af.** Dan is opzegging nodig (art. 7:667 lid 6), en de werkgever hoeft niets aan te zeggen. -/
theorem art7_668a_en_7_667 (g : Ketengeval) (d op : Dag) (v : Opzegvereiste) (h : g.omgezetOp = some d) (ho : d ≤ op) : let e : Eindegeval := { dienst := g.dienstOp op, vereiste := v }
    e.opzeggingNodig = true ∧ e.vanRechtswege = none ∧ e.aanzegplichtOp = none := by
  have hb : (g.dienstOp op).bepaaldeTijd = false := by simp [Ketengeval.dienstOp, h, ho, Arbeidscontract.bepaaldeTijd]
  simp [Eindegeval.opzeggingNodig, Eindegeval.vanRechtswege, Eindegeval.aanzegplichtOp, hb]

/-- Voor de dag van omzetting is het nog een gewoon tijdelijk contract. -/
theorem Ketengeval.dienstOp_ervoor (g : Ketengeval) (d op : Dag) (h : g.omgezetOp = some d) (ho : op < d) : g.dienstOp op = g.laatste.dienst := by
  have : ¬ d ≤ op := Nat.not_le_of_lt ho
  simp [Ketengeval.dienstOp, h, this]

/-- **Voor die dag was het nog een contract dat op zijn einddatum van rechtswege eindigt** (art. 7:667 lid 1), als het niet al eerder anders was geëindigd. -/
theorem art7_668a_en_7_667_ervoor (g : Ketengeval) (d op : Dag) (h : g.omgezetOp = some d) (ho : op < d) (hb : g.laatste.dienst.bepaaldeTijd = true) (ha : g.laatste.dienst.andersGeeindigd = none) :
    ({ dienst := g.dienstOp op } : Eindegeval).vanRechtswege = g.laatste.dienst.duur.laatste := by
  rw [Ketengeval.dienstOp_ervoor g d op h ho]
  cases hl : g.laatste.dienst.duur.laatste <;> simp [Eindegeval.vanRechtswege, Eindegeval.opzeggingNodig, Eindegeval.onbepaaldeVoorganger, Arbeidscontract.tijdVerstrekenOp, Opzegvereiste.nodig, hb, ha, hl, Option.filter]

/-- **Zonder omzetting blijft het contract tijdelijk**, hoe lang geleden het ook inging. -/
theorem Ketengeval.dienstOp_zonder (g : Ketengeval) (op : Dag) (h : g.omgezetOp = none) : g.dienstOp op = g.laatste.dienst := by simp [Ketengeval.dienstOp, h]

/-- **Ook een projectcontract zonder einddatum wordt vast**, zodra de 36 maanden om zijn of als het het vierde is. -/
theorem art7_668a_lid1_project : let project (a : Datum) : Ketenschakel := { dienst := { ingang := a.nr, duur := .nietKalender true none } }
    (ketenVan [schakelVan ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩] (project ⟨2027, 1, 1⟩)).omgezetOp = some (Datum.nr ⟨2029, 1, 1⟩) ∧ ({ vierMaandcontracten 0 with laatste := project ⟨2026, 4, 1⟩ } : Ketengeval).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) := by decide +kernel

/-- **Wordt het vierde contract later ook langer dan 36 maanden, dan telt de vroegste dag.** -/
theorem art7_668a_vroegste : let g : Ketengeval := { vierMaandcontracten 0 with laatste := schakelVan ⟨2026, 4, 1⟩ ⟨2029, 12, 31⟩ }
    g.doorPeriode false = some (Datum.nr ⟨2029, 1, 1⟩) ∧ g.doorAantal false = some (Datum.nr ⟨2026, 4, 1⟩) ∧ g.omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) := by decide +kernel

/-- **Wie een kwartaalcontract steeds laat doorlopen, heeft na drie keer een vaste werknemer.** Elke voortzetting volgens art. 7:668 lid 4 is een nieuwe schakel. -/
theorem art7_668a_en_7_668 : let eerste : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩) }; let door (d : Arbeidscontract) := (({ dienst := d } : Eindegeval).voortzetting [] {}).getD d
    let twee := door eerste; let drie := door twee; let vier := door drie
    (ketenVan [{ dienst := eerste }, { dienst := twee }] { dienst := drie }).omgezetOp = none ∧ (ketenVan [{ dienst := eerste }, { dienst := twee }, { dienst := drie }] { dienst := vier }).omgezetOp = some (Datum.nr ⟨2026, 10, 1⟩) := by decide +kernel

/-- **Bij een andere werkgever telt het verleden alleen mee als hij de opvolger is**, en een cao kan dat uitsluiten. In het contract zelf kan dat niet: dat beding kan de werknemer vernietigen. -/
theorem art7_668a_lid2_lid6 : let g := vierMaandcontracten 1; let o (a : Option Opvolgerafwijking) := ({ g with opvolgers := [(0, 1)], afwijkingLid2 := a } : Ketengeval).omgezetOp; let april := some (Datum.nr ⟨2026, 4, 1⟩)
    g.omgezetOp = none ∧ o none = april ∧ o (some { paren := [(1, 0)], vernietigd := true }) = none ∧ o (some { paren := [(0, 1)], vernietigd := true }) = none ∧ o (some { paren := [(0, 2)] }) = april ∧
    o (some { bron := .schriftelijk, paren := [(0, 1)], vernietigd := true }) = april ∧ o (some { bron := .schriftelijk, paren := [(0, 1)] }) = none := by decide +kernel

/-- **Een cao kan voor leercontracten alleen het verleden bij een andere werkgever uitsluiten.** Dat werkt of het leercontract nu het laatste is of de eerdere contracten leercontracten waren. Bij dezelfde werkgever wordt het vierde contract gewoon vast. Is het doel niet leren, of staat het alleen in het contract zelf, dan kan de werknemer de uitsluiting vernietigen. -/
theorem art7_668a_lid9_lid2 : let u (doel : Bool) (b : Afspraakbron) (s : Ketenschakel) : Ketenschakel := { s with uitsluiting := some { bron := b, grond := .educatie doel [.opvolgers], vernietigd := true } }
    let g (w : Nat) : Ketengeval := { vierMaandcontracten w with opvolgers := [(0, 1)] }; let laatste (w : Nat) (f : Ketenschakel → Ketenschakel) := ({ g w with laatste := f (g w).laatste } : Ketengeval).omgezetOp
    let eerdere (w : Nat) (f : Ketenschakel → Ketenschakel) := ({ g w with eerdere := (g w).eerdere.map f } : Ketengeval).omgezetOp; let april := some (Datum.nr ⟨2026, 4, 1⟩)
    laatste 1 id = april ∧ laatste 1 (u true .cao) = none ∧ eerdere 1 (u true .cao) = none ∧ laatste 0 (u true .cao) = april ∧ eerdere 0 (u true .cao) = april ∧ laatste 1 (u false .cao) = april ∧ laatste 1 (u true .schriftelijk) = april := by decide +kernel

/-- Zonder uitsluiting van lid 2 is opvolgen in de keten hetzelfde als in de andere artikelen van deze afdeling. -/
theorem Ketengeval.volgtOp_gewoon (g : Ketengeval) (a b : Ketenschakel) (ha : a.uitsluiting = none) (hb : b.uitsluiting = none) : g.volgtOp a b = g.maat.volgtOp a.dienst b.dienst := by
  simp [Ketengeval.volgtOp, ha, hb]

/-- **Na een contract van drie jaar mag er nog één van drie maanden achteraan.** Niet langer, niet na een dag pauze, niet bij een opvolger en niet na een contract dat een dag korter was dan drie jaar. Tegen te veel contracten helpt lid 3 niet. -/
theorem art7_668a_lid3 : let lang := schakelVan ⟨2024, 1, 1⟩ ⟨2026, 12, 31⟩; let op (l : List Ketenschakel) (s : Ketenschakel) := ({ ketenVan l s with opvolgers := [(0, 1)] } : Ketengeval).omgezetOp; let nieuwjaar := some (Datum.nr ⟨2027, 1, 1⟩)
    op [lang] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 3, 31⟩) = none ∧ op [lang] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 4, 1⟩) = nieuwjaar ∧ op [lang] (schakelVan ⟨2027, 1, 2⟩ ⟨2027, 3, 31⟩) = some (Datum.nr ⟨2027, 1, 2⟩) ∧
    op [lang] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 3, 31⟩ 1) = nieuwjaar ∧ op [schakelVan ⟨2024, 1, 2⟩ ⟨2026, 12, 31⟩] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 3, 31⟩) = some (Datum.nr ⟨2027, 1, 2⟩) ∧
    op [schakelVan ⟨2023, 11, 1⟩ ⟨2023, 11, 30⟩, schakelVan ⟨2023, 12, 1⟩ ⟨2023, 12, 31⟩, lang] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 3, 31⟩) = nieuwjaar := by decide +kernel

/-- **De opzegtermijn telt vanaf het sluiten van het eerste contract van de keten**, ook als dat eerder was dan de eerste werkdag. Zonder omzetting geldt lid 4 niet. -/
theorem art7_668a_lid4 : let g := vierMaandcontracten 0; let vroeg : Ketenschakel := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, aangegaan := Datum.nr ⟨2025, 11, 20⟩, duur := .totEnMet (Datum.nr ⟨2026, 1, 31⟩) } }
    ({ g with eerdere := vroeg :: g.eerdere.drop 1 } : Ketengeval).opzegtermijnVanaf = some (Datum.nr ⟨2025, 11, 20⟩) ∧ ({ g with eerdere := [vroeg] } : Ketengeval).opzegtermijnVanaf = none ∧
    ({ g with laatste := { g.laatste with uitsluiting := some { grond := .educatie true [.opzegtermijn] } } } : Ketengeval).opzegtermijnVanaf = none ∧
    ({ g with laatste := { g.laatste with uitsluiting := some { grond := .educatie true [.opzegtermijn] } } } : Ketengeval).omgezetOp = g.omgezetOp := by decide +kernel

/-- **Wordt een contract op dezelfde dag langs beide wegen vast, dan telt de opzegtermijn vanaf het vroegste begin.** Hier telt een leercontract wel voor de 36 maanden, maar volgens de cao niet voor het aantal. -/
theorem art7_668a_lid4_beide : let leer : Ketenschakel := { schakelVan ⟨2024, 1, 1⟩ ⟨2026, 9, 30⟩ with uitsluiting := some { grond := .educatie true [.aantal] } }
    let g := ketenVan [leer, schakelVan ⟨2026, 10, 1⟩ ⟨2026, 10, 31⟩, schakelVan ⟨2026, 11, 1⟩ ⟨2026, 11, 30⟩, schakelVan ⟨2026, 12, 1⟩ ⟨2026, 12, 31⟩] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 6, 30⟩)
    g.doorPeriode false = g.omgezetOp ∧ g.doorAantal false = g.omgezetOp ∧ g.omgezetOp = some (Datum.nr ⟨2027, 1, 1⟩) ∧ g.opzegtermijnVanaf = some (Datum.nr ⟨2024, 1, 1⟩) := by decide +kernel

/-- **De afgesproken getallen werken door in de keten.** Met een cao van 48 maanden wordt het derde contract pas een jaar later vast, en met een cao van zes is het vierde contract niet vast. -/
theorem art7_668a_lid5_keten : let lang := ketenVan [schakelVan ⟨2024, 1, 1⟩ ⟨2025, 12, 31⟩] (schakelVan ⟨2026, 1, 1⟩ ⟨2028, 6, 30⟩)
    lang.omgezetOp = some (Datum.nr ⟨2027, 1, 1⟩) ∧ ({ lang with periode := some { waarde := 48 } } : Ketengeval).omgezetOp = some (Datum.nr ⟨2028, 1, 1⟩) ∧ ({ lang with aantal := some { waarde := 6 } } : Ketengeval).omgezetOp = lang.omgezetOp ∧
    ({ vierMaandcontracten 0 with aantal := some { waarde := 6 } } : Ketengeval).omgezetOp = none ∧ ({ vierMaandcontracten 0 with periode := some { waarde := 48 } } : Ketengeval).omgezetOp = (vierMaandcontracten 0).omgezetOp ∧
    ({ lang with bestuurder := true, periode := some { bron := .schriftelijk, waarde := 60, vernietigd := true } } : Ketengeval).omgezetOp = none := by decide +kernel

/-- **Een verkorte tussenpoos breekt de keten eerder.** Na vier maanden stil telt het verleden niet meer mee als de cao voor seizoenswerk drie maanden zegt. -/
theorem art7_668a_lid13_keten : let g : Ketengeval := { vierMaandcontracten 0 with laatste := schakelVan ⟨2026, 8, 1⟩ ⟨2026, 8, 31⟩ }; let t (d : Datum) := ({ g with laatste := schakelVan d ⟨2026, 8, 31⟩, tussenpoos := some { maanden := 3, functie := { maandenPerJaar := 8, aansluitend := 8 } } } : Ketengeval).omgezetOp
    g.omgezetOp = some (Datum.nr ⟨2026, 8, 1⟩) ∧ t ⟨2026, 8, 1⟩ = none ∧ t ⟨2026, 7, 1⟩ = some (Datum.nr ⟨2026, 7, 1⟩) ∧ t ⟨2026, 7, 2⟩ = none := by decide +kernel

/-- **Naar de letter kan een cao de tussenpoos tot nul terugbrengen.** "Ten hoogste drie maanden" noemt geen ondergrens. Dan volgt alleen een contract dat de dag erna ingaat nog op, en één vrije dag breekt de keten: met steeds een dag ertussen wordt het vierde contract nooit vast. -/
theorem art7_668a_lid13_geenOndergrens : let t : Tussenpoosafspraak := { maanden := 0, functie := { maandenPerJaar := 9, aansluitend := 9 }, vernietigd := true }
    let op (d : Datum) := ({ vierMaandcontracten 0 with laatste := schakelVan d ⟨2026, 4, 30⟩, tussenpoos := some t } : Ketengeval).omgezetOp
    t.geldend = 0 ∧ op ⟨2026, 4, 1⟩ = some (Datum.nr ⟨2026, 4, 1⟩) ∧ op ⟨2026, 4, 2⟩ = none := by decide +kernel

/-- **Lid 8 vraagt een cao én een aanwijzing door de Minister, en niets meer dan de voorwaarden die hij stelt. Het geldt niet voor uitzendkrachten.** Lid 9 vraagt alleen dat leren voorop staat, en kan ook een deel van het artikel opzij zetten. -/
theorem art7_668a_lid8_lid9 (d : Option Dag) (o : Ketenonderdeel) : let u (b : Afspraakbron) (g : Ketenuitsluitingsgrond) (s : Schakelsoort) := ({ bron := b, grond := g, vernietigd := true } : Ketenuitsluiting).treft s o
    u .cao (.functie true true) .gewoon = true ∧ u .bestuursorgaan (.functie true true) .gewoon = true ∧ u .schriftelijk (.functie true true) .gewoon = false ∧
    u .cao (.functie false true) .gewoon = false ∧ u .cao (.functie true false) .gewoon = false ∧
    u .cao (.functie true true) (.uitzend d) = false ∧ u .cao (.functie true true) .uitzendInGroep = false ∧
    u .cao (.educatie true [.periode, .aantal, .opvolgers, .opzegtermijn]) (.uitzend d) = true ∧ u .cao (.educatie false [.periode, .aantal, .opvolgers, .opzegtermijn]) .gewoon = false ∧ u .schriftelijk (.educatie true [.periode, .aantal, .opvolgers, .opzegtermijn]) .gewoon = false ∧
    u .cao (.educatie true [.periode]) .gewoon = (o == .periode) := by
  cases d <;> cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een leerwerkcontract of een contract om een zieke leraar te vervangen telt niet**, niet als laatste en niet als schakel. Voor een zieke conciërge, een vervanging om een andere reden of een andere school geldt dat niet. -/
theorem art7_668a_lid10_lid15 : let g := vierMaandcontracten 0; let met (f : Ketenschakel → Ketenschakel) := ({ g with laatste := f g.laatste } : Ketengeval).omgezetOp; let eerder (f : Ketenschakel → Ketenschakel) := ({ g with eerdere := g.eerdere.map f } : Ketengeval).omgezetOp
    let v (x : Schoolvervanging) (s : Ketenschakel) : Ketenschakel := { s with vervanging := some x }; let leer (s : Ketenschakel) : Ketenschakel := { s with beroepsbegeleidend := true }
    met leer = none ∧ eerder leer = none ∧ met (v { school := .primairOnderwijs }) = none ∧ eerder (v { school := .expertisecentra }) = none ∧ met (v { school := .primairOnderwijs, functie := .onderwijsondersteunend }) = none ∧
    met (v { school := .andere }) = g.omgezetOp ∧ met (v { school := .primairOnderwijs, wegensZiekte := false }) = g.omgezetOp ∧ met (v { school := .primairOnderwijs, functie := .andere }) = g.omgezetOp ∧
    met (v { school := .primairOnderwijs, functie := .onderwijsondersteunend, lesOfBehandeltaken := false }) = g.omgezetOp := by decide +kernel

/-- **Een bijbaan tot de achttiende verjaardag telt niet, als die gemiddeld hoogstens twaalf uur per week is.** Het contract dat op die verjaardag loopt, telt vanaf die dag: wie op 15 maart achttien wordt, begint op 15 maart met de eerste 36 maanden. Bij meer dan twaalf uur telt alles gewoon mee. -/
theorem art7_668a_lid11 : let klein (n : Nat) (s : Ketenschakel) : Ketenschakel := { s with omvang := { minuten := n, dagen := 7 } }; let g := vierMaandcontracten 0
    let op (n : Nat) := ({ g with geboren := ⟨2008, 3, 15⟩, eerdere := g.eerdere.map (klein n) } : Ketengeval)
    (op 720).omgezetOp = none ∧ (op 721).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧ ((op 720).keten .aantal false).map (·.2) = [Datum.nr ⟨2026, 3, 15⟩, Datum.nr ⟨2026, 4, 1⟩] ∧
    ({ op 720 with laatste := schakelVan ⟨2026, 4, 1⟩ ⟨2029, 12, 31⟩ } : Ketengeval).omgezetOp = some (Datum.nr ⟨2029, 3, 15⟩) ∧ ({ op 720 with geboren := ⟨2000, 1, 1⟩ } : Ketengeval).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧
    (klein 720 (schakelVan ⟨2026, 1, 1⟩ ⟨2026, 3, 14⟩)).teltVanaf ⟨2008, 3, 15⟩ .aantal = none := by decide +kernel

/-- `n` contracten van een maand na elkaar, vanaf januari 2026, voor iemand die op dag `aow` de AOW-leeftijd bereikt. -/
def maandcontractenRondAow (n : Nat) (aow : Dag) : Ketengeval :=
  let s (k : Nat) : Ketenschakel := let van := maandenVanaf (Datum.nr ⟨2026, 1, 1⟩) k + 1; { dienst := { ingang := van, duur := .totEnMet (maandenVanaf van 1) } }
  { aowOp := some aow, eerdere := (List.range (n - 1)).map s, laatste := s (n - 1) }

/-- **Na de AOW-leeftijd mogen het zes contracten in 48 maanden zijn, en de teller begint opnieuw.** Pas het zevende is vast. Contracten van voor die leeftijd tellen dan niet meer mee, maar wie al een vast contract had voor hij die leeftijd bereikte, houdt dat. -/
theorem art7_668a_lid12 : let jan := Datum.nr ⟨2026, 1, 1⟩; let lang (b : Datum) (aow : Dag) := ({ ketenVan [schakelVan ⟨2026, 1, 1⟩ ⟨2027, 12, 31⟩] (schakelVan ⟨2028, 1, 1⟩ b) with aowOp := some aow } : Ketengeval).omgezetOp
    (maandcontractenRondAow 6 jan).omgezetOp = none ∧ (maandcontractenRondAow 7 jan).omgezetOp = some (Datum.nr ⟨2026, 7, 1⟩) ∧ (maandcontractenRondAow 7 (jan + 1)).omgezetOp = none ∧
    (maandcontractenRondAow 4 (Datum.nr ⟨2026, 4, 1⟩)).omgezetOp = none ∧ (maandcontractenRondAow 4 (Datum.nr ⟨2026, 4, 2⟩)).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧
    lang ⟨2029, 12, 31⟩ jan = none ∧ lang ⟨2030, 1, 1⟩ jan = some (Datum.nr ⟨2030, 1, 1⟩) ∧ lang ⟨2030, 1, 1⟩ (Datum.nr ⟨2029, 1, 1⟩) = none ∧ lang ⟨2030, 1, 1⟩ (Datum.nr ⟨2029, 1, 2⟩) = some (Datum.nr ⟨2029, 1, 1⟩) := by decide +kernel

/-- **Een cao die voor iedereen vier contracten of 40 maanden toestaat, neemt een AOW'er zijn zes en 48 niet af.** Het vijfde contract is dan niet vast, het zevende wel. Voor wie jonger is, gelden de vier en de 40. Met een bestuurder die de AOW-leeftijd heeft, kan nog steeds 60 maanden worden afgesproken. -/
theorem art7_668a_lid5_lid12 : let jan := Datum.nr ⟨2026, 1, 1⟩; let vier (n : Nat) (aow : Dag) := ({ maandcontractenRondAow n aow with aantal := some { waarde := 4 } } : Ketengeval).omgezetOp
    let g : Ketengeval := { ketenVan [schakelVan ⟨2026, 1, 1⟩ ⟨2027, 12, 31⟩] (schakelVan ⟨2028, 1, 1⟩ ⟨2031, 12, 31⟩) with periode := some { waarde := 40 } }
    vier 5 jan = none ∧ vier 7 jan = some (Datum.nr ⟨2026, 7, 1⟩) ∧ vier 4 (jan + 1000) = none ∧ vier 5 (jan + 1000) = some (Datum.nr ⟨2026, 5, 1⟩) ∧ g.omgezetOp = some (Datum.nr ⟨2029, 5, 1⟩) ∧
    ({ g with aowOp := some jan } : Ketengeval).omgezetOp = some (Datum.nr ⟨2030, 1, 1⟩) ∧
    ({ g with aowOp := some jan, bestuurder := true, periode := some { bron := .schriftelijk, waarde := 60, vernietigd := true } } : Ketengeval).omgezetOp = some (Datum.nr ⟨2031, 1, 1⟩) := by decide +kernel

/-- **Vernietigt de werknemer een verboden afspraak, dan gelden weer 36 maanden en drie contracten, en na de AOW-leeftijd 48 en zes**, ook als zij uitdrukkelijk over AOW'ers ging. Een afspraak dat het aantal nul is, maakt het eerste contract meteen vast en mag in elke vorm. -/
theorem art7_668a_lid5_naVernietiging : let g (w : Nat) (b : Ketenbereik) : Ketengeval := let a : Ketenafspraak := { bron := .schriftelijk, waarde := w, vernietigd := true, bereik := b }; { ketenVan [] (schakelVan ⟨2026, 4, 1⟩ ⟨2026, 4, 30⟩) with periode := some a, aantal := some a }
    (g 40 .lid1).maanden false = 36 ∧ (g 40 .lid1).hoogsteAantal false = 3 ∧ (g 60 .ookAow).maanden true = 48 ∧ (g 60 .ookAow).hoogsteAantal true = 6 ∧ (g 60 .alleenAow).maanden true = 48 ∧
    (g 0 .lid1).maanden false = 0 ∧ (g 0 .lid1).hoogsteAantal false = 0 ∧ (g 0 .lid1).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧
    (vierMaandcontracten 0).maanden true = 48 ∧ (vierMaandcontracten 0).hoogsteAantal true = 6 := by decide +kernel

/-- **Zegt een afspraak niets over AOW'ers, dan gelden voor hen nooit minder dan 48 maanden en zes contracten.** -/
theorem art7_668a_lid12_bodem (g : Ketengeval) (hp : g.periode.all (·.bereik == .lid1) = true) (ha : g.aantal.all (·.bereik == .lid1) = true) : 48 ≤ g.maanden true ∧ 6 ≤ g.hoogsteAantal true := by
  constructor
  · unfold Ketengeval.maanden
    cases h : g.periode with
    | none => exact Nat.le_refl _
    | some a =>
      have hb : a.bereik = .lid1 := by simpa [h] using hp
      simp only [Ketenafspraak.getal, hb]
      exact Nat.le_max_left ..
  · unfold Ketengeval.hoogsteAantal
    cases h : g.aantal with
    | none => exact Nat.le_refl _
    | some a =>
      have hb : a.bereik = .lid1 := by simpa [h] using ha
      simp only [Ketenafspraak.getal, hb]
      exact Nat.le_max_left ..

/-- **Spreekt een AOW'er uitdrukkelijk vier contracten of 40 maanden af, dan houdt de werkgever zich daaraan**, ook zonder cao: het vijfde contract is vast. Een afspraak die alleen over AOW'ers gaat, verandert voor anderen niets, ook niet voor wie die leeftijd pas later bereikt. Zeven contracten kan de werkgever ook uitdrukkelijk niet afspreken. -/
theorem art7_668a_lid12_uitdrukkelijk : let jan := Datum.nr ⟨2026, 1, 1⟩; let a (w : Nat) (b : Ketenbereik) : Ketenafspraak := { bron := .schriftelijk, waarde := w, bereik := b, vernietigd := true }
    let n (c : Nat) (aow : Dag) (a : Ketenafspraak) := ({ maandcontractenRondAow c aow with aantal := some a } : Ketengeval).omgezetOp; let mei := some (Datum.nr ⟨2026, 5, 1⟩)
    n 5 jan (a 4 .ookAow) = mei ∧ n 5 jan (a 4 .alleenAow) = mei ∧ n 4 jan (a 4 .ookAow) = none ∧ n 5 jan (a 4 .lid1) = none ∧ n 7 jan (a 7 .ookAow) = some (Datum.nr ⟨2026, 7, 1⟩) ∧
    n 4 (jan + 1000) { bron := .cao, waarde := 4, bereik := .alleenAow } = some (Datum.nr ⟨2026, 4, 1⟩) ∧ n 4 (jan + 1000) { bron := .cao, waarde := 4, bereik := .ookAow } = none ∧
    (let g (b : Ketenbereik) := ({ vierMaandcontracten 0 with periode := some (a 40 b) } : Ketengeval).maanden true; (g .lid1, g .ookAow, g .alleenAow)) = (48, 40, 40) := by decide +kernel

/-- **Een contract dat voor de AOW-leeftijd is getekend maar daarna ingaat, telt niet mee voor lid 12.** De opzegtermijn van wie na die leeftijd een vast contract krijgt, telt vanaf het eerste contract van daarna. -/
theorem art7_668a_lid12_aangegaan : let jan := Datum.nr ⟨2026, 1, 1⟩; let g := maandcontractenRondAow 7 jan; let vroeg (s : Ketenschakel) : Ketenschakel := if s.dienst.ingang == jan then { s with dienst := { s.dienst with aangegaan := jan - 1 } } else s
    ({ g with eerdere := g.eerdere.map vroeg } : Ketengeval).omgezetOp = none ∧ (maandcontractenRondAow 8 (Datum.nr ⟨2026, 2, 1⟩)).opzegtermijnVanaf = some (Datum.nr ⟨2026, 2, 1⟩) := by decide +kernel

/-- **Voor een uitzendkracht begint de keten pas als art. 7:668a voor hem gaat gelden.** Het contract dat op die dag loopt, is het eerste van de keten; wat eerder afliep, telt niet. Geldt het artikel nog niet, dan wordt niets vast. -/
theorem art7_668a_uitzend (d : Dag) : let uit (v : Option Dag) (s : Ketenschakel) : Ketenschakel := { s with soort := .uitzend v }; let g (v : Option Dag) := let k := vierMaandcontracten 0; ({ k with eerdere := k.eerdere.map (uit v), laatste := uit v k.laatste } : Ketengeval)
    (g none).omgezetOp = none ∧ (g (some (Datum.nr ⟨2026, 1, 31⟩))).omgezetOp = some (Datum.nr ⟨2026, 4, 1⟩) ∧ (g (some (Datum.nr ⟨2026, 2, 1⟩))).omgezetOp = none ∧
    ((g (some (Datum.nr ⟨2026, 2, 10⟩))).keten .periode false).map (·.2) = [Datum.nr ⟨2026, 2, 10⟩, Datum.nr ⟨2026, 3, 1⟩, Datum.nr ⟨2026, 4, 1⟩] ∧ ({ dienst := { ingang := d } } : Ketenschakel).teltVanaf ⟨1990, 1, 1⟩ .aantal = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Ketenschakel.teltVanaf, Arbeidscontract.bepaaldeTijd]⟩

/-- **Het eerste contract dat vast werd, is waar het om gaat.** Na vijf maandcontracten was het vierde al vast. Gaat aan het contract van drie jaar van lid 3 al een ander contract vooraf, dan was dat lange contract zelf al vast geworden, en lid 3 maakt dat niet ongedaan. -/
theorem art7_668a_eersteOmzetting : let g := vierMaandcontracten 0
    ({ g with eerdere := g.eerdere ++ [g.laatste], laatste := schakelVan ⟨2026, 5, 1⟩ ⟨2026, 5, 31⟩ } : Ketengeval).eersteOmzetting = some (3, Datum.nr ⟨2026, 4, 1⟩) ∧ ({ g with eerdere := g.eerdere.drop 1 } : Ketengeval).eersteOmzetting = none ∧
    (let k := ketenVan [schakelVan ⟨2023, 1, 1⟩ ⟨2023, 12, 31⟩, schakelVan ⟨2024, 1, 1⟩ ⟨2026, 12, 31⟩] (schakelVan ⟨2027, 1, 1⟩ ⟨2027, 3, 31⟩); (k.omgezetOp, k.eersteOmzetting) = (none, some (1, Datum.nr ⟨2026, 1, 1⟩))) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
