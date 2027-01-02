import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.Slotbepalingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidVakantieOpbouw

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 3: vakantie opnemen, kwijtraken en uitbetaald krijgen (art. 7:636–7:642)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

`Vakantierecht.saldo` zegt hoeveel vakantie een werknemer op een dag nog heeft, wettelijk en bovenwettelijk. Hoe vakantie wordt opgebouwd, staat in `ArbeidVakantieOpbouw.lean`. Tijd in minuten als breuk, bedragen in centen.

**Lezingen.**
1. *Twee weken (7:638 lid 2).* De termijn begint op de dag nadat de werknemer zijn wensen schriftelijk heeft laten weten en eindigt veertien dagen later, ook op een zaterdag, zondag of feestdag: art. 7A:2031 lid 1 sluit de
   Algemene termijnenwet uit voor titel 10.
2. *Redenen aangevoerd (7:638 lid 2).* Voert de werkgever op tijd schriftelijk redenen aan die niet gewichtig blijken, dan is de vakantie niet vanzelf vastgesteld, maar moet hij de wensen wel volgen. Komt er daarna, voordat de vakantie is vastgesteld, alsnog een gewichtige reden, dan telt die. Andere lezing: dan staat de vakantie ook vast, of kan de werkgever na de twee weken geen nieuwe reden meer aanvoeren.
   Redenen van voor de wens zijn niet aangevoerd "nadat" hij die kenbaar maakte: zij houden de twee weken niet tegen.
3. *Twee weken of tweemaal een week (7:638 lid 3).* De werkgever voldoet met een van beide. Andere lezing: de werknemer kiest.
4. *Welke vakantie het eerst opgaat.* De wet zegt het niet. Wij nemen wat het eerst vervalt of verjaart, zoals dat op de dag van opnemen was, en bij gelijke datum het minimum. Andere lezing: de oudste aanspraak eerst.
5. *Opnemen voordat het is opgebouwd.* Ook dat regelt de wet niet. De vakantie van het lopende kalenderjaar geldt als een geheel: wie in augustus opneemt, put ook uit wat hij later dat jaar opbouwt. Neemt hij nog meer op, dan gaat dat af van de opbouw van latere jaren; tot die tijd is het `tekort`. Verzuim en ziekte die als
   vakantie gelden, putten nooit uit een later jaar. Afkoop kan alleen van wat op die dag "is verworven" (7:640 lid 2) en nog niet is opgenomen; hoeveel dat is, staat daarna vast. Geeft de telling per maand (7:634 lid 3) bij het einde iets minder dan naar dagen al was verkocht, dan wordt het saldo nul en geen schuld. Andere lezing: te veel verleende vakantie blijft voor rekening van de werkgever.
6. *Instemmen met vakantie in plaats van verzuim (7:636 lid 1 en 7:637 lid 1).* "Ten minste recht houdt op het … minimum": zulke dagen gaan alleen af van de vakantie boven het minimum. Art. 7:638 lid 8, eerste zin, heeft die woorden niet: wie tijdens zijn vakantie ziek wordt en instemt, kan ook het minimum
   gebruiken. Andere lezing: ook daar blijft het minimum buiten schot.
7. *Ziektedagen volgens afspraak (7:637 lid 2 en 3, 7:638 lid 8).* Het hoogste aantal is wat voor dat jaar boven het minimum is overeengekomen, bij een deel van een jaar met dezelfde telling als de opbouw. De dagen gaan alleen af van vakantie boven het minimum die er nog is. Andere lezing: het volle aantal van het contract, ook bij
   een deel van een jaar.
8. *Vervallen (7:640a).* De laatste dag is 30 juni van het volgende jaar. Kon de werknemer tot die dag redelijkerwijs geen vakantie opnemen, dan vervalt de hele aanspraak niet en geldt alleen de verjaring. Andere lezing: de termijn begint opnieuw zodra hij weer kan.
9. *Langere vervaltermijn (7:640a, tweede zin).* Dat moet op papier: schriftelijk, in een cao of in een regeling van een bestuursorgaan. Alleen een afwijking ten nadele is immers verboden (art. 7:645). Andere lezing: niet in een cao, want de zin noemt alleen de schriftelijke overeenkomst.
10. *Verjaring (7:642).* De berekening gaat ervan uit dat de werkgever zich op verjaring beroept (art. 3:322). "Onverminderd artikel 640a": stuiten (art. 3:316 tot en met 3:319) of een verlengingsgrond (art. 3:320 en 3:321) helpt niet tegen verval. Andere lezing: art. 7:640a is ook een verjaring en kan worden gestuit.
11. *Na het einde (7:641 lid 1).* Bij het einde wordt de aanspraak een vordering in geld. Het saldo van de laatste dag staat dan vast: het vervalt niet meer volgens art. 7:640a. De geldvordering verjaart na vijf jaar (art. 3:307 lid 1). Andere lezing: wat bij doorwerken zou zijn vervallen, kan ook niet meer in geld worden gevraagd.
12. *Deel via een fonds (7:639 lid 2 en 7:641 lid 1).* Gaat maar een deel van het vakantieloon via bonnen of een fonds, dan geldt lid 2 voor dat deel en volgt de rest in geld. Andere lezing: de uitkering vervalt dan helemaal.
13. *Minder meenemen naar een nieuwe baan (7:641 lid 4).* Van de meegenomen aanspraak blijft ten minste het deel dat bij de vorige werkgever tot het minimum hoorde. Andere lezing: samen met de vakantie bij de nieuwe werkgever moet hij vier weken per jaar houden.
14. *Gelegenheid voor vier weken (7:638 lid 1).* De aanspraak "op grond van artikel 634" omvat ook wat over tijd zonder loon is opgebouwd, want art. 7:635 vult die aanspraak aan. Andere lezing: alleen de opbouw over tijd met loon.
15. *Resterende aanspraak (7:638 lid 6).* Vakantie die al is vastgesteld maar nog niet genoten, hoort daar niet meer bij. Andere lezing: pas als zij is genoten.
16. *Zwangerschap tijdens een vastgestelde vakantie (7:636 lid 2 en 7:638 lid 8).* Kan zij dan door zwangerschap of bevalling niet werken, of begint haar verlof, dan zijn die dagen nooit vakantie, ook niet met instemming of een afspraak. Andere lezing: art. 7:638 lid 8 geldt voor elke ziekte tijdens de vakantie, ook door zwangerschap, zodat zij ermee kan instemmen.

**Invoer.** Open normen: of redenen gewichtig zijn, en of iemand redelijkerwijs geen vakantie kon opnemen (daar hoort ook bij of de werkgever hem genoeg heeft gewaarschuwd; rechtspraak niet gezocht).
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (einddag)

/-! ## De vakantie vaststellen (art. 7:638 lid 1 tot en met 4 en lid 7) -/

/-- Art. 7:638 lid 1: gaf de werkgever de werknemer in `jaar` genoeg gelegenheid? `gelegenheid`: de minuten vakantie die hij dat jaar kon opnemen. Ten minste zoveel als "waarop de werknemer op grond van artikel 634 ten minste aanspraak heeft". -/
@[artikel "7:638" 1]
def art7_638_lid1_voldaan (o : Vakantieopbouw) (jaar : Nat) (gelegenheid : Rat) : Bool := decide (o.verworven .wettelijk jaar (Kalender.beginJaar (jaar + 1)) ≤ gelegenheid)

/-- **Vier weken per jaar moet de werkgever mogelijk maken, niet de extra dagen.** Wie een half jaar in dienst is, moet naar evenredigheid vrij kunnen nemen. -/
theorem art7_638_lid1_jaar : let o := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩
    art7_638_lid1_voldaan o 2026 9600 = true ∧ art7_638_lid1_voldaan o 2026 9599 = false ∧ art7_638_lid1_voldaan (voltijdvakantie ⟨2026, 7, 1⟩ ⟨2026, 12, 31⟩) 2026 4840 = true ∧ art7_638_lid1_voldaan (voltijdvakantie ⟨2026, 7, 1⟩ ⟨2026, 12, 31⟩) 2026 4839 = false := by decide +kernel

/-- Waarin de vaststelling van de vakantie al is geregeld (art. 7:638 lid 2, eerste zin). -/
@[artikel "7:638" 2]
inductive Vakantieregeling where
  /-- In een afspraak of regeling. "bij of krachtens" een cao: ook iets wat op de cao steunt. -/
  | bron (b : Afspraakbron)
  | wet
  deriving DecidableEq, Repr

/-- Art. 7:638 lid 2: is daarmee "in de vaststelling van de vakantie … voorzien"? Een mondelinge afspraak telt niet. -/
@[artikel "7:638" 2, artikel "7:645"]
def Vakantieregeling.voorziet (r : Vakantieregeling) (d : Vakantiedeel) : Bool := match r with
  | .bron b => (art7_645_dwang .tijdstippen d).beding b true == .geldig
  | .wet => true

/-- Redenen die de werkgever tegen de wensen van de werknemer aanvoert. -/
@[artikel "7:638" 2]
structure Redenenmelding where
  op : Dag
  schriftelijk : Bool := true
  /-- Het zijn inderdaad "gewichtige redenen" (open norm). -/
  gewichtig : Bool := true
  deriving DecidableEq, Repr

/-- De wensen van een werknemer over het begin en einde van zijn vakantie. -/
@[artikel "7:638" 2]
structure Vakantiewens where
  kenbaarOp : Dag
  schriftelijk : Bool := true
  /-- Het deel van de aanspraak waaruit hij de vakantie neemt (lid 7). -/
  deel : Vakantiedeel := .wettelijk
  regeling : Option Vakantieregeling := none
  /-- Lid 7: een afgesproken termijn in dagen in plaats van de twee weken. -/
  termijn : Option (Afspraakbron × Nat) := none
  /-- Alle keren dat de werkgever redenen aanvoerde; een mondelinge melding kan later schriftelijk zijn herhaald. -/
  redenen : List Redenenmelding := []
  deriving DecidableEq, Repr

/-- Art. 7:638 lid 2 en 7: de laatste dag waarop de werkgever schriftelijk redenen kan aanvoeren. Een afgesproken termijn die later eindigt dan de wettelijke, is ten nadele van de werknemer, en geldt alleen voor het deel boven het minimum en alleen schriftelijk. Een termijn die niet later eindigt, mag altijd. -/
@[artikel "7:638" 2, artikel "7:638" 7, artikel "7:645"]
def Vakantiewens.uiterlijk (w : Vakantiewens) : Option Dag :=
  let wettelijk := art7A_2031_einddag .titel7_10 w.kenbaarOp (.weken 2)
  match w.termijn with
  | some (b, n) => if (art7_645_dwang .reactietermijn w.deel).beding b (wettelijk.any (· < w.kenbaarOp + n)) == .geldig then some (w.kenbaarOp + n) else wettelijk
  | none => wettelijk

/-- Hoe het met de vaststelling staat. -/
@[artikel "7:638" 2, artikel "7:638" 3]
inductive Vakantievaststelling where
  /-- De afspraak, cao, regeling of wet bepaalt de tijdstippen. -/
  | volgensRegeling
  /-- De werkgever moet nog vaststellen, "overeenkomstig de wensen van de werknemer". -/
  | moetWensenVolgen
  /-- "is de vakantie vastgesteld overeenkomstig de wensen": vanzelf. -/
  | vastVolgensWensen
  /-- Er zijn gewichtige redenen: de werkgever bepaalt de tijd, binnen lid 3. -/
  | werkgeverBepaalt
  deriving DecidableEq, Repr

/-- Art. 7:638 lid 2: hoe staat het op dag `op` met de vaststelling? -/
@[artikel "7:638" 2, artikel "7:638" 7]
def Vakantiewens.stand (w : Vakantiewens) (op : Dag) : Vakantievaststelling :=
  if w.regeling.any (·.voorziet w.deel) then .volgensRegeling
  else
    let gemeld := w.redenen.filter fun r => decide (r.op ≤ op)
    let tijdig := gemeld.any fun r => r.schriftelijk && decide (w.kenbaarOp ≤ r.op) && w.uiterlijk.any (r.op ≤ ·)
    if w.schriftelijk && !tijdig && w.uiterlijk.any (· < op) then .vastVolgensWensen
    else if gemeld.any (·.gewichtig) then .werkgeverBepaalt else .moetWensenVolgen

/-- **Zwijgt de werkgever twee weken, dan staat de vakantie vast zoals de werknemer haar vroeg.** Aangevraagd op maandag 1 juni 2026: op 15 juni kan de werkgever nog schriftelijk redenen geven, op 16 juni niet meer. Een mondeling bezwaar telt niet, maar hij kan het binnen de twee weken nog op papier zetten. Een aanvraag op zaterdag 2 mei loopt tot en met zaterdag 16 mei: de Algemene termijnenwet verlengt niet (art. 7A:2031 lid 1). -/
theorem art7_638_lid2_zwijgen : let w : Vakantiewens := { kenbaarOp := Datum.nr ⟨2026, 6, 1⟩ }; let juni (n : Nat) := Datum.nr ⟨2026, 6, n⟩; let met (r : Redenenmelding) := { w with redenen := [r] }
    w.stand (juni 15) = .moetWensenVolgen ∧ w.stand (juni 16) = .vastVolgensWensen ∧ (met { op := juni 15 }).stand (juni 16) = .werkgeverBepaalt ∧ (met { op := juni 16 }).stand (juni 16) = .vastVolgensWensen ∧
    (met { op := juni 15, schriftelijk := false }).stand (juni 16) = .vastVolgensWensen ∧ (met { op := juni 15, gewichtig := false }).stand (juni 16) = .moetWensenVolgen ∧
    { w with redenen := [{ op := juni 3, schriftelijk := false }, { op := juni 10 }] }.stand (juni 16) = .werkgeverBepaalt ∧ ({ kenbaarOp := Datum.nr ⟨2026, 5, 2⟩ } : Vakantiewens).uiterlijk = some (Datum.nr ⟨2026, 5, 16⟩) := by decide +kernel

/-- **Een brief van voor de aanvraag telt niet, een van dezelfde dag wel.** Wie in mei schreef dat juli te druk is, moet na de aanvraag van 1 juni opnieuw schrijven. Gaf de werkgever op tijd een reden die niet gewichtig was, dan staat er niets vast en telt een echte reden van 20 juni nog. -/
theorem art7_638_lid2_nadat : let juni (n : Nat) := Datum.nr ⟨2026, 6, n⟩; let s (r : List Redenenmelding) (n : Nat) := ({ kenbaarOp := juni 1, redenen := r } : Vakantiewens).stand (juni n)
    s [{ op := juni 1 - 1 }] 16 = .vastVolgensWensen ∧ s [{ op := juni 1 }] 16 = .werkgeverBepaalt ∧ s [{ op := juni 1 - 1 }, { op := juni 10 }] 16 = .werkgeverBepaalt ∧ s [{ op := juni 10, gewichtig := false }, { op := juni 20 }] 19 = .moetWensenVolgen ∧
    s [{ op := juni 10, gewichtig := false }, { op := juni 20 }] 20 = .werkgeverBepaalt ∧ s [{ op := juni 20 }] 20 = .vastVolgensWensen := by decide +kernel

/-- **Ook de werknemer moet schriftelijk vragen.** Vroeg hij het mondeling, dan staat er na twee weken niets vast, maar de werkgever moet zijn wensen nog steeds volgen als hij geen gewichtige redenen heeft. -/
theorem art7_638_lid2_mondeling (d e : Dag) : ({ kenbaarOp := d, schriftelijk := false } : Vakantiewens).stand e = .moetWensenVolgen ∧ ({ kenbaarOp := d, schriftelijk := false, redenen := [{ op := d, schriftelijk := false }] } : Vakantiewens).stand (d + e) = .werkgeverBepaalt := by
  simp [Vakantiewens.stand]

/-- **Een collectieve bouwvak gaat voor de wensen van de werknemer**, als hij schriftelijk, in een cao, bij regeling van een bestuursorgaan of in de wet staat. Een mondelinge afspraak is niet genoeg. -/
theorem art7_638_lid2_regeling : let s (r : Vakantieregeling) := ({ kenbaarOp := 10, regeling := some r } : Vakantiewens).stand 10
    s (.bron .schriftelijk) = .volgensRegeling ∧ s (.bron .cao) = .volgensRegeling ∧ s (.bron .bestuursorgaan) = .volgensRegeling ∧ s .wet = .volgensRegeling ∧ s (.bron .mondeling) = .moetWensenVolgen := by decide +kernel

/-- **Meer bedenktijd voor de werkgever kan alleen op papier en alleen voor de extra dagen.** Voor de vier weken blijft het bij twee weken. Een termijn die niet later eindigt mag altijd, ook mondeling. Eindigt de veertiende dag op een zaterdag, dan is een mondelinge termijn van vijftien dagen toch te lang. -/
theorem art7_638_lid7_termijn : let u (d : Vakantiedeel) (b : Afspraakbron) (n : Nat) := ({ kenbaarOp := Datum.nr ⟨2026, 6, 1⟩, deel := d, termijn := some (b, n) } : Vakantiewens).uiterlijk; let juni (n : Nat) := some (Datum.nr ⟨2026, 6, n⟩)
    u .bovenwettelijk .schriftelijk 28 = juni 29 ∧ u .wettelijk .schriftelijk 28 = juni 15 ∧ u .bovenwettelijk .mondeling 28 = juni 15 ∧ u .bovenwettelijk .cao 28 = juni 15 ∧ u .wettelijk .mondeling 7 = juni 8 ∧ u .wettelijk .schriftelijk 15 = juni 15 ∧
    [12, 14, 15, 17].map (fun n => ({ kenbaarOp := Datum.nr ⟨2026, 5, 2⟩, termijn := some (.mondeling, n) } : Vakantiewens).uiterlijk) = [14, 16, 16, 16].map fun g => some (Datum.nr ⟨2026, 5, g⟩) := by decide +kernel

/-- Art. 7:638 lid 3: hoeveel weken aaneen of in twee delen de werkgever mogelijk moet maken: twee, "voorzover zijn aanspraak daartoe toereikend is". -/
@[artikel "7:638" 3]
def art7_638_lid3_weken (aanspraak : Rat) (duur : Arbeidsduur) : Nat := if 2 * duur.week ≤ aanspraak then 2 else if duur.week ≤ aanspraak then 1 else 0

/-- Art. 7:638 lid 3: voldoet de vaststelling bij gewichtige redenen? `blokken`: de lengte van elk vastgesteld stuk vakantie in aaneengesloten dagen. `verlangd`: de werknemer verlangt het ("desverlangd"). -/
@[artikel "7:638" 3]
def art7_638_lid3_voldaan (verlangd : Bool) (aanspraak : Rat) (duur : Arbeidsduur) (blokken : List Nat) : Bool := !verlangd || (match art7_638_lid3_weken aanspraak duur with
  | 2 => blokken.any (14 ≤ ·) || decide (2 ≤ blokken.countP (7 ≤ ·))
  | 1 => blokken.any (7 ≤ ·)
  | _ => true)

/-- **Ook in de drukste tijd houdt de werknemer recht op twee weken achter elkaar, of twee keer een week.** Veertien losse dagen zijn niet genoeg. Heeft hij maar voor een week aanspraak, dan gaat het om die week. -/
theorem art7_638_lid3_blokken : let v := art7_638_lid3_voldaan true 4800 (.perWeek 2400)
    v [14] = true ∧ v [3, 14] = true ∧ v [7, 7] = true ∧ v [13] = false ∧ v [7, 6, 1] = false ∧ v (List.replicate 14 1) = false ∧ art7_638_lid3_voldaan true 4799 (.perWeek 2400) [7] = true ∧ art7_638_lid3_voldaan true 4799 (.perWeek 2400) [3, 7] = true ∧ art7_638_lid3_voldaan true 2400 (.perWeek 2400) [6] = false ∧
    art7_638_lid3_voldaan true 2399 (.perWeek 2400) [] = true ∧ art7_638_lid3_voldaan false 4800 (.perWeek 2400) [] = true := by decide +kernel

/-- Art. 7:638 lid 4: is de vakantie "zo tijdig" vastgesteld? `nodig`: het aantal dagen dat deze werknemer redelijkerwijs voor zijn voorbereidingen nodig heeft (open norm). -/
@[artikel "7:638" 4]
def art7_638_lid4_tijdig (vastgesteldOp begin_ : Dag) (nodig : Nat) : Bool := decide (vastgesteldOp + nodig ≤ begin_)

/-! ## Een vastgestelde vakantie wijzigen (art. 7:638 lid 5) -/

/-- De werkgever wil een vastgestelde vakantie verplaatsen. -/
@[artikel "7:638" 5]
structure Vakantiewijziging where
  /-- "gewichtige redenen" (open norm). -/
  gewichtig : Bool := true
  /-- "na overleg met de werknemer"; instemming hoeft niet. -/
  overleg : Bool := true
  /-- "De schade die de werknemer lijdt ten gevolge van de wijziging", zoals annuleringskosten. -/
  schade : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:638 lid 5: het tijdvak dat na de wijziging geldt, en wat de werkgever moet vergoeden. Zonder redenen of overleg blijft het oude tijdvak staan en is er geen wijziging waarvan dit lid de schade regelt. -/
@[artikel "7:638" 5]
def Vakantiewijziging.uitkomst {α : Type} (w : Vakantiewijziging) (oud nieuw : α) : α × Nat := if w.gewichtig && w.overleg then (nieuw, w.schade) else (oud, 0)

/-- **Ook wie zijn vakantie met goede reden intrekt, betaalt de geannuleerde reis.** Zonder gewichtige redenen of zonder overleg verandert er niets aan de vakantie. Een vakantie die twee weken vooraf wordt vastgesteld, is te laat voor wie er drie nodig heeft. -/
theorem art7_638_lid5_annuleren (s : Nat) : let w : Vakantiewijziging := { schade := s }
    w.uitkomst "juli" "september" = ("september", s) ∧ { w with gewichtig := false }.uitkomst "juli" "september" = ("juli", 0) ∧ { w with overleg := false }.uitkomst "juli" "september" = ("juli", 0) ∧
    art7_638_lid4_tijdig 100 114 14 = true ∧ art7_638_lid4_tijdig 100 114 15 = false := ⟨rfl, rfl, rfl, by decide, by decide⟩

/-! ## Loon tijdens de vakantie (art. 7:639) -/

/-- Wat de werkgever voor het loon over de vakantie deed, met het bedrag aan loon waar het voor is. -/
@[artikel "7:639" 1, artikel "7:639" 2]
inductive Vakantiebetaling where
  | geld (bedrag : Nat)
  /-- "aan de werknemer vakantiebonnen over te dragen ten laste van een fonds". -/
  | bonnen (bedrag : Nat) (tenLasteVanFonds : Bool)
  /-- "betaling aan een fonds ten laste waarvan de werknemer gelijkwaardige rechten verwerft". -/
  | fonds (bedrag : Nat) (gelijkwaardigeRechten : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:639 lid 2: is in bonnen of een fonds voorzien? Alleen een cao of een regeling van een bestuursorgaan kan dat. -/
@[artikel "7:639" 2, artikel "7:641" 1, artikel "7:645"]
def art7_639_lid2_voorzien (bron : Option Afspraakbron) : Bool := bron.any fun b => (art7_645_dwang .loon .wettelijk).beding b true == .geldig

/-- Art. 7:639 lid 2: voor welk bedrag de werkgever aan zijn verplichting voldoet. Bonnen of een storting voor een deel van het loon tellen alleen voor dat deel. -/
@[artikel "7:639" 1, artikel "7:639" 2]
def Vakantiebetaling.voldaan (voorzienIn : Option Afspraakbron) : Vakantiebetaling → Nat
  | .geld n => n
  | .bonnen n f => if art7_639_lid2_voorzien voorzienIn && f then n else 0
  | .fonds n g => if art7_639_lid2_voorzien voorzienIn && g then n else 0

/-- Art. 7:639 lid 2, laatste zin: "Voor de toepassing van dit artikel worden vakantiebonnen als loon beschouwd". Welke vorm van loon de werknemer krijgt; `none`: geen loon, zoals bij een storting in een fonds. -/
@[artikel "7:639" 2, artikel "7:617" 1]
def Vakantiebetaling.loonvorm : Vakantiebetaling → Option Loonvorm
  | .geld _ => some .geld
  | .bonnen .. => some (.papier .bon)
  | .fonds .. => none

/-- Art. 7:639 lid 1: het loon dat de werknemer over zijn vakantie heeft gekregen, met de bonnen erbij. -/
@[artikel "7:639" 1, artikel "7:639" 2]
def art7_639_loonOntvangen (betalingen : List Vakantiebetaling) (voorzienIn : Option Afspraakbron) : Nat := ((betalingen.filter (·.loonvorm.isSome)).map (·.voldaan voorzienIn)).sum

/-- Art. 7:639: hoeveel de werkgever over de vakantie nog schuldig is. De werknemer "behoudt … recht op loon". `basis`: het loon over de vakantietijd. -/
@[artikel "7:639" 1, artikel "7:639" 2]
def art7_639_nogTeBetalen (betalingen : List Vakantiebetaling) (voorzienIn : Option Afspraakbron) (basis : Loonbasis) : Nat := basis.loon - (betalingen.map (·.voldaan voorzienIn)).sum

/-- **Met vakantie gaan kost geen loon.** Bonnen of een storting in een fonds tellen alleen als de cao of een regeling van een bestuursorgaan dat zegt, en een fonds alleen als het gelijkwaardige rechten geeft. Zijn er bonnen voor € 600 van de € 1.000, dan is de werkgever nog € 400 schuldig. -/
theorem art7_639_bonnen : let n (b : List Vakantiebetaling) (v : Option Afspraakbron) := art7_639_nogTeBetalen b v (.naarTijdruimte 100000)
    n [] none = 100000 ∧ n [.geld 100000] none = 0 ∧ n [.bonnen 100000 true] (some .cao) = 0 ∧ n [.bonnen 100000 true] (some .bestuursorgaan) = 0 ∧ n [.bonnen 100000 true] (some .schriftelijk) = 100000 ∧ n [.bonnen 100000 true] none = 100000 ∧ n [.bonnen 100000 false] (some .cao) = 100000 ∧
    n [.fonds 100000 true] (some .cao) = 0 ∧ n [.fonds 100000 false] (some .cao) = 100000 ∧ n [.bonnen 60000 true] (some .cao) = 40000 ∧ n [.bonnen 60000 true, .geld 30000, .fonds 10000 true] (some .cao) = 0 ∧ art7_639_nogTeBetalen [] none (.anders 100000) = 100000 := by decide

/-- **Een vakantiebon is loon, een storting in een fonds niet**, ook al is de werkgever met allebei klaar. Als vorm van loon mag een bon ook volgens art. 7:617 en 7:621: wie hem uitreikt zoals is afgesproken, is bevrijd. Voor het vakantieloon is toch een cao of regeling nodig. -/
theorem art7_639_lid2_bonIsLoon : art7_639_loonOntvangen [.bonnen 60000 true, .geld 30000, .fonds 10000 true] (some .cao) = 90000 ∧ art7_639_loonOntvangen [.bonnen 60000 true] none = 0 ∧
    (Vakantiebetaling.bonnen 60000 true).loonvorm.any (fun v => art7_621_bevrijdendOp v (.inNatura 10 "uitreiken") {} "uitreiken" == some 10) = true ∧ (Vakantiebetaling.fonds 60000 true).loonvorm = none := by decide

/-! ## Vervallen en verjaren (art. 7:640a en 7:642) -/

/-- De laatste dag van een kalenderjaar. -/
def oudejaarsdag (jaar : Nat) : Dag := Datum.nr ⟨jaar, 12, 31⟩

/-- Art. 7:640a, tweede zin, met 7:645: een afspraak over de termijn van zes maanden, voor het minimum (lezing 9). -/
@[artikel "7:640a", artikel "7:645", artikel "3:39"]
def art7_640a_beding (bron : Afspraakbron) (maanden : Nat) : Geldigheid :=
  if 6 < maanden && bron == .mondeling then (Gebrek.vorm none).gevolg .meerzijdig else (art7_645_dwang .verval .wettelijk).beding bron (decide (maanden < 6))

/-- Art. 7:640a: de laatste dag van de aanspraak op het minimum over `jaar`. `nietInStaat`: de werknemer is "tot aan dat tijdstip redelijkerwijs niet in staat … geweest vakantie op te nemen"; dan vervalt zij niet (`none`). -/
@[artikel "7:640a"]
def art7_640a_laatsteDag (jaar : Nat) (nietInStaat : Bool) (afspraak : Option (Afspraakbron × Nat) := none) : Option Dag :=
  if nietInStaat then none else some (termijnEindeMaanden (oudejaarsdag jaar) ((afspraak.filter fun a => art7_640a_beding a.1 a.2 == .geldig).elim 6 (·.2)))

/-- Art. 7:642 met 3:316 tot en met 3:320: de laatste dag van de rechtsvordering tot toekenning van vakantie over `jaar`: vijf jaren na de laatste dag van dat kalenderjaar, met stuiting en verlenging. `none`: er loopt geen termijn. -/
@[artikel "7:642"]
def art7_642_laatsteDag (jaar : Nat) (stuitingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Option Dag := verjaringMet (termijnEinde (oudejaarsdag jaar) 5) 5 (stuitingenVan true stuitingen) verlengingen

/-- **De vier weken van 2026 zijn er nog op 30 juni 2027 en zijn weg op 1 juli.** Wie al die tijd geen vakantie kon opnemen, houdt ze tot de verjaring. Een langere termijn kan op papier; een kortere is vernietigbaar en een mondelinge verlenging nietig, zodat het bij zes maanden blijft. -/
theorem art7_640a_eenJuli : let d (j m g : Nat) := some (Datum.nr ⟨j, m, g⟩)
    art7_640a_laatsteDag 2026 false = d 2027 6 30 ∧ isVerjaard (art7_640a_laatsteDag 2026 false) (Datum.nr ⟨2027, 6, 30⟩) = false ∧ isVerjaard (art7_640a_laatsteDag 2026 false) (Datum.nr ⟨2027, 7, 1⟩) = true ∧ art7_640a_laatsteDag 2026 true = none ∧
    art7_640a_laatsteDag 2026 false (some (.schriftelijk, 18)) = d 2028 6 30 ∧ art7_640a_laatsteDag 2026 false (some (.schriftelijk, 7)) = d 2027 7 31 ∧ art7_640a_laatsteDag 2026 false (some (.schriftelijk, 5)) = d 2027 6 30 ∧ art7_640a_laatsteDag 2026 false (some (.mondeling, 18)) = d 2027 6 30 ∧
    art7_640a_beding .schriftelijk 5 = .vernietigbaar ∧ art7_640a_beding .cao 5 = .vernietigbaar ∧ art7_640a_beding .mondeling 18 = .nietig ∧ art7_640a_beding .mondeling 7 = .nietig ∧ art7_640a_beding .cao 18 = .geldig ∧ art7_640a_beding .mondeling 6 = .geldig := by decide +kernel

/-- **Vijf jaar na oudjaar verjaart de rest.** Vakantie over 2026 kan tot en met 31 december 2031 worden gevorderd. Een brief in 2030 geeft vijf jaar erbij; een mondeling verzoek niet, en een brief na de laatste dag ook niet. -/
theorem art7_642_vijfJaar : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩; let brief (s : Bool) := Stuitingshandeling.aanmaning s none
    art7_642_laatsteDag 2026 = some (d 2031 12 31) ∧ isVerjaard (art7_642_laatsteDag 2026) (d 2031 12 31) = false ∧ isVerjaard (art7_642_laatsteDag 2026) (d 2032 1 1) = true ∧ art7_642_laatsteDag 2026 [(d 2030 3 1, brief true)] = some (d 2035 3 1) ∧
    art7_642_laatsteDag 2026 [(d 2030 3 1, brief false)] = some (d 2031 12 31) ∧ art7_642_laatsteDag 2026 [(d 2032 1 1, brief true)] = some (d 2031 12 31) := by decide +kernel

/-! ## Wat van de aanspraak afgaat (art. 7:636, 7:637, 7:638 lid 6 en 8 en 7:640) -/

/-- Of de werknemer ermee instemt dat verzuim als vakantie telt. -/
@[artikel "7:636" 1, artikel "7:637" 1, artikel "7:638" 8]
inductive Verzuiminstemming where
  | geen
  /-- Vooraf en in het algemeen, bijvoorbeeld in het contract. -/
  | vooraf
  /-- "in een voorkomend geval": voor dit verzuim. -/
  | ditGeval
  deriving DecidableEq, Repr

/-- Wat er met een stuk tijd gebeurt dat misschien van de vakantie afgaat. -/
@[artikel "7:636" 1, artikel "7:636" 2, artikel "7:637" 1, artikel "7:638" 8, artikel "7:640" 1]
inductive Vakantieboekingssoort where
  /-- Vastgestelde vakantie die hij opneemt (art. 7:638). -/
  | opgenomen
  /-- Hij werkt niet om een van de redenen van art. 7:635. -/
  | verzuim (reden : Geenloonreden) (instemming : Verzuiminstemming)
  /-- Hij werkt niet wegens ziekte (art. 7:637). Komt dat door zwangerschap of bevalling, dan is het `.verzuim (.nietInStaat true true)`, want daarvoor geldt art. 7:636 lid 2. -/
  | ziek (instemming : Verzuiminstemming)
  /-- Hij is ziek "tijdens een vastgestelde vakantie" (art. 7:638 lid 8). -/
  | ziekTijdensVakantie (instemming : Verzuiminstemming)
  /-- Hij doet tijdens de arbeidsovereenkomst afstand "tegen schadevergoeding" (art. 7:640); de afspraak staat in `bron`. -/
  | afkoop (bron : Afspraakbron)
  deriving DecidableEq, Repr

/-- Van welk deel van de aanspraak een boeking afgaat. -/
@[artikel "7:636" 1, artikel "7:637" 1, artikel "7:637" 2, artikel "7:640" 2]
inductive Vakantieafschrijving where
  | niets
  | alleenBovenwettelijk
  /-- Alleen wat op die dag al boven het minimum "is verworven" (art. 7:640 lid 2). -/
  | verworvenBovenwettelijk
  /-- Alleen het deel boven het minimum, en samen met andere ziektedagen niet meer dan voor dat jaar was overeengekomen. -/
  | binnenJaargrens
  | alles
  deriving DecidableEq, Repr

/-- Schriftelijke afspraken dat ziektedagen als vakantie gelden: die van art. 7:637 lid 2, en die van 7:638 lid 8 voor ziekte tijdens een vastgestelde vakantie. -/
@[artikel "7:637" 2, artikel "7:638" 8]
structure Ziekteafspraken where
  gewoon : Option Afspraakbron := none
  tijdensVakantie : Option Afspraakbron := none
  deriving DecidableEq, Repr

/-- Art. 7:640: is de afkoop van dit deel van de aanspraak tijdens de arbeidsovereenkomst geldig? -/
@[artikel "7:640" 1, artikel "7:640" 2, artikel "7:645"]
def art7_640_afkoop (d : Vakantiedeel) (bron : Afspraakbron) : Geldigheid := (art7_645_dwang .afkoop d).beding bron true

/-- Art. 7:636, 7:637, 7:638 lid 8 en 7:640: waar gaat deze tijd van af (lezing 6)? Verzuim buiten art. 7:635, zoals onbetaald verlof, regelen deze artikelen niet; met instemming is het gewone vakantie. -/
@[artikel "7:636" 1, artikel "7:636" 2, artikel "7:637" 1, artikel "7:637" 2, artikel "7:638" 8, artikel "7:640" 1, artikel "7:640" 2]
def Vakantieboekingssoort.afschrijving (z : Ziekteafspraken) : Vakantieboekingssoort → Vakantieafschrijving
  | .opgenomen => .alles
  | .verzuim reden i => if reden.vanLid2Of3 then .niets else match reden.regel with
    | some _ => if i == .ditGeval then .alleenBovenwettelijk else .niets
    | none => if i == .ditGeval then .alles else .niets
  | .ziek i => if i == .ditGeval then .alleenBovenwettelijk else if z.gewoon.any fun b => (art7_645_dwang .ziekteMetInstemming .bovenwettelijk).beding b true == .geldig then .binnenJaargrens else .niets
  | .ziekTijdensVakantie i => if i == .ditGeval then .alles else if z.tijdensVakantie.any fun b => (art7_645_dwang .ziekTijdensVakantie .bovenwettelijk).beding b true == .geldig then .binnenJaargrens else .niets
  | .afkoop b => if art7_640_afkoop .bovenwettelijk b == .geldig then .verworvenBovenwettelijk else .niets

/-- **Een snipperdag inleveren voor een vakbondsdag kan alleen als de werknemer er dan mee instemt, en zwangerschapsverlof is nooit vakantie**, ook niet als zij het goedvindt, als er geen uitkering is, of als het verzuim als onvermogen om te werken is geboekt. Een clausule vooraf in het contract werkt niet, zelfs niet voor de extra dagen. -/
theorem art7_636_instemming (z : Ziekteafspraken) (i : Verzuiminstemming) : let a (r : Geenloonreden) (i : Verzuiminstemming) := (Vakantieboekingssoort.verzuim r i).afschrijving z
    a (.bijeenkomst true true true) .ditGeval = .alleenBovenwettelijk ∧ a (.bijeenkomst true true true) .vooraf = .niets ∧ a (.bijeenkomst true true true) .geen = .niets ∧ a (.onderricht true) .ditGeval = .alleenBovenwettelijk ∧ a (.onderricht true) .vooraf = .niets ∧
    (∀ u, a (.zwangerschapOfBevalling u) i = .niets ∧ a (.adoptieOfPleegkind u) i = .niets ∧ a (.nietInStaat u true) i = .niets) ∧ a (.nietInStaat true false) .ditGeval = .alleenBovenwettelijk ∧ a .ander .ditGeval = .alles ∧ a .ander .vooraf = .niets ∧ (art7_645_dwang .verzuimMetInstemming .bovenwettelijk).beding .schriftelijk true = .vernietigbaar := by 
  cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun u => by cases u <;> exact ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Ziek is geen vakantie, tenzij de werknemer er op dat moment mee instemt of het schriftelijk is afgesproken.** Elke afspraak dekt alleen haar eigen geval: ziek in plaats van werk, of ziek tijdens de vakantie. Een cao telt niet als schriftelijke overeenkomst. Alleen bij ziekte tijdens een vastgestelde vakantie kan instemming ook
het minimum kosten, want de zin "ten minste recht houdt op het … minimum" van art. 7:637 lid 1 staat niet in art. 7:638 lid 8. -/
theorem art7_637_art7_638_ziek : let z (g v : Option Afspraakbron) (s : Vakantieboekingssoort) := s.afschrijving ⟨g, v⟩
    z none none (.ziek .geen) = .niets ∧ z none none (.ziek .vooraf) = .niets ∧ z none none (.ziek .ditGeval) = .alleenBovenwettelijk ∧ z (some .schriftelijk) none (.ziek .geen) = .binnenJaargrens ∧ z (some .cao) none (.ziek .geen) = .niets ∧ z (some .mondeling) none (.ziek .geen) = .niets ∧
    z none (some .schriftelijk) (.ziek .geen) = .niets ∧ z none none (.ziekTijdensVakantie .geen) = .niets ∧ z none none (.ziekTijdensVakantie .vooraf) = .niets ∧ z none none (.ziekTijdensVakantie .ditGeval) = .alles ∧ z none (some .schriftelijk) (.ziekTijdensVakantie .geen) = .binnenJaargrens ∧
    z none (some .mondeling) (.ziekTijdensVakantie .geen) = .niets ∧ z (some .schriftelijk) none (.ziekTijdensVakantie .geen) = .niets := by decide

/-- **De vier weken zijn tijdens het dienstverband niet te koop; extra dagen wel, maar alleen schriftelijk.** -/
theorem art7_640_afkoop_deel (b : Afspraakbron) : art7_640_afkoop .wettelijk b = .vernietigbaar ∧ (art7_640_afkoop .bovenwettelijk b = .geldig ↔ b = .schriftelijk) ∧ (Vakantieboekingssoort.afkoop .schriftelijk).afschrijving {} = .verworvenBovenwettelijk ∧ (Vakantieboekingssoort.afkoop .mondeling).afschrijving {} = .niets := by
  cases b <;> decide

/-- Een hoeveelheid tijd die op dag `op` van de vakantie afgaat, of waarvan dat de vraag is. -/
@[artikel "7:638" 6, artikel "7:638" 8]
structure Vakantieboeking where
  op : Dag
  /-- In minuten: hele dagen, "gedeelten van dagen" of uren. -/
  tijd : Nat
  soort : Vakantieboekingssoort := .opgenomen
  /-- De dag waarop deze vakantie is vastgesteld, als dat eerder was. -/
  vastgesteldOp : Option Dag := none
  /-- Delen van `tijd` waarin iets anders gold, samen hooguit `tijd`. Werd hij tijdens de vakantie twee dagen ziek, dan zijn dat 960 minuten `.ziekTijdensVakantie`: die vervangen twee opgenomen dagen en komen er niet bij. Kon zij die dagen door zwangerschap of bevalling niet werken, dan is het `.verzuim (.nietInStaat true true)` (lezing 16).
  Een losse boeking `.ziekTijdensVakantie` is alleen juist als die dagen niet ook als opgenomen zijn geboekt. -/
  daarvan : List (Nat × Vakantieboekingssoort) := []
  deriving DecidableEq, Repr

/-- De boeking in delen: wat echt zo is verlopen, en wat anders liep. -/
@[artikel "7:638" 8]
def Vakantieboeking.delen (b : Vakantieboeking) : List Vakantieboeking :=
  { b with tijd := b.tijd - (b.daarvan.map (·.1)).sum, daarvan := [] } :: b.daarvan.map fun d => { b with tijd := d.1, soort := d.2, daarvan := [] }

/-! ## Het saldo -/

/-- Het jaar en het deel van een aanspraak. -/
abbrev Potsleutel := Nat × Vakantiedeel

/-- De aanspraak over één jaar, met wat er nog van over is. -/
@[artikel "7:640a", artikel "7:642"]
structure Vakantiepot where
  sleutel : Potsleutel
  rest : Rat
  deriving DecidableEq, Repr

/-- Gaat een aanspraak met haar laatste dag voor of gelijk met een andere? Wat het eerst vervalt of verjaart, gaat het eerst op (lezing 4); `none`: er loopt geen termijn. -/
def gaatEerderOp (p q : Potsleutel × Option Dag) : Bool := match p.2, q.2 with
  | some a, some b => decide (a < b) || (a == b && (p.1.2 == .wettelijk || q.1.2 == .bovenwettelijk))
  | some _, none => true
  | none, some _ => false
  | none, none => p.1.2 == .wettelijk || q.1.2 == .bovenwettelijk

/-- Zet een aanspraak op haar plaats in de volgorde. -/
def voegPotIn (p : Potsleutel × Option Dag) : List (Potsleutel × Option Dag) → List (Potsleutel × Option Dag)
  | [] => [p]
  | q :: qs => if gaatEerderOp p q then p :: q :: qs else q :: voegPotIn p qs

/-- **Eerst wat het eerst vervalt, en bij gelijke datum het minimum**, in welke volgorde de aanspraken ook komen. Een aanspraak zonder laatste dag komt achteraan. -/
theorem voegPotIn_volgorde : let p (d : Vakantiedeel) (l : Option Dag) : Potsleutel × Option Dag := ((2026, d), l); let goed := [p .bovenwettelijk (some 5), p .wettelijk (some 10), p .bovenwettelijk (some 10), p .wettelijk none, p .bovenwettelijk none]
    goed.foldr voegPotIn [] = goed ∧ goed.reverse.foldr voegPotIn [] = goed := by decide +kernel

/-- Neem `tijd` uit de potten in de genoemde volgorde. Het tweede getal is wat er niet af kon. -/
def neemVakantie : List Potsleutel → Rat → List Vakantiepot → List Vakantiepot × Rat
  | [], tijd, potten => (potten, tijd)
  | k :: ks, tijd, potten =>
    let n := min tijd ((potten.filter (·.sleutel == k)).map (·.rest)).sum
    neemVakantie ks (tijd - n) (potten.map fun p => if p.sleutel == k then { p with rest := p.rest - n } else p)

/-- Alles wat de vakantie van een werknemer bij één werkgever bepaalt. -/
@[artikel "7:634" 1, artikel "7:638" 1, artikel "7:640a", artikel "7:642"]
structure Vakantierecht where
  opbouw : Vakantieopbouw
  /-- Op volgorde van dag. -/
  boekingen : List Vakantieboeking := []
  ziekteafspraken : Ziekteafspraken := {}
  /-- De jaren waarvan het minimum niet vervalt, omdat de werknemer "redelijkerwijs niet in staat is geweest vakantie op te nemen". -/
  nietInStaat : List Nat := []
  /-- Een afspraak over de termijn van art. 7:640a. -/
  vervaltermijn : Option (Afspraakbron × Nat) := none
  /-- Stuitingen van de verjaring, met het jaar van de aanspraak. -/
  stuitingen : List (Nat × Dag × Stuitingshandeling) := []
  /-- Gronden die de verjaring verlengen (art. 3:320 en 3:321), bijvoorbeeld een huwelijk tussen werkgever en werknemer. -/
  verlengingen : List Verlenging := []
  deriving Repr

/-- Art. 7:640a en 7:642: de laatste dag van de aanspraak, zoals het er op dag `gezien` voor staat: een latere stuiting telt dan nog niet, en of iemand tot het einde van de vervaltermijn geen vakantie kon opnemen, blijkt pas daarna. "Onverminderd artikel 640a": voor het minimum telt wat het eerst komt, en stuiten verlengt alleen de verjaring. -/
@[artikel "7:640a", artikel "7:642"]
def Vakantierecht.laatsteDag (v : Vakantierecht) (k : Potsleutel) (gezien : Dag) : Option Dag :=
  let verjaring := art7_642_laatsteDag k.1 ((v.stuitingen.filter fun s => s.1 == k.1 && decide (s.2.1 ≤ gezien)).map (·.2)) v.verlengingen
  match k.2 with
  | .wettelijk =>
    let verval := art7_640a_laatsteDag k.1 false v.vervaltermijn
    eerste (if verval.any (· < gezien) then art7_640a_laatsteDag k.1 (v.nietInStaat.contains k.1) v.vervaltermijn else verval) verjaring
  | .bovenwettelijk => verjaring

/-- Bestaat de aanspraak op dag `op` nog? -/
@[artikel "7:640a", artikel "7:642"]
def Vakantierecht.bestaat (v : Vakantierecht) (k : Potsleutel) (op : Dag) : Bool := !isVerjaard (v.laatsteDag k op) op

/-- De aanspraken van het begin van de overeenkomst tot en met het jaar van dag `op`. -/
@[artikel "7:634" 1]
def Vakantierecht.sleutels (v : Vakantierecht) (op : Dag) : List Potsleutel :=
  let begin_ := Kalender.jaarVan v.opbouw.dienst.van
  (List.range (Kalender.jaarVan op + 1 - begin_)).flatMap fun i => [(begin_ + i, .wettelijk), (begin_ + i, .bovenwettelijk)]

/-- Waar een boeking op dag `op` uit put, in volgorde: aanspraken tot en met haar eigen jaar, die dan nog bestaan. -/
@[artikel "7:640a", artikel "7:642"]
def Vakantierecht.volgorde (v : Vakantierecht) (op : Dag) (mag : Potsleutel → Bool) : List Potsleutel :=
  (((v.sleutels op).map fun k => (k, v.laatsteDag k op)).foldr voegPotIn []).map (·.1) |>.filter fun k => mag k && decide (k.1 ≤ Kalender.jaarVan op) && v.bestaat k op

/-- De stand na een aantal boekingen. -/
structure Vakantiestand where
  potten : List Vakantiepot
  /-- Per jaar: de ziektedagen die volgens een schriftelijke afspraak als vakantie golden. -/
  ziekteVolgensAfspraak : List (Nat × Rat) := []
  tekort : Rat := 0
  deriving DecidableEq, Repr

/-- Art. 7:637 lid 2 en 3 en 7:638 lid 8: hoeveel van `tijd` nog als vakantie kan gelden, als in dat jaar `al` ziektedagen volgens een van beide afspraken als vakantie golden. Samen "niet meer dan het aantal vakantiedagen dat voor dat jaar boven het … minimum is overeengekomen". -/
@[artikel "7:637" 2, artikel "7:637" 3, artikel "7:638" 8]
def art7_637_lid3_ruimte (overeengekomen al tijd : Rat) : Rat := min tijd (max 0 (overeengekomen - al))

/-- Verwerk `tijd` van één boeking. Alleen vakantie die te veel is opgenomen, blijft als tekort staan. -/
@[artikel "7:636" 1, artikel "7:637" 1, artikel "7:637" 2, artikel "7:637" 3, artikel "7:638" 8, artikel "7:640" 2]
def Vakantierecht.boek (v : Vakantierecht) (s : Vakantiestand) (b : Vakantieboeking) (tijd : Rat) : Vakantiestand :=
  let boven := v.volgorde b.op (·.2 == .bovenwettelijk)
  match b.soort.afschrijving v.ziekteafspraken with
  | .niets => s
  | .alles =>
    let r := neemVakantie (v.volgorde b.op fun _ => true) tijd s.potten
    { s with potten := r.1, tekort := if b.soort == .opgenomen then s.tekort + r.2 else s.tekort }
  | .alleenBovenwettelijk | .verworvenBovenwettelijk => { s with potten := (neemVakantie boven tijd s.potten).1 }
  | .binnenJaargrens =>
    let jaar := Kalender.jaarVan b.op
    let ruimte := art7_637_lid3_ruimte (v.opbouw.overeengekomenBoven jaar) ((s.ziekteVolgensAfspraak.filter (·.1 == jaar)).map (·.2)).sum tijd
    let r := neemVakantie boven ruimte s.potten
    { s with potten := r.1, ziekteVolgensAfspraak := (jaar, ruimte - r.2) :: s.ziekteVolgensAfspraak }

/-- Het jaar `jaar` verwerken: eerst gaat een tekort uit eerdere jaren van de nieuwe opbouw af (lezing 5), daarna komen de boekingen van dat jaar, elk met haar hoeveelheid. -/
@[artikel "7:638" 6]
def Vakantierecht.verwerkJaar (v : Vakantierecht) (boekingen : List (Vakantieboeking × Rat)) (peil : Dag) (s : Vakantiestand) (jaar : Nat) : Vakantiestand :=
  let r := neemVakantie (v.volgorde (Kalender.beginJaar jaar) (·.1 == jaar)) s.tekort s.potten
  (boekingen.filter fun b => decide (b.1.op ≤ peil) && Kalender.jaarVan b.1.op == jaar).foldl (fun s b => v.boek s b.1 b.2) { s with potten := r.1, tekort := r.2 }

/-- Art. 7:641 lid 1: na het einde van de arbeidsovereenkomst blijft het saldo dat van de laatste dag (lezing 11). -/
@[artikel "7:641" 1]
def Vakantierecht.peildag (v : Vakantierecht) (op : Dag) : Dag := min op (v.opbouw.dienst.totEnMet.getD op)

/-- De stand op dag `op` na deze boekingen, elk met haar hoeveelheid. -/
@[artikel "7:638" 6]
def Vakantierecht.standNa (v : Vakantierecht) (boekingen : List (Vakantieboeking × Rat)) (op : Dag) : Vakantiestand :=
  let peil := v.peildag op
  let begin_ := Kalender.jaarVan v.opbouw.dienst.van
  ((List.range (Kalender.jaarVan peil + 1 - begin_)).map (begin_ + ·)).foldl (v.verwerkJaar boekingen peil) { potten := (v.sleutels peil).map fun k => ⟨k, v.opbouw.verworven k.2 k.1 peil⟩ }

/-- De vakantie van deze soort die in de stand nog over is en op dag `op` nog bestaat. -/
@[artikel "7:640a", artikel "7:642"]
def Vakantierecht.over (v : Vakantierecht) (s : Vakantiestand) (d : Vakantiedeel) (op : Dag) : Rat := ((s.potten.filter fun p => p.sleutel.2 == d && v.bestaat p.sleutel (v.peildag op)).map (·.rest)).sum

/-- Hoeveel tijd een boeking beslaat, na de boekingen `eerder`. Bij afkoop staat dat op de dag zelf vast: hooguit wat dan boven het minimum "is verworven" en nog over is (art. 7:640 lid 2). -/
@[artikel "7:640" 2]
def Vakantierecht.hoeveelheid (v : Vakantierecht) (eerder : List (Vakantieboeking × Rat)) (b : Vakantieboeking) : Rat :=
  if b.soort.afschrijving v.ziekteafspraken == .verworvenBovenwettelijk then min b.tijd (v.over (v.standNa eerder b.op) .bovenwettelijk b.op) else b.tijd

/-- Alle delen van de boekingen met hun hoeveelheid. Er komt geen peildag aan te pas. -/
@[artikel "7:638" 8, artikel "7:640" 2]
def Vakantierecht.vasteBoekingen (v : Vakantierecht) : List (Vakantieboeking × Rat) := (v.boekingen.flatMap (·.delen)).foldl (fun l b => l ++ [(b, v.hoeveelheid l b)]) []

/-- De stand op dag `op`. -/
@[artikel "7:638" 6]
def Vakantierecht.stand (v : Vakantierecht) (op : Dag) : Vakantiestand := v.standNa v.vasteBoekingen op

/-- Hoeveel vakantie er nog is, in minuten. -/
@[artikel "7:638" 6, artikel "7:641" 1]
structure Vakantiesaldo where
  wettelijk : Rat
  bovenwettelijk : Rat
  /-- Wat hij meer opnam dan hij had. -/
  tekort : Rat := 0
  deriving DecidableEq, Repr

/-- **Hoeveel vakantie heeft deze werknemer op dag `op` nog?** Opgebouwd tot en met die dag, min wat ervan af mag, min wat is vervallen of verjaard. Na het einde van de arbeidsovereenkomst: wat er op de laatste dag was. -/
@[artikel "7:634" 1, artikel "7:638" 6, artikel "7:640a", artikel "7:641" 1, artikel "7:642"]
def Vakantierecht.saldo (v : Vakantierecht) (op : Dag) : Vakantiesaldo :=
  let s := v.stand op
  ⟨v.over s .wettelijk op, v.over s .bovenwettelijk op, s.tekort⟩

/-- Potten waar niet uit wordt geput, blijven gelijk. -/
theorem neemVakantie_buiten (q : Potsleutel → Bool) (ks : List Potsleutel) (h : ∀ k ∈ ks, q k = false) (tijd : Rat) (ps : List Vakantiepot) : (neemVakantie ks tijd ps).1.filter (q ·.sleutel) = ps.filter (q ·.sleutel) := by
  induction ks generalizing tijd ps with
  | nil => rfl
  | cons k ks ih =>
    rw [neemVakantie, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    generalize min tijd _ = n
    have hk := h k List.mem_cons_self
    induction ps with
    | nil => rfl
    | cons p ps ihp =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, ihp]
      cases e : p.sleutel == k with
      | false => simp
      | true => have : q p.sleutel = false := by rw [eq_of_beq e]; exact hk
                simp [this]

theorem Vakantierecht.volgorde_mag (v : Vakantierecht) (op : Dag) (mag : Potsleutel → Bool) (k : Potsleutel) (h : k ∈ v.volgorde op mag) : mag k = true ∧ k.1 ≤ Kalender.jaarVan op := by
  simp only [volgorde, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

/-- **Een boeking raakt nooit de vakantie van een later jaar**, wat er ook wordt geboekt. Wat te veel is opgenomen, blijft als tekort staan. -/
theorem Vakantierecht.boek_latereJaren (v : Vakantierecht) (s : Vakantiestand) (b : Vakantieboeking) (tijd : Rat) : (v.boek s b tijd).potten.filter (fun p => decide (Kalender.jaarVan b.op < p.sleutel.1)) = s.potten.filter fun p => decide (Kalender.jaarVan b.op < p.sleutel.1) := by
  have h (mag : Potsleutel → Bool) (tijd : Rat) := neemVakantie_buiten (fun k => decide (Kalender.jaarVan b.op < k.1)) (v.volgorde b.op mag) (fun k hk => by simpa using (v.volgorde_mag b.op mag k hk).2) tijd s.potten
  unfold boek
  simp only
  split
  · rfl
  all_goals exact h _ _

/-- **Alleen opgenomen vakantie kan een tekort geven.** Verzuim, ziekte en afkoop komen nooit ten laste van latere opbouw. -/
theorem Vakantierecht.boek_tekort (v : Vakantierecht) (s : Vakantiestand) (b : Vakantieboeking) (tijd : Rat) (h : b.soort ≠ .opgenomen) : (v.boek s b tijd).tekort = s.tekort := by
  unfold boek
  simp only
  split <;> simp [h]

/-- **Wat er ook voor verzuim, ziekte of afkoop wordt geboekt, het minimum blijft onaangetast**, tenzij de tijd echt vakantie is: opgenomen, of in dit geval door de werknemer als vakantie aanvaard bij ziekte tijdens zijn vakantie of bij gewoon onbetaald verlof. -/
theorem Vakantierecht.boek_minimum (v : Vakantierecht) (s : Vakantiestand) (b : Vakantieboeking) (tijd : Rat) (h : b.soort.afschrijving v.ziekteafspraken ≠ .alles) : (v.boek s b tijd).potten.filter (·.sleutel.2 == .wettelijk) = s.potten.filter (·.sleutel.2 == .wettelijk) := by
  have h' (tijd : Rat) := neemVakantie_buiten (·.2 == .wettelijk) (v.volgorde b.op (·.2 == .bovenwettelijk)) (fun k hk => by have := (v.volgorde_mag b.op _ k hk).1; simp_all) tijd s.potten
  unfold boek
  simp only
  split
  · rfl
  · contradiction
  all_goals exact h' _

/-- **Wat is geboekt, staat vast: latere boekingen veranderen de hoeveelheden niet.** Zo blijft ook een afkoop wat hij op zijn eigen dag was. -/
theorem Vakantierecht.vasteBoekingen_later (v : Vakantierecht) (later : List Vakantieboeking) : ∃ rest, { v with boekingen := v.boekingen ++ later }.vasteBoekingen = v.vasteBoekingen ++ rest := by
  have h (bs : List Vakantieboeking) (l : List (Vakantieboeking × Rat)) : ∃ rest, bs.foldl (fun l b => l ++ [(b, v.hoeveelheid l b)]) l = l ++ rest := by
    induction bs generalizing l with
    | nil => exact ⟨[], by simp⟩
    | cons b bs ih =>
      obtain ⟨r, hr⟩ := ih (l ++ [(b, v.hoeveelheid l b)])
      exact ⟨(b, v.hoeveelheid l b) :: r, by rw [List.foldl_cons, hr]; simp⟩
  obtain ⟨r, hr⟩ := h (later.flatMap (·.delen)) v.vasteBoekingen
  refine ⟨r, ?_⟩
  rw [← hr]
  unfold vasteBoekingen
  rw [List.flatMap_append, List.foldl_append]
  rfl

/-- Een voltijder met vier weken en vijf extra dagen per jaar, in dienst vanaf 1 januari 2026. Een werkdag is 480 minuten. -/
def voorbeeldvakantie (b : List Vakantieboeking) : Vakantierecht := { opbouw := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2035, 12, 31⟩, boekingen := b }

/-- **Twee jaar volgen.** Op oudjaar 2026 zijn er 160 en 40 uur. Na tien opgenomen dagen (80 uur) in augustus blijven er 80 wettelijke uren over, want die vervallen het eerst. Op 30 juni 2027 zijn zij er nog, naast de opbouw van 181 dagen in 2027; op 1 juli zijn zij weg en zijn alleen de wettelijke uren van 2027 over. De extra dagen
van 2026 blijven tot en met 31 december 2031. -/
theorem vakantiesaldo_verloop : let v := voorbeeldvakantie [{ op := Datum.nr ⟨2026, 8, 3⟩, tijd := 4800 }]; let s (r : Vakantierecht) (j m d : Nat) := r.saldo (Datum.nr ⟨j, m, d⟩)
    s (voorbeeldvakantie []) 2026 12 31 = ⟨9600, 2400, 0⟩ ∧ s v 2026 8 2 = ⟨214 * 9600 / 365, 214 * 2400 / 365, 0⟩ ∧ s v 2026 12 31 = ⟨4800, 2400, 0⟩ ∧ s v 2027 6 30 = ⟨4800 + 181 * 9600 / 365, 2400 + 181 * 2400 / 365, 0⟩ ∧ s v 2027 7 1 = ⟨182 * 9600 / 365, 2400 + 182 * 2400 / 365, 0⟩ ∧
    (s v 2031 12 31).bovenwettelijk = 6 * 2400 ∧ (s v 2032 1 1).bovenwettelijk = 5 * 2400 + 2400 / 366 := by decide +kernel

/-- **Wat het eerst vervalt, gaat het eerst op.** Wie in maart 2027 vakantie neemt, gebruikt eerst de wettelijke uren van 2026 en houdt zijn extra dagen. Neemt hij in augustus op, dan zijn die wettelijke uren al vervallen. Neemt hij meer op dan hij heeft, dan is er een tekort. -/
theorem vakantiesaldo_volgorde : let s (b : List Vakantieboeking) (j m d : Nat) := (voorbeeldvakantie b).saldo (Datum.nr ⟨j, m, d⟩)
    s [{ op := Datum.nr ⟨2027, 3, 1⟩, tijd := 9600 }] 2027 12 31 = ⟨9600, 4800, 0⟩ ∧ s [{ op := Datum.nr ⟨2027, 8, 2⟩, tijd := 9600 }] 2027 12 31 = ⟨0, 4800, 0⟩ ∧ s [{ op := Datum.nr ⟨2026, 8, 3⟩, tijd := 12001 }] 2026 12 31 = ⟨0, 0, 1⟩ ∧
    s [{ op := Datum.nr ⟨2026, 12, 31⟩, tijd := 480 }] 2026 12 30 = ⟨364 * 9600 / 365, 364 * 2400 / 365, 0⟩ ∧ s [{ op := Datum.nr ⟨2026, 12, 31⟩, tijd := 480 }] 2026 12 31 = ⟨9120, 2400, 0⟩ := by decide +kernel

/-- **Wie langdurig ziek was en geen vakantie kon nemen, houdt de vier weken tot de verjaring**, en ook een schriftelijk verlengde termijn helpt. Een brief of een verlengingsgrond rekt de verjaring van de extra dagen, maar houdt de wettelijke dagen niet tegen: die vervallen toch op 1 juli. Deze werknemer bouwt alleen in 2026 op en blijft in dienst. -/
theorem vakantiesaldo_verval : let o := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩; let v : Vakantierecht := { opbouw := { o with dienst := { van := Datum.nr ⟨2026, 1, 1⟩ } } }; let s (r : Vakantierecht) (j m d : Nat) := r.saldo (Datum.nr ⟨j, m, d⟩)
    let brief (j : Nat) (d : Datum) : Vakantierecht := { v with stuitingen := [(j, d.nr, .aanmaning true none)] }; let verborgen := { v with verlengingen := [{ grond := .verborgenSchuld, van := Datum.nr ⟨2031, 1, 1⟩, tot := some (Datum.nr ⟨2031, 12, 1⟩) }] }
    s v 2027 6 30 = ⟨9600, 2400, 0⟩ ∧ s v 2027 7 1 = ⟨0, 2400, 0⟩ ∧ s { v with nietInStaat := [2026] } 2031 12 31 = ⟨9600, 2400, 0⟩ ∧ s { v with nietInStaat := [2026] } 2032 1 1 = ⟨0, 0, 0⟩ ∧ s { v with nietInStaat := [2025] } 2027 7 1 = ⟨0, 2400, 0⟩ ∧
    s { v with vervaltermijn := some (.schriftelijk, 12) } 2027 12 31 = ⟨9600, 2400, 0⟩ ∧ s { v with vervaltermijn := some (.schriftelijk, 12) } 2028 1 1 = ⟨0, 2400, 0⟩ ∧ s (brief 2026 ⟨2027, 6, 1⟩) 2027 7 1 = ⟨0, 2400, 0⟩ ∧
    s (brief 2026 ⟨2031, 6, 1⟩) 2036 6 1 = ⟨0, 2400, 0⟩ ∧ s (brief 2026 ⟨2031, 6, 1⟩) 2036 6 2 = ⟨0, 0, 0⟩ ∧ s (brief 2025 ⟨2031, 6, 1⟩) 2036 6 1 = ⟨0, 0, 0⟩ ∧ s verborgen 2032 6 1 = ⟨0, 2400, 0⟩ ∧ s verborgen 2032 6 2 = ⟨0, 0, 0⟩ := by decide +kernel

/-- **Welke dag de laatste is, hangt af van wat er dan al is gebeurd.** Een brief telt vanaf de dag van de brief. Of iemand tot en met 30 juni geen vakantie kon opnemen, staat pas op 1 juli vast. -/
theorem laatsteDag_gezien : let v : Vakantierecht := { voorbeeldvakantie [] with nietInStaat := [2026], stuitingen := [(2026, Datum.nr ⟨2031, 6, 2⟩, .aanmaning true none)] }; let l (d : Vakantiedeel) (j m g : Nat) := v.laatsteDag (2026, d) (Datum.nr ⟨j, m, g⟩); let dag (j m g : Nat) := some (Datum.nr ⟨j, m, g⟩)
    l .bovenwettelijk 2031 6 1 = dag 2031 12 31 ∧ l .bovenwettelijk 2031 6 2 = dag 2036 6 2 ∧ l .wettelijk 2027 6 30 = dag 2027 6 30 ∧ l .wettelijk 2027 7 1 = dag 2031 12 31 := by decide +kernel

/-- **Te veel opnemen gaat eerst van het lopende jaar af en pas daarna van het volgende.** Wie op 3 augustus 2026 168 uur opneemt, heeft op die dag een tekort, op oudjaar 32 extra uren over en in 2027 zijn volle wettelijke vakantie. Nam hij 201 uur op, dan gaat één uur van 2027 af. -/
theorem vakantiesaldo_vooruit : let s (n : Nat) (j m d : Nat) := (voorbeeldvakantie [{ op := Datum.nr ⟨2026, 8, 3⟩, tijd := n }]).saldo (Datum.nr ⟨j, m, d⟩)
    s 10080 2026 8 3 = ⟨0, 0, 10080 - 215 * 12000 / 365⟩ ∧ s 10080 2026 12 31 = ⟨0, 1920, 0⟩ ∧ s 10080 2027 12 31 = ⟨9600, 4320, 0⟩ ∧ s 12060 2026 12 31 = ⟨0, 0, 60⟩ ∧ s 12060 2027 12 31 = ⟨9540, 2400, 0⟩ ∧ s 12060 2028 12 31 = ⟨9600, 4800, 0⟩ := by decide +kernel

/-- **Ziekte, verzuim en afkoop komen nooit ten laste van een later jaar.** Is alles van 2026 op, dan kosten ziektedagen volgens afspraak of vrijwillig ingeleverde vakbondsdagen in december niets van 2027. Afkopen kan alleen wat al is opgebouwd: van de 40 extra uren op 2 november 2026 zijn dat er 306/365. Nam hij meer op dan dat, dan valt er die dag niets af te kopen. -/
theorem vakantiesaldo_nooitVooruit : let eind := Datum.nr ⟨2027, 12, 31⟩; let op (m d n : Nat) (s : Vakantieboekingssoort) : Vakantieboeking := { op := Datum.nr ⟨2026, m, d⟩, tijd := n, soort := s }
    let v (b : List Vakantieboeking) : Vakantierecht := { voorbeeldvakantie b with ziekteafspraken := ⟨some .schriftelijk, none⟩ }
    (v [op 8 3 12000 .opgenomen, op 12 7 2400 (.ziek .geen)]).saldo eind = ⟨9600, 2400, 0⟩ ∧ (v [op 8 3 12000 .opgenomen, op 12 7 480 (.verzuim (.bijeenkomst true true true) .ditGeval)]).saldo eind = ⟨9600, 2400, 0⟩ ∧ (v [op 8 3 12000 .opgenomen, op 12 7 480 (.verzuim .ander .ditGeval)]).saldo eind = ⟨9600, 2400, 0⟩ ∧
    (v [op 11 2 2400 (.afkoop .schriftelijk), op 12 7 2400 (.ziek .geen)]).saldo eind = ⟨9600, 2400, 0⟩ ∧ (v [op 11 2 2400 (.afkoop .schriftelijk)]).saldo eind = ⟨9600, 4800 - 306 * 2400 / 365, 0⟩ ∧ (v [op 11 2 480 (.afkoop .schriftelijk)]).saldo eind = ⟨9600, 4320, 0⟩ ∧
    (v [op 8 3 11700 .opgenomen, op 11 2 480 (.afkoop .schriftelijk)]).saldo eind = ⟨9600, 2700, 0⟩ := by decide +kernel

/-- **Wat is afgekocht, staat op de dag zelf vast, en het saldo is daarna op elk van de zes peildagen hier precies dat bedrag lager.** Nam hij in augustus 175 uur op, dan is er op 2 november 2026 niets meer boven het minimum en verkoopt hij niets, ook niet achteraf gezien. Na 10.000 opgenomen minuten is er nog 22000/365 (ruim een uur) te verkopen, en niet meer als de
rest van het jaar is opgebouwd. Een tweede verkoop op dezelfde dag levert niets op. -/
theorem art7_640_lid2_verkochtVast : let op (m d n : Nat) (s : Vakantieboekingssoort) : Vakantieboeking := { op := Datum.nr ⟨2026, m, d⟩, tijd := n, soort := s }; let verkoop := op 11 2 480 (.afkoop .schriftelijk)
    let boven (b : List Vakantieboeking) (j m d : Nat) := ((voorbeeldvakantie b).saldo (Datum.nr ⟨j, m, d⟩)).bovenwettelijk; let verkocht (b : List Vakantieboeking) := (voorbeeldvakantie b).vasteBoekingen.map (·.2)
    let dagen := [(2026, 11, 2), (2026, 11, 3), (2026, 12, 1), (2026, 12, 31), (2027, 7, 1), (2031, 12, 31)]
    verkocht [op 8 3 10500 .opgenomen, verkoop] = [10500, 0] ∧ boven [op 8 3 10500 .opgenomen, verkoop] 2026 12 31 = 1500 ∧ verkocht [op 8 3 10000 .opgenomen, verkoop] = [10000, 22000 / 365] ∧ verkocht [op 8 3 10000 .opgenomen, verkoop, verkoop] = [10000, 22000 / 365, 0] ∧
    dagen.all (fun (j, m, d) => boven [op 8 3 10000 .opgenomen, verkoop] j m d + 22000 / 365 == boven [op 8 3 10000 .opgenomen] j m d) = true := by decide +kernel

/-- **Ziek in de vakantie: die dagen komen terug, en gaan er niet dubbel af.** Van tien opgenomen dagen was hij er twee ziek. Zonder afspraak kost dat acht dagen van het minimum. Met een schriftelijke afspraak gaan de twee ziektedagen van de extra dagen af, en stemt hij ermee in, dan blijven het tien gewone vakantiedagen. Kon zij die
dagen door zwangerschap niet werken, dan zijn zij nooit vakantie, ook niet met instemming en een afspraak. -/
theorem art7_638_lid8_vervangt : let s (z : Ziekteafspraken) (soort : Vakantieboekingssoort) := { voorbeeldvakantie [{ op := Datum.nr ⟨2026, 8, 3⟩, tijd := 4800, daarvan := [(960, soort)] }] with ziekteafspraken := z }.saldo (Datum.nr ⟨2026, 12, 31⟩); let p : Ziekteafspraken := ⟨some .schriftelijk, some .schriftelijk⟩
    s {} (.ziekTijdensVakantie .geen) = ⟨5760, 2400, 0⟩ ∧ s p (.ziekTijdensVakantie .geen) = ⟨5760, 1440, 0⟩ ∧ s {} (.ziekTijdensVakantie .ditGeval) = ⟨4800, 2400, 0⟩ ∧ s p (.verzuim (.nietInStaat true true) .ditGeval) = ⟨5760, 2400, 0⟩ := by decide +kernel

/-- **Een latere brief verandert niet waar vroegere vakantie van af ging.** Vrijwillig ingeleverde uren in maart 2031 kwamen van 2026, want die verjaarden het eerst. Stuit de werknemer in november de verjaring over 2026, dan is daar niets meer van over; de extra uren van 2027 waren er nog, tot en met 2032. -/
theorem vakantiesaldo_latereStuiting : let o := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2027, 12, 31⟩
    let v : Vakantierecht := { opbouw := { o with dienst := { van := o.dienst.van } }, boekingen := [{ op := Datum.nr ⟨2031, 3, 3⟩, tijd := 2400, soort := .verzuim .politiekVerlof .ditGeval }], stuitingen := [(2026, Datum.nr ⟨2031, 11, 3⟩, .aanmaning true none)] }
    (v.saldo (Datum.nr ⟨2032, 12, 31⟩)).bovenwettelijk = 2400 ∧ (v.saldo (Datum.nr ⟨2033, 1, 1⟩)).bovenwettelijk = 0 ∧ ({ v with boekingen := [] }.saldo (Datum.nr ⟨2033, 1, 1⟩)).bovenwettelijk = 2400 := by decide +kernel

/-- **Ziektedagen kunnen samen nooit meer kosten dan de extra dagen van dat jaar.** Met beide afspraken, drie ziektedagen in plaats van werk en vier tijdens de vakantie, gaan er vijf dagen af en geen zeven. In een ander jaar is er weer een eigen grens. Zonder afspraak kost ziek zijn niets, en een geldige afkoop van twee dagen ook het minimum niet. -/
theorem art7_637_lid3_samen : let e : Vakantieboeking := { op := Datum.nr ⟨2026, 3, 2⟩, tijd := 3 * 480, soort := .ziek .geen }; let t : Vakantieboeking := { op := Datum.nr ⟨2026, 8, 3⟩, tijd := 4 * 480, soort := .ziekTijdensVakantie .geen }
    let s (b : List Vakantieboeking) (z : Ziekteafspraken) := { voorbeeldvakantie b with ziekteafspraken := z }.stand (Datum.nr ⟨2027, 12, 31⟩); let boven (b : List Vakantieboeking) (z : Ziekteafspraken) := ((s b z).potten.filter (·.sleutel.2 == .bovenwettelijk)).map (·.rest)
    let p : Option Afspraakbron := some .schriftelijk
    boven [e, t] ⟨p, p⟩ = [0, 2400] ∧ (s [e, t] ⟨p, p⟩).ziekteVolgensAfspraak = [(2026, 2 * 480), (2026, 3 * 480)] ∧ boven [e, t] ⟨p, none⟩ = [2 * 480, 2400] ∧ boven [e, t] ⟨none, p⟩ = [480, 2400] ∧ boven [e, t] {} = [2400, 2400] ∧
    boven [e, t, { e with op := Datum.nr ⟨2027, 3, 1⟩ }] ⟨p, p⟩ = [0, 2 * 480] ∧ boven [{ op := Datum.nr ⟨2026, 12, 1⟩, tijd := 960, soort := .afkoop .schriftelijk }] {} = [1440, 2400] ∧ art7_637_lid3_ruimte 2400 2400 480 = 0 ∧ art7_637_lid3_ruimte 2400 2000 480 = 400 ∧ art7_637_lid3_ruimte 2400 1920 480 = 480 ∧
    art7_637_lid3_ruimte 0 1 480 = 0 := by decide +kernel

/-- Art. 7:638 lid 6: "de resterende aanspraak" op dag `op`: het saldo, min de vakantie die dan al is vastgesteld en nog moet komen (lezing 15). Na het einde van de arbeidsovereenkomst is er niets meer te verlenen: dan geldt art. 7:641. -/
@[artikel "7:638" 6]
def Vakantierecht.resterend (v : Vakantierecht) (op : Dag) : Rat :=
  let gepland := ((v.boekingen.filter fun b => b.soort == .opgenomen && decide (op < b.op) && b.vastgesteldOp.any (· ≤ op)).map fun b => (b.tijd : Rat)).sum
  if v.opbouw.dienst.totEnMet.any (· < op) then 0 else max 0 ((v.saldo op).wettelijk + (v.saldo op).bovenwettelijk - gepland)

/-- Art. 7:638 lid 6: hoeveel de werkgever van het verzoek om losse dagen of uren moet verlenen, tenzij gewichtige redenen zich verzetten. -/
@[artikel "7:638" 6]
def art7_638_lid6_verlenen (v : Vakantierecht) (op : Dag) (gevraagd : Rat) (gewichtig : Bool) : Rat := if gewichtig then 0 else min gevraagd (v.resterend op)

/-- **Losse uren moet de werkgever geven zolang er saldo is**, ook uit de extra dagen, tenzij hij een gewichtige reden heeft. Uren die al voor een vastgestelde vakantie in januari zijn bestemd, kan de werknemer niet nog eens vragen; een wens die nog niet is vastgesteld, telt niet mee, en een vrije dag van vandaag gaat er maar een keer af. -/
theorem art7_638_lid6_uren : let zomer : Vakantieboeking := { op := Datum.nr ⟨2026, 8, 3⟩, tijd := 9600 }; let winter (d : Option Dag) : Vakantieboeking := { op := Datum.nr ⟨2027, 1, 4⟩, tijd := 1920, vastgesteldOp := d }; let oudjaar := Datum.nr ⟨2026, 12, 31⟩
    let g (b : List Vakantieboeking) := art7_638_lid6_verlenen (voorbeeldvakantie b) oudjaar
    g [zomer] 60 false = 60 ∧ g [zomer] 2400 false = 2400 ∧ g [zomer] 2401 false = 2400 ∧ g [zomer] 60 true = 0 ∧ g [zomer, winter (some oudjaar)] 2400 false = 480 ∧ g [zomer, winter (some (oudjaar + 1))] 2400 false = 2400 ∧ g [zomer, winter none] 2400 false = 2400 ∧
    g [zomer, { winter (some oudjaar) with tijd := 4800 }] 60 false = 0 ∧
    g [{ op := oudjaar, tijd := 480, vastgesteldOp := some (oudjaar - 10) }] 12000 false = 11520 := by decide +kernel

/-- **Na de laatste werkdag kan hij geen vrije uren meer vragen.** Op 31 december 2026, zijn laatste dag, nog wel; op 1 januari 2027 niet meer. Is er geen einddag, dan kan het gewoon. Het saldo staat dan nog open, maar in geld (art. 7:641 lid 1). -/
theorem art7_638_lid6_naEinde : let v : Vakantierecht := { opbouw := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ }
    art7_638_lid6_verlenen v (Datum.nr ⟨2026, 12, 31⟩) 60 false = 60 ∧ art7_638_lid6_verlenen v (Datum.nr ⟨2027, 1, 1⟩) 60 false = 0 ∧ v.saldo (Datum.nr ⟨2027, 1, 1⟩) = ⟨9600, 2400, 0⟩ ∧
    art7_638_lid6_verlenen { v with opbouw := { v.opbouw with dienst := { van := v.opbouw.dienst.van } } } (Datum.nr ⟨2027, 1, 1⟩) 60 false = 60 := by decide +kernel

/-! ## Het einde van de arbeidsovereenkomst (art. 7:641) -/

/-- Art. 7:641 lid 2: de verklaring "waaruit blijkt over welk tijdvak de werknemer bij het einde … nog aanspraak op vakantie heeft". De wet vraagt de beide delen niet apart; voor lid 4 maakt het verschil. -/
@[artikel "7:641" 2]
structure Vakantieverklaring where
  wettelijk : Rat
  bovenwettelijk : Rat
  deriving DecidableEq, Repr

/-- Art. 7:641 lid 2: wat in de verklaring moet staan. `none`: de arbeidsovereenkomst heeft nog geen einddag, dus er is nog geen plicht. -/
@[artikel "7:641" 2]
def Vakantierecht.verklaring (v : Vakantierecht) : Option Vakantieverklaring := v.opbouw.dienst.totEnMet.map fun e => ⟨(v.saldo e).wettelijk, (v.saldo e).bovenwettelijk⟩

/-- Art. 7:641 lid 1: de uitkering in geld, in centen: "het loon over een tijdvak overeenkomend met de aanspraak". `weekloon`: het loon per week bij arbeidsduur `duur`. `viaFonds`: het deel van het vakantieloon dat volgens art. 7:639 lid 2 via bonnen of een fonds gaat; dat haalt hij daar (lezing 12). -/
@[artikel "7:641" 1]
def Vakantierecht.uitkering (v : Vakantierecht) (weekloon : Nat) (duur : Arbeidsduur) (viaFonds : Rat := 0) (voorzienIn : Option Afspraakbron := none) : Rat :=
  v.verklaring.elim 0 fun x => (x.wettelijk + x.bovenwettelijk) * weekloon / duur.week * (1 - if art7_639_lid2_voorzien voorzienIn then min 1 viaFonds else 0)

/-- Art. 7:641 lid 1 met 3:307 lid 1: de laatste dag van de vordering tot uitbetaling, als zij op de laatste dag van de arbeidsovereenkomst opeisbaar wordt. -/
@[artikel "7:641" 1, artikel "3:307" 1]
def Vakantierecht.uitkeringTot (v : Vakantierecht) : Option Dag := v.opbouw.dienst.totEnMet.bind fun e => (Vordering.nakomingOvereenkomst e).laatsteDag

/-- **Bij vertrek wordt alles uitbetaald, ook de vier weken die tijdens het dienstverband niet te koop waren.** Wie op 31 december 2026 weggaat met 200 uur tegoed en € 1.000 per week verdient, krijgt € 5.000. Gaat alles via een geldig fonds, dan krijgt hij het daar; gaat zes tiende via het fonds, dan is de rest € 2.000. Zolang de
overeenkomst loopt, is er geen uitkering. -/
theorem art7_641_lid1_uitbetalen : let v : Vakantierecht := { opbouw := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ }; let a : Arbeidsduur := .perWeek 2400
    v.verklaring = some ⟨9600, 2400⟩ ∧ v.uitkering 100000 a = 500000 ∧ { v with boekingen := [{ op := Datum.nr ⟨2026, 8, 3⟩, tijd := 4800 }] }.uitkering 100000 a = 300000 ∧ v.uitkering 100000 a 1 (some .cao) = 0 ∧ v.uitkering 100000 a (6 / 10) (some .cao) = 200000 ∧ v.uitkering 100000 a 1 (some .schriftelijk) = 500000 ∧
    { v with opbouw := { v.opbouw with dienst := { van := Datum.nr ⟨2026, 1, 1⟩ } } }.uitkering 100000 a = 0 ∧ art7_640_afkoop .wettelijk .schriftelijk = .vernietigbaar := by decide +kernel

/-- **Na het vertrek vervalt het tegoed niet meer op 1 juli.** Het is een geldvordering geworden, die vijf jaar na het einde verjaart. Wat voor het einde al was vervallen, komt niet terug: wie op 30 juni 2027 vertrekt, krijgt de wettelijke dagen van 2026 nog, wie een dag later gaat niet. -/
theorem art7_641_lid1_naHetEinde : let v (e : Datum) : Vakantierecht := { opbouw := { voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ with dienst := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some e.nr } } }; let later := Datum.nr ⟨2030, 1, 1⟩
    (v ⟨2026, 12, 31⟩).saldo later = ⟨9600, 2400, 0⟩ ∧ (v ⟨2027, 6, 30⟩).saldo later = ⟨9600, 2400, 0⟩ ∧ (v ⟨2027, 7, 1⟩).saldo later = ⟨0, 2400, 0⟩ ∧ (v ⟨2026, 12, 31⟩).uitkeringTot = some (Datum.nr ⟨2031, 12, 31⟩) := by decide +kernel

/-- Art. 7:641 lid 3 en 4: hoeveel vakantie "zonder behoud van loon" de werknemer bij de nieuwe werkgever kan opnemen. Zonder verklaring blijkt er niets. `hooguit`: een afspraak dat het minder is, en waar die staat (lezing 13). -/
@[artikel "7:641" 3, artikel "7:641" 4, artikel "7:645"]
def art7_641_lid3_meegenomen (v : Option Vakantieverklaring) (hooguit : Option (Afspraakbron × Rat) := none) : Rat := v.elim 0 fun x =>
  match hooguit with
  | some (b, n) => if (art7_645_dwang .nieuweWerkgever .bovenwettelijk).beding b true == .geldig then min (x.wettelijk + x.bovenwettelijk) (max n x.wettelijk) else x.wettelijk + x.bovenwettelijk
  | none => x.wettelijk + x.bovenwettelijk

/-- **Het tegoed gaat mee als onbetaald verlof.** De nieuwe werkgever kan het schriftelijk beperken, maar niet tot minder dan het wettelijke deel. Een mondelinge afspraak of een cao telt niet, en zonder verklaring is er niets mee te nemen. Tijdens dat onbetaalde verlof bouwt de werknemer wel nieuwe vakantie op (art. 7:635 lid 1 onder b). -/
theorem art7_641_lid3_lid4 (a : List Opbouwafspraak) : let x : Option Vakantieverklaring := some ⟨9600, 2400⟩
    art7_641_lid3_meegenomen x = 12000 ∧ art7_641_lid3_meegenomen none = 0 ∧ art7_641_lid3_meegenomen x (some (.schriftelijk, 0)) = 9600 ∧ art7_641_lid3_meegenomen x (some (.schriftelijk, 10000)) = 10000 ∧ art7_641_lid3_meegenomen x (some (.schriftelijk, 20000)) = 12000 ∧
    art7_641_lid3_meegenomen x (some (.mondeling, 0)) = 12000 ∧ art7_641_lid3_meegenomen x (some (.cao, 0)) = 12000 ∧ Geenloonreden.vakantieUitVorigeBaan.telt a .wettelijk = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Geenloonreden.telt_wettelijk _ _⟩ <;> decide +kernel

end Wetgeving.BurgerlijkWetboek
