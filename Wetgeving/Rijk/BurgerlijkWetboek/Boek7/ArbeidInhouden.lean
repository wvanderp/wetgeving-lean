import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Stichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.VerrekeningGevolgen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidNietWerken

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: wat van het loon af mag (art. 7:630–7:633)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen.

**Lezingen.**
1. *Volmacht tot het minimumloon (7:631 lid 1).* Van het loon boven het minimumloon mag de werkgever elke betaling doen; van het minimumloon zelf alleen de betalingen die krachtens art. 13 lid 2 van de Wet minimumloon en minimumvakantiebijslag zijn aangewezen.
2. *Een fonds dat niet voldoet (7:631 lid 3).* Dan geldt de uitzondering niet en is het beding nietig volgens lid 1 en 2. Wat de werknemer daardoor betaalde, kan hij volgens lid 6 terugvragen. Andere lezing: lid 6 gaat alleen over bedingen die uitdrukkelijk een besteding voorschrijven.
3. *In eigen bedrijf gebruikt (7:632 lid 1 onder e).* Dit hoort alleen bij werktuigen, machines en gereedschappen. Andere lezing: ook bij de woning en de grond.
4. *Het einde van de overeenkomst (7:632 lid 1).* "Behalve bij het einde" opent alleen de lijst van lid 1. De grenzen van lid 2 gelden ook dan, want daar staat geen uitzondering. Andere lezing: bij de eindafrekening geldt alleen de beslagvrije voet van art. 6:135.
5. *Voorschot (7:632 lid 2).* Met een afspraak vooraf mag een voorschot ook van het minimumloon af, maar nooit van het beslagvrije deel. De tweede zin zegt dat alleen als het minimumloon lager is dan dat deel; voor de andere gevallen volgt het uit art. 6:135 onder a.
6. *Meer vorderingen samen (7:632 lid 2).* De grenzen gelden voor alle verrekeningen bij één betaling samen. Eerst gaan de andere vorderingen en boetes af, dan de voorschotten.
7. *Beslag (7:632 lid 3).* Het ingehouden bedrag gaat ook af van het tiende deel voor boetes. Andere lezing: alleen van de ruimte boven het minimumloon en de beslagvrije voet.
8. *Ruimer beding (7:632 lid 4).* Elke verrekening die zich op het beding beroept, kan apart worden vernietigd, met een eigen termijn van drie jaar (art. 7:614 en 3:52). Wat zonder het beding mocht, blijft staan.
9. *Afwijken van 7:633 (lid 3).* Elke afwijking is nietig (art. 3:40 lid 2), ook een die de werknemer meer bescherming geeft.
10. *Beslag bij de achterstand (7:625 lid 1).* Wat de werkgever door een beslag inhoudt, telt bij wat derden toekomt. Art. 7:633, waar 7:625 naar verwijst, gaat letterlijk alleen over rechten die de werknemer zelf toekent. Andere lezing: dan loopt de verhoging ook over het beslagen deel. De volgorde is: eerst
   de verrekening, dan het beslag, dan een overdracht of verpanding. De wet noemt geen volgorde; een andere volgorde kan het deel van de derde vergroten ten koste van de verrekening.

**Invoer.** De beslagvrije voet (art. 475b tot en met 475da Rv), het minimumloon, of een boete volgens art. 7:650 is verschuldigd (dat hoort bij een latere afdeling), en of een fonds of spaarregeling aan de maatregel van bestuur voldoet (niet gezocht).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Loon in natura dat even niet kan worden gegeven (art. 7:630) -/

/-- De werkgever kan loon in een andere vorm dan geld niet voldoen. -/
@[artikel "7:630" 1]
structure Naturaverhindering where
  vorm : Loonvorm
  tijdelijk : Bool := true
  /-- De verhindering is "het gevolg … van een eigen toedoen van de werknemer". -/
  doorWerknemer : Bool := false
  /-- Het bedrag dat "bij overeenkomst" is vastgesteld. -/
  overeengekomen : Option Nat := none
  /-- Wat de rechter bepaalt "volgens het gebruik of de billijkheid". -/
  volgensRechter : Nat
  deriving DecidableEq, Repr

/-- Art. 7:630 lid 1: de vergoeding die de werkgever schuldig is. -/
@[artikel "7:630" 1]
def Naturaverhindering.vergoeding (n : Naturaverhindering) : Nat := if n.vorm != .geld && n.tijdelijk && !n.doorWerknemer then n.overeengekomen.getD n.volgensRechter else 0

/-- **Brandt de dienstwoning uit, dan is de werkgever geld schuldig**: wat is afgesproken, en anders wat de rechter bepaalt. Stak de werknemer haar zelf in brand, dan niet. Over loon in geld en over een blijvende verhindering gaat dit artikel niet. -/
theorem art7_630_lid1_woning : let n : Naturaverhindering := { vorm := .woning, volgensRechter := 60000 }
    n.vergoeding = 60000 ∧ { n with overeengekomen := some 50000 }.vergoeding = 50000 ∧ { n with doorWerknemer := true }.vergoeding = 0 ∧ { n with vorm := .geld }.vergoeding = 0 ∧ { n with tijdelijk := false }.vergoeding = 0 := by decide

/-- Art. 7:630 lid 2: "Van dit artikel kan niet ten nadele van de werknemer worden afgeweken". -/
@[artikel "7:630" 2]
def art7_630_dwang : Arbeidsdwang := .nooitTenNadele

/-- **Afspreken dat er geen vergoeding is, kan niet.** -/
theorem art7_630_lid2_dwang (b : Afspraakbron) : art7_630_dwang.beding b true = .vernietigbaar ∧ art7_630_dwang.beding b false = .geldig := by cases b <;> decide

/-! ## Volmacht om van het loon te betalen (art. 7:631 lid 1 en 7:633 lid 2) -/

/-- Een volmacht van de werknemer: aan de werkgever om betalingen uit het loon te doen, of aan een ander om het loon te vorderen. -/
@[artikel "7:631" 1, artikel "7:633" 2]
structure Loonvolmacht where
  schriftelijk : Bool := true
  /-- De dag waarop de werknemer haar herriep. -/
  herroepenOp : Option Dag := none
  /-- Een beding dat zij niet kan worden herroepen (art. 3:74). -/
  onherroepelijk : Option Onherroepelijkheid := none
  deriving DecidableEq, Repr

/-- Art. 7:631 lid 1 en 7:633 lid 2: kan de volmacht op dag `op` worden gebruikt? Zij moet schriftelijk zijn en is "te allen tijde herroepelijk", ook als iets anders is bedongen. -/
@[artikel "7:631" 1, artikel "7:633" 2]
def Loonvolmacht.werkt (v : Loonvolmacht) (op : Dag) : Bool := v.schriftelijk && v.herroepenOp.all (op < ·)

/-- **Intrekken kan altijd, ook als de volmacht onherroepelijk heet.** Bij een gewone volmacht kan zo'n beding wel geldig zijn (art. 3:74 lid 1); bij loon helpt het niet. Mondeling telt de volmacht niet. -/
theorem loonvolmacht_herroepelijk (d : Dag) : let beding : Onherroepelijkheid := { belangGevolmachtigdeOfDerde := true, onherroepelijk := true }
    let v : Loonvolmacht := { herroepenOp := some d, onherroepelijk := some beding }
    beding.geldig .onderling = true ∧ v.werkt d = false ∧ (0 < d → v.werkt (d - 1) = true) ∧ ({ schriftelijk := false } : Loonvolmacht).werkt d = false ∧ ({} : Loonvolmacht).werkt d = true := by
  refine ⟨by decide, by simp [Loonvolmacht.werkt], fun h => ?_, rfl, rfl⟩
  simpa [Loonvolmacht.werkt] using Nat.sub_lt h Nat.one_pos

/-- Een betaling die de werkgever namens de werknemer uit het loon wil doen. -/
@[artikel "7:631" 1]
structure Loonopdracht where
  volmacht : Loonvolmacht := {}
  bedrag : Nat
  /-- Het is een betalingsverplichting als bedoeld in art. 13 lid 2 van de Wet minimumloon en minimumvakantiebijslag. -/
  aangewezen : Bool := false
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "13" lid 2 voor Loonopdracht omdat "art. 7:631 lid 1: welke betalingen ook van het minimumloon af mogen"

/-- Art. 7:631 lid 1: hoeveel de werkgever op dag `op` uit het loon mag betalen. `minimum`: het bedrag van art. 7 van de Wet minimumloon en minimumvakantiebijslag over deze tijd. -/
@[artikel "7:631" 1]
def art7_631_lid1_uitLoon (loon minimum : Nat) (opdrachten : List Loonopdracht) (op : Dag) : Nat :=
  let som (aangewezen : Bool) := ((opdrachten.filter fun o => o.volmacht.werkt op && o.aangewezen == aangewezen).map (·.bedrag)).sum
  min loon (min (som false) (loon - minimum) + som true)

vereist WetMinimumloonEnMinimumvakantiebijslag art "7" voor art7_631_lid1_uitLoon omdat "het deel van het loon waarvan niet mag worden betaald"

/-- **De sportschool mag van het loon af, maar niet van het minimumloon; een aangewezen betaling, zoals de huur, mag dat wel.** Van € 2.500 loon bij een minimumloon van € 2.300 kan voor een gewone opdracht hoogstens € 200 af. -/
theorem art7_631_lid1_minimum : let m (l : List Loonopdracht) := art7_631_lid1_uitLoon 250000 230000 l 10
    m [{ bedrag := 20000 }] = 20000 ∧ m [{ bedrag := 30000 }] = 20000 ∧ m [{ bedrag := 30000, aangewezen := true }] = 30000 ∧ m [{ bedrag := 30000 }, { bedrag := 50000, aangewezen := true }] = 70000 ∧
    m [{ bedrag := 20000, volmacht := { schriftelijk := false } }] = 0 ∧ m [{ bedrag := 20000, volmacht := { herroepenOp := some 10 } }] = 0 ∧ m [{ bedrag := 300000, aangewezen := true }] = 250000 := by decide

/-! ## Bedingen over het loon (art. 7:631 lid 1 tot en met 5) -/

/-- Waaraan de werknemer zich bindt deel te nemen of bij te dragen (art. 7:631 lid 3). -/
@[artikel "7:631" 3]
inductive Loonfonds where
  /-- a: een pensioenfonds; `volgensPensioenwet`: aan de voorschriften van die wet wordt voldaan. -/
  | pensioenfonds (volgensPensioenwet : Bool)
  /-- b: premie aan een verzekeraar, premiepensioeninstelling of pensioeninstelling uit een andere lidstaat, overeenkomstig de Pensioenwet. -/
  | pensioenpremie (volgensPensioenwet : Bool)
  /-- c: "enig ander fonds", dat aan de maatregel van bestuur moet voldoen. `voorZiekteOfWia`: het heeft tot doel een uitkering te doen, aan de werkgever of aan de werknemer, die verband houdt met het loon "tijdens ziekte, zwangerschap of bevalling" (art. 7:629 lid 1) of met een uitkering als bedoeld in art. 84 WIA of 75a WAO. Art. 75a WAO is vervallen en geldt alleen nog voor oude gevallen (art. 91b lid 1 en 91c WAO). -/
  | anderFonds (volgensMaatregel voorZiekteOfWia : Bool)
  /-- d: een regeling tot sparen; `teZijnenBehoeve`: voor de werknemer zelf. -/
  | sparen (volgensMaatregel teZijnenBehoeve : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:631 lid 3: gelden lid 1 en 2 niet voor een beding over deze deelneming? -/
@[artikel "7:631" 3]
def Loonfonds.uitgezonderd : Loonfonds → Bool
  | .pensioenfonds w | .pensioenpremie w => w
  | .anderFonds m ziekte => m && !ziekte
  | .sparen m eigen => m && eigen

vereist Pensioenwet art "1" voor Loonfonds.uitgezonderd omdat "art. 7:631 lid 3 onder a en b: pensioenfonds, verzekeraar en premiepensioeninstelling"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "91b" lid 1 voor Loonfonds.uitgezonderd omdat "art. 7:631 lid 3, slot: art. 75a is vervallen, maar blijft gelden voor wie voor 1 januari 2004 arbeidsongeschikt werd"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "84" voor Loonfonds.uitgezonderd omdat "art. 7:631 lid 3, slot: de uitkering waarvoor geen fonds mag worden gebruikt"

/-- Een beding tussen werkgever en werknemer over wat er met het loon gebeurt. -/
@[artikel "7:631" 1, artikel "7:631" 2, artikel "7:631" 3]
inductive Inkomensbeding where
  /-- Lid 1: "waarbij de werkgever het recht krijgt enig bedrag van het loon op de betaaldag in te houden". -/
  | inhouden
  /-- Lid 2: loon of overige inkomsten "op bepaalde wijze te besteden". -/
  | besteden
  /-- Lid 2: benodigdheden "op een bepaalde plaats of bij een bepaalde persoon aan te schaffen". -/
  | aanschaffen
  /-- Lid 3. -/
  | deelnemen (fonds : Loonfonds)
  deriving DecidableEq, Repr

/-- Art. 7:631 lid 1 tot en met 3: hoe staat het beding ervoor? -/
@[artikel "7:631" 1, artikel "7:631" 2, artikel "7:631" 3]
def Inkomensbeding.geldigheid (b : Inkomensbeding) (bron : Afspraakbron) : Geldigheid := match b with
  | .deelnemen f => if f.uitgezonderd then .geldig else (Arbeidsdwang.dwingend (some .nietig)).beding bron true
  | _ => (Arbeidsdwang.dwingend (some .nietig)).beding bron true

/-- Art. 7:631 lid 4: hoeveel de werkgever voor het beding op het loon mag inhouden: "de daartoe nodige bedragen". Dat mag ook van het minimumloon (art. 13 lid 2, eerste zin, van de Wet minimumloon en minimumvakantiebijslag). -/
@[artikel "7:631" 4]
def Inkomensbeding.inhouding (b : Inkomensbeding) (nodig : Nat) : Nat := match b with
  | .deelnemen f => if f.uitgezonderd then nodig else 0
  | _ => 0

/-- Art. 7:631 lid 4: komt de werkgever na de inhouding zijn plicht na? Hij moet "deze bedragen overeenkomstig het beding ten behoeve van de werknemer … voldoen". -/
@[artikel "7:631" 4]
def art7_631_lid4_voldaan (ingehouden afgedragen : Nat) : Bool := decide (ingehouden ≤ afgedragen)

/-- **Winkelnering is nietig, pensioenpremie niet.** Een fonds dat het ziekterisico van de werkgever dekt, mag de werknemer niet meebetalen, ook al voldoet het verder. Sparen moet voor hemzelf zijn. Het maakt niet uit waar het beding staat. -/
theorem art7_631_lid2_lid3 (b : Afspraakbron) : let g (x : Inkomensbeding) := x.geldigheid b
    g .inhouden = .nietig ∧ g .besteden = .nietig ∧ g .aanschaffen = .nietig ∧ g (.deelnemen (.pensioenfonds true)) = .geldig ∧ g (.deelnemen (.pensioenfonds false)) = .nietig ∧ g (.deelnemen (.pensioenpremie true)) = .geldig ∧ g (.deelnemen (.pensioenpremie false)) = .nietig ∧
    g (.deelnemen (.anderFonds true false)) = .geldig ∧ g (.deelnemen (.anderFonds false false)) = .nietig ∧ g (.deelnemen (.anderFonds true true)) = .nietig ∧ g (.deelnemen (.sparen true true)) = .geldig ∧ g (.deelnemen (.sparen false true)) = .nietig ∧
    g (.deelnemen (.sparen true false)) = .nietig := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Inhouden mag alleen voor een geldig beding van lid 3, en dan moet alles worden afgedragen.** -/
theorem art7_631_lid4_afdragen (n : Nat) : (Inkomensbeding.deelnemen (.pensioenfonds true)).inhouding n = n ∧ (Inkomensbeding.deelnemen (.pensioenfonds false)).inhouding n = 0 ∧ Inkomensbeding.inhouden.inhouding n = 0 ∧ Inkomensbeding.besteden.inhouding n = 0 ∧
    art7_631_lid4_voldaan n n = true ∧ art7_631_lid4_voldaan (n + 1) n = false := by simp [Inkomensbeding.inhouding, Loonfonds.uitgezonderd, art7_631_lid4_voldaan]

/-- Art. 2:304 lid 1 en 2: is dit "een pensioenfonds of … een fonds als bedoeld in artikel 631, lid 3, onder c"? -/
@[artikel "2:304" 1, artikel "2:304" 2, artikel "7:631" 3]
def Loonfonds.art2_304 : Loonfonds → Bool
  | .pensioenfonds _ => true
  | .anderFonds m ziekte => (Loonfonds.anderFonds m ziekte).uitgezonderd
  | _ => false

/-- **Een personeelsfonds kan een stichting zijn**: wie eraan deelneemt is geen lid, en ook een oprichter die er werkt, mag er een uitkering uit krijgen. Voor een spaarregeling, of een fonds voor het loon bij ziekte, geldt dat niet. -/
theorem art2_304_personeelsfonds : let mag (f : Loonfonds) := (Doeluitkering.oprichterOfOrgaan f.art2_304).toegestaan
    mag (.anderFonds true false) = true ∧ mag (.pensioenfonds true) = true ∧ mag (.anderFonds true true) = false ∧ mag (.anderFonds false false) = false ∧ mag (.sparen true true) = false ∧ mag (.pensioenpremie true) = false ∧
    (if (Loonfonds.anderFonds true false).art2_304 then Stichtingsbetrokkene.fondsdeelnemer else .alsLid).isLid = false := by decide

/-- Art. 7:631 lid 5: hoe staat op dag `op` de deelneming van een minderjarige ervoor? Art. 7:612 geldt overeenkomstig: `j` beschrijft de dag waarop hij ging deelnemen en de toestemming daarvoor. -/
@[artikel "7:631" 5]
def art7_631_lid5_geldigheid (j : Jeugdcontract) (op : Dag) : Geldigheid := j.geldigheid op

/-- **Met zestien kan hij zelf aan een spaarregeling meedoen, met vijftien alleen met toestemming.** Werkt hij daarna vier weken zonder dat zijn ouders ertegen opkomen, dan telt die toestemming als gegeven. -/
theorem art7_631_lid5_zestien : let j : Jeugdcontract := { geboren := ⟨2010, 6, 1⟩, aangegaan := ⟨2026, 5, 1⟩ }; let op := Datum.nr ⟨2026, 5, 29⟩
    art7_631_lid5_geldigheid j op = .vernietigbaar ∧ art7_631_lid5_geldigheid { j with toestemming := .bepaald } op = .geldig ∧ art7_631_lid5_geldigheid { j with aangegaan := ⟨2026, 6, 1⟩ } (Datum.nr ⟨2026, 6, 1⟩) = .geldig ∧
    art7_631_lid5_geldigheid { j with arbeid := some ⟨Datum.nr ⟨2026, 5, 1⟩, none⟩ } op = .geldig ∧ art7_631_lid5_geldigheid { j with arbeid := some ⟨Datum.nr ⟨2026, 5, 2⟩, none⟩ } op = .vernietigbaar := by decide +kernel

/-! ## Terugvragen na een nietig beding (art. 7:631 lid 6 tot en met 8) -/

/-- Een overeenkomst die de werknemer sloot omdat een beding hem daartoe verplichtte. -/
@[artikel "7:631" 6]
structure Gedwongenkoop where
  beding : Inkomensbeding
  /-- Met de werkgever zelf; anders met een derde. -/
  metWerkgever : Bool
  /-- Wat hij uit dien hoofde heeft voldaan. -/
  voldaan : Nat
  deriving DecidableEq, Repr

/-- Gaat het om "een nietig beding als bedoeld in lid 2"? Ook een deelneming die niet aan lid 3 voldoet, is zo'n beding (lezing 2). -/
@[artikel "7:631" 6]
def Inkomensbeding.nietigLid2 : Inkomensbeding → Bool
  | .inhouden => false
  | .besteden | .aanschaffen => true
  | .deelnemen f => !f.uitgezonderd

/-- Art. 7:631 lid 6, eerste zin: wat hij van de werkgever kan vorderen, ook als hij een derde betaalde. -/
@[artikel "7:631" 6]
def Gedwongenkoop.vordering (g : Gedwongenkoop) : Nat := if g.beding.nietigLid2 then g.voldaan else 0

/-- Art. 7:631 lid 6, tweede zin: kan hij de overeenkomst ook vernietigen? Alleen die met de werkgever. -/
@[artikel "7:631" 6]
def Gedwongenkoop.vernietigbaar (g : Gedwongenkoop) : Bool := g.beding.nietigLid2 && g.metWerkgever

/-- Art. 7:631 lid 7: wat de rechter toewijst, met dezelfde woorden als art. 7:621 lid 2: hij kan beperken, maar niet onder de schade. -/
@[artikel "7:631" 7]
def Gedwongenkoop.toewijzing (g : Gedwongenkoop) (billijk : Option Nat) (schade : Nat) : Nat := art7_621_lid2_toewijzing g.vordering billijk schade

/-- Art. 7:631 lid 8: de laatste dag van de vordering: "zes maanden na de dag van het ontstaan van het vorderingsrecht". -/
@[artikel "7:631" 8]
def art7_631_lid8_laatsteDag (ontstaanOp : Dag) : Dag := termijnEindeMaanden ontstaanOp 6

/-- **Wie verplicht bij de winkel van de baas of van diens broer kocht, krijgt zijn geld van de baas terug.** De koop bij de baas kan hij ook vernietigen, die bij de broer niet. De rechter kan matigen tot de schade. -/
theorem art7_631_lid6_lid7 : let g (w : Bool) : Gedwongenkoop := ⟨.aanschaffen, w, 50000⟩
    (g true).vordering = 50000 ∧ (g false).vordering = 50000 ∧ (g true).vernietigbaar = true ∧ (g false).vernietigbaar = false ∧ (g false).toewijzing (some 0) 10000 = 10000 ∧ (g false).toewijzing none 10000 = 50000 ∧ (g false).toewijzing (some 20000) 10000 = 20000 ∧
    (Gedwongenkoop.mk .inhouden true 50000).vordering = 0 ∧ (Gedwongenkoop.mk (.deelnemen (.pensioenfonds true)) true 50000).vernietigbaar = false ∧ (Gedwongenkoop.mk (.deelnemen (.sparen false true)) true 50000).vordering = 50000 ∧
    (Gedwongenkoop.mk .besteden true 50000).vordering = 50000 := by decide

/-- **Zes maanden, tot en met de laatste dag.** Ontstaan op 31 augustus 2026: tot en met 28 februari 2027. Net zo bij loon in een verboden vorm (art. 7:621 lid 3). -/
theorem art7_631_lid8_grens (d : Dag) : let verjaard (o op : Datum) := isVerjaard (some (art7_631_lid8_laatsteDag o.nr)) op.nr
    verjaard ⟨2026, 8, 31⟩ ⟨2027, 2, 28⟩ = false ∧ verjaard ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = true ∧ verjaard ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ = false ∧ verjaard ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ = true ∧ art7_631_lid8_laatsteDag d = art7_621_lid3_laatsteDag d :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-! ## Verrekenen met het loon (art. 7:632) -/

/-- Waarmee de werkgever wil verrekenen (art. 7:632 lid 1). -/
@[artikel "7:632" 1]
inductive Loontegenvordering where
  /-- a: schadevergoeding. -/
  | schade
  /-- b: boetes volgens art. 7:650. Het schriftelijke bewijs van de werkgever (`bewijs`) vermeldt van iedere boete het bedrag, de tijd, de reden en de overtreden bepaling; die staat in een schriftelijk aangegane overeenkomst. -/
  | boete (bewijs bedrag tijd reden bepaling schriftelijkeOvereenkomst : Bool)
  /-- c: een voorschot op het loon. `inGeld` verstrekt, en `schriftelijkBlijkt`. `voorafOvereengekomen`: vooraf is schriftelijk afgesproken dat het wordt verrekend (lid 2). -/
  | voorschot (inGeld schriftelijkBlijkt voorafOvereengekomen : Bool)
  /-- d: te veel betaald loon. -/
  | teveelBetaald
  /-- e: huur van een woning, een andere ruimte of een stuk grond. -/
  | huurRuimteOfGrond (schriftelijk : Bool)
  /-- e: huur van werktuigen, machines of gereedschappen, "door de werknemer in eigen bedrijf gebruikt". -/
  | huurWerktuigen (schriftelijk inEigenBedrijf : Bool)
  | andere
  deriving DecidableEq, Repr

/-- Art. 7:632 lid 1: mag de werkgever tijdens de arbeidsovereenkomst met deze vordering verrekenen? -/
@[artikel "7:632" 1]
def Loontegenvordering.toegelaten : Loontegenvordering → Bool
  | .schade | .teveelBetaald => true
  | .boete bewijs bedrag tijd reden bepaling schriftelijk => bewijs && bedrag && tijd && reden && bepaling && schriftelijk
  | .voorschot inGeld blijkt _ => inGeld && blijkt
  | .huurRuimteOfGrond schriftelijk => schriftelijk
  | .huurWerktuigen schriftelijk eigen => schriftelijk && eigen
  | .andere => false

/-- Is het een boete? Daarvoor geldt ook de grens van een tiende (lid 2). -/
@[artikel "7:632" 2]
def Loontegenvordering.isBoete : Loontegenvordering → Bool
  | .boete .. => true
  | _ => false

/-- Art. 7:632 lid 2, eerste zin: mag dit ook van het minimumloon af? Alleen "een vordering als bedoeld in lid 1, onderdeel c", die vooraf schriftelijk is geregeld. -/
@[artikel "7:632" 2]
def Loontegenvordering.ookMinimumloon : Loontegenvordering → Bool
  | .voorschot inGeld blijkt vooraf => inGeld && blijkt && vooraf
  | _ => false

/-- Wat de werkgever bij één betaling van loon wil verrekenen. -/
@[artikel "7:632" 1, artikel "7:632" 2, artikel "7:632" 3]
structure Loonverrekening where
  /-- Het in geld vastgestelde loon dat nu moet worden voldaan. -/
  loon : Nat
  /-- Het bedrag van art. 7 van de Wet minimumloon en minimumvakantiebijslag. -/
  minimum : Nat
  /-- "het deel van het loon waarop beslag onder de werkgever niet geldig kan zijn". -/
  beslagvrij : Nat
  /-- Lid 3: wat de werkgever door een beslag op het loon inhoudt. -/
  beslagIngehouden : Nat := 0
  /-- De verrekening is "bij het einde van de arbeidsovereenkomst". -/
  bijEinde : Bool := false
  vorderingen : List (Loontegenvordering × Nat)
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "7" voor Loonverrekening omdat "art. 7:632 lid 2: het deel van het loon waarop niet wordt verrekend"
vereist WetboekVanBurgerlijkeRechtsvordering art "475b" lid 1 voor Loonverrekening omdat "art. 7:632 lid 2: beslag is alleen geldig boven de beslagvrije voet"
vereist WetboekVanBurgerlijkeRechtsvordering art "475c" lid 1 voor Loonverrekening omdat "art. 7:632 lid 2: loon heeft een beslagvrije voet"

/-- De som van de toegelaten vorderingen die aan `soort` voldoen (lid 1). -/
@[artikel "7:632" 1]
def Loonverrekening.som (v : Loonverrekening) (soort : Loontegenvordering → Bool) : Nat := ((v.vorderingen.filter fun t => (v.bijEinde || t.1.toegelaten) && soort t.1).map (·.2)).sum

/-- Art. 7:632 lid 2 en 3: hoeveel mag worden verrekend zonder het minimumloon en het beslagvrije deel te raken? -/
@[artikel "7:632" 2, artikel "7:632" 3]
def Loonverrekening.ruimte (v : Loonverrekening) : Nat := v.loon - max v.minimum v.beslagvrij - v.beslagIngehouden

/-- Art. 7:632 lid 2, derde zin, en lid 3: hoeveel aan boetes mag worden verrekend: "niet meer … dan een tiende gedeelte" van het loon dat nu moet worden voldaan. -/
@[artikel "7:632" 2, artikel "7:632" 3]
def Loonverrekening.boetes (v : Loonverrekening) : Nat := min (v.som (·.isBoete)) (v.loon / 10 - v.beslagIngehouden)

/-- Wat afgaat van het deel boven het minimumloon en de beslagvrije voet: alle vorderingen behalve een voorschot dat ook van het minimumloon af mag. -/
@[artikel "7:632" 2]
def Loonverrekening.gewoon (v : Loonverrekening) : Nat := min v.ruimte (v.som (fun t => !t.isBoete && !t.ookMinimumloon) + v.boetes)

/-- Art. 7:632 lid 2: het voorschot dat ook van het minimumloon af mag, tot het beslagvrije deel (lezing 5). -/
@[artikel "7:632" 2, artikel "6:135"]
def Loonverrekening.voorschotten (v : Loonverrekening) : Nat := min (v.som (·.ookMinimumloon)) (v.loon - v.beslagvrij - v.beslagIngehouden - v.gewoon)

/-- Art. 7:632 lid 1 tot en met 3: hoeveel de werkgever bij deze betaling mag verrekenen. -/
@[artikel "7:632" 1, artikel "7:632" 2, artikel "7:632" 3]
def Loonverrekening.totaal (v : Loonverrekening) : Nat := v.gewoon + v.voorschotten

/-- **Het beslagvrije deel blijft altijd over**, met welke vorderingen ook en ook bij het einde. En zonder voorschot blijft ook het minimumloon over. Wat voor een beslag is ingehouden, komt daar nog bij. -/
theorem art7_632_lid2_bodem (v : Loonverrekening) : v.totaal ≤ v.loon - v.beslagvrij - v.beslagIngehouden ∧ (v.som (·.ookMinimumloon) = 0 → v.totaal ≤ v.loon - v.minimum - v.beslagIngehouden) := by
  have h1 : v.gewoon ≤ v.ruimte := Nat.min_le_left _ _
  have h2 : v.voorschotten ≤ v.loon - v.beslagvrij - v.beslagIngehouden - v.gewoon := Nat.min_le_right _ _
  have h3 : v.voorschotten ≤ v.som (·.ookMinimumloon) := Nat.min_le_left _ _
  have h4 : v.ruimte = v.loon - max v.minimum v.beslagvrij - v.beslagIngehouden := rfl
  unfold Loonverrekening.totaal
  refine ⟨?_, fun h => ?_⟩ <;> omega

/-- Een boete met alles wat lid 1 onder b vraagt. -/
def goedeBoete : Loontegenvordering := .boete true true true true true true

/-- **Alleen vorderingen van de lijst, en elk met haar eigen bewijs.** Een boete zonder reden erbij of een huurschuld zonder huurcontract op papier kan niet van het loon af. Bij het einde van de overeenkomst mag elke vordering. -/
theorem art7_632_lid1_lijst : Loontegenvordering.schade.toegelaten = true ∧ Loontegenvordering.teveelBetaald.toegelaten = true ∧ goedeBoete.toegelaten = true ∧
    [Loontegenvordering.boete false true true true true true, .boete true false true true true true, .boete true true false true true true, .boete true true true false true true, .boete true true true true false true, .boete true true true true true false].all (!·.toegelaten) = true ∧
    (Loontegenvordering.voorschot true true false).toegelaten = true ∧ (Loontegenvordering.voorschot false true true).toegelaten = false ∧ (Loontegenvordering.voorschot true false true).toegelaten = false ∧
    (Loontegenvordering.huurRuimteOfGrond true).toegelaten = true ∧ (Loontegenvordering.huurRuimteOfGrond false).toegelaten = false ∧ (Loontegenvordering.huurWerktuigen true true).toegelaten = true ∧ (Loontegenvordering.huurWerktuigen true false).toegelaten = false ∧
    (Loontegenvordering.huurWerktuigen false true).toegelaten = false ∧ (let v : Loonverrekening := { loon := 300000, minimum := 230000, beslagvrij := 180000, vorderingen := [(.andere, 50000)] }
      v.totaal = 0 ∧ { v with bijEinde := true }.totaal = 50000 ∧ { v with bijEinde := true, vorderingen := [(.andere, 100000)] }.totaal = 70000) := by decide

/-- **Schade gaat niet van het minimumloon af, een afgesproken voorschot wel.** Loon € 3.000, minimumloon € 2.300, beslagvrij € 1.800: voor schade hoogstens € 700, voor een voorschot € 1.200. Is het beslagvrije deel hoger dan het minimumloon, dan is dat de grens voor allebei. Zonder afspraak vooraf
of zonder schriftelijk bewijs blijft ook bij een voorschot het minimumloon heel. -/
theorem art7_632_lid2_grenzen : let t (voet : Nat) (l : List (Loontegenvordering × Nat)) := ({ loon := 300000, minimum := 230000, beslagvrij := voet, vorderingen := l } : Loonverrekening).totaal; let voorschot : Loontegenvordering := .voorschot true true true
    t 180000 [(.schade, 500000)] = 70000 ∧ t 180000 [(voorschot, 500000)] = 120000 ∧ t 180000 [(.schade, 500000), (voorschot, 500000)] = 120000 ∧ t 180000 [(.schade, 500000), (voorschot, 20000)] = 90000 ∧ t 250000 [(.schade, 500000)] = 50000 ∧ t 250000 [(voorschot, 500000)] = 50000 ∧
    t 180000 [(.voorschot true true false, 500000)] = 70000 ∧ t 180000 [(.schade, 10000)] = 10000 ∧
    ({ loon := 300000, minimum := 230000, beslagvrij := 180000, bijEinde := true, vorderingen := [(.voorschot true false true, 500000)] } : Loonverrekening).totaal = 70000 := by decide

/-- **Aan boetes mag per keer een tiende van het loon af**, ook van meer boetes samen: € 300 van € 3.000. Ander verrekenen kan daarnaast, tot het minimumloon. Een beslag gaat van beide grenzen af (lid 3). -/
theorem art7_632_lid2_lid3_boete : let v (beslag : Nat) (l : List (Loontegenvordering × Nat)) : Loonverrekening := { loon := 300000, minimum := 230000, beslagvrij := 180000, beslagIngehouden := beslag, vorderingen := l }
    (v 0 [(goedeBoete, 30000)]).totaal = 30000 ∧ (v 0 [(goedeBoete, 20000), (goedeBoete, 20000)]).totaal = 30000 ∧ (v 0 [(goedeBoete, 40000), (.schade, 10000)]).totaal = 40000 ∧ (v 0 [(goedeBoete, 40000), (.schade, 60000)]).totaal = 70000 ∧
    (v 10000 [(goedeBoete, 40000)]).totaal = 20000 ∧ (v 50000 [(.schade, 60000)]).totaal = 20000 ∧ ({ v 0 [(goedeBoete, 40000)] with minimum := 290000 }).totaal = 10000 := by decide

/-- De verrekeningsverklaring van Boek 6 voor deze betaling, met art. 7:632 als extra grens op wat kan tenietgaan. -/
@[artikel "7:632" 2, artikel "6:127" 1, artikel "6:135"]
def Loonverrekening.rest (v : Loonverrekening) (t : Tegenvordering) (vordering : Nat) : Nat × Nat := ({ tegen := t, beslagvrij := v.loon - v.totaal } : Verrekeningsverklaring).rest v.loon vordering

/-- **Bij loon blijft meer over dan bij een gewone verrekening.** Van € 3.000 loon mag volgens Boek 6 alles af behalve het beslagvrije deel van € 1.800; art. 7:632 houdt voor schade ook het minimumloon van € 2.300 heel. De rest van de schade blijft de werknemer schuldig. Kan de werkgever
volgens art. 6:127 niet verrekenen, bijvoorbeeld omdat zijn vordering nog niet opeisbaar is, dan helpt art. 7:632 hem niet. -/
theorem art7_632_naast_6_135 : let t : Tegenvordering := ⟨true, true, true, true, false⟩; let v : Loonverrekening := { loon := 300000, minimum := 230000, beslagvrij := 180000, vorderingen := [(.schade, 500000)] }
    v.rest t 500000 = (230000, 430000) ∧ ({ tegen := t, beslagvrij := v.beslagvrij } : Verrekeningsverklaring).rest v.loon 500000 = (180000, 380000) ∧ v.rest { t with afdwingbaar := false } 500000 = (300000, 500000) := by decide

/-- Art. 7:632 lid 4: een beding dat de werkgever een ruimere bevoegdheid geeft, "is vernietigbaar", waar het ook staat. -/
@[artikel "7:632" 4]
def art7_632_lid4_dwang : Arbeidsdwang := .tenNadeleAlleen [] (some .vernietigbaar)

/-- Een verrekening waarbij de werkgever van de geldigheid van zo'n ruimer beding uitgaat. -/
@[artikel "7:632" 4]
structure Bedingverrekening where
  /-- De dag van de verrekeningsverklaring: dan doet hij een beroep op het beding. -/
  op : Dag
  bedrag : Nat
  /-- Wat zonder het beding mocht (`Loonverrekening.totaal`). -/
  toegelaten : Nat
  /-- Hoe en wanneer de werknemer deze verrekening aanvocht. -/
  vernietiging : Option (Vernietigingsweg × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 7:632 lid 4 met 7:614: slaagt de vernietiging "ter zake van" deze verklaring? -/
@[artikel "7:632" 4, artikel "7:614"]
def Bedingverrekening.vernietigd (b : Bedingverrekening) : Bool :=
  b.vernietiging.any fun (weg, dag) => (art7_614_grond art7_632_lid4_dwang .schriftelijk true (some b.op)).any fun g => Vernietigingspoging.slaagt { weg := weg, grond := g, op := dag }

/-- Art. 7:632 lid 4: wat is verrekend, per verklaring. -/
@[artikel "7:632" 4]
def Bedingverrekening.verrekend (b : Bedingverrekening) : Nat := if b.vernietigd then min b.bedrag b.toegelaten else b.bedrag

/-- **Elke maand kan apart worden aangevochten.** Liet de werknemer de verrekening van maart zitten, dan kan hij die van april nog vernietigen, en het beding blijft voor de rest bestaan. Voor elke verrekening heeft hij drie jaar. Wat zonder het beding ook mocht, blijft verrekend. -/
theorem art7_632_lid4_perVerklaring : let brief (d : Datum) : Option (Vernietigingsweg × Dag) := some (.verklaring { partijen := true }, d.nr); let b (op : Datum) (v : Option (Vernietigingsweg × Dag)) : Bedingverrekening := ⟨op.nr, 90000, 70000, v⟩
    [b ⟨2026, 3, 31⟩ none, b ⟨2026, 4, 30⟩ (brief ⟨2026, 5, 10⟩)].map (·.verrekend) = [90000, 70000] ∧ (b ⟨2026, 3, 31⟩ (brief ⟨2029, 4, 1⟩)).verrekend = 90000 ∧ (b ⟨2026, 3, 31⟩ (brief ⟨2029, 3, 31⟩)).verrekend = 70000 ∧
    (b ⟨2026, 4, 30⟩ (brief ⟨2029, 4, 1⟩)).verrekend = 70000 ∧ art7_632_lid4_dwang.beding .cao true = .vernietigbaar ∧ art7_632_lid4_dwang.beding .schriftelijk false = .geldig := by decide +kernel

/-! ## Loon aan een ander toekennen (art. 7:633) -/

/-- Art. 7:633 lid 1: voor welk bedrag is "overdracht, verpanding of elke andere handeling waardoor de werknemer enig recht op zijn loon aan derden toekent" geldig? "slechts in zover … als een beslag op zijn loon geldig zou zijn". -/
@[artikel "7:633" 1]
def art7_633_lid1_geldig (loon beslagvrij toegekend : Nat) : Nat := min toegekend (loon - beslagvrij)

vereist WetboekVanBurgerlijkeRechtsvordering art "475b" lid 1 voor art7_633_lid1_geldig omdat "beslag is alleen geldig boven de beslagvrije voet"

/-- **Je loon weggeven kan alleen boven de beslagvrije voet.** Van € 3.000 loon met € 1.800 beslagvrij kan hoogstens € 1.200 naar een ander; de rest van de afspraak blijft zonder gevolg, maar dat deel geldt wel. -/
theorem art7_633_lid1_deel (l b t : Nat) : art7_633_lid1_geldig 300000 180000 100000 = 100000 ∧ art7_633_lid1_geldig 300000 180000 120001 = 120000 ∧ art7_633_lid1_geldig 150000 180000 1 = 0 ∧ (b ≤ l → b ≤ l - art7_633_lid1_geldig l b t) := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  unfold art7_633_lid1_geldig; omega

/-- Art. 7:633 lid 3: "Van dit artikel kan niet worden afgeweken", dus ook niet in het voordeel van de werknemer. -/
@[artikel "7:633" 3]
def art7_633_dwang : Arbeidsdwang := .dwingend none

/-- **Hier is elke andere afspraak nietig, ook een die de werknemer beter beschermt.** Bij art. 7:632 is alleen een ruimere verrekening ongeldig, en moet de werknemer die zelf vernietigen. -/
theorem art7_633_lid3_dwingend (b : Afspraakbron) (n : Bool) (beroep : Option Dag) : art7_633_dwang.beding b n = .nietig ∧ art7_614_grond art7_633_dwang b n beroep = none ∧ (art7_614_grond art7_632_lid4_dwang b true beroep).isSome = true := by
  cases b <;> cases n <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Wat te laat is betaald (art. 7:625) -/

/-- Art. 7:625 lid 1: de achterstand, na aftrek van wat volgens art. 7:632 is verrekend en wat volgens art. 7:633 aan derden toekomt. `toegekend`: wat de werknemer aan een derde overdroeg of verpandde. -/
@[artikel "7:625" 1, artikel "7:632" 1, artikel "7:633" 1]
def Loonverrekening.achterstand (v : Loonverrekening) (betaaldag : Dag) (toegekend : Nat) : Loonachterstand :=
  { betaaldag := betaaldag, loon := v.loon, verrekend := v.totaal, derden := v.beslagIngehouden + art7_633_lid1_geldig (v.loon - v.beslagIngehouden - v.totaal) v.beslagvrij toegekend }

/-- **De verhoging van art. 7:625 loopt altijd over ten minste het beslagvrije deel.** Hoeveel er ook wordt verrekend, overgedragen of beslagen, dat deel moet de werkgever op tijd betalen, zolang het beslag zelf de beslagvrije voet heel laat. -/
theorem art7_625_naast_632_633 (v : Loonverrekening) (d : Dag) (toegekend : Nat) (h : v.beslagvrij + v.beslagIngehouden ≤ v.loon) : v.beslagvrij ≤ (v.achterstand d toegekend).verschuldigd := by
  have h1 := (art7_632_lid2_bodem v).1
  simp only [Loonachterstand.verschuldigd, Loonverrekening.achterstand, art7_633_lid1_geldig]
  omega

/-- **€ 3.000 loon, € 700 schade verrekend en € 200 aan een derde overgedragen: € 2.100 is te laat**, en op de vierde werkdag kost dat vijf procent. Had de werkgever de schade niet mogen verrekenen, dan liep de verhoging over € 2.800. -/
theorem art7_625_voorbeeld : let v (t : Loontegenvordering) : Loonverrekening := { loon := 300000, minimum := 230000, beslagvrij := 180000, vorderingen := [(t, 70000)] }; let na (t : Loontegenvordering) := ((v t).achterstand (Datum.nr ⟨2026, 7, 1⟩) 20000).verhoging (Datum.nr ⟨2026, 7, 7⟩)
    na .schade = 5 * 210000 ∧ na .andere = 5 * 280000 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
