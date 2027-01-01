import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoonbetaling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DringendeReden

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: gedeelde begrippen over het einde van de arbeidsovereenkomst

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Hier staat alleen wat meer artikelen van afdeling 9 tot en met 11 delen: een dienstverband, de namen van de gronden voor opzegging, en wanneer arbeidsovereenkomsten elkaar opvolgen.

**Lezingen.**
1. *Tussenpoos van ten hoogste zes maanden.* De tussenpoos begint op de dag na de laatste dag van de eerdere overeenkomst en duurt tot de ingang van de latere. Precies zes maanden is nog goed. Andere lezing: tellen vanaf de dag waarop de latere overeenkomst is gesloten.
2. *Opvolgen.* Een overeenkomst die ingaat terwijl de eerdere nog loopt, volgt haar niet op. Andere lezing: dan is de tussenpoos nul.
3. *Aangegaan voor een periode van zoveel maanden.* Dat is de afgesproken periode, niet de tijd die de overeenkomst echt duurde. Is het einde niet op een kalenderdatum gesteld, dan is zij niet voor zo'n periode aangegaan.
4. *De keten.* Twee overeenkomsten van dezelfde partijen volgen elkaar ook op als de werknemer daartussen voor een ander werkte, mits de tussenpoos kort genoeg is.

**Invoer.** Of werkgevers "ten aanzien van de verrichte arbeid redelijkerwijze geacht moeten worden elkaars opvolger te zijn".
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Een dienstverband -/

/-- Voor welke tijd een arbeidsovereenkomst is aangegaan (art. 7:667 lid 1 en 6 en 7:668 lid 2 onder a). -/
@[artikel "7:667" 1, artikel "7:667" 6, artikel "7:668" 2]
inductive Dienstduur where
  | onbepaald
  /-- "de tijd … bij overeenkomst of bij de wet aangegeven", met een kalenderdatum als laatste dag. -/
  | totEnMet (laatste : Dag)
  /-- Voor bepaalde tijd, maar tot "een tijdstip dat niet op een kalenderdatum is gesteld", zoals het einde van een project. `schriftelijk`: dat is bij het aangaan schriftelijk overeengekomen. `laatste`: de dag waarop het zover bleek; `none`: nog niet bekend. -/
  | nietKalender (schriftelijk : Bool) (laatste : Option Dag)
  deriving DecidableEq, Repr

/-- De laatste dag van de tijd waarvoor de overeenkomst is aangegaan. -/
@[artikel "7:667" 1]
def Dienstduur.laatste : Dienstduur → Option Dag
  | .onbepaald => none
  | .totEnMet l => some l
  | .nietKalender _ l => l

/-- Eén arbeidsovereenkomst in de tijd. -/
@[artikel "7:667" 1, artikel "7:667" 3, artikel "7:667" 4, artikel "7:667" 5]
structure Arbeidscontract where
  /-- De eerste dag van het dienstverband. -/
  ingang : Dag
  /-- De dag waarop de overeenkomst tot stand kwam. -/
  aangegaan : Dag := ingang
  duur : Dienstduur := .onbepaald
  /-- Voor wie schriftelijk is overeengekomen dat hij tussentijds kan opzeggen (art. 7:667 lid 3). -/
  tussentijds : List Arbeidspartij := []
  /-- De laatste dag, als zij anders is geëindigd dan door het verstrijken van de afgesproken tijd. -/
  andersGeeindigd : Option Dag := none
  /-- De werkgever; elke werkgever van de werknemer heeft een eigen nummer. -/
  werkgever : Nat := 0
  deriving DecidableEq, Repr

/-- Is de overeenkomst voor bepaalde tijd aangegaan? -/
@[artikel "7:667" 1]
def Arbeidscontract.bepaaldeTijd (d : Arbeidscontract) : Bool := d.duur != .onbepaald

/-- De laatste dag van het dienstverband; `none`: dat is nog niet bekend. -/
@[artikel "7:667" 1]
def Arbeidscontract.laatsteDag (d : Arbeidscontract) : Option Dag := match d.andersGeeindigd with
  | some e => some e
  | none => d.duur.laatste

/-- Loopt het dienstverband op dag `op`? -/
@[artikel "7:667" 1]
def Arbeidscontract.loopt (d : Arbeidscontract) (op : Dag) : Bool := decide (d.ingang ≤ op) && d.laatsteDag.all (op ≤ ·)

/-- Is zij aangegaan voor `n` maanden of langer? -/
@[artikel "7:668" 2, artikel "7:668a" 3]
def Arbeidscontract.voorMinstens (d : Arbeidscontract) (n : Nat) : Bool := match d.duur with
  | .totEnMet l => decide (maandenVanaf d.ingang n ≤ l)
  | _ => false

/-- Is zij aangegaan voor ten hoogste `n` maanden? -/
@[artikel "7:668a" 3]
def Arbeidscontract.voorHoogstens (d : Arbeidscontract) (n : Nat) : Bool := match d.duur with
  | .totEnMet l => decide (l ≤ maandenVanaf d.ingang n)
  | _ => false

/-- Is zij aangegaan "voor een periode korter dan" `n` maanden? -/
@[artikel "7:668" 2]
def Arbeidscontract.voorKorterDan (d : Arbeidscontract) (n : Nat) : Bool := match d.duur with
  | .totEnMet l => decide (l < maandenVanaf d.ingang n)
  | _ => false

/-- **Een halfjaarcontract loopt van 1 januari tot en met 30 juni.** Dat is zes maanden of langer en ook ten hoogste zes maanden; een dag eerder is het korter dan zes, een dag later is het meer. Een contract voor de duur van een project valt onder geen van de drie. -/
theorem Arbeidscontract.zesMaanden : let tot (d : Datum) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet d.nr }
    let drie (d : Arbeidscontract) := (d.voorMinstens 6, d.voorHoogstens 6, d.voorKorterDan 6)
    drie (tot ⟨2026, 6, 29⟩) = (false, true, true) ∧ drie (tot ⟨2026, 6, 30⟩) = (true, true, false) ∧ drie (tot ⟨2026, 7, 1⟩) = (true, false, false) ∧
    drie { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .nietKalender true (some (Datum.nr ⟨2026, 6, 30⟩)) } = (false, false, false) := by decide +kernel

/-- **De feitelijke laatste dag gaat voor de afgesproken dag**, en op die laatste dag loopt het dienstverband nog. -/
theorem Arbeidscontract.feitelijkEinde (i e f : Dag) (h : i ≤ f) : let d : Arbeidscontract := { ingang := i, duur := .totEnMet e, andersGeeindigd := some f }
    d.laatsteDag = some f ∧ d.loopt f = true ∧ d.loopt (f + 1) = false ∧ { d with andersGeeindigd := none }.laatsteDag = some e ∧ ({ ingang := i } : Arbeidscontract).loopt f = true := by
  simp [Arbeidscontract.laatsteDag, Arbeidscontract.loopt, Dienstduur.laatste]
  omega

/-! ## Gronden voor opzegging -/

/-- De redelijke gronden van art. 7:669 lid 3, alleen bij naam. -/
@[artikel "7:669" 3]
inductive RedelijkeOntslaggrond where
  /-- a: vervallen van arbeidsplaatsen. -/
  | a
  /-- b: langdurige ziekte of gebreken. -/
  | b
  /-- c: bij regelmaat niet kunnen werken door ziekte of gebreken. -/
  | c
  /-- d: ongeschiktheid anders dan door ziekte of gebreken. -/
  | d
  /-- e: verwijtbaar handelen of nalaten. -/
  | e
  /-- f: een ernstig gewetensbezwaar. -/
  | f
  /-- g: een verstoorde arbeidsverhouding. -/
  | g
  /-- h: andere omstandigheden. -/
  | h
  /-- i: een combinatie. -/
  | i
  deriving DecidableEq, Repr

/-- Art. 7:669 lid 3 onder i: de gronden die kunnen worden gecombineerd, "de onderdelen c tot en met e, g en h". -/
@[artikel "7:669" 3]
def RedelijkeOntslaggrond.combineerbaar : RedelijkeOntslaggrond → Bool
  | .c | .d | .e | .g | .h => true
  | .a | .b | .f | .i => false

/-- **Bedrijfseconomisch ontslag, langdurige ziekte en een gewetensbezwaar doen niet mee in een combinatie**, en een combinatie kan niet zelf weer een onderdeel zijn. -/
theorem art7_669_lid3_combinatie (grond : RedelijkeOntslaggrond) : grond.combineerbaar = false ↔ grond = .a ∨ grond = .b ∨ grond = .f ∨ grond = .i := by cases grond <;> decide

/-- De gevallen waarin de werkgever zonder schriftelijke instemming kan opzeggen (art. 7:671 lid 1 onder a tot en met h), alleen bij naam. -/
@[artikel "7:671" 1, artikel "7:667" 4]
inductive OpzegrouteZonderInstemming where
  /-- a: met toestemming als bedoeld in art. 7:671a. -/
  | toestemming
  /-- b -/
  | proeftijd
  /-- c: art. 7:677 lid 1. -/
  | dringendeReden
  /-- d: diensten in het huishouden. -/
  | huishouden
  /-- e -/
  | bestuurder
  /-- f -/
  | geestelijkAmbt
  /-- g: art. 7:669 lid 4. -/
  | leeftijd
  /-- h: bijzondere school of instelling. -/
  | grondslag
  deriving DecidableEq, Repr

/-! ## Elkaar opvolgen -/

/-- Wanneer arbeidsovereenkomsten "elkaar met tussenpozen van ten hoogste zes maanden hebben opgevolgd", ook bij opvolgende werkgevers (art. 7:667 lid 4 en 5, 7:668a lid 1 en 2, 7:673 lid 4 onder b en 7:691 lid 4 en 5). -/
@[artikel "7:667" 4, artikel "7:667" 5, artikel "7:668a" 1, artikel "7:668a" 2, artikel "7:673" 4, artikel "7:691" 4, artikel "7:691" 5]
structure Opvolgmaat where
  /-- De langste tussenpoos, in maanden. -/
  tussenpoos : Nat := 6
  /-- Werkgevers die geacht moeten worden "elkaars opvolger te zijn", ongeacht of de een wist wat de werknemer bij de ander deed. De volgorde in een paar maakt niet uit. -/
  opvolgers : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Zijn dit dezelfde werkgever of elkaars opvolgers? -/
@[artikel "7:667" 5, artikel "7:668a" 2]
def Opvolgmaat.verwant (m : Opvolgmaat) (a b : Nat) : Bool := a == b || m.opvolgers.contains (a, b) || m.opvolgers.contains (b, a)

/-- De laatste dag waarop een volgende overeenkomst kan ingaan na een tussenpoos van ten hoogste `maanden` maanden. -/
@[artikel "7:667" 4, artikel "7:668a" 1]
def uiterlijkeOpvolging (laatsteDag : Dag) (maanden : Nat) : Dag := termijnEindeMaanden laatsteDag maanden + 1

/-- Heeft `later` de overeenkomst `eerder` opgevolgd, "aansluitend of na een tussenpoos van ten hoogste" zoveel maanden? -/
@[artikel "7:667" 4, artikel "7:667" 5, artikel "7:668a" 1, artikel "7:668a" 2]
def Opvolgmaat.volgtOp (m : Opvolgmaat) (eerder later : Arbeidscontract) : Bool := m.verwant eerder.werkgever later.werkgever && match eerder.laatsteDag with
  | none => false
  | some e => decide (e < later.ingang) && decide (later.ingang ≤ uiterlijkeOpvolging e m.tussenpoos)

/-- De reeks van elkaar opvolgende overeenkomsten die met `laatste` eindigt. `eerdere`: alle eerdere overeenkomsten van de werknemer, op volgorde van ingang. `dienst`: waar het dienstverband in `α` staat. -/
@[artikel "7:668a" 1, artikel "7:673" 4]
def Opvolgmaat.reeks {α : Type} (m : Opvolgmaat) (dienst : α → Arbeidscontract) (eerdere : List α) (laatste : α) : List α :=
  eerdere.foldr (fun v rij => if rij.any fun l => m.volgtOp (dienst v) (dienst l) then v :: rij else rij) [laatste]

/-- **Zes maanden ertussen is een keten, zes maanden en een dag niet.** Na een contract tot en met 31 januari is 1 augustus de laatste dag waarop het volgende nog opvolgt; na 30 augustus is dat 1 maart. Is de tussenpoos verkort tot drie maanden, dan is het 1 mei. -/
theorem Opvolgmaat.tussenpoosGrens : let eerst : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 1, 31⟩) }
    let op (m : Opvolgmaat) (d : Datum) := m.volgtOp eerst { ingang := d.nr }
    op {} ⟨2026, 2, 1⟩ = true ∧ op {} ⟨2026, 8, 1⟩ = true ∧ op {} ⟨2026, 8, 2⟩ = false ∧ op { tussenpoos := 3 } ⟨2026, 5, 1⟩ = true ∧ op { tussenpoos := 3 } ⟨2026, 5, 2⟩ = false ∧
    op {} ⟨2026, 1, 31⟩ = false ∧ uiterlijkeOpvolging (Datum.nr ⟨2026, 8, 30⟩) 6 = Datum.nr ⟨2027, 3, 1⟩ := by decide +kernel

/-- **Een andere werkgever telt alleen mee als hij de opvolger is**, en dat werkt naar beide kanten. Loopt de eerdere overeenkomst nog, dan is er niets om op te volgen. -/
theorem Opvolgmaat.werkgevers (m : Opvolgmaat) (a b : Nat) (i : Dag) (l : Arbeidscontract) : m.verwant a a = true ∧ m.verwant a b = m.verwant b a ∧
    (Opvolgmaat.mk 6 [(1, 2)]).verwant 2 1 = true ∧ ({} : Opvolgmaat).verwant 1 2 = false ∧ m.volgtOp { ingang := i } l = false := by
  refine ⟨by simp [Opvolgmaat.verwant], ?_, by decide, by decide, by simp [Opvolgmaat.volgtOp, Arbeidscontract.laatsteDag, Dienstduur.laatste]⟩
  simp only [Opvolgmaat.verwant, Bool.or_assoc, Bool.or_comm (m.opvolgers.contains (a, b)), BEq.comm (a := a)]

/-- **Een baan bij een ander breekt de keten niet, een lange onderbreking wel.** Tussen twee contracten bij werkgever 0 zit werk bij werkgever 1. Dat telt pas mee als 0 en 1 elkaars opvolger zijn, en dan kan het ook de brug vormen over een lange onderbreking. -/
theorem Opvolgmaat.reeks_tussenwerk : let c (van tot : Datum) (w : Nat) : Arbeidscontract := { ingang := van.nr, duur := .totEnMet tot.nr, werkgever := w }
    let eerst := c ⟨2025, 1, 1⟩ ⟨2025, 6, 30⟩ 0; let ander := c ⟨2025, 7, 1⟩ ⟨2025, 12, 31⟩ 1; let snel := c ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ 0; let traag := c ⟨2026, 2, 1⟩ ⟨2026, 6, 30⟩ 0
    let rij (o : List (Nat × Nat)) (l : Arbeidscontract) := Opvolgmaat.reeks { opvolgers := o } id [eerst, ander] l
    rij [] snel = [eerst, snel] ∧ rij [(0, 1)] snel = [eerst, ander, snel] ∧ rij [] traag = [traag] ∧ rij [(0, 1)] traag = [eerst, ander, traag] := by decide +kernel

/-! ## Weinig uren onder de achttien -/

/-- De gewerkte tijd in een periode, waaruit "de gemiddelde omvang" van de arbeid volgt (art. 7:668a lid 11 en 7:673 lid 4 onder a). -/
@[artikel "7:668a" 11, artikel "7:673" 4]
structure Gewerkteomvang where
  minuten : Nat
  dagen : Nat
  deriving DecidableEq, Repr

/-- Bedroeg de gemiddelde omvang "ten hoogste twaalf uur per week"? -/
@[artikel "7:668a" 11, artikel "7:673" 4]
def Gewerkteomvang.hoogstensTwaalfUur (g : Gewerkteomvang) : Bool := decide (g.minuten * 7 ≤ 12 * 60 * g.dagen)

/-- De dag waarop iemand achttien jaar wordt. -/
@[artikel "7:668a" 11, artikel "7:673" 4]
def dagAchttien (geboren : Datum) : Dag := let d := geboren.plusJaren 18; if geboren.leeftijdBereikt d 18 then d.nr else d.nr + 1

/-- **Gemiddeld precies twaalf uur per week is nog weinig, een minuut meer niet.** Wie op 29 februari is geboren, wordt in een gewoon jaar op 1 maart achttien. -/
theorem weinigUren_grenzen : (Gewerkteomvang.mk (4 * 720) 28).hoogstensTwaalfUur = true ∧ (Gewerkteomvang.mk (4 * 720 + 1) 28).hoogstensTwaalfUur = false ∧
    dagAchttien ⟨2008, 2, 29⟩ = Datum.nr ⟨2026, 3, 1⟩ ∧ dagAchttien ⟨2008, 7, 15⟩ = Datum.nr ⟨2026, 7, 15⟩ := by decide +kernel

end Wetgeving.BurgerlijkWetboek
