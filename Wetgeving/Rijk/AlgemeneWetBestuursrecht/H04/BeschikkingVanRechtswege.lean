import Basis.Verwijzing
import Basis.Tijd

/-!
# Algemene wet bestuursrecht

Bron: BWBR0005537, versie 1 januari 2024, geldend op 9 februari 2024.
https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/

De termijnberekeningen gebruiken dagnummers. Waar de Algemene termijnenwet een einddag
kan verschuiven, kan de aanroeper een kalendercorrectie meegeven.
-/

namespace Wetgeving.Awb

/-- Awb 4:20a: een wettelijk voorschrift bepaalt of § 4.1.3.3 van toepassing is.
Bij toepassing geldt § 4.1.3.2 niet. -/
@[artikel "4:20a"]
def art4_20a_sluitGewoneDwangsomUit (fictieVanToepassing : Bool) : Bool :=
  fictieVanToepassing

/-- Awb 4:20b leden 1–2: een van rechtswege gegeven beschikking, met de toepasselijke
laatste dag van de beslistermijn als basis voor de verdere termijnen. -/
structure BeschikkingVanRechtswege where
  uitersteBeslisdatum : Dag
  deriving DecidableEq, Repr

/-- Awb 4:20b leden 1–2: als de regeling van toepassing is, ontstaat de beschikking
na de laatste beslisdag bij gebrek aan een tijdig genomen én bekendgemaakt reëel besluit.
`bekendgemaakt` is de dag van rechtsgeldige bekendmaking van dat besluit op de aanvraag. -/
@[artikel "4:20b"]
def art4_20b_beschikking (fictieVanToepassing : Bool) (uiterste nu : Dag)
    (bekendgemaakt : Option Dag) : Option BeschikkingVanRechtswege :=
  if fictieVanToepassing && decide (uiterste < nu) &&
      !(bekendgemaakt.any (fun d => decide (d ≤ uiterste))) then
    some ⟨uiterste⟩
  else none

/-- Awb 4:20b lid 1: de beschikking is gegeven op de dag na de laatste beslisdag. -/
def BeschikkingVanRechtswege.gegeven (b : BeschikkingVanRechtswege) : Dag :=
  b.uitersteBeslisdatum + 1

/-- Awb 4:20b lid 3: inwerkingtreding op de derde dag na de laatste beslisdag. -/
def BeschikkingVanRechtswege.inWerking (b : BeschikkingVanRechtswege) : Dag :=
  b.uitersteBeslisdatum + 3

/-- Awb 4:20c lid 1: bekendmaking binnen twee weken na verlening van rechtswege. -/
@[artikel "4:20c"]
def art4_20c_uitersteBekendmaking (b : BeschikkingVanRechtswege)
    (corrigeerEinddag : Dag → Dag := id) : Dag :=
  corrigeerEinddag (b.gegeven + weken 2)

/-- Awb 4:20c leden 1–2: tijdige bekendmaking met vermelding van de verlening
van rechtswege. De vermelding is ook verplicht bij mededeling van de beschikking. -/
@[artikel "4:20c"]
def art4_20c_tijdigBekendgemaakt (b : BeschikkingVanRechtswege) (dag : Dag)
    (vermeldtVanRechtswege : Prop) (corrigeerEinddag : Dag → Dag := id) : Prop :=
  b.gegeven ≤ dag ∧ dag ≤ art4_20c_uitersteBekendmaking b corrigeerEinddag ∧
    vermeldtVanRechtswege

/-- Awb 4:20d leden 1 en 3: mogelijke eerste dwangsomdag na een geldige
ingebrekestelling door de aanvrager. `bekendgemaakt` geeft de dag van een
bekendmaking overeenkomstig 4:20c lid 2, indien die heeft plaatsgevonden.
De uitzonderingen wegens onredelijk late ingebrekestelling en ontbreken van
belanghebbendheid volgen uit art. 4:17 lid 6 onder a en b. -/
@[artikel "4:20d"]
def art4_20d_eersteDwangsomdag (b : BeschikkingVanRechtswege) (ingebrekestelling : Dag)
    (bekendgemaakt : Option Dag) (onredelijkLaat belanghebbende : Bool)
    (corrigeerEinddag : Dag → Dag := id) : Option Dag :=
  let eerste := corrigeerEinddag (ingebrekestelling + weken 2)
  if decide (art4_20c_uitersteBekendmaking b corrigeerEinddag < ingebrekestelling) &&
      !onredelijkLaat && belanghebbende &&
      !(bekendgemaakt.any (fun dag => decide (dag < eerste))) then
    some eerste
  else none

/-- Awb 4:20d lid 2 jo. 4:17 leden 1–2: het bedrag in euro voor het vastgestelde
aantal dwangsomdagen. Elke tariefschijf duurt ten hoogste veertien dagen. -/
@[artikel "4:20d"]
def art4_20d_dwangsom (dagen : Nat) : Nat :=
  23 * min dagen 14 + 35 * min (dagen - 14) 14 + 45 * min (dagen - 28) 14

/-- Awb 4:20e: voorschriften die krachtens wettelijk voorschrift of beleidsregel
altijd in de beschikking worden opgenomen gelden ook bij verlening van rechtswege. -/
@[artikel "4:20e"]
def art4_20e_voorschriften {V : Type} (steedsOpgenomen : V → Prop) (v : V) : Prop :=
  steedsOpgenomen v

/-- Awb 4:20f leden 1–2: na bekendmaking kan het bestuursorgaan binnen zes weken
voorschriften toevoegen of de beschikking intrekken voor zover dat noodzakelijk is
ter voorkoming van ernstige gevolgen voor het algemeen belang. -/
@[artikel "4:20f"]
def art4_20f_kanIngrijpen (bekendgemaakt ingreep : Dag) (noodzakelijk : Prop)
    (corrigeerEinddag : Dag → Dag := id) : Prop :=
  bekendgemaakt ≤ ingreep ∧ ingreep ≤ corrigeerEinddag (bekendgemaakt + weken 6) ∧ noodzakelijk

/-- Awb 4:20f lid 3: schade die door de ingreep van lid 1 is veroorzaakt komt voor vergoeding
door het bestuursorgaan in aanmerking. -/
@[artikel "4:20f"]
def art4_20f_schadeVergoeden (ingreepOpGrondVanLid1 schadeDoorIngreep : Prop) : Prop :=
  ingreepOpGrondVanLid1 ∧ schadeDoorIngreep

example : art4_20b_beschikking true 56 56 none = none := by decide
example : art4_20b_beschikking true 56 57 (some 56) = none := by decide
example : (art4_20b_beschikking true 56 57 (some 57)).map
    (fun b => (b.gegeven, b.inWerking, art4_20c_uitersteBekendmaking b)) = some (57, 59, 71) := by
  decide
example : art4_20d_eersteDwangsomdag ⟨56⟩ 71 none false true = none := by decide
example : art4_20d_eersteDwangsomdag ⟨56⟩ 72 none false true = some 86 := by decide
example : art4_20d_dwangsom 60 = 1442 := by decide

end Wetgeving.Awb
