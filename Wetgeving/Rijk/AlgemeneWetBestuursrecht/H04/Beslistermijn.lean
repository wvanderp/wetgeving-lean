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

/-- Awb 4:13 lid 1: bij een wettelijke beslistermijn geldt die termijn. Anders geldt een
redelijke termijn, waarvan de duur een oordeel in het concrete dossier is. -/
@[artikel "4:13"]
def art4_13_beslisduur (wettelijk : Option Nat) (redelijk : Nat) : Nat :=
  wettelijk.getD redelijk

/-- Awb 4:14 leden 1–2: bij verwachte overschrijding van de wettelijke termijn is een
mededeling vereist als het bestuursorgaan na afloop bevoegd blijft. De mededeling
noemt een zo kort mogelijke nadere termijn en wijzigt de wettelijke termijn zelf niet. -/
@[artikel "4:14" 1, artikel "4:14" 2]
def art4_14_lid1_mededelingVereist
    (wettelijkeTermijnKanNietWordenGehaald bevoegdheidBlijft : Prop) : Prop :=
  wettelijkeTermijnKanNietWordenGehaald ∧ bevoegdheidBlijft

/-- Awb 4:14 lid 3: zonder wettelijke termijn vereist een verwachte overschrijding
van acht weken binnen die acht weken een mededeling met een redelijke nadere termijn. -/
@[artikel "4:14" 3]
def art4_14_lid3_mededelingVereist (wettelijk : Option Nat)
    (achtWekenKanNietWordenGehaald : Prop) : Prop :=
  wettelijk = none ∧ achtWekenKanNietWordenGehaald

/-- Awb 4:13 lid 2 en 4:14 lid 3: zonder wettelijke termijn geldt bij het ontbreken van
een tijdige beschikking én van een tijdige mededeling met redelijke termijn deze
bovengrens. Geef de toepasselijke einddag van de achtwekentermijn mee. -/
@[artikel "4:13" 2]
def art4_13_lid2_inIederGevalVerstreken (wettelijk : Option Nat) (achtWekenEinddag nu : Dag)
    (tijdigeBeschikking tijdigeMededelingMetRedelijkeTermijn : Prop) : Prop :=
  wettelijk = none ∧ achtWekenEinddag < nu ∧
    ¬ tijdigeBeschikking ∧ ¬ tijdigeMededelingMetRedelijkeTermijn

/-- Awb 4:15 leden 1–2: de toepasselijke grond voor opschorting en de dag waarop
de termijn weer loopt. `none` betekent dat de opschorting nog loopt in het dossier.
Bij lid 1 is de eerste datum de dag van de uitnodiging of mededeling. Bij lid 2
is het de eerste dag van het toepasselijke tijdvak. -/
inductive Opschorting where
  | aanvulling (uitnodiging : Dag) (hervatting : Option Dag)
  | buitenlandseInformatie (mededeling : Dag) (hervatting : Option Dag)
  | schriftelijkeInstemming (begin : Dag) (hervatting : Option Dag)
  | toerekenbareVertraging (begin : Dag) (hervatting : Option Dag)
  | overmacht (begin : Dag) (hervatting : Option Dag)
  deriving DecidableEq, Repr

/-- Awb 4:15 leden 1–2: op deze dag staat de beslisklok stil. Het tijdvak
omvat de eerste opschortingsdag en loopt tot de dag van hervatting. -/
def Opschorting.geldtOp (o : Opschorting) (dag : Dag) : Bool :=
  let (begin, hervatting) := match o with
    | .aanvulling d h | .buitenlandseInformatie d h => (d + 1, h)
    | .schriftelijkeInstemming d h | .toerekenbareVertraging d h | .overmacht d h => (d, h)
  decide (begin ≤ dag) && (hervatting.map (fun d => decide (dag < d))).getD true

/-- Awb 4:15 lid 3: bij overmacht moet zo spoedig mogelijk een mededeling volgen
met de opschorting en de termijn waarbinnen de beschikking wordt verwacht. -/
def Opschorting.beginmededelingVereist : Opschorting → Bool
  | .overmacht .. => true
  | _ => false

/-- Awb 4:15 lid 4: na afloop van deze opschortingsgronden is zo spoedig mogelijk
een mededeling aan de aanvrager vereist met de resterende beslistermijn. -/
def Opschorting.eindmededelingVereist : Opschorting → Bool
  | .buitenlandseInformatie _ h | .toerekenbareVertraging _ h | .overmacht _ h => h.isSome
  | .aanvulling .. | .schriftelijkeInstemming .. => false

/-- Awb 4:15: zoek tot en met `tot` de einddag van een termijn in kalenderdagen.
De ontvangstdag telt niet mee en overlappingen schorten een dag maar eenmaal op.
`none` betekent dat de einddag nog niet is bereikt. Een kalendercorrectie op de
gevonden einddag volgt zonodig afzonderlijk. -/
@[artikel "4:15"]
def art4_15_einddag (ontvangen : Dag) (duur : Nat) (opschortingen : List Opschorting)
    (tot : Dag) : Option Dag :=
  if duur = 0 then
    if ontvangen ≤ tot then some ontvangen else none
  else
    let dagen := List.range' (ontvangen + 1) (tot - ontvangen)
    let lopendeDagen := dagen.filter (fun dag => !(opschortingen.any (·.geldtOp dag)))
    lopendeDagen[duur - 1]?

-- Dag 10 telt, opschorting op 11–14, en dag 15 telt weer. Overlap telt één keer.
example : art4_15_einddag 9 2
    [.aanvulling 10 (some 15), .overmacht 12 (some 14)] 20 = some 15 := by decide

example : art4_15_einddag 9 2 [.aanvulling 10 none] 20 = none := by decide
example : art4_15_einddag 9 2 [.aanvulling 11 none] 20 = some 11 := by decide

end Wetgeving.Awb
