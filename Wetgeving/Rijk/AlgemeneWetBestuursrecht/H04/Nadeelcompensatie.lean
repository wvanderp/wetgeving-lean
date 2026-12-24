import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, titel 4.5 (art. 4:126–4:131): nadeelcompensatie

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Bedragen zijn hele euro's.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-- De feiten voor een vergoeding van rechtmatig veroorzaakte schade (art. 4:126). -/
@[artikel "4:126"]
structure Nadeel where
  /-- Lid 1: rechtmatige uitoefening van een publiekrechtelijke bevoegdheid of taak. -/
  rechtmatigePubliekeTaak : Bool
  schade : Nat
  /-- Lid 1: het deel dat binnen het normale maatschappelijke risico valt (oordeel). -/
  normaalRisico : Nat
  /-- Lid 1: treft de benadeelde in vergelijking met anderen onevenredig zwaar (oordeel). -/
  onevenredigZwaar : Bool
  /-- Lid 2: het deel dat voor eigen rekening blijft: risico aanvaard (a), schade niet beperkt (b), anderszins toe te
  rekenen (c) of anderszins verzekerd (d). -/
  eigenRekening : Nat := 0
  /-- Lid 3: voordeel uit dezelfde gebeurtenis. -/
  voordeel : Nat := 0
  gevraagd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:126 lid 1–3: de vergoeding. Het bestuursorgaan mag haar ook in een andere vorm geven (lid 4); dan is dit de
waarde. Het voordeel gaat hier van de schade af voordat het normale risico eraf gaat. De volgorde maakt voor deze
aftreksom niet uit; wel als het normale risico een percentage van de schade is. -/
@[artikel "4:126" 1, artikel "4:126" 2, artikel "4:126" 3, artikel "4:126" 4]
def Nadeel.vergoeding (n : Nadeel) : Nat :=
  if n.gevraagd && n.rechtmatigePubliekeTaak && n.onevenredigZwaar
  then n.schade - n.voordeel - n.eigenRekening - n.normaalRisico else 0

/-- Schade binnen het normale maatschappelijke risico wordt niet vergoed. -/
theorem art4_126_normaalRisico (n : Nadeel) (h : n.schade ≤ n.normaalRisico) : n.vergoeding = 0 := by
  unfold Nadeel.vergoeding; split <;> omega

/-- Schade door onrechtmatig handelen valt buiten deze titel; daarvoor is titel 8.4 er. -/
theorem art4_126_alleenRechtmatig (n : Nadeel) (h : n.rechtmatigePubliekeTaak = false) : n.vergoeding = 0 := by
  simp [Nadeel.vergoeding, h]

/-- De extra inhoud van de aanvraag (art. 4:127), naast die van art. 4:2. -/
@[artikel "4:127"]
structure Art4_127_Aanvraag where
  /-- a -/
  gebeurtenis : Bool
  /-- b: de aard van de schade. -/
  aardSchade : Bool
  /-- b: bedrag en specificatie. -/
  bedragEnSpecificatie : Bool
  /-- b: bedrag en specificatie zijn redelijkerwijs mogelijk. -/
  bedragMogelijk : Bool := true
  deriving DecidableEq, Repr

@[artikel "4:127"]
def Art4_127_Aanvraag.volledig (a : Art4_127_Aanvraag) : Bool :=
  a.gebeurtenis && a.aardSchade && (a.bedragEnSpecificatie || !a.bedragMogelijk)

/-- Art. 4:128: het recht dat voor de behandeling mag worden geheven: alleen bij wettelijk voorschrift, en ten hoogste
€ 500. Voor de centrale overheid kan dat voorschrift een (ministeriële regeling krachtens een) algemene maatregel van
bestuur zijn (lid 2). -/
@[artikel "4:128" 1, artikel "4:128" 2]
def art4_128_recht (bijVoorschrift : Option Nat) : Nat := min (bijVoorschrift.getD 0) 500

/-- Wat naast de vergoeding wordt betaald (art. 4:129). -/
@[artikel "4:129"]
structure Art4_129_Bijkomend where
  /-- a: redelijke kosten om schade te voorkomen of beperken. -/
  schadebeperking : Nat := 0
  /-- b: redelijke kosten van beroepsmatige rechtsbijstand of andere deskundigen. -/
  deskundigen : Nat := 0
  /-- c: het betaalde recht. -/
  betaaldRecht : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:129: alles wat wordt vergoed, zonder de rente (onder d). Zonder toegekende vergoeding is er ook geen recht op
deze kosten. `toegekend` is los van het bedrag, omdat een vergoeding ook in natura kan zijn. -/
@[artikel "4:129"]
def art4_129_totaal (toegekend : Bool) (n : Nadeel) (b : Art4_129_Bijkomend) : Nat :=
  if toegekend then n.vergoeding + b.schadebeperking + b.deskundigen + b.betaaldRecht else 0

/-- Art. 4:129 onder d: de wettelijke rente loopt vanaf de ontvangst van de aanvraag, of vanaf het ontstaan van de
schade als dat later is. -/
@[artikel "4:129"]
def art4_129_d_renteVanaf (ontvangen schadeOntstaan : Dag) : Dag := max ontvangen schadeOntstaan

/-- De adviescommissie bij nadeelcompensatie (art. 4:130 lid 1). -/
@[artikel "4:130"]
inductive Art4_130_Commissie where
  | geen
  /-- De voorzitter of het enige lid hoort bij het bestuursorgaan of werkt onder zijn verantwoordelijkheid. -/
  | intern
  | onafhankelijk
  deriving DecidableEq, Repr

/-- Art. 4:130 lid 1 en 2: de termijn, en de langste verdaging die eenmaal mogelijk is. Lid 2 spreekt van een commissie
die "is ingeschakeld", lid 1 van een die "is ingesteld"; hier is dat hetzelfde. -/
@[artikel "4:130" 1, artikel "4:130" 2]
def art4_130_termijn (c : Art4_130_Commissie) : AlgemeneTermijnenwet.Termijnduur :=
  if c == .onafhankelijk then .maanden 6 else .weken 8

/-- Art. 4:130: de laatste dag om te beslissen. `andersBepaald` is de laatste dag volgens een wettelijk voorschrift. De
verdaging duurt hier de volle termijn; korter mag. `onherroepelijk`: lid 3, de aanhouding tot het schadebesluit
onherroepelijk is; daarna loopt hier de gewone termijn. Het artikel zegt niet hoeveel tijd er na de aanhouding is. -/
@[artikel "4:130" 1, artikel "4:130" 2, artikel "4:130" 3]
def art4_130_uitersteDag (andersBepaald : Option Dag) (c : Art4_130_Commissie) (ontvangen : Dag) (verdaagd : Bool)
    (onherroepelijk : Option Dag := none) : Option Dag :=
  andersBepaald <|> do
    let eerste ← AlgemeneTermijnenwet.einddag (max ontvangen (onherroepelijk.getD 0)) (art4_130_termijn c)
    if verdaagd then AlgemeneTermijnenwet.einddag eerste (art4_130_termijn c) else some eerste

/-- Aanvraag op 9 februari 2024: zonder commissie uiterlijk vrijdag 5 april beslissen, met een
onafhankelijke commissie uiterlijk 9 augustus. -/
example : (art4_130_uitersteDag none .geen (Datum.nr ⟨2024, 2, 9⟩) false).map Kalender.datumVan = some ⟨2024, 4, 5⟩ ∧
    (art4_130_uitersteDag none .onafhankelijk (Datum.nr ⟨2024, 2, 9⟩) false).map Kalender.datumVan =
      some ⟨2024, 8, 9⟩ := by
  set_option maxRecDepth 8000 in decide

/-- Verjaring van de aanspraak (art. 4:131). -/
@[artikel "4:131"]
structure Art4_131_Feiten where
  /-- Lid 1: bekend met de schade en met het verantwoordelijke bestuursorgaan. -/
  bekend : Option Dag
  /-- Lid 1: de schade is veroorzaakt. -/
  veroorzaakt : Dag
  /-- Lid 2: de schade komt door een besluit waartegen beroep openstaat; de dag waarop het onherroepelijk werd, of
  `none` als het dat nog niet is. -/
  besluit : Option (Option Dag) := none
  deriving DecidableEq, Repr

/-- Art. 4:131 lid 1 en 2: de laatste dag van de termijn van vijf jaar, of `none` als zij nog niet loopt. -/
@[artikel "4:131" 1, artikel "4:131" 2]
def Art4_131_Feiten.vijfJaar (f : Art4_131_Feiten) : Option Dag :=
  match f.bekend, f.besluit with
  | none, _ | _, some none => none
  | some b, none => some (jarenLater b 5)
  | some b, some (some o) => some (jarenLater (max b o) 5)

/-- Art. 4:131: het bestuursorgaan kan de aanvraag wegens tijdsverloop afwijzen: na vijf jaar bekendheid, en in elk
geval twintig jaar nadat de schade is veroorzaakt. Het blijft een bevoegdheid ("kan"). Lid 2 noemt alleen de termijn van
vijf jaar, dus een lang slepende procedure houdt de twintig jaar niet tegen. -/
@[artikel "4:131" 1, artikel "4:131" 2]
def Art4_131_Feiten.magAfwijzen (f : Art4_131_Feiten) (aanvraag : Dag) : Bool :=
  f.vijfJaar.any (· < aanvraag) || decide (jarenLater f.veroorzaakt 20 < aanvraag)

/-- Zolang het besluit niet onherroepelijk is, kan alleen de termijn van twintig jaar de aanvraag tegenhouden. -/
theorem art4_131_lid2_nietOnherroepelijk (b : Option Dag) (v a : Dag) (h : a ≤ jarenLater v 20) :
    Art4_131_Feiten.magAfwijzen ⟨b, v, some none⟩ a = false := by
  have : ¬ jarenLater v 20 < a := Nat.not_lt.2 h
  cases b <;> simp [Art4_131_Feiten.magAfwijzen, Art4_131_Feiten.vijfJaar, this]

end Wetgeving.Awb
