import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdeling 10.2.1: goedkeuring

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 10:25–10:32. Een art. 10:24 bestaat niet.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Welke instemming van een ander bestuursorgaan nodig is (art. 10:25 en 10:32). -/
@[artikel "10:25", artikel "10:32"]
inductive Toestemmingssoort where
  /-- Art. 10:25: nodig voor de inwerkingtreding van het besluit. -/
  | goedkeuring
  /-- Art. 10:32: nodig om het besluit te kunnen nemen. -/
  | toestemmingVooraf
  deriving DecidableEq, Repr

/-- Art. 10:32 lid 1: de afdeling geldt ook voor toestemming vooraf. Alleen daarbij kan een termijn worden gesteld
waarin het besluit moet worden genomen (lid 2). -/
@[artikel "10:32" 1, artikel "10:32" 2]
def Toestemmingssoort.termijnMogelijk : Toestemmingssoort → Bool
  | .goedkeuring => false
  | .toestemmingVooraf => true

/-- Art. 10:25: een besluit dat goedkeuring nodig heeft, treedt niet eerder in werking. -/
@[artikel "10:25"]
def art10_25_kanInWerkingTreden (goedkeuringVereist goedgekeurd : Bool) : Bool := !goedkeuringVereist || goedgekeurd

/-- Art. 10:26: goedkeuring is alleen vereist in gevallen die bij of krachtens de wet zijn bepaald. -/
@[artikel "10:26"]
def art10_26_goedkeuringsplichtGeldig (bijOfKrachtensWet : Bool) : Bool := bijOfKrachtensWet

/-- Waarom goedkeuring wordt onthouden (art. 10:27 en 10:28). -/
@[artikel "10:27", artikel "10:28"]
structure Onthouding where
  strijdMetRecht : Bool
  /-- Een grond uit de wet waarin of krachtens welke de goedkeuring is voorgeschreven. -/
  wettelijkeGrond : Bool
  /-- Art. 10:28: de rechter deed uitspraak over het besluit, of het besluit voert zo'n onherroepelijke uitspraak uit.
  -/
  rechterlijkeUitspraak : Bool := false
  /-- Art. 10:28: de rechtsgrond is in strijd met die waarop de uitspraak steunt. -/
  strijdigMetUitspraak : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:27 en 10:28: onthouding is toegestaan. Doelmatigheid alleen is geen grond, tenzij de wet die noemt. Art.
10:28 beperkt alleen rechtsgronden: op een andere wettelijke grond kan het nog. -/
@[artikel "10:27", artikel "10:28"]
def Onthouding.toegestaan (o : Onthouding) : Bool :=
  (o.strijdMetRecht && !(o.rechterlijkeUitspraak && o.strijdigMetUitspraak)) || o.wettelijkeGrond

/-- De inhoud van een goedkeuringsbesluit (art. 10:29 en 10:30). -/
@[artikel "10:29", artikel "10:30"]
inductive Goedkeuringsbesluit where
  | geheel
  /-- `strookt`: gedeeltelijke inwerkingtreding strookt met aard en inhoud van het besluit. -/
  | gedeeltelijk (strookt : Bool)
  | onthouden
  /-- Art. 10:29 lid 2: voor bepaalde tijd, onder voorwaarden, of de intrekking van een goedkeuring. -/
  | tijdelijkVoorwaardelijkOfIntrekking
  deriving DecidableEq, Repr

/-- Art. 10:29 en 10:30: het goedkeuringsbesluit is toegestaan. Bij gedeeltelijke goedkeuring of onthouding is eerst
overleg aangeboden, en de motivering gaat daarop in. -/
@[artikel "10:29" 1, artikel "10:29" 2, artikel "10:30" 1, artikel "10:30" 2]
def Goedkeuringsbesluit.toegestaan (overlegGeboden motiveringNoemtOverleg : Bool) : Goedkeuringsbesluit → Bool
  | .geheel => true
  | .gedeeltelijk strookt => strookt && overlegGeboden && motiveringNoemtOverleg
  | .onthouden => overlegGeboden && motiveringNoemtOverleg
  | .tijdelijkVoorwaardelijkOfIntrekking => false

/-- De verdaging van een besluit over goedkeuring (art. 10:31 lid 2 en 3). -/
@[artikel "10:31" 2, artikel "10:31" 3]
inductive Goedkeuringsverdaging where
  | geen
  /-- Lid 2: ten hoogste dertien weken. -/
  | weken (n : Nat)
  /-- Lid 3: ten hoogste zes maanden, als advies van een adviseur (art. 3:5) is vereist. -/
  | maanden (n : Nat) (adviesVereist : Bool)
  deriving DecidableEq, Repr

/-- Art. 10:31 lid 1–3: de laatste dag om het besluit over goedkeuring bekend te maken: dertien weken na de verzending
ter goedkeuring, met één verdaging. Een te lange of ongegronde verdaging telt tot haar maximum, of niet. Bij een ander
wettelijk voorschrift geldt dat. -/
@[artikel "10:31" 1, artikel "10:31" 2, artikel "10:31" 3]
def art10_31_uiterlijk (verzonden : Dag) (v : Goedkeuringsverdaging := .geen) (andersBepaald : Option Dag := none) :
    Option Dag :=
  andersBepaald <|> (AlgemeneTermijnenwet.einddag verzonden (.weken 13)).bind fun eerste =>
    match v with
    | .geen => some eerste
    | .weken n => some (eerste + Wetgeving.weken (min n 13))
    | .maanden n advies => some (if advies then Kalender.maandenLater eerste (min n 6) else eerste)

/-- Art. 10:31 lid 4: paragraaf 4.1.3.3 geldt overeenkomstig: zonder tijdig besluit is de goedkeuring van rechtswege
gegeven (zie `art4_20b_beschikking`). Een wettelijk voorschrift kan anders bepalen. Bij gewone aanvragen is het
omgekeerd: daar geldt de paragraaf alleen als een voorschrift dat bepaalt (art. 4:20a). -/
@[artikel "10:31" 4]
def art10_31_lid4_vanRechtswege (andersBepaald : Bool) : Bool := !andersBepaald

end Wetgeving.Awb
