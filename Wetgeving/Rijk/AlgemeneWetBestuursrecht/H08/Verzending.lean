import Basis.Verwijzing
import Basis.Tijd

/-!
# Awb, afdeling 8.1.7: verzending van stukken door de griffier

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:37–8:40. Art. 8:36g en 8:40a staan in
`DigitaalProcederen.lean`.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Wat de griffier verzendt (art. 8:37). -/
@[artikel "8:37" 1]
inductive Griffiestuk where
  | oproeping
  /-- Uitnodiging voor de zitting. -/
  | uitnodigingZitting
  /-- De vraag of een partij van haar recht om te worden gehoord gebruik wil maken. -/
  | vraagHoorrecht
  /-- Afschrift van de uitspraak of van het proces-verbaal van de mondelinge uitspraak. -/
  | uitspraak
  | overig
  deriving DecidableEq, Repr

inductive Briefsoort where
  | aangetekend | gewoon
  deriving DecidableEq, Repr

/-- Art. 8:37 lid 1 en 2: per aangetekende of gewone brief, tenzij de rechter anders bepaalt. Dit geldt alleen voor wie
niet digitaal hoeft te procederen en dat ook niet doet; bij anderen is er geen brief (`none`). -/
@[artikel "8:37" 1, artikel "8:37" 2]
def art8_37_brief (procedeertOpPapier : Bool) (andersBepaald : Option Briefsoort) (s : Griffiestuk) :
    Option Briefsoort :=
  if procedeertOpPapier then some (andersBepaald.getD (if s == .overig then .gewoon else .aangetekend)) else none

/-- Art. 8:37 lid 3: elke brief vermeldt de datum van verzending; daar begint menige termijn. -/
@[artikel "8:37" 3]
def art8_37_lid3_briefInOrde (datumVerzendingVermeld : Bool) : Bool := datumVerzendingVermeld

/-- Een aangetekende brief die terugkomt (art. 8:38). -/
@[artikel "8:38"]
structure Teruggekomen where
  verzonden : Dag
  /-- De dagen waarop de geadresseerde in de basisregistratie personen op het vermelde adres stond. -/
  ingeschrevenOp : Dag → Bool
  /-- Het adres kan worden verbeterd. -/
  verbeteringMogelijk : Bool

vereist WetBasisregistratiePersonen voor Teruggekomen omdat "art. 8:38 lid 1: de inschrijving op een adres"

/-- Wat de griffier dan doet (art. 8:38). -/
@[artikel "8:38"]
inductive Hernieuwd where
  /-- Lid 1: hetzelfde adres, gewone brief. -/
  | gewoneBrief
  /-- Lid 2: opnieuw aangetekend, zo mogelijk op het verbeterde adres. -/
  | aangetekend (adresVerbeterd : Bool)
  deriving DecidableEq, Repr

/-- Art. 8:38 lid 1 en 2. Het adres klopte als de geadresseerde er stond ingeschreven op de dag van verzending of op een
dag tot en met een week daarna. -/
@[artikel "8:38" 1, artikel "8:38" 2]
def Teruggekomen.vervolg (t : Teruggekomen) : Hernieuwd :=
  if (List.range (weken 1 + 1)).any fun n => t.ingeschrevenOp (t.verzonden + n) then .gewoneBrief
  else .aangetekend t.verbeteringMogelijk

/-- Een processtuk dat naar partijen moet (art. 8:39). -/
@[artikel "8:39"]
structure Doorzendstuk where
  /-- Lid 1: de rechter besliste anders op grond van art. 8:29 of 8:32. -/
  afgeschermd : Bool := false
  /-- Lid 1: het stuk is zelf voorwerp van een Woo-verzoek. -/
  gevraagdeWooStuk : Bool := false
  /-- Lid 2: zeer omvangrijk of moeilijk te vermenigvuldigen. -/
  omvangrijkOfMoeilijk : Bool := false
  /-- Lid 2: hoeveel dagen het dan ter griffie ter inzage ligt, als dat aan partijen is gemeld. -/
  inzagedagen : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 8:39 lid 1: moet de griffier het stuk aan partijen sturen of ter inzage leggen? -/
@[artikel "8:39" 1]
def Doorzendstuk.voorPartijen (s : Doorzendstuk) : Bool := !s.afgeschermd && !s.gevraagdeWooStuk

/-- Art. 8:39 lid 1 en 2: de griffier deed wat hij moest. In plaats van toezending volstaat inzage van ten minste een
week, maar alleen bij omvangrijke of moeilijk te vermenigvuldigen stukken. -/
@[artikel "8:39" 1, artikel "8:39" 2]
def Doorzendstuk.voldaan (s : Doorzendstuk) (toegezonden : Bool) : Bool :=
  !s.voorPartijen || toegezonden || (s.omvangrijkOfMoeilijk && s.inzagedagen.any fun n => decide (weken 1 ≤ n))

/-- Art. 8:39 lid 3: partijen kunnen van stukken die alleen ter inzage liggen afschriften krijgen, tegen kosten. -/
@[artikel "8:39" 3]
def art8_39_lid3_afschrift (terInzageGelegd kostenVoldaan : Bool) : Bool := terInzageGelegd && kostenVoldaan

vereist WetTarievenInStrafzaken voor art8_39_lid3_afschrift omdat "de kosten van een afschrift"

/-- Art. 8:40: hebben twee of meer personen samen één beroepschrift ingediend, dan mag alles naar de eerstgenoemde. De
ontvangers in de volgorde van het beroepschrift. -/
@[artikel "8:40"]
def art8_40_verzendingVolstaat {P : Type} [DecidableEq P] (indieners ontvangers : List P) : Bool :=
  match indieners with
  | [] => true
  | eerste :: _ => ontvangers.contains eerste || indieners.all ontvangers.contains

/-- Alleen de tweede ondertekenaar aanschrijven is niet genoeg. -/
example : art8_40_verzendingVolstaat ["A", "B"] ["A"] = true ∧ art8_40_verzendingVolstaat ["A", "B"] ["B"] = false := by
  decide

end Wetgeving.Awb
