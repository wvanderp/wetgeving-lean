import Basis.Verwijzing
import Wetgeving.Rijk.Wegenwet.H02.Openbaarheid

/-!
# Wegenwet, hoofdstukken III en IV: dulden en onderhouden (art. 14–17 en 50)

Bron: zie `Openbaarheid`.

APV 2:11 lid 3 laat het verbod op wegwerkzaamheden wijken voor "situaties waarin wordt voorzien
door […] de Wegenwet". De Wegenwet kent geen verbod of vergunning voor werk aan de weg; zij
regelt welk werk rechthebbende en onderhoudplichtige moeten **dulden** (art. 14 lid 3) en wie
de weg moet **onderhouden** (art. 15–17). **Interpretatie:** zij voorziet in de situatie als
het werk aan een openbare weg (art. 1 lid 1) onder een van die regels valt (`art14_art17_voorziet`):

* onderhoud of verbetering door wie de weg moet onderhouden of voor de goede staat moet zorgen;
* werk dat nodig is voor de aansluiting van een weg of uitweg (art. 14 lid 3 onder II);
* voorwerpen ten behoeve van het verkeer (art. 14 lid 3 onder III).

Art. 14 lid 3 onder I noemt "alle werken tot onderhoud of verbetering" zonder te zeggen wie ze
uitvoert. Las men dat letterlijk, dan mocht iedere voorbijganger de weg verbeteren zonder
vergunning; daarom eist het koppelpunt hier een onderhouder of zorgplichtige.
-/

namespace Wetgeving.Wegenwet

/-! ## Art. 14: duldplicht -/

/-- Verkeer over de weg of de berm (art. 14 lid 1 en 2). -/
structure Verkeer where
  opBerm : Bool := false
  /-- Lid 1: het gebruik valt buiten een beperking als bedoeld in art. 6 (uit de gesteldheid
  van de weg en het gewone gebruik, bijv. een voetpad). -/
  buitenBeperking : Bool := false
  /-- Lid 2: door omstandigheden gebillijkt (alleen voor de berm). -/
  gebillijkt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 14 lid 1 en 2: rechthebbende en onderhoudplichtige moeten het verkeer dulden. -/
@[artikel "14" 1]
def art14_lid1_lid2_dulden (w : Weg) (v : Verkeer) : Bool :=
  openbareWeg w && (if v.opBerm then v.gebillijkt else !v.buitenBeperking)

/-- ABRvS 22 november 2017 (ECLI:NL:RVS:2017:3221, toelichting APV 2:11): op een niet-openbare
weg bestaat geen duldplicht. -/
theorem art14_alleenOpenbaar (w : Weg) (v : Verkeer) (h : openbareWeg w = false) :
    art14_lid1_lid2_dulden w v = false := by simp [art14_lid1_lid2_dulden, h]

/-- Werk aan of voorwerpen bij de weg, de berm of de bermsloot. -/
inductive Werk where
  /-- Art. 14 lid 3 onder I. -/
  | onderhoudOfVerbetering
  /-- Onder II: vereist voor de aansluiting van een weg of uitweg. -/
  | aansluitingWegOfUitweg
  /-- Onder III: een voorwerp ten behoeve van het verkeer, van werken onder I en II of van de
  uitvoering daarvan. -/
  | voorwerpVoorVerkeerOfWerk
  /-- Ander werk, bijv. het leggen van een leiding of een opgraving voor eigen gebruik. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 14 lid 3: werken die rechthebbende en onderhoudplichtige moeten dulden. -/
@[artikel "14" 3]
def art14_lid3_dulden (w : Weg) (k : Werk) : Bool := openbareWeg w && k != .ander

/-! ## Art. 15–17: onderhoudsplicht en zorgplicht -/

/-- De feiten over het onderhoud van een weg. -/
structure Onderhoud where
  /-- Wie de weg feitelijk onderhoudt, als dat een openbaar lichaam is. -/
  onderhoudenDoor : Option Lichaam := none
  /-- Art. 15 lid 2: aantal achtereenvolgende jaren dat dat lichaam de weg onderhoudt. -/
  jarenOnderhouden : Nat := 0
  /-- Art. 17: het waterschap heeft krachtens inrichting of reglement op de weg toe te zien. -/
  toezichtWaterschap : Bool := false
  /-- Art. 16: een ander dan de gemeente heft tol en de weg staat niet als gemeentelijke weg in de
  bijlage bij de Wet vrachtwagenheffing. -/
  tolDoorAnder : Bool := false
  /-- Art. 50: de onderhoudsplichtige volgens de legger, als die plicht niet is vervallen. -/
  volgensLegger : Option Lichaam := none
  deriving DecidableEq, Repr

/-- Art. 15 lid 1 en 2 en art. 50: het openbare lichaam moet de weg onderhouden, omdat het die
tot openbare weg heeft bestemd, tien jaar heeft onderhouden of als zodanig op de legger staat. -/
@[artikel "15"]
def art15_onderhoudsplichtig (w : Weg) (o : Onderhoud) (l : Lichaam) : Bool :=
  openbareWeg w &&
    (w.bestemming.any (fun b => b.door == some l && art5_geldig b) ||
      (o.onderhoudenDoor == some l && decide (10 ≤ o.jarenOnderhouden)) ||
      o.volgensLegger == some l)

/-- Art. 17: het waterschap zorgt voor de goede staat van de wegen die het onderhoudt of waarop
het heeft toe te zien. -/
@[artikel "17"]
def art17_zorgWaterschap (w : Weg) (o : Onderhoud) : Bool :=
  openbareWeg w && (o.onderhoudenDoor == some .waterschap || o.toezichtWaterschap)

/-- Art. 16: de gemeente zorgt voor de goede staat van alle andere wegen op haar gebied, behalve
die van Rijk of provincie, die van art. 17 en wegen waarop een ander tol heft. -/
@[artikel "16"]
def art16_zorgGemeente (w : Weg) (o : Onderhoud) : Bool :=
  openbareWeg w && o.onderhoudenDoor != some .rijk && o.onderhoudenDoor != some .provincie &&
    !art17_zorgWaterschap w o && !o.tolDoorAnder

/-- Gemeente en waterschap hebben nooit tegelijk de zorgplicht. -/
theorem art16_art17_nietBeide (w : Weg) (o : Onderhoud) :
    (art16_zorgGemeente w o && art17_zorgWaterschap w o) = false := by
  unfold art16_zorgGemeente
  cases art17_zorgWaterschap w o <;> simp

/-- Heeft dit lichaam volgens art. 15–17 of 50 een taak bij het onderhoud van de weg? -/
@[artikel "15"]
def art15_art17_onderhoudstaak (w : Weg) (o : Onderhoud) (l : Lichaam) : Bool :=
  art15_onderhoudsplichtig w o l ||
    (l == .gemeente && art16_zorgGemeente w o) || (l == .waterschap && art17_zorgWaterschap w o)

/-! ## Koppelpunt voor APV 2:11 lid 3 -/

/-- Feiten over werk aan een weg. -/
structure Wegwerk where
  weg : Weg
  onderhoud : Onderhoud := {}
  werk : Werk
  /-- Het openbare lichaam dat het werk (laat) uitvoeren; `none`: een particulier. -/
  door : Option Lichaam := none
  /-- Een particulier op wie volgens de legger of een andere titel de onderhoudsplicht rust. -/
  particulierOnderhoudsplichtig : Bool := false
  deriving DecidableEq, Repr

/-- De Wegenwet voorziet in het werk aan de weg (APV 2:11 lid 3). Zie de moduledoc voor de
interpretatie. -/
@[artikel "14"]
def art14_art17_voorziet (f : Wegwerk) : Bool :=
  art14_lid3_dulden f.weg f.werk &&
    (f.werk != .onderhoudOfVerbetering ||
      (match f.door with
        | some l => art15_art17_onderhoudstaak f.weg f.onderhoud l
        | none => f.particulierOnderhoudsplichtig))

/-- Op een weg die (nog) niet openbaar is, voorziet de Wegenwet nergens in; daar geldt APV 2:11
onverkort zodra de weg feitelijk openstaat (APV 1:1). -/
theorem voorziet_alleenOpenbaar (f : Wegwerk) (h : openbareWeg f.weg = false) :
    art14_art17_voorziet f = false := by
  simp [art14_art17_voorziet, art14_lid3_dulden, h]

/-- Een leiding leggen of voor eigen gebruik graven regelt de Wegenwet niet: het nutsbedrijf
heeft een vergunning op grond van APV 2:11 nodig (toelichting APV 2:11). -/
theorem voorziet_nietAnderWerk (f : Wegwerk) (h : f.werk = .ander) :
    art14_art17_voorziet f = false := by
  simp [art14_art17_voorziet, art14_lid3_dulden, h]

/-- De gemeente die een openbare weg zonder andere beheerder onderhoudt, valt onder de Wegenwet. -/
example : art14_art17_voorziet
    { weg := { opLegger := true }, werk := .onderhoudOfVerbetering, door := some .gemeente } =
      true := by decide

/-- Een buurtbewoner die de weg op eigen initiatief verbetert, niet. -/
example : art14_art17_voorziet
    { weg := { opLegger := true }, werk := .onderhoudOfVerbetering } = false := by decide

/-- Een aansluiting voor een uitweg moet de wegeigenaar dulden. APV 2:12 kent geen uitzondering
voor de Wegenwet, dus de uitwegvergunning blijft daar nodig. -/
example : art14_art17_voorziet
    { weg := { opLegger := true }, werk := .aansluitingWegOfUitweg } = true := by decide

end Wetgeving.Wegenwet
