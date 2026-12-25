import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Omgevingswet, hoofdstuk 10: gedoogplichten (voor APV 2:21 lid 2)

Toestand `BWBR0037885_2024-01-01_0`. APV 2:21 verplicht de rechthebbende op een bouwwerk om
borden en voorzieningen voor het verkeer of de openbare verlichting toe te laten, behalve in
"situaties waarin wordt voorzien door hoofdstuk 10 van de Omgevingswet". `art10_voorziet`
berekent dat uit de feiten: er geldt een gedoogplicht van rechtswege (afdeling 10.2) of er is er
een opgelegd (afdeling 10.3).
-/

namespace Wetgeving.Omgevingswet

/-- Wat er op of aan de onroerende zaak wordt aangebracht of gedaan. -/
inductive Gedoogvoorwerp where
  /-- Art. 10.2 lid 1 onder a. -/
  | onderhoudOfHerstel
  /-- Art. 10.2 lid 1 onder b: meetmiddel, sein, merk, verkeersteken of ander teken. -/
  | meetmiddelOfTeken
  /-- Art. 10.2 lid 1 onder c: graaf- of meetwerk voor een ontwerp. -/
  | graafOfMeetwerkVoorOntwerp
  /-- Art. 10.2 lid 1 onder d. -/
  | elektrischeGeleiding
  /-- Een lantaarn, armatuur of lichtmast zelf (niet de leiding ernaartoe). Art. 10.2 noemt
  verlichting niet. -/
  | verlichtingsarmatuur
  /-- Iets anders. -/
  | anders
  deriving DecidableEq, Repr

/-- Feiten voor art. 10.2. -/
@[artikel "10.2"]
structure Art10_2_Feiten where
  /-- Art. 10.1: de betrokkene heeft enig recht op de onroerende zaak. -/
  rechthebbende : Bool := true
  /-- Het gaat om (de functie van) een weg of een waterstaatswerk. -/
  voorWegOfWaterstaatswerk : Bool := true
  /-- Verricht door of namens de beheerder van de weg of het waterstaatswerk. -/
  doorOfNamensBeheerder : Bool
  voorwerp : Gedoogvoorwerp
  /-- Onder b: volgens de beheerder nodig voor de functievervulling. -/
  nodigVolgensBeheerder : Bool := true
  /-- Onder d: in een afgesloten tuin of erf dat een geheel vormt met een bewoond perceel. -/
  inAfgeslotenTuinOfErf : Bool := false
  /-- Lid 2: verkeersteken op grond van de Scheepvaartverkeerswet, door of namens het bevoegd
  gezag, voor een waterstaatswerk. -/
  scheepvaartteken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10.2 lid 1 en 2: gedoogplicht van rechtswege. Onder c stelt niet de eis dat de
beheerder het werk (laat) uitvoeren. -/
@[artikel "10.2"]
def art10_2_gedoogplicht (f : Art10_2_Feiten) : Bool :=
  f.rechthebbende && f.voorWegOfWaterstaatswerk &&
    ((match f.voorwerp with
      | .onderhoudOfHerstel => f.doorOfNamensBeheerder
      | .meetmiddelOfTeken => f.doorOfNamensBeheerder && f.nodigVolgensBeheerder
      | .graafOfMeetwerkVoorOntwerp => true
      | .elektrischeGeleiding => f.doorOfNamensBeheerder && !f.inAfgeslotenTuinOfErf
      | .verlichtingsarmatuur | .anders => false) || f.scheepvaartteken)

/-- Feiten voor een bij beschikking opgelegde gedoogplicht (afdeling 10.3). -/
structure Gedoogplichtbeschikking where
  /-- De beschikking berust op een van de artikelen 10.13–10.21a, bijvoorbeeld art. 10.21 (ander
  werk van algemeen belang), en betreft dit voorwerp op deze onroerende zaak (art. 10.22). -/
  dektVoorwerp : Bool
  /-- Art. 10.11 onder a: gebruik van de onroerende zaak is nodig. -/
  gebruikNodig : Bool
  /-- Onder b: ondanks een redelijke poging geen schriftelijke overeenstemming. -/
  geenOvereenstemming : Bool
  /-- Onder c: niet meer belemmering dan redelijkerwijs nodig. -/
  belemmeringBeperkt : Bool
  /-- Onder d: de belangen van de rechthebbende vorderen geen onteigening. -/
  onteigeningNietGevorderd : Bool
  deriving DecidableEq, Repr

/-- Art. 10.11: de gedoogplicht *kon* worden opgelegd. -/
@[artikel "10.11"]
def art10_11_magOpleggen (b : Gedoogplichtbeschikking) : Bool :=
  b.gebruikNodig && b.geenOvereenstemming && b.belemmeringBeperkt && b.onteigeningNietGevorderd

/-- APV 2:21 lid 2: hoofdstuk 10 voorziet in de situatie als er van rechtswege of bij een
genomen beschikking een gedoogplicht voor dit voorwerp bestaat. De mogelijkheid om er een op te
leggen is niet genoeg; anders zou APV 2:21 door art. 10.21 nooit gelden. -/
@[artikel "10.2", artikel "10.11"]
def art10_voorziet (f : Art10_2_Feiten) (beschikking : Option Gedoogplichtbeschikking := none) :
    Bool :=
  art10_2_gedoogplicht f ||
    f.rechthebbende && beschikking.any (fun b => b.dektVoorwerp && art10_11_magOpleggen b)

/-- Een verkeersbord dat de wegbeheerder aan een gevel hangt, valt onder art. 10.2; een lantaarn
niet. APV 2:21 heeft dus vooral nog betekenis voor de openbare verlichting zelf. -/
theorem art10_2_bord_wel_lantaarn_niet :
    art10_voorziet { doorOfNamensBeheerder := true, voorwerp := .meetmiddelOfTeken } = true ∧
    art10_voorziet { doorOfNamensBeheerder := true, voorwerp := .verlichtingsarmatuur } = false :=
  by decide

/-- De voedingskabel van een lantaarn moet worden gedoogd, behalve in een afgesloten tuin of erf
bij een woning. -/
example :
    art10_voorziet { doorOfNamensBeheerder := true, voorwerp := .elektrischeGeleiding } = true ∧
    art10_voorziet { doorOfNamensBeheerder := true, voorwerp := .elektrischeGeleiding,
                     inAfgeslotenTuinOfErf := true } = false := by decide

end Wetgeving.Omgevingswet
