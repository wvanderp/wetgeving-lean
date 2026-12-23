import Basis.Verwijzing
/-!
# Dienstenrichtlijn (2006/123/EG), art. 2 en 4: dienst, vergunningstelsel, dwingende redenen

Bron: Richtlijn 2006/123/EG, PbEU L 376 van 27 december 2006, Nederlandse tekst (CELEX 32006L0123),
opgehaald bij het Publicatiebureau van de EU.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32006L0123>
-/

namespace Wetgeving.Dienstenrichtlijn

/-- Art. 2 lid 2 en 3: de activiteiten waarop de richtlijn niet van toepassing is. -/
@[artikel "2" 2]
inductive Uitzondering where
  /-- a -/
  | nietEconomischAlgemeenBelang
  /-- b -/
  | financieel
  /-- c -/
  | elektronischeCommunicatie
  /-- d -/
  | vervoer
  /-- e -/
  | uitzendbedrijf
  /-- f -/
  | gezondheidszorg
  /-- g -/
  | audiovisueel
  /-- h: kansspelen met een inzet van financiële waarde. -/
  | gokactiviteit
  /-- i -/
  | openbaarGezag
  /-- j -/
  | socialeDienst
  /-- k -/
  | particuliereBeveiliging
  /-- l -/
  | notarisOfDeurwaarder
  /-- Lid 3 -/
  | belastingen
  deriving DecidableEq, Repr

/-- Een activiteit, met de kenmerken van art. 4 (1). Of verkoop van goederen (detailhandel) een
economische activiteit in deze zin is, beslist de rechtspraak van het Hof van Justitie; dat is
invoer. -/
structure Activiteit where
  economisch : Bool
  inLoondienst : Bool := false
  gewoonlijkTegenVergoeding : Bool
  uitzondering : Option Uitzondering := none
  deriving DecidableEq, Repr

/-- Art. 4 (1): dienst. -/
@[artikel "4"]
def art4_1_dienst (a : Activiteit) : Bool :=
  a.economisch && !a.inLoondienst && a.gewoonlijkTegenVergoeding

/-- Art. 2: de richtlijn is van toepassing op deze activiteit. -/
@[artikel "2"]
def art2_vanToepassing (a : Activiteit) : Bool := art4_1_dienst a && a.uitzondering.isNone

/-- Een speelautomatenhal valt door art. 2 lid 2 h buiten de richtlijn; een café, standplaats of
seksbedrijf is niet uitgezonderd. Een collecte zonder vergoeding is geen dienst. -/
example : art2_vanToepassing ⟨true, false, true, some .gokactiviteit⟩ = false ∧
    art2_vanToepassing ⟨true, false, true, none⟩ = true ∧
    art2_vanToepassing ⟨false, false, false, none⟩ = false := by decide

/-- Art. 4 (8): de redenen die de richtlijn zelf noemt. `rechtspraak` staat voor een andere reden die
in de rechtspraak van het Hof van Justitie als zodanig is erkend ("waaronder"). -/
@[artikel "4"]
inductive Reden where
  | openbareOrde
  | openbareVeiligheid
  | staatsveiligheid
  | volksgezondheid
  | evenwichtSocialezekerheidsstelsel
  | beschermingConsumentenAfnemersWerknemers
  | eerlijkheidHandelstransacties
  | fraudebestrijding
  | milieuEnStedelijkMilieu
  | diergezondheid
  | intellectueleEigendom
  | nationaalErfgoed
  | sociaalOfCultuurbeleid
  | rechtspraak
  /-- Een belang dat niet in art. 4 (8) staat en waarvan geen erkenning is aangewezen. -/
  | nietErkend
  deriving DecidableEq, Repr

/-- Art. 4 (8): dwingende reden van algemeen belang. -/
@[artikel "4"]
def art4_8_dwingendeReden (r : Reden) : Bool := r != .nietErkend

end Wetgeving.Dienstenrichtlijn
