import Basis.Verwijzing
import Wetgeving.Europa.Dienstenrichtlijn.H01.Begrippen

/-!
# Dienstenrichtlijn, art. 9–13 en 15: vergunningstelsels, schaarste en kwantitatieve beperkingen

Bron: zie `Begrippen`. Noodzaak, evenredigheid en discriminatie zijn open normen en dus invoer.
De richtlijn richt zich tot de lidstaten; art. 28 Dienstenwet en de APV-artikelen werken haar uit.
-/

namespace Wetgeving.Dienstenrichtlijn

/-- De toets die art. 9 lid 1 en art. 15 lid 3 delen. -/
structure Toets where
  discriminerend : Bool
  reden : Reden
  /-- Geschikt om het doel te bereiken. -/
  geschikt : Bool
  /-- Het doel kan met een minder beperkende maatregel worden bereikt, of de maatregel gaat verder dan
  nodig. -/
  minderBeperkendMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 9 lid 1: een vergunningstelsel is alleen toegestaan als het niet discrimineert,
gerechtvaardigd is om een dwingende reden, en geen lichter middel volstaat. -/
@[artikel "9" 1]
def art9_lid1_toegestaan (t : Toets) : Bool :=
  !t.discriminerend && art4_8_dwingendeReden t.reden && !t.minderBeperkendMogelijk

/-- Art. 10 lid 2: de eisen aan de criteria van een vergunningstelsel, a–g. -/
@[artikel "10" 2]
structure Criteria where
  nietDiscriminatoir : Bool
  reden : Reden
  evenredig : Bool
  duidelijkEnOndubbelzinnig : Bool
  objectief : Bool
  voorafBekendgemaakt : Bool
  transparantEnToegankelijk : Bool
  deriving DecidableEq, Repr

@[artikel "10" 2]
def art10_lid2_voldoet (c : Criteria) : Bool :=
  c.nietDiscriminatoir && art4_8_dwingendeReden c.reden && c.evenredig &&
    c.duidelijkEnOndubbelzinnig && c.objectief && c.voorafBekendgemaakt && c.transparantEnToegankelijk

/-- Art. 11 lid 1: een vergunning mag voor bepaalde tijd gelden. -/
@[artikel "11" 1]
def art11_lid1_magTijdelijk (automatischVerlengd aantalBeperktOmDwingendeReden
    duurGerechtvaardigdOmDwingendeReden : Bool) : Bool :=
  automatischVerlengd || aantalBeperktOmDwingendeReden || duurGerechtvaardigdOmDwingendeReden

/-- De verdeling van een beperkt aantal vergunningen. -/
structure Verdeling where
  /-- Schaarste van natuurlijke hulpbronnen of bruikbare technische mogelijkheden (art. 12 lid 1). -/
  natuurlijkeOfTechnischeSchaarste : Bool
  onpartijdigEnTransparant : Bool
  toereikendBekendgemaakt : Bool
  /-- Lid 2: passende beperkte duur. -/
  passendeBeperkteDuur : Bool
  automatischVerlengd : Bool
  voordeelVoorZittendeHouder : Bool
  deriving DecidableEq, Repr

/-- Art. 12 lid 1 en 2. Bij andere schaarste, zoals een zelf gekozen maximum, geldt art. 12 naar de
letter niet; dan is `true` geen oordeel over andere verdelingsregels. -/
@[artikel "12"]
def art12_voldoet (v : Verdeling) : Bool :=
  !v.natuurlijkeOfTechnischeSchaarste ||
    (v.onpartijdigEnTransparant && v.toereikendBekendgemaakt && v.passendeBeperkteDuur &&
      !v.automatischVerlengd && !v.voordeelVoorZittendeHouder)

/-- Art. 13 lid 4: blijft een antwoord uit, dan geldt de vergunning als verleend, tenzij een andere
regeling gerechtvaardigd is om een dwingende reden. -/
@[artikel "13" 4]
def art13_lid4_andereRegelingToegestaan (reden : Reden) (gerechtvaardigd : Bool) : Bool :=
  art4_8_dwingendeReden reden && gerechtvaardigd

/-- Art. 15 lid 3: een eis van lid 2, zoals een kwantitatieve of territoriale beperking (lid 2 a), is
alleen verenigbaar met de richtlijn als hij niet discrimineert, noodzakelijk en evenredig is. -/
@[artikel "15" 3]
def art15_lid3_verenigbaar (t : Toets) : Bool :=
  !t.discriminerend && art4_8_dwingendeReden t.reden && t.geschikt && !t.minderBeperkendMogelijk

/-- **Koppelpunt APV 5:18 lid 4 onder b** (`beperkingNoodzakelijk`): een kwantitatieve of territoriale
beperking is als gevolg van bijzondere omstandigheden in (een deel van) de gemeente noodzakelijk in
verband met een dwingende reden van algemeen belang. De APV noemt alleen noodzaak; evenredigheid en
het discriminatieverbod volgen uit art. 15 lid 3 zodra de standplaats een dienst is. -/
def beperkingNoodzakelijk (a : Activiteit) (bijzondereOmstandigheden noodzakelijk : Bool)
    (t : Toets) : Bool :=
  bijzondereOmstandigheden && noodzakelijk && art4_8_dwingendeReden t.reden &&
    (!art2_vanToepassing a || art15_lid3_verenigbaar t)

/-- Zonder erkende dwingende reden kan het college niet op deze grond weigeren, ook niet als de
verkoop buiten de richtlijn valt: de APV stelt de eis zelf. -/
theorem geenDwingendeReden_geenBeperking (a : Activiteit) (b n : Bool) (t : Toets)
    (h : t.reden = .nietErkend) : beperkingNoodzakelijk a b n t = false := by
  simp [beperkingNoodzakelijk, art4_8_dwingendeReden, h]

/-- Is een lichter middel mogelijk, dan kan de grond bij een dienst niet worden gebruikt. -/
theorem lichterMiddel_geenBeperking (a : Activiteit) (b n : Bool) (t : Toets)
    (ha : art2_vanToepassing a = true) (h : t.minderBeperkendMogelijk = true) :
    beperkingNoodzakelijk a b n t = false := by
  simp [beperkingNoodzakelijk, art15_lid3_verenigbaar, ha, h]

end Wetgeving.Dienstenrichtlijn
