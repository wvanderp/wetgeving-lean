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

/-- Awb 1:1 leden 1–3: een orgaan van een publiekrechtelijke rechtspersoon, of een
ander met openbaar gezag bekleed persoon of college. De aanroeper stelt vast of lid 2
een uitzondering maakt en of lid 3 in dat geval alsnog van toepassing is. -/
@[artikel "1:1"]
def art1_1_bestuursorgaan (publiekrechtelijkOrgaan openbaarGezag
    uitgezonderdLid2 alsnogBestuursorgaanLid3 : Prop) : Prop :=
  (publiekrechtelijkOrgaan ∨ openbaarGezag) ∧ (¬ uitgezonderdLid2 ∨ alsnogBestuursorgaanLid3)

/-- Awb 1:3 lid 1 en 2: een beschikking is een besluit zonder algemene strekking,
waaronder de afwijzing van een aanvraag om zo'n besluit. -/
structure Besluitfeiten where
  doorBestuursorgaan : Prop
  schriftelijk : Prop
  publiekrechtelijkeRechtshandeling : Prop
  algemeneStrekking : Prop

/-- Awb 1:3 lid 1: de voorwaarden voor een besluit. -/
@[artikel "1:3"]
def art1_3_besluit (f : Besluitfeiten) : Prop :=
  f.doorBestuursorgaan ∧ f.schriftelijk ∧ f.publiekrechtelijkeRechtshandeling

/-- Awb 1:3 lid 2: een besluit zonder algemene strekking. -/
@[artikel "1:3"]
def art1_3_beschikking (f : Besluitfeiten) : Prop :=
  art1_3_besluit f ∧ ¬ f.algemeneStrekking

/-- Awb 1:3 lid 3: de aanvrager is belanghebbende en verzoekt om een besluit. -/
@[artikel "1:3"]
def art1_3_aanvraag (belanghebbende verzoektOmBesluit : Prop) : Prop :=
  belanghebbende ∧ verzoektOmBesluit

/-- Awb 1:3 lid 4: een bij besluit vastgestelde algemene regel, geen algemeen verbindend
voorschrift, over de afweging van belangen, de vaststelling van feiten of de uitleg van
voorschriften bij het gebruik van een bevoegdheid. -/
@[artikel "1:3"]
def art1_3_beleidsregel (f : Besluitfeiten) (algemeneRegel algemeenVerbindendVoorschrift
    overGebruikVanBevoegdheid : Prop) : Prop :=
  art1_3_besluit f ∧ algemeneRegel ∧ ¬ algemeenVerbindendVoorschrift ∧ overGebruikVanBevoegdheid

/-- Awb 1:6 onder a: op opsporing, vervolging en strafrechtelijke tenuitvoerlegging zijn de
hoofdstukken 2–8 en 10 niet van toepassing. Een strafbeschikking is dus geen Awb-beschikking met
bezwaar en beroep. De onderdelen b–e raken de APV niet. -/
@[artikel "1:6"]
def art1_6_hoofdstukkenVanToepassing (opsporingVervolgingOfTenuitvoerlegging : Bool)
    (hoofdstuk : Nat) : Bool :=
  !(opsporingVervolgingOfTenuitvoerlegging &&
    ((2 ≤ hoofdstuk && hoofdstuk ≤ 8) || hoofdstuk == 10))

end Wetgeving.Awb
