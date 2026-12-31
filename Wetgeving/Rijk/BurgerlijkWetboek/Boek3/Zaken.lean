import Basis.Verwijzing
/-!
# Burgerlijk Wetboek Boek 3: zaken, onroerend en roerend, vruchtgebruik en zekerheidsrechten

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml` uit de BWB-repository).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De APV gebruikt "zaak" (1:1 rechthebbende) en "onroerende zaak" (2:60, 3:22, 4:15) zonder
definitie; Boek 3 geeft die. Of een gebouw "duurzaam met de grond is verenigd" is een feit van
het geval en dus invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De feiten over een object die art. 3:2, 3:2a en 3:3 gebruiken. -/
structure Object where
  /-- Art. 3:2: een stoffelijk object dat voor menselijke beheersing vatbaar is. -/
  stoffelijk : Bool := true
  beheersbaar : Bool := true
  /-- Art. 3:2a: een dier. -/
  dier : Bool := false
  grond : Bool := false
  nogNietGewonnenDelfstof : Bool := false
  beplantingMetGrondVerenigd : Bool := false
  gebouwOfWerk : Bool := false
  /-- Art. 3:3 lid 1: duurzaam met de grond verenigd, rechtstreeks. -/
  duurzaamRechtstreeksVerenigd : Bool := false
  /-- Art. 3:3 lid 1: duurzaam met de grond verenigd door vereniging met andere gebouwen of
  werken. -/
  duurzaamViaAnderGebouwOfWerk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:2 en 3:2a lid 1: "Zaken zijn de voor menselijke beheersing vatbare stoffelijke
objecten." "Dieren zijn geen zaken." -/
@[artikel "3:2", artikel "3:2a" 1]
def art3_2_zaak (o : Object) : Bool := o.stoffelijk && o.beheersbaar && !o.dier

/-- Art. 3:2a lid 2: de bepalingen over zaken zijn wel op dieren van toepassing. De beperkingen die
het lid daarbij noemt, staan in `art3_2a_lid2_toepasbaar`. -/
@[artikel "3:2a" 2]
def art3_2a_zaakbepalingenGelden (o : Object) : Bool := o.stoffelijk && o.beheersbaar

/-- **De bepalingen over zaken gelden niet voor de zon en niet voor een idee**: het een is stoffelijk maar niet te
beheersen, het ander niet stoffelijk (art. 3:2). -/
theorem art3_2_zonEnIdee : art3_2a_zaakbepalingenGelden { beheersbaar := false } = false ∧
    art3_2a_zaakbepalingenGelden { stoffelijk := false } = false ∧ art3_2a_zaakbepalingenGelden {} = true := ⟨rfl, rfl, rfl⟩

/-- Wat zich in het gegeven geval verzet tegen een bepaling over zaken (art. 3:2a lid 2). -/
@[artikel "3:2a" 2]
structure Dierbeperking where
  /-- Een beperking, verplichting of rechtsbeginsel uit een wettelijk voorschrift, zoals de Wet dieren. -/
  wettelijkVoorschrift : Bool := false
  /-- Een beperking, verplichting of rechtsbeginsel uit ongeschreven recht. -/
  ongeschrevenRecht : Bool := false
  openbareOrde : Bool := false
  goedeZeden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:2a lid 2: kan een bepaling over zaken in dit geval op het object worden toegepast? Bij een
dier alleen "met in achtneming van" de genoemde beperkingen; voor een zaak zegt dit lid niets. -/
@[artikel "3:2a" 2]
def art3_2a_lid2_toepasbaar (o : Object) (b : Dierbeperking) : Bool :=
  art3_2a_zaakbepalingenGelden o &&
    !(o.dier && (b.wettelijkVoorschrift || b.ongeschrevenRecht || b.openbareOrde || b.goedeZeden))

/-- **Een eigenaar mag met zijn hond niet alles wat hij met zijn fiets mag**: elk van de vier
beperkingen is genoeg. Zonder beperking is er geen verschil. -/
theorem art3_2a_lid2_hondEnFiets (b : Dierbeperking) :
    art3_2a_lid2_toepasbaar {} b = true ∧ art3_2a_lid2_toepasbaar { dier := true } {} = true ∧
    art3_2a_lid2_toepasbaar { dier := true } { wettelijkVoorschrift := true } = false ∧
    art3_2a_lid2_toepasbaar { dier := true } { ongeschrevenRecht := true } = false ∧
    art3_2a_lid2_toepasbaar { dier := true } { openbareOrde := true } = false ∧
    art3_2a_lid2_toepasbaar { dier := true } { goedeZeden := true } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:3 lid 1: "Onroerend zijn de grond, de nog niet gewonnen delfstoffen, de met de grond
verenigde beplantingen, alsmede de gebouwen en werken die duurzaam met de grond zijn verenigd,
hetzij rechtstreeks, hetzij door vereniging met andere gebouwen of werken." -/
@[artikel "3:3" 1]
def art3_3_onroerend (o : Object) : Bool :=
  art3_2_zaak o &&
    (o.grond || o.nogNietGewonnenDelfstof || o.beplantingMetGrondVerenigd ||
      (o.gebouwOfWerk && (o.duurzaamRechtstreeksVerenigd || o.duurzaamViaAnderGebouwOfWerk)))

/-- Art. 3:3 lid 2: "Roerend zijn alle zaken die niet onroerend zijn." -/
@[artikel "3:3" 2]
def art3_3_lid2_roerend (o : Object) : Bool := art3_2_zaak o && !art3_3_onroerend o

/-- Elke zaak is óf onroerend óf roerend. -/
theorem art3_3_verdeling (o : Object) (h : art3_2_zaak o = true) :
    art3_3_onroerend o = !art3_3_lid2_roerend o := by
  simp [art3_3_lid2_roerend, h]

/-- **Grond, olie in de bodem en een boom met wortels zijn elk op zichzelf onroerend**: geen van de drie
heeft een ander kenmerk uit lid 1 nodig. -/
theorem art3_3_elkGenoeg : art3_3_onroerend { grond := true } = true ∧ art3_3_onroerend { nogNietGewonnenDelfstof := true } = true ∧
    art3_3_onroerend { beplantingMetGrondVerenigd := true } = true := by decide

def voorbeeldPerceel : Object := { grond := true }
def voorbeeldWoning : Object := { gebouwOfWerk := true, duurzaamRechtstreeksVerenigd := true }
/-- Een losse marktkraam: een werk dat niet duurzaam met de grond is verenigd. -/
def voorbeeldKraam : Object := { gebouwOfWerk := true }

example : art3_3_onroerend voorbeeldWoning = true ∧ art3_3_lid2_roerend voorbeeldKraam = true := by
  decide

/-- Een uithangbord aan een woning kan via dat gebouw onroerend zijn. -/
example : art3_3_onroerend { gebouwOfWerk := true, duurzaamViaAnderGebouwOfWerk := true } = true := by
  decide

/-- Een hond is geen zaak en dus ook niet roerend; wel gelden de bepalingen over zaken. -/
theorem art3_2a_hond : art3_3_lid2_roerend { dier := true } = false ∧
    art3_2a_zaakbepalingenGelden { dier := true } = true := by decide

end Wetgeving.BurgerlijkWetboek
