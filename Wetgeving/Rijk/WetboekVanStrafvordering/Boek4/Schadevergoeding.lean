import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel VIa: schadevergoeding en andere kosten (art. 529–539)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Bedragen in euro, tijd in dagen.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Hoe de zaak eindigde (art. 530 en 533). -/
@[artikel "530" 1, artikel "530" 2, artikel "533" 1]
inductive Zaakeinde where
  /-- Zonder straf of maatregel, en zonder toepassing van art. 9a Sr. -/
  | zonderStraf
  /-- Schuldig zonder straf (art. 9a Sr). -/
  | schuldigZonderStraf
  /-- Met straf of maatregel; `hechtenisfeit`: voor het feit is voorlopige hechtenis toegelaten. -/
  | metStraf (hechtenisfeit : Bool)
  deriving DecidableEq, Repr

/-- Art. 530 lid 1: reis- en verblijfkosten moeten worden vergoed bij een einde zonder straf en zonder art. 9a Sr; ook voor opgeroepen ouders
(lid 3). -/
@[artikel "530" 1, artikel "530" 3]
def Zaakeinde.reiskosten (z : Zaakeinde) : Bool := z == .zonderStraf

/-- Art. 530 lid 2: tijdverzuim kan worden vergoed bij een einde zonder straf; de raadsman ook bij straf voor een feit zonder voorlopige hechtenis. -/
@[artikel "530" 2, artikel "530" 4, artikel "530" 5]
def Zaakeinde.raadsmankosten : Zaakeinde → Bool
  | .zonderStraf => true
  | .schuldigZonderStraf => false
  | .metStraf hechtenisfeit => !hechtenisfeit

/-- **Art. 533 lid 1: kan de rechter de dagen in verzekering, observatie of voorlopige hechtenis vergoeden?** Bij een einde zonder straf of maatregel
(art. 9a Sr hoort daarbij: het voorbehoud van art. 530 staat hier niet), en bij straf voor een feit zonder voorlopige hechtenis. -/
@[artikel "533" 1]
def Zaakeinde.hechtenisschade : Zaakeinde → Bool
  | .zonderStraf | .schuldigZonderStraf => true
  | .metStraf hechtenisfeit => !hechtenisfeit

/-- **Wie schuldig is verklaard zonder straf, krijgt wel zijn dagen in de cel vergoed, maar niet zijn advocaat.** -/
theorem art533_schuldigZonderStraf : Zaakeinde.schuldigZonderStraf.hechtenisschade = true ∧ Zaakeinde.schuldigZonderStraf.raadsmankosten = false := by
  decide

/-- **Wie een maand vastzat en een boete van een euro krijgt voor een feit waarvoor hechtenis kon, krijgt niets**: art. 533 kijkt naar straf, niet naar
de verhouding tussen straf en hechtenis. -/
theorem art533_kleineStraf : (Zaakeinde.metStraf true).hechtenisschade = false := rfl

/-- Art. 529 lid 2, 533 lid 3: de laatste dag voor het verzoek: drie maanden na het einde van de zaak, met een maand als dertig dagen. -/
@[artikel "529" 2, artikel "530" 4, artikel "533" 3]
def art533_verzoekTot (einde : Dag) : Dag := uitersteDag einde (art136_maand 3)

/-- Art. 529: kosten uit de Wet tarieven in strafzaken als ze het onderzoek dienden of door intrekking nutteloos werden; ook bij de tenuitvoerlegging van
een terbeschikkingstelling en klaagschriften. -/
@[artikel "529" 1, artikel "529" 3, artikel "529" 4, artikel "529" 5]
def art529_vergoed (belangOnderzoek nutteloosDoorIntrekking : Bool) : Bool := belangOnderzoek || nutteloosDoorIntrekking

/-- Art. 531 en 532: kosten van overbrenging en van het verstrekken van gegevens *kunnen* worden vergoed; een lager bedrag als de administratie niet op
orde was. Over de kosten van de benadeelde partij beslist de strafrechter. -/
@[artikel "531" 1, artikel "531" 2, artikel "531" 3, artikel "532"]
def art531_volledig (administratieOpOrde : Bool) : Bool := administratieOpOrde

/-- Art. 533 lid 2, 4 en 5: ook detentie in het buitenland voor uitlevering aan Nederland; beslist door de laatste feitenrechter. -/
@[artikel "533" 2, artikel "533" 4, artikel "533" 5]
def art533_buitenland (opVerzoekNederland : Bool) : Bool := opVerzoekNederland

/-- Wat er wordt vergoed (art. 533 lid 1 en 6). -/
@[artikel "533" 1, artikel "533" 6]
structure Hechtenisschade where
  vermogensschade : Nat
  /-- Nadeel dat niet in vermogensschade bestaat. -/
  immaterieel : Nat
  deriving DecidableEq, Repr

/-- Art. 533 lid 6: vragen de erfgenamen zelf, dan valt het immateriële deel weg; stierf hij na zijn verzoek, dan niet. -/
@[artikel "533" 1, artikel "533" 6]
def Hechtenisschade.bedrag (s : Hechtenisschade) (doorErfgenamenGevraagd : Bool) : Nat :=
  s.vermogensschade + if doorErfgenamenGevraagd then 0 else s.immaterieel

/-- Art. 534 lid 1–3: naar billijkheid, met oog voor levensomstandigheden, en verrekend met openstaande boetes uit onherroepelijke vonnissen en
strafbeschikkingen. -/
@[artikel "534" 1, artikel "534" 2, artikel "534" 3, artikel "534" 5]
def art534_uitTeKeren (toegekend openstaandAanStaat : Nat) : Nat := toegekend - openstaandAanStaat

/-- Art. 534 lid 4: in plaats van geld kunnen de dagen van een andere onherroepelijke vrijheidsstraf af. -/
@[artikel "534" 4]
def art534_restStraf (andereStraf dagenInDetentie : Nat) (geheel : Bool) (deel : Nat) : Nat :=
  andereStraf - (if geheel then dagenInDetentie else min deel dagenInDetentie)

/-- Art. 535: hoger beroep bij het hof: de officier veertien dagen na de beslissing, de verdachte een maand na de betekening. -/
@[artikel "535" 1, artikel "535" 2, artikel "535" 3]
def art535_beroepTot (beslissing betekening : Dag) (doorOfficier : Bool) : Dag :=
  if doorOfficier then uitersteDag beslissing 14 else uitersteDag betekening (art136_maand 1)

/-- Art. 536: een bevelschrift van de voorzitter en uitbetaling door de griffier. -/
@[artikel "536" 1, artikel "536" 2]
def art536_uitbetalen (bevelschrift : Bool) : Bool := bevelschrift

/-- Wanneer vergoeding kan voor vrijheidsbeneming vooruitlopend op tenuitvoerlegging (art. 537). -/
@[artikel "537" 1, artikel "537" 2, artikel "537" 3]
inductive VoorlopigeUitvoering where
  /-- Lid 1: de vordering is afgewezen of het OM niet-ontvankelijk. -/
  | vorderingAfgewezen
  /-- Lid 2: vernietigd in beroep, of geen vrijheidsbeperkende maatregel (art. 38v Sr) opgelegd. -/
  | vernietigdInBeroep
  /-- Lid 3: bezwaar tegen herroeping van de voorwaardelijke invrijheidstelling gegrond, of herroepen om een feit dat zonder straf eindigde. -/
  | herroepingOnterecht
  | terecht
  deriving DecidableEq, Repr

@[artikel "537" 1, artikel "537" 2, artikel "537" 3, artikel "537" 4]
def VoorlopigeUitvoering.vergoedingMogelijk (v : VoorlopigeUitvoering) : Bool := v != .terecht

/-- Art. 538: de waarborgsom vervalt geheel of deels aan de staat bij de beslissing van art. 6:6:21; de rest gaat terug, niet overdraagbaar. -/
@[artikel "538" 1, artikel "538" 2, artikel "538" 3]
def art538_terug (waarborgsom vervallen : Nat) : Nat := waarborgsom - vervallen

/-- Art. 539 lid 1 en 2: na herziening zonder straf *wordt* de ondergane straf vergoed, naar billijkheid. Bij voorlopige hechtenis (art. 533) *kan* het
slechts. Ook wat aan de benadeelde partij is betaald kan terug (lid 3 en 4). -/
@[artikel "539" 1, artikel "539" 2, artikel "539" 3, artikel "539" 4]
def art539_recht (uitspraakVernietigd geenStraf verzocht billijk : Bool) : Bool := uitspraakVernietigd && geenStraf && verzocht && billijk

end Wetgeving.WetboekVanStrafvordering
