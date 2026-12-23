import Basis.Verwijzing

/-!
# Regeling model legitimatiebewijs toezichthouders Awb, art. 1–4

Bron: BWBR0011459, toestand 6 juli 2002 (`BWBR0011459_2002-07-06_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0011459/2024-02-09>
-/

namespace Wetgeving.RegelingModelLegitimatiebewijsAwb

/-- Wat op het legitimatiebewijs staat. "Orgaan" is het bestuursorgaan of het onderdeel daarvan waarvoor
de toezichthouder werkzaam is. -/
@[artikel "1", artikel "2", artikel "3"]
structure Legitimatiebewijs where
  /-- Art. 1 onder a. -/
  naam : Bool
  hoedanigheid : Bool
  handtekening : Bool
  /-- Art. 1 onder b. -/
  foto : Bool
  /-- Art. 4: een pasfoto met een duidelijk en goed gelijkend beeld. -/
  duidelijkePasfoto : Bool
  /-- Art. 1 onder c: naam, correspondentieadres en telefoonnummer van het orgaan. -/
  gegevensOrgaan : Bool
  /-- Art. 1 onder d: naam en handtekening van wie het bewijs namens het orgaan afgaf. -/
  afgever : Bool
  /-- Art. 1 onder e: de wettelijke voorschriften waarop hij toeziet. -/
  voorschriften : Bool
  /-- Art. 1 onder f. -/
  datumAfgifte : Bool
  /-- Art. 2: logo of beeldmerk van het orgaan. -/
  logo : Bool
  /-- Art. 3: "legitimatiebewijs" en "toezichthouder als bedoeld in artikel 5:11 van de Algemene wet
  bestuursrecht". -/
  opschrift : Bool
  deriving DecidableEq, Repr

/-- Art. 1: de verplichte inhoud, onder a–f. -/
@[artikel "1"]
def art1_volledig (l : Legitimatiebewijs) : Bool :=
  l.naam && l.hoedanigheid && l.handtekening && l.foto && l.gegevensOrgaan && l.afgever &&
    l.voorschriften && l.datumAfgifte

/-- Art. 2. -/
@[artikel "2"]
def art2_logo (l : Legitimatiebewijs) : Bool := l.logo

/-- Art. 3. -/
@[artikel "3"]
def art3_opschrift (l : Legitimatiebewijs) : Bool := l.opschrift

/-- Art. 4. -/
@[artikel "4"]
def art4_pasfoto (l : Legitimatiebewijs) : Bool := l.duidelijkePasfoto

/-- **Koppelpunt art. 5:12 lid 3 Awb**: het bewijs volgt het model. -/
@[artikel "1", artikel "2", artikel "3", artikel "4"]
def volgtModel (l : Legitimatiebewijs) : Bool :=
  art1_volledig l && art2_logo l && art3_opschrift l && art4_pasfoto l

end Wetgeving.RegelingModelLegitimatiebewijsAwb
