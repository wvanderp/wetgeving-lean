import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdelingen 8.1.2, 8.1.2a en 8.1.2b: kamers, conclusie en opmerkingen van anderen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:10–8:12b.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Kamers (art. 8:10–8:12) -/

/-- De kamers van een bestuursrechter (art. 8:10 en 8:10a). -/
@[artikel "8:10", artikel "8:10a"]
inductive Bestuurskamer where
  | enkelvoudig | meervoudig | groot
  deriving DecidableEq, Repr

/-- Art. 8:10 lid 1 en 8:10a lid 1: de rechtbank begint met één rechter, elke andere bestuursrechter met een
meervoudige kamer. -/
@[artikel "8:10" 1, artikel "8:10a" 1]
def eersteKamer : Bestuursrechter → Bestuurskamer
  | .rechtbank => .enkelvoudig
  | _ => .meervoudig

/-- Hoe geschikt de zaak voor één rechter is, naar het oordeel van de kamer die haar heeft. -/
@[artikel "8:10", artikel "8:10a"]
structure Kameroordeel where
  geschiktVoorEenRechter : Bool
  /-- Art. 8:10a lid 4: een grote kamer is geraden met het oog op rechtseenheid of rechtsontwikkeling. -/
  groteKamerGeraden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:10 en 8:10a: mag deze kamer de zaak naar een andere kamer verwijzen? Een enkelvoudige kamer van de rechtbank
mag altijd naar een meervoudige verwijzen; bij de andere rechters noemt de wet alleen de zaak die ongeschikt is voor één
rechter. Een grote kamer bestaat niet bij de rechtbank en het gerechtshof. -/
@[artikel "8:10" 2, artikel "8:10" 3, artikel "8:10a" 2, artikel "8:10a" 3, artikel "8:10a" 4]
def kamerMagVerwijzen (r : Bestuursrechter) (o : Kameroordeel) : Bestuurskamer → Bestuurskamer → Bool
  | .enkelvoudig, .meervoudig => r == .rechtbank || !o.geschiktVoorEenRechter
  | .meervoudig, .enkelvoudig => o.geschiktVoorEenRechter
  | .meervoudig, .groot => o.groteKamerGeraden && r != .rechtbank && r != .gerechtshof
  | _, _ => false

/-- Art. 8:10 lid 2 en 8:10a lid 3: is de zaak ongeschikt voor één rechter, dan is verwijzing naar een meervoudige kamer
geen keuze maar een plicht. -/
@[artikel "8:10" 2, artikel "8:10a" 3]
def kamerMoetVerwijzen (o : Kameroordeel) (k : Bestuurskamer) : Bool := k == .enkelvoudig && !o.geschiktVoorEenRechter

/-- Wat moet, mag ook. -/
theorem kamerMoetVerwijzen_mag (r : Bestuursrechter) (o : Kameroordeel) (k : Bestuurskamer)
    (h : kamerMoetVerwijzen o k = true) : kamerMagVerwijzen r o k .meervoudig = true := by
  cases k <;> simp_all [kamerMoetVerwijzen, kamerMagVerwijzen]

/-- Art. 8:10 lid 4 en 8:10a lid 5: een verwezen zaak gaat verder in de stand waarin zij is. -/
@[artikel "8:10" 4, artikel "8:10a" 5]
def standNaVerwijzing {Stand : Type} (stand : Stand) : Stand := stand

/-- Art. 8:11 lid 1: de regels over de behandeling gelden in elke kamer. Lid 2: de rechter in een enkelvoudige kamer
heeft de bevoegdheden en plichten van de voorzitter. `voorzitter`: de rechter is dat in een andere kamer. -/
@[artikel "8:11" 1, artikel "8:11" 2]
def art8_11_heeftVoorzittersbevoegdheid (k : Bestuurskamer) (voorzitter : Bool) : Bool :=
  k == .enkelvoudig || voorzitter

/-- Art. 8:12: een rechter-commissaris kan alleen het vooronderzoek doen, of een deel daarvan. -/
@[artikel "8:12"]
def art8_12_opdrachtMogelijk (vooronderzoek : Bool) : Bool := vooronderzoek

/-! ## De conclusie (art. 8:12a) -/

/-- De drie colleges die een conclusie kunnen vragen (art. 8:12a) en anderen om opmerkingen kunnen vragen (8:12b). -/
@[artikel "8:12a" 1, artikel "8:12b" 1]
def isHoogsteCollege : Bestuursrechter → Bool
  | .afdelingBestuursrechtspraak | .centraleRaadVanBeroep | .collegeBedrijfsleven => true
  | .rechtbank | .gerechtshof | .hogeRaad => false

/-- Art. 8:12a lid 1 en 8:12b lid 1: het kan alleen in zaken bij een meervoudige of grote kamer. -/
@[artikel "8:12a" 1, artikel "8:12b" 1]
def meedenkenMogelijk (r : Bestuursrechter) (k : Bestuurskamer) : Bool := isHoogsteCollege r && k != .enkelvoudig

/-- Een conclusie (art. 8:12a lid 2 en 3). -/
@[artikel "8:12a" 2, artikel "8:12a" 3]
structure Conclusie where
  /-- Het college waarvan de schrijver lid is. -/
  lidVan : Bestuursrechter
  /-- Lid 2: de voorzitter of president van dat andere college stemt in. -/
  overeenstemming : Bool := false
  schriftelijk : Bool
  gemotiveerd : Bool
  naamVermeld : Bool
  dagVermeld : Bool
  deriving DecidableEq, Repr

/-- Art. 8:12a lid 1–3: de conclusie is geldig gevraagd door dit college en voldoet aan de vormeisen. -/
@[artikel "8:12a" 1, artikel "8:12a" 2, artikel "8:12a" 3]
def Conclusie.inOrde (r : Bestuursrechter) (k : Bestuurskamer) (c : Conclusie) : Bool :=
  meedenkenMogelijk r k && isHoogsteCollege c.lidVan && (c.lidVan == r || c.overeenstemming) &&
    c.schriftelijk && c.gemotiveerd && c.naamVermeld && c.dagVermeld

/-- Art. 8:12a lid 4: uiterlijk zes weken na de sluiting van het onderzoek ter zitting. Die termijn geldt voor de
schrijver, dus de Algemene termijnenwet is toegepast zoals bij andere termijnen in de wet. -/
@[artikel "8:12a" 4]
def art8_12a_lid4_uitersteDag (zittingGesloten : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag zittingGesloten (.weken 6)

/-- Art. 8:12a lid 5: partijen reageren binnen twee weken na verzending van het afschrift. -/
@[artikel "8:12a" 5]
def art8_12a_lid5_uitersteReactie (verzonden : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verzonden (.weken 2)

/-- Art. 8:12a lid 6: anderen dan partijen kunnen tegen kosten een afschrift krijgen, zoals bij een uitspraak (art. 8:79
lid 2). -/
@[artikel "8:12a" 6]
def art8_12a_lid6_afschriftVoorAnderen (kostenVoldaan : Bool) : Bool := kostenVoldaan

/-- Art. 8:12a lid 7 en 8: de schrijver beraadslaagt niet mee en de conclusie bindt het college niet: de uitspraak kan
elke uitkomst hebben. -/
@[artikel "8:12a" 7, artikel "8:12a" 8]
def art8_12a_uitspraakToegestaan {Uitkomst : Type} (schrijverBeraadslaagt : Bool) (_conclusie _uitspraak : Uitkomst) :
    Bool := !schrijverBeraadslaagt

/-! ## Opmerkingen door anderen dan partijen (art. 8:12b) -/

/-- Hoe het college anderen om opmerkingen vraagt (art. 8:12b). -/
@[artikel "8:12b"]
structure Meedenkronde where
  /-- Lid 1: het college heeft een termijn bepaald. -/
  termijnBepaald : Bool
  /-- Lid 2: op een door het college te bepalen wijze aangekondigd. -/
  aangekondigd : Bool
  /-- Lid 3: het voornemen is aan partijen meegedeeld. -/
  voornemenMeegedeeld : Bool
  /-- Lid 5: de schrijvers zijn uitgenodigd om op de zitting te worden gehoord. -/
  terZittingUitgenodigd : Bool := false
  /-- Lid 6: dat staat in de uitnodiging van partijen (art. 8:56). -/
  partijenDaaroverIngelicht : Bool := false
  deriving DecidableEq, Repr

@[artikel "8:12b" 1, artikel "8:12b" 2, artikel "8:12b" 3, artikel "8:12b" 5, artikel "8:12b" 6]
def Meedenkronde.inOrde (r : Bestuursrechter) (k : Bestuurskamer) (m : Meedenkronde) : Bool :=
  meedenkenMogelijk r k && m.termijnBepaald && m.aangekondigd && m.voornemenMeegedeeld &&
    (!m.terZittingUitgenodigd || m.partijenDaaroverIngelicht)

/-- De laatste dag van een termijn van vier weken na verzending, die de rechter kan verlengen. Dezelfde termijn geldt
voor een zienswijze over opmerkingen (art. 8:12b lid 4), inlichtingen van de Europese Commissie (8:45 lid 6 en 8:45a lid
4), een deskundigenverslag (8:47 lid 5 en 6) en het herstel van een gebrek (8:51b lid 3). `verlengdTot`: het nieuwe
einde. -/
@[artikel "8:12b" 4, artikel "8:45" 6, artikel "8:45a" 4, artikel "8:47" 5, artikel "8:47" 6, artikel "8:51b" 3]
def uitersteDagZienswijzePartij (verzonden : Dag) (verlengdTot : Option Dag := none) : Option Dag :=
  verlengdTot <|> AlgemeneTermijnenwet.einddag verzonden (.weken 4)

end Wetgeving.Awb
