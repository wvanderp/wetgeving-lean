import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Kamers
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraak

/-!
# Awb, afdelingen 8.2.3 en 8.2.4: versnelde en vereenvoudigde behandeling, en verzet

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:52–8:55; art. 8:55a is vervallen.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Versnelde behandeling (art. 8:52 en 8:53) -/

/-- Wat de rechter bij een versnelde behandeling kan doen (art. 8:52 lid 2). -/
@[artikel "8:52" 2]
inductive Versnelling where
  | griffierechttermijnKorter    -- a, art. 8:41 lid 5
  | stukkentermijnKorter         -- b, art. 8:42 lid 1
  | geenUiteenzettingAnderen     -- c, art. 8:43 lid 2
  | geenVoornemenDeskundige      -- d, art. 8:47 lid 3
  | zienswijzeVerslagKorter      -- e, art. 8:47 lid 5
  | nadereStukkenKorter          -- f, art. 8:58 lid 1
  /-- Lid 3: de uitnodigingstermijn van drie weken (art. 8:56) geldt niet. -/
  | uitnodigingstermijn
  /-- De beslistermijn voor de uitspraak (art. 8:66). -/
  | uitspraaktermijn
  deriving DecidableEq, Repr

/-- Art. 8:52 lid 1–3 en 8:53: welke afwijkingen zijn toegestaan? Blijkt de zaak niet spoedeisend genoeg, of vraagt zij
een gewone behandeling, dan geen enkele meer. De termijn voor de uitspraak staat niet in de lijst. -/
@[artikel "8:52" 1, artikel "8:52" 2, artikel "8:52" 3, artikel "8:53"]
def Versnelling.toegestaan (spoedeisend gewoneBehandelingGevorderd : Bool) (v : Versnelling) : Bool :=
  spoedeisend && !gewoneBehandelingGevorderd && v != .uitspraaktermijn

/-- Art. 8:52 lid 3: de rechter bepaalt zo spoedig mogelijk de zitting en meldt dat onverwijld aan partijen. -/
@[artikel "8:52" 3]
def art8_52_lid3_voldaan (zittingBepaald onverwijldGemeld : Bool) : Bool := zittingBepaald && onverwijldGemeld

/-! ## Uitspraak zonder zitting (art. 8:54 en 8:54a) -/

/-- Waarom voortzetting van het onderzoek niet nodig is (art. 8:54 lid 1 en 8:54a lid 1). -/
@[artikel "8:54" 1, artikel "8:54a" 1]
inductive Kennelijk where
  /-- Art. 8:54 lid 1: kennelijk onbevoegd (a), niet-ontvankelijk (b), ongegrond (c) of gegrond (d). -/
  | uitkomst (u : Uitspraaksoort)
  /-- Art. 8:54a: het bestuursorgaan stemde kennelijk ten onrechte in met rechtstreeks beroep. -/
  | tenOnrechteRechtstreeks
  deriving DecidableEq, Repr

/-- Art. 8:54 lid 1 en 8:54a lid 1: het onderzoek kan worden gesloten zonder zitting, totdat partijen voor een zitting
zijn uitgenodigd. -/
@[artikel "8:54" 1, artikel "8:54a" 1]
def kanZonderZittingSluiten (grond : Option Kennelijk) (uitgenodigdVoorZitting : Bool) : Bool :=
  grond.isSome && !uitgenodigdVoorZitting

/-- Wat na zo'n uitspraak mogelijk is. -/
@[artikel "8:54" 2, artikel "8:54a" 2, artikel "8:55" 1]
inductive Vervolg where
  /-- Art. 8:55 lid 1: verzet bij dezelfde bestuursrechter; daarop wijst de uitspraak (art. 8:54 lid 2). -/
  | verzet
  /-- Art. 8:54a lid 2: het bestuursorgaan behandelt het beroepschrift als bezwaarschrift. -/
  | alsBezwaar
  deriving DecidableEq, Repr

/-- Art. 8:54 lid 2, 8:54a lid 2 en 8:55 lid 1: verzet staat alleen open tegen de uitspraak van art. 8:54. -/
@[artikel "8:54" 2, artikel "8:54a" 2, artikel "8:55" 1]
def Kennelijk.vervolg : Kennelijk → Vervolg
  | .uitkomst _ => .verzet
  | .tenOnrechteRechtstreeks => .alsBezwaar

/-- Art. 8:54a lid 2: voor het beslissen geldt art. 7:10 overeenkomstig. `beginpunt`: de dag waarna de beslistermijn
loopt. De wet zegt niet of dat het einde van de bezwaartermijn is, zoals in art. 7:10 lid 1, of de uitspraak. -/
@[artikel "8:54a" 2]
def art8_54a_beslistermijn (beginpunt : Dag) (adviescommissie : Bool) : Beslistermijn :=
  beslistermijnBezwaar beginpunt adviescommissie

/-! ## Verzet (art. 8:55) -/

/-- Wie verzet kan doen (art. 8:55 lid 1): een belanghebbende en het bestuursorgaan. -/
@[artikel "8:55" 1]
def art8_55_lid1_kanVerzetDoen (belanghebbende bestuursorgaan : Bool) : Bool := belanghebbende || bestuursorgaan

/-- De bepalingen van hoofdstuk 6 die bij verzet overeenkomstig gelden (art. 8:55 lid 2) en bij een verzoek om
proceskosten na intrekking van hoger beroep (art. 8:118 lid 3). Bij het laatste geldt art. 6:4 lid 3 niet. -/
@[artikel "8:55" 2, artikel "8:118" 3]
def verzetbepalingen (verzet : Bool) : List String :=
  (if verzet then ["6:4 lid 3"] else []) ++ ["6:5", "6:6", "6:7", "6:8", "6:9", "6:11", "6:14", "6:15", "6:17", "6:21"]

/-- Art. 8:55 lid 2 met 6:7 en 6:8: verzet kan tot zes weken na de bekendmaking van de uitspraak. -/
@[artikel "8:55" 2]
def verzet_laatsteDag (uitspraakVerzonden : Dag) : Option Dag := art6_8_laatsteDag uitspraakVerzonden

/-- Art. 8:55 lid 3: heeft hoger beroep tegen zo'n uitspraak schorsende werking, dan verzet ook. Dat geldt niet bij
beroep tegen niet tijdig beslissen (art. 8:55e lid 2). -/
@[artikel "8:55" 3, artikel "8:55e" 2]
def verzet_schorst (hogerBeroepSchorst nietTijdigBeslissen : Bool) : Bool := hogerBeroepSchorst && !nietTijdigBeslissen

/-- Art. 8:55 lid 4: de indiener die erom vraagt, moet worden gehoord, tenzij de rechter het verzet gegrond vindt. -/
@[artikel "8:55" 4]
def verzet_moetHoren (gevraagd verzetGegrond : Bool) : Bool := gevraagd && !verzetGegrond

/-- De kamer die over het verzet beslist (art. 8:55 lid 6). -/
@[artikel "8:55" 6]
structure Verzetkamer where
  eersteUitspraakDoor : Bestuurskamer
  kamer : Bestuurskamer
  /-- Er zit iemand in die ook de bestreden uitspraak deed. -/
  overlap : Bool
  deriving DecidableEq, Repr

/-- Art. 8:55 lid 6: op verzet tegen een meervoudige kamer beslist een meervoudige kamer, zonder overlap. -/
@[artikel "8:55" 6]
def Verzetkamer.inOrde (k : Verzetkamer) : Bool :=
  !k.overlap && (k.eersteUitspraakDoor != .meervoudig || k.kamer == .meervoudig)

/-- De uitspraak op verzet (art. 8:55 lid 7). -/
@[artikel "8:55" 7]
inductive Verzetuitspraak where
  | nietOntvankelijk | ongegrond | gegrond
  deriving DecidableEq, Repr

/-- Art. 8:55 lid 8 en 9: de uitspraak waartegen verzet is gedaan, blijft in stand, behalve bij gegrond verzet. Dan
vervalt zij en gaat het onderzoek verder in de stand waarin het was. -/
@[artikel "8:55" 8, artikel "8:55" 9]
def Verzetuitspraak.eersteUitspraakBlijft : Verzetuitspraak → Bool
  | .nietOntvankelijk | .ongegrond => true
  | .gegrond => false

/-- Art. 8:55 lid 10: bij gegrond verzet kan de rechter meteen op het beroep beslissen als nader onderzoek niets kan
toevoegen, en partijen konden worden gehoord en wisten dat dit kon. -/
@[artikel "8:55" 10]
def Verzetuitspraak.kanMeteenOpBeroep (u : Verzetuitspraak)
    (onderzoekVoegtNietsToe gelegenheidZitting gewezenOpBevoegdheid : Bool) : Bool :=
  u == .gegrond && onderzoekVoegtNietsToe && gelegenheidZitting && gewezenOpBevoegdheid

/-- Art. 8:55 lid 5: de andere partijen kunnen op die zitting worden gehoord. Dat is geen recht: de rechter beslist. -/
@[artikel "8:55" 5]
def verzet_anderenGehoord (zitting rechterStaatToe : Bool) : Bool := zitting && rechterStaatToe

end Wetgeving.Awb
