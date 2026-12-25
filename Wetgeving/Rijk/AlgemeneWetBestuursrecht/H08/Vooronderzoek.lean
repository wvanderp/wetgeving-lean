import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Kamers
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Partijen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen

/-!
# Awb, afdelingen 8.2.1a en 8.2.2: algemene bepaling en vooronderzoek

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:41a–8:51.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- Art. 8:41a: de rechter beslecht het geschil "zoveel mogelijk definitief". Kan dat, dan hoort hij het ook te doen. -/
@[artikel "8:41a"]
def art8_41a_voldaan (definitiefMogelijk definitiefBeslecht : Bool) : Bool := !definitiefMogelijk || definitiefBeslecht

/-! ## Stukken, verweer, repliek en dupliek (art. 8:42 en 8:43) -/

/-- De stukkenwisseling met het bestuursorgaan (art. 8:42). -/
@[artikel "8:42"]
structure Stukkenronde where
  /-- De dag waarop de gronden van het beroep aan het bestuursorgaan zijn verzonden. -/
  grondenVerzonden : Dag
  /-- De dag waarop de rechter om een verweerschrift vroeg, als hij dat deed. -/
  verweerGevraagd : Option Dag := none
  /-- Lid 2: het nieuwe einde van de termijnen na verlenging. -/
  verlengdTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 8:42 lid 1 en 2: de laatste dag voor de stukken en een vrijwillig verweerschrift: vier weken na verzending van
de gronden. -/
@[artikel "8:42" 1, artikel "8:42" 2]
def Stukkenronde.uitersteDagStukken (s : Stukkenronde) : Option Dag :=
  s.verlengdTot <|> AlgemeneTermijnenwet.einddag s.grondenVerzonden (.weken 4)

/-- Art. 8:42 lid 1, tweede zin: de laatste dag voor een gevraagd verweerschrift. De wet noemt geen begin van die vier
weken; hier tellen zij vanaf het verzoek. Zij kunnen ook samenvallen met de termijn van de eerste zin. -/
@[artikel "8:42" 1, artikel "8:42" 2]
def Stukkenronde.uitersteDagVerweer (s : Stukkenronde) : Option Dag :=
  s.verlengdTot <|> s.verweerGevraagd.bind fun d => AlgemeneTermijnenwet.einddag d (.weken 4)

/-- Art. 8:42 lid 1: de stukken sturen moet altijd, verweer voeren alleen als de rechter erom vraagt. -/
@[artikel "8:42" 1]
def Stukkenronde.voldaan (s : Stukkenronde) (stukken verweer : Option Dag) : Bool :=
  let opTijd (d u : Option Dag) := d.any fun x => u.any fun y => decide (x ≤ y)
  opTijd stukken s.uitersteDagStukken && (s.verweerGevraagd.isNone || opTijd verweer s.uitersteDagVerweer)

/-- Art. 8:43: na repliek moet het bestuursorgaan kunnen dupliceren, en andere partijen mogen ten minste één keer
schriftelijk reageren. -/
@[artikel "8:43" 1, artikel "8:43" 2]
def art8_43_voldaan (repliekGeboden dupliekGeboden anderePartijen uiteenzettingGeboden : Bool) : Bool :=
  (!repliekGeboden || dupliekGeboden) && (!anderePartijen || uiteenzettingGeboden)

/-! ## Horen en inlichtingen (art. 8:44 en 8:45) -/

/-- Een proces-verbaal in de procedure (art. 8:44, 8:45a, 8:50, 8:61 en 8:67). -/
@[artikel "8:44" 2, artikel "8:44" 3, artikel "8:50" 4, artikel "8:50" 5, artikel "8:61" 6, artikel "8:67" 3,
  artikel "8:67" 4]
structure ProcesVerbaal where
  doorGriffier : Bool
  ondertekendVoorzitter : Bool
  ondertekendGriffier : Bool
  /-- Een ontbrekende handtekening komt door verhindering en dat staat erin. -/
  verhinderingVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Voorzitter en griffier tekenen allebei, of de verhindering is vermeld. -/
@[artikel "8:44" 2, artikel "8:44" 3, artikel "8:50" 4, artikel "8:50" 5, artikel "8:61" 6, artikel "8:67" 3,
  artikel "8:67" 4]
def ProcesVerbaal.inOrde (p : ProcesVerbaal) : Bool :=
  p.doorGriffier && ((p.ondertekendVoorzitter && p.ondertekendGriffier) || p.verhinderingVermeld)

/-- Art. 8:44 lid 1: roept de rechter niet alle partijen op, dan mogen de andere het horen bijwonen en hun kant van de
zaak geven. -/
@[artikel "8:44" 1]
def art8_44_lid1_voldaan (allePartijenOpgeroepen overigenInGelegenheid : Bool) : Bool :=
  allePartijenOpgeroepen || overigenInGelegenheid

/-- Aan wie de rechter schriftelijke inlichtingen of stukken kan vragen (art. 8:45). -/
@[artikel "8:45" 1, artikel "8:45" 2, artikel "8:45" 3]
inductive Bevraagde where
  | partij
  | bestuursorgaan
  | werkgeverVanPartij
  /-- Ieder ander, zoals een buurman of een ngo. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 8:45 lid 1–3 met 8:28: moet de bevraagde antwoorden? Bestuursorganen en werkgevers ook als zij geen partij
zijn. Voor een partij volgt de plicht uit art. 8:28. Ieder ander mag weigeren. -/
@[artikel "8:28", artikel "8:45" 1, artikel "8:45" 2, artikel "8:45" 3]
def Bevraagde.verplicht : Bevraagde → Bool
  | .partij | .bestuursorgaan | .werkgeverVanPartij => true
  | .ander => false

/-- Art. 8:45 lid 2, 3 en 5: ook een bevraagde die geen partij is, kan een beroep doen op art. 8:29. -/
@[artikel "8:45" 2, artikel "8:45" 3, artikel "8:45" 5]
def Bevraagde.moetGeven (b : Bevraagde) (afscherming : Option Afschermverzoek) : Bool :=
  b.verplicht && afscherming.all fun a => a.gevolg != .plichtVervalt

/-- Art. 8:45 lid 4 en 8:47 lid 3: het voornemen om de Europese Commissie iets te vragen of een deskundige te benoemen,
wordt aan partijen gemeld. Of zij hun wensen kenbaar mogen maken, is aan de rechter. -/
@[artikel "8:45" 4, artikel "8:47" 3]
def voornemenInOrde (gemeldAanPartijen : Bool) : Bool := gemeldAanPartijen

/-- Wie zonder partij te zijn in mededingingszaken opmerkingen kan maken (art. 8:45a lid 1 en 2). -/
@[artikel "8:45a" 1, artikel "8:45a" 2]
inductive Mededingingsautoriteit where
  | europeseCommissie | autoriteitConsumentEnMarkt
  deriving DecidableEq, Repr

/-- Art. 8:45a lid 1 en 2: schriftelijke opmerkingen kunnen op eigen wens; mondelinge alleen met toestemming van de
rechter, terwijl partijen erbij kunnen zijn. -/
@[artikel "8:45a" 1, artikel "8:45a" 2]
def art8_45a_magOpmerken (_a : Mededingingsautoriteit)
    (partij wensGeuit mondeling toestemming partijenAanwezig : Bool) :
    Bool :=
  !partij && if mondeling then toestemming && partijenAanwezig else wensGeuit

/-- Art. 8:45a lid 3: partijen horen schriftelijk welke stukken de autoriteiten kregen. -/
@[artikel "8:45a" 3]
def art8_45a_lid3_voldaan (stukkenVerstrekt partijenSchriftelijkIngelicht : Bool) : Bool :=
  !stukkenVerstrekt || partijenSchriftelijkIngelicht

/-! ## Getuigen, deskundigen en onderzoek ter plaatse (art. 8:46–8:51) -/

/-- De aankondiging van een getuigenverhoor aan partijen (art. 8:46 lid 2). -/
@[artikel "8:46" 2]
structure Getuigenbericht where
  meegedeeld : Dag
  namenEnWoonplaatsen : Bool
  plaatsEnTijdstip : Bool
  feiten : Bool
  deriving DecidableEq, Repr

/-- Art. 8:46 lid 2: ten minste een week tevoren. -/
@[artikel "8:46" 1, artikel "8:46" 2]
def Getuigenbericht.inOrde (b : Getuigenbericht) (verhoor : Dag) : Bool :=
  b.namenEnWoonplaatsen && b.plaatsEnTijdstip && b.feiten && decide (b.meegedeeld + weken 1 ≤ verhoor)

/-- Art. 8:46 lid 2 en 3: het verhoor in het vooronderzoek is goed verlopen. Partijen wisten het op tijd, wie nog moest worden gehoord wachtte
buiten (art. 179 lid 1 Rv), en het proces-verbaal voldoet aan art. 180 lid 1–3 en 5 Rv. -/
@[artikel "8:46" 2, artikel "8:46" 3]
def Getuigenbericht.verhoorInOrde (b : Getuigenbericht) (verhoor : Dag)
    (aanwezig : List WetboekVanBurgerlijkeRechtsvordering.Medegetuige) (p : WetboekVanBurgerlijkeRechtsvordering.Verhoorverslag) : Bool :=
  b.inOrde verhoor && aanwezig.all (·.magErbijZijn) && p.inOrde

/-- De benoeming van een deskundige (art. 8:47 lid 1–4). -/
@[artikel "8:47" 1, artikel "8:47" 2, artikel "8:47" 3, artikel "8:47" 4]
structure Deskundigenbenoeming where
  voornemenGemeld : Bool
  opdrachtVermeld : Bool
  /-- De termijn voor het schriftelijk verslag is gesteld en vermeld. -/
  termijnVermeld : Bool
  deriving DecidableEq, Repr

@[artikel "8:47" 1, artikel "8:47" 2, artikel "8:47" 3, artikel "8:47" 4]
def Deskundigenbenoeming.inOrde (b : Deskundigenbenoeming) : Bool :=
  voornemenInOrde b.voornemenGemeld && b.opdrachtVermeld && b.termijnVermeld

/-- Aan welke arts de onderzoekende arts inlichtingen kan vragen (art. 8:48 lid 1). -/
@[artikel "8:48" 1]
inductive Bevraagdearts where
  | behandelend | verzekeringsarts | adviserendArtsBestuursorgaan
  deriving DecidableEq, Repr

/-- Art. 8:48 lid 1 en 2: deze artsen verstrekken wat voor het onderzoek van belang is, voor zover dat de persoonlijke
levenssfeer niet onevenredig schaadt. -/
@[artikel "8:48" 1, artikel "8:48" 2]
def art8_48_verstrekken (_a : Bevraagdearts) (vanBelang levenssfeerOnevenredigGeschaad : Bool) : Bool :=
  vanBelang && !levenssfeerOnevenredigGeschaad

/-- Art. 8:49: de bestuursrechter kan tolken benoemen, ambtshalve of op verzoek. -/
@[artikel "8:49"]
def art8_49_kanTolkBenoemen (doorBestuursrechter : Bool) : Bool := doorBestuursrechter

/-- Een onderzoek ter plaatse (art. 8:50 en 8:51). -/
@[artikel "8:50", artikel "8:51"]
structure OnderzoekTerPlaatse where
  /-- Art. 8:51: opgedragen aan de griffier. -/
  doorGriffier : Bool
  /-- De toegang is redelijkerwijs nodig voor de taak. -/
  toegangNodig : Bool
  /-- Het gaat om een woning en de bewoner geeft geen toestemming. -/
  woningZonderToestemming : Bool := false
  /-- Art. 8:51 lid 1: de rechter gaf een machtiging tot binnentreden. -/
  machtiging : Bool := false
  /-- Art. 8:50 lid 3: plaats en tijdstip zijn aan partijen gemeld. -/
  partijenIngelicht : Bool
  deriving DecidableEq, Repr

vereist AlgemeneWetOpHetBinnentreden art "2" voor OnderzoekTerPlaatse omdat "wie een machtiging nodig heeft"

/-- Art. 8:50 lid 1 en 8:51 lid 1: er is toegang tot elke plaats voor zover nodig. De griffier heeft voor een woning
zonder toestemming een machtiging nodig, die de rechter kan geven. Dat de rechter zelf er geen nodig heeft, is afgeleid
uit het feit dat alleen art. 8:51 een machtiging noemt. -/
@[artikel "8:50" 1, artikel "8:51" 1]
def OnderzoekTerPlaatse.toegang (o : OnderzoekTerPlaatse) : Bool :=
  o.toegangNodig && !(o.doorGriffier && o.woningZonderToestemming && !o.machtiging)

/-- Art. 8:50 lid 2 en 8:51 lid 2: bestuursorganen moeten meewerken voor zover het onderzoek dat vereist. -/
@[artikel "8:50" 2, artikel "8:51" 2]
def art8_50_lid2_medewerkingVerplicht (bestuursorgaan vereistVoorOnderzoek : Bool) : Bool :=
  bestuursorgaan && vereistVoorOnderzoek

/-- Art. 8:50 lid 3–5 en 8:51 lid 2 en 3: partijen zijn ingelicht en er is een proces-verbaal. Doet de griffier het
onderzoek, dan is alleen zijn handtekening nodig. -/
@[artikel "8:50" 3, artikel "8:50" 4, artikel "8:50" 5, artikel "8:51" 2, artikel "8:51" 3]
def OnderzoekTerPlaatse.vastgelegd (o : OnderzoekTerPlaatse) (p : ProcesVerbaal) : Bool :=
  o.partijenIngelicht && if o.doorGriffier then p.doorGriffier && p.ondertekendGriffier else p.inOrde

end Wetgeving.Awb
