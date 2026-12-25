import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Behandeling

/-!
# Awb, afdeling 8.1.6a: elektronisch verkeer met de bestuursrechter

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:36a–8:36g.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De plicht om digitaal te procederen (art. 8:36a, 8:36b en 8:36g) geldt op de peildatum alleen voor de soorten zaken
waarvoor zij in werking is getreden. Voor de andere zaken geldt een tweede tekst van art. 8:36c. Art. 8:40a, dat daar
afdeling 2.3 van toepassing verklaarde, is vervallen.
Welke tekst geldt, is hier invoer: `Zaaksoort`. Het BWB-bestand bevat beide teksten, maar niet de lijst van zaken.
-/

namespace Wetgeving.Awb

/-- Is de plicht om digitaal te procederen voor dit soort zaken in werking? -/
@[artikel "8:36a"]
inductive Zaaksoort where
  | digitaalInWerking
  | overig
  deriving DecidableEq, Repr

/-- Wie procedeert (art. 8:36b lid 1). -/
@[artikel "8:36b" 1]
inductive Procespartij where
  | natuurlijkPersoon
  /-- Een vereniging waarvan de statuten niet in een notariële akte staan. -/
  | informeleVereniging
  /-- Iedere andere partij, zoals een bestuursorgaan of een bv. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 8:36a lid 1–4 en 8:36b lid 1 en 2: moet deze partij digitaal procederen? Dat geldt voor beroep, verzoeken,
verzet, overige stukken en een bezwaarschrift dat als rechtstreeks beroep wordt doorgezonden. `uitzonderingAmvb`: een
uitzondering bij algemene maatregel van bestuur. -/
@[artikel "8:36a" 1, artikel "8:36a" 2, artikel "8:36a" 3, artikel "8:36a" 4, artikel "8:36b" 1, artikel "8:36b" 2]
def moetDigitaal (z : Zaaksoort) (p : Procespartij) (beroepsmatigVertegenwoordigd uitzonderingAmvb : Bool) : Bool :=
  z == .digitaalInWerking && !uitzonderingAmvb && (p == .overig || beroepsmatigVertegenwoordigd)

/-- Een burger zonder advocaat mag altijd op papier procederen. -/
theorem moetDigitaal_burgerOpPapier (z : Zaaksoort) (u : Bool) : moetDigitaal z .natuurlijkPersoon false u = false := by
  cases z <;> cases u <;> rfl

/-- Art. 8:36a lid 5–7: wat er met een stuk gebeurt dat ten onrechte op papier is ingediend. -/
@[artikel "8:36a" 5, artikel "8:36a" 6, artikel "8:36a" 7]
structure Papierverzuim where
  /-- Lid 5: de rechter bood een termijn om het verzuim te herstellen. -/
  hersteltermijnGeboden : Bool
  hersteld : Bool := false
  /-- Lid 6: de rechter laat de procedure op papier doorgaan. -/
  voortzettingOpPapier : Bool := false
  /-- Lid 7: het stuk kwam na de termijn, maar de indiener was redelijkerwijs niet in verzuim. -/
  nietInVerzuim : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:36a lid 5–7: het beroep kan niet-ontvankelijk worden verklaard, of het stuk kan buiten beschouwing blijven.
-/
@[artikel "8:36a" 5, artikel "8:36a" 6, artikel "8:36a" 7]
def Papierverzuim.kanGevolgHebben (v : Papierverzuim) : Bool :=
  v.hersteltermijnGeboden && !v.hersteld && !v.voortzettingOpPapier && !v.nietInVerzuim

/-- Art. 8:36b lid 3: hoe een partij die niet digitaal hoeft en dat ook niet doet, de stukken krijgt: op papier, of
digitaal als zij dat wil. -/
@[artikel "8:36b" 3, artikel "8:36g"]
def krijgtStukkenOpPapier (moet procedeertDigitaal wilDigitaalOntvangen : Bool) : Bool :=
  !moet && !procedeertDigitaal && !wilDigitaalOntvangen

/-- Een bericht in het digitale systeem van de bestuursrechter (art. 8:36c). `T` is het soort tijdstip. -/
@[artikel "8:36c"]
inductive Systeembericht (T : Type) where
  /-- Lid 1: een bericht aan de rechter, dat zijn systeem op dit tijdstip bereikte. -/
  | aanRechter (systeemBereikt : T)
  /-- Lid 2 en 3: een bericht van de rechter of een andere partij, met het tijdstip van de kennisgeving buiten het
  systeem. -/
  | metKennisgeving (kennisgevingVerzonden : T)
  /-- Lid 4: de geadresseerde ziet af van bereikbaarheid buiten het systeem; het bericht werd op dit tijdstip
  toegankelijk. -/
  | zonderKennisgeving (toegankelijk : T)
  deriving DecidableEq, Repr

/-- Art. 8:36c lid 1–4: het tijdstip van ontvangst. In beide teksten van het artikel gelijk. -/
@[artikel "8:36c" 1, artikel "8:36c" 2, artikel "8:36c" 3, artikel "8:36c" 4]
def Systeembericht.ontvangen {T : Type} : Systeembericht T → T
  | .aanRechter t | .metKennisgeving t | .zonderKennisgeving t => t

/-- Art. 8:36c lid 1, slot: de indiener krijgt een ontvangstbevestiging. Dat staat alleen in de tekst voor zaken waarin
de digitale plicht in werking is. -/
@[artikel "8:36c" 1]
def art8_36c_bevestigingVereist : Zaaksoort → Bool
  | .digitaalInWerking => true
  | .overig => false

/-- Art. 8:36a lid 2 met 6:9 en 8:36c lid 1: een digitaal beroepschrift is op tijd als het systeem het uiterlijk op de
laatste dag bereikte. -/
@[artikel "8:36a" 2, artikel "8:36c" 1]
def digitaalBeroepOpTijd (laatsteDag systeemBereikt : Dag) : Bool :=
  art6_9_tijdig laatsteDag { ontvangen := (Systeembericht.aanRechter systeemBereikt).ontvangen }

/-- Art. 8:36d: aan een eis van ondertekening is voldaan door een elektronische handtekening die aan de eisen van de
algemene maatregel van bestuur voldoet, of doordat een beroep- of verzoekschrift in het systeem is ingediend. -/
@[artikel "8:36d" 1, artikel "8:36d" 2]
def art8_36d_ondertekend (handtekeningVoldoet beroepOfVerzoekschriftInSysteem : Bool) : Bool :=
  handtekeningVoldoet || beroepOfVerzoekschriftInSysteem

/-- Waarvan een beeld- of geluidsopname kan worden gemaakt (art. 8:36e). -/
@[artikel "8:36e"]
inductive Opnamemoment where
  | inlichtingen           -- a, art. 8:44
  | mondelingeOpmerkingen  -- b, art. 8:45a lid 2
  | onderzoekTerPlaatse    -- c, art. 8:50 en 8:51
  | zitting                -- d, art. 8:61
  deriving DecidableEq, Repr

/-- Art. 8:36e: een opname vervangt het proces-verbaal alleen als zij door of namens de rechter is gemaakt, een
zakelijke samenvatting bevat en de rechter dat bepaalt. Bij de mondelinge uitspraak kan het niet: art. 8:67 staat er
niet bij. -/
@[artikel "8:36e"]
def art8_36e_vervangt (_m : Opnamemoment) (doorOfNamensRechter zakelijkeSamenvatting bepaald : Bool) : Bool :=
  doorOfNamensRechter && zakelijkeSamenvatting && bepaald

/-- Art. 8:36ea: geldt de digitale plicht niet, dan kan de rechter de elektronische weg openstellen. De partij mag haar
dan gebruiken, maar hoeft niet. -/
@[artikel "8:36ea"]
def magDigitaal (moet opengesteld : Bool) : Bool := moet || opengesteld

/-- In zaken waarin de digitale plicht niet geldt, beslist alleen de rechter of de elektronische weg open is. Bij een
bestuursorgaan is dat anders: daar geeft art. 2:13 lid 1 een recht. -/
theorem magDigitaal_overig (p : Procespartij) (v u o : Bool) : magDigitaal (moetDigitaal .overig p v u) o = o := by
  cases o <;> rfl

/-- Waarover bij of krachtens algemene maatregel van bestuur regels kunnen komen (art. 8:36f). -/
@[artikel "8:36f"]
inductive DigitaleRegelgeving where
  | elektronischVerkeer
  | digitaalSysteem
  /-- Wanneer een te late indiening door een storing verschoonbaar is. -/
  | storingen
  | opnamen
  /-- Stond alleen in het vervallen art. 8:40a lid 3. -/
  | videoconferentie
  deriving DecidableEq, Repr

/-- Art. 8:36f lid 1 en 2: de wettelijke grondslag voor deze regels. Videoconferentie wordt niet meer genoemd. -/
@[artikel "8:36f" 1, artikel "8:36f" 2]
def DigitaleRegelgeving.toegestaan : DigitaleRegelgeving → Bool
  | .videoconferentie => false
  | .elektronischVerkeer | .digitaalSysteem | .storingen | .opnamen => true

/-- Met art. 8:40a verdween de uitdrukkelijke grondslag voor regels over videoconferentie; de andere onderwerpen dekt
art. 8:36f. -/
theorem DigitaleRegelgeving.alleenVideoconferentieNiet (d : DigitaleRegelgeving) :
    d.toegestaan = false ↔ d = .videoconferentie := by cases d <;> decide

end Wetgeving.Awb
