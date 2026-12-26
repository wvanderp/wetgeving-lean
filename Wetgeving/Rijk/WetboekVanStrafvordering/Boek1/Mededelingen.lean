import Wetgeving.Rijk.Politiewet2012.H01.Politie
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel IIB: kennisgeving van gerechtelijke mededelingen (art. 36a–36n)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Art. 36a–36d: vormen -/

/-- Art. 36a lid 1: mededelingen gaan uit op last van het openbaar ministerie dat de zaak opspoort, vervolgt of het laatst
vervolgde, tenzij de wet anders bepaalt. Het kan ieder om de nodige inlichtingen vragen, met de uitzonderingen van art. 96a
lid 3. Verzoeken kunnen elektronisch (lid 2). -/
@[artikel "36a" 1, artikel "36a" 2]
def art36a_inlichtingenVorderen (noodzakelijk uitgezonderd96a : Bool) : Bool := noodzakelijk && !uitgezonderd96a

/-- Hoe een gerechtelijke mededeling wordt gedaan (art. 36b lid 1 en 2). -/
@[artikel "36b" 1, artikel "36b" 2]
inductive Mededelingsvorm where
  | uitreiking
  | elektronischeOverdracht
  | toezending
  /-- Zo spoedig mogelijk schriftelijk vastgelegd (lid 4), met de gegevens van art. 36h lid 1. -/
  | mondeling
  deriving DecidableEq, Repr

/-- Art. 36b lid 2: betekening is uitreiking of elektronische overdracht. -/
@[artikel "36b" 2, artikel "36b" 3, artikel "36b" 4]
def Mededelingsvorm.betekening : Mededelingsvorm → Bool
  | .uitreiking | .elektronischeOverdracht => true
  | _ => false

/-- Art. 36b lid 2: elektronisch gaat voor; lukt dat niet of niet binnen een redelijke termijn, dan uitreiking. -/
@[artikel "36b" 2]
def art36b_betekeningsvorm (elektronischTijdigMogelijk : Bool) : Mededelingsvorm :=
  if elektronischTijdigMogelijk then .elektronischeOverdracht else .uitreiking

/-- Een mededeling, voor de vraag of zij moet worden betekend (art. 36c). -/
structure Mededeling where
  /-- De wet schrijft betekening voor. -/
  betekeningVoorgeschreven : Bool := false
  /-- Een dagvaarding of aanzegging die aan het openbaar ministerie of de procureur-generaal bij de Hoge Raad is opgedragen. -/
  dagvaardingOfAanzegging : Bool := false
  /-- De wet bepaalt anders: geen betekening van die dagvaarding of aanzegging. -/
  andersBepaald : Bool := false
  /-- De wet bepaalt dat het mondeling gebeurt. -/
  mondeling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 36c: welke vorm is voorgeschreven? Zonder bijzondere bepaling volstaat toezending. -/
@[artikel "36c" 1, artikel "36c" 2]
def Mededeling.vorm (m : Mededeling) (elektronischTijdigMogelijk : Bool) : Mededelingsvorm :=
  if m.betekeningVoorgeschreven || (m.dagvaardingOfAanzegging && !m.andersBepaald) then
    art36b_betekeningsvorm elektronischTijdigMogelijk
  else if m.mondeling then .mondeling else .toezending

/-- Wie uitreikt (art. 36d lid 1 en 3). -/
@[artikel "36d" 1, artikel "36d" 3]
inductive Bezorger where
  | postvervoerbedrijf
  | aangewezenVervoerder
  /-- Lid 3: aangesteld voor de politietaak. -/
  | ambtenaarVanPolitie (a : Politiewet2012.Aanstelling)
  /-- Lid 3: aangewezen bij ministeriële regeling. -/
  | andereFunctionaris (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 36d: mag deze bezorger uitreiken? Politie en andere functionarissen alleen in opdracht van het openbaar ministerie.
Elektronische overdracht gaat via de aangewezen voorziening (lid 2). -/
@[artikel "36d" 1, artikel "36d" 2, artikel "36d" 3]
def Bezorger.bevoegd (opdrachtOM : Bool) : Bezorger → Bool
  | .postvervoerbedrijf | .aangewezenVervoerder => true
  | .ambtenaarVanPolitie a => opdrachtOM && Politiewet2012.art2_voorPolitietaak a
  | .andereFunctionaris aangewezen => opdrachtOM && aangewezen

/-! ## Art. 36e–36g: uitreiking aan een natuurlijk persoon -/

/-- De geadresseerde (art. 36e). -/
@[artikel "36e"]
structure Geadresseerde where
  /-- Lid 1 onder a: in Nederland gedetineerd in verband met deze zaak, of in een geval dat bij of krachtens algemene maatregel van
  bestuur is bepaald. -/
  gedetineerd : Bool := false
  /-- Ingeschreven als ingezetene in de basisregistratie personen. -/
  ingeschrevenBRP : Bool := false
  /-- Een bekende woon- of verblijfplaats in Nederland. -/
  verblijfplaatsNederland : Bool := false
  /-- Lid 3: een bekende woon- of verblijfplaats in het buitenland. -/
  verblijfplaatsBuitenland : Bool := false
  deriving DecidableEq, Repr

/-- Waar de uitreiking moet plaatsvinden. -/
inductive Uitreikingsplaats where
  | inPersoon
  | brpAdres
  | woonOfVerblijfplaats
  /-- Lid 3: toezending naar het buitenland, rechtstreeks of via de buitenlandse autoriteit. -/
  | buitenland
  /-- Lid 2 onder b: aan de autoriteit van welke de mededeling uitgaat. -/
  | autoriteit
  deriving DecidableEq, Repr

/-- Art. 36e lid 1 en 3: waar moet worden uitgereikt? Het adres in de basisregistratie gaat voor op de feitelijke verblijfplaats.
Uitreiking in persoon mag altijd (`inPersoon` is hier: moet in persoon). -/
@[artikel "36e" 1, artikel "36e" 3]
def Geadresseerde.uitreikingsplaats (g : Geadresseerde) (inPersoonVoorgeschreven : Bool) : Uitreikingsplaats :=
  if g.gedetineerd || inPersoonVoorgeschreven then .inPersoon
  else if g.ingeschrevenBRP then .brpAdres
  else if g.verblijfplaatsNederland then .woonOfVerblijfplaats
  else if g.verblijfplaatsBuitenland then .buitenland
  else .autoriteit

/-- **Wie gedetineerd is, moet de mededeling zelf in handen krijgen.** Een inschrijving op een adres maakt dat niet anders. -/
theorem art36e_gedetineerde (g : Geadresseerde) (h : g.gedetineerd = true) (p : Bool) :
    g.uitreikingsplaats p = .inPersoon := by simp [Geadresseerde.uitreikingsplaats, h]

/-- Wat er bij de aanbieding aan een adres gebeurt (art. 36e lid 2). -/
@[artikel "36e" 2]
inductive Aanbieding where
  | geadresseerdeZelf
  /-- a: een ander op dat adres, die zich bereid verklaart het stuk onverwijld door te geven. -/
  | anderOpAdres (bereidDoorTeGeven : Bool)
  | niemand
  deriving DecidableEq, Repr

/-- Wat de betekening oplevert. -/
inductive Betekeningsresultaat where
  | inPersoon
  | nietInPersoon
  | aanAutoriteit
  deriving DecidableEq, Repr

/-- Art. 36e lid 2: het resultaat van de aanbieding aan het adres. -/
@[artikel "36e" 2]
def Aanbieding.resultaat : Aanbieding → Betekeningsresultaat
  | .geadresseerdeZelf => .inPersoon
  | .anderOpAdres true => .nietInPersoon
  | .anderOpAdres false | .niemand => .aanAutoriteit

/-- Art. 36e lid 2 onder b: moet na uitreiking aan de autoriteit een afschrift naar het adres? Als de geadresseerde op de dag van
aanbieding en ten minste vijf dagen daarna op het vermelde adres stond ingeschreven (`ingeschrevenTot`: de laatste dag van die
inschrijving, `none`: nog steeds). Sinds 1 juli 2025 gaat het afschrift alleen daarheen, niet ook naar een adres dat de verdachte zelf opgaf; daarvoor
geldt art. 36g, maar alleen bij een dagvaarding of oproeping. -/
@[artikel "36e" 2]
def art36e_afschriftToezenden (aangeboden ingeschrevenVanaf : Dag) (ingeschrevenTot : Option Dag) : Bool :=
  decide (ingeschrevenVanaf ≤ aangeboden) && ingeschrevenTot.all fun t => decide (aangeboden + 5 ≤ t)

/-- Art. 36e lid 3: hoe een stuk voor iemand in het buitenland wordt vertaald. -/
@[artikel "36e" 3]
inductive Vertaalplicht where
  | volledig | essentieleOnderdelen
  deriving DecidableEq, Repr

/-- Art. 36e lid 3: een dagvaarding wordt volledig vertaald; bij andere stukken volstaan de essentiële onderdelen. -/
@[artikel "36e" 3, artikel "36e" 4]
def art36e_vertaling (dagvaarding : Bool) : Vertaalplicht := if dagvaarding then .volledig else .essentieleOnderdelen

/-- Art. 36e lid 3 en 36f lid 2: wanneer een betekening op afstand als betekening in persoon geldt: de buitenlandse autoriteit
bericht dat is uitgereikt, of de geadresseerde heeft zich toegang verschaft tot de elektronische voorziening. Het bericht dat er
iets klaarstaat (art. 36f lid 1) is daarvoor niet genoeg. -/
@[artikel "36e" 3, artikel "36f" 1, artikel "36f" 2, artikel "36f" 3]
def opAfstandInPersoon (berichtBuitenlandseAutoriteit toegangTotVoorziening : Bool) : Bool :=
  berichtBuitenlandseAutoriteit || toegangTotVoorziening

/-- Het adres dat de verdachte voor de strafzaak opgaf (art. 36g lid 1). -/
@[artikel "36g" 1, artikel "36g" 2]
inductive Adresopgave where
  /-- a -/ | eersteVerhoor
  /-- b -/ | beginTerechtzitting
  /-- c: door of namens hem bij het instellen van een gewoon rechtsmiddel. -/ | instellenRechtsmiddel
  deriving DecidableEq, Repr

/-- Art. 36g lid 3: waarom geen afschrift hoeft te worden gestuurd. -/
@[artikel "36g" 3]
inductive GeenAfschrift where
  /-- a -/ | zelfdeAdresAlsUitreiking
  /-- b -/ | opgaveIngetrokken
  /-- c: na de opgave zijn inschrijving in de basisregistratie gewijzigd. -/ | nieuweInschrijving
  /-- d: "in persoon is betekend". -/ | inPersoonBetekend
  deriving DecidableEq, Repr

/-- Art. 36g: moet een afschrift van de dagvaarding of oproeping naar het laatst opgegeven adres in Nederland? De termijn voor de
dagvaarding geldt ook voor dit afschrift (lid 4). -/
@[artikel "36g" 1, artikel "36g" 3, artikel "36g" 4, artikel "36g" 5]
def art36g_afschrift (opgegeven : List Adresopgave) (uitzondering : Option GeenAfschrift) : Bool :=
  !opgegeven.isEmpty && uitzondering.isNone

/-- Is de dagvaarding al in persoon betekend, dan hoeft er geen afschrift meer (art. 36g lid 3 onder d). Dat kan sinds 1 juli 2025 ook zonder dat iemand haar
uitreikte: wie haar elektronisch opent, geldt als in persoon betekend (art. 36f lid 2). -/
@[artikel "36g" 3]
def art36g_uitzonderingBetekend (r : Betekeningsresultaat) (opAfstand : Bool) : Option GeenAfschrift :=
  if r == .inPersoon || opAfstand then some .inPersoonBetekend else none

/-- **Wie zijn dagvaarding elektronisch opent, krijgt geen afschrift meer thuis**, ook als hij daarvoor een adres opgaf. -/
theorem art36g_elektronisch (l : List Adresopgave) (r : Betekeningsresultaat) :
    art36g_afschrift l (art36g_uitzonderingBetekend r (opAfstandInPersoon false true)) = false := by
  simp [art36g_afschrift, art36g_uitzonderingBetekend, opAfstandInPersoon]

/-! ## Art. 36h en 36i: vastlegging -/

/-- Een akte van uitreiking (art. 36h). -/
@[artikel "36h"]
structure Uitreikingsakte where
  autoriteit : Bool
  nummer : Bool
  bestemdVoor : Bool
  /-- Lid 1 onder d: aan wie is uitgereikt; zijn identiteit zo mogelijk gecontroleerd met een identiteitsbewijs (lid 3). -/
  uitgereiktAan : Bool
  plaats : Bool
  dagEnUur : Bool
  ondertekend : Bool
  /-- Lid 2: na uitreiking aan de autoriteit met toezending ook de dag van aanbieding aan het adres. -/
  dagVanAanbieding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 36h lid 1–3 en 5: is de akte volledig? -/
@[artikel "36h" 1, artikel "36h" 2, artikel "36h" 3, artikel "36h" 5]
def Uitreikingsakte.volledig (a : Uitreikingsakte) (afschriftToegezonden : Bool) : Bool :=
  a.autoriteit && a.nummer && a.bestemdVoor && a.uitgereiktAan && a.plaats && a.dagEnUur && a.ondertekend &&
    (!afschriftToegezonden || a.dagVanAanbieding)

/-- Art. 36h lid 4: het proces-verbaal van een mondelinge mededeling bevat dezelfde gegevens als de akte. -/
@[artikel "36h" 4]
def art36h_lid4_mondeling (a : Uitreikingsakte) : Bool := { a with ondertekend := true }.volledig false

/-- Art. 36i: wat bij elektronische overdracht wordt vastgelegd: autoriteit, nummer, geadresseerde, en wijze, dag en uur waarop
hij zich toegang verschafte. -/
@[artikel "36i" 1, artikel "36i" 2]
def art36i_volledig (autoriteit nummer bestemdVoor wijzeDagEnUurToegang : Bool) : Bool :=
  autoriteit && nummer && bestemdVoor && wijzeDagEnUurToegang

/-! ## Art. 36j–36n: organisaties en gebreken -/

/-- Een geadresseerde die geen natuurlijk persoon is (art. 36j en 36k). -/
@[artikel "36j", artikel "36k"]
inductive Organisatie where
  | rechtspersoon
  /-- Ook een vennootschap zonder rechtspersoonlijkheid. -/
  | maatschap
  /-- Art. 36k lid 4 -/ | doelvermogen | rederij
  deriving DecidableEq, Repr

/-- Aan wie wordt uitgereikt. -/
inductive Ontvanger where
  | bestuurder
  /-- Een boekhouder of lid van de rederij. -/
  | boekhouderOfLidRederij
  | aansprakelijkeVennoot
  | gemachtigde
  /-- In dienstbetrekking, bereid te bezorgen, en aangetroffen op een plaats van lid 1. -/
  | werknemer (bereid opPlaatsLid1 : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 36j lid 2 en 36k lid 2 en 4: wie de organisatie zelf vertegenwoordigt. -/
@[artikel "36j" 2, artikel "36k" 2, artikel "36k" 4]
def Organisatie.vertegenwoordigt : Organisatie → Ontvanger → Bool
  | _, .gemachtigde => true
  | .rechtspersoon, .bestuurder | .doelvermogen, .bestuurder => true
  | .maatschap, .aansprakelijkeVennoot => true
  | .rederij, .boekhouderOfLidRederij => true
  | _, _ => false

/-- Art. 36j lid 2 en 3, 36k lid 2–4 en 36l: het resultaat van de uitreiking. Lukt het niet, dan gaat het stuk naar de autoriteit,
die altijd een afschrift naar het vermelde adres stuurt. -/
@[artikel "36j" 1, artikel "36j" 2, artikel "36j" 3, artikel "36k" 1, artikel "36k" 2, artikel "36k" 3, artikel "36k" 4,
  artikel "36l"]
def Organisatie.resultaat (o : Organisatie) (ontvanger : Ontvanger) : Betekeningsresultaat :=
  if o.vertegenwoordigt ontvanger then .inPersoon
  else match ontvanger with
    | .werknemer true true => .nietInPersoon
    | _ => .aanAutoriteit

/-- **Een receptioniste kan een dagvaarding aannemen, maar niet in persoon.** Dat bepaalt of de termijn voor hoger beroep loopt
(art. 408). -/
example : Organisatie.rechtspersoon.resultaat (.werknemer true true) = .nietInPersoon ∧
    Organisatie.rechtspersoon.resultaat .gemachtigde = .inPersoon := by decide

/-- Art. 36m: welke bepalingen voor natuurlijke personen ook voor organisaties gelden. Van art. 36e en 36n maar enkele leden:
de vijfdagenregel van art. 36e lid 2 en de oproeping van art. 36n lid 2 niet. -/
@[artikel "36m"]
def art36m_geldt (artikel : String) (lid : Nat) : Bool :=
  ["36b", "36c", "36d", "36f", "36g", "36i"].contains artikel ||
    (artikel == "36e" && (lid == 3 || lid == 4)) || (artikel == "36h" && (lid == 1 || lid == 3 || lid == 5)) ||
    (artikel == "36n" && (lid == 1 || lid == 3))

/-- Hoe de niet verschenen verdachte is opgeroepen (art. 36n). -/
@[artikel "36n"]
structure Betekeningsgebrek where
  /-- Lid 1: uitreiking in strijd met deze afdeling. -/
  uitreikingOnjuist : Bool := false
  /-- Lid 2: ingeschreven als ingezetene, maar verblijft feitelijk elders. -/
  verblijftElders : Bool := false
  /-- Lid 3: het afschrift van art. 36g is niet of te laat verzonden. -/
  afschriftVerzuimd : Bool := false
  /-- Lid 3 onder a: de zittingsdag was hem tevoren bekend. -/
  dagBekend : Bool := false
  /-- Lid 3 onder b: hij stelt kennelijk geen prijs op berechting in zijn aanwezigheid. -/
  steltGeenPrijsOpAanwezigheid : Bool := false
  deriving DecidableEq, Repr

/-- Wat de rechter doet. -/
inductive Gebreksgevolg where
  | kanNietigVerklaren | kanOproepen | moetSchorsen
  deriving DecidableEq, Repr

/-- Art. 36n: de gevolgen. Alleen schorsing wegens het gemiste afschrift is verplicht. -/
@[artikel "36n" 1, artikel "36n" 2, artikel "36n" 3]
def Betekeningsgebrek.gevolgen (b : Betekeningsgebrek) : List Gebreksgevolg :=
  (if b.uitreikingOnjuist then [.kanNietigVerklaren] else []) ++
  (if b.verblijftElders then [.kanOproepen] else []) ++
  (if b.afschriftVerzuimd && !b.dagBekend && !b.steltGeenPrijsOpAanwezigheid then [.moetSchorsen] else [])

/-- **Een fout in de betekening kan zonder gevolg blijven, een vergeten afschrift niet.** Bij een onjuiste uitreiking "kan" de rechter
nietig verklaren; bij een verzuimd afschrift "beveelt" hij schorsing. -/
theorem art36n_afschriftZwaarder :
    ({ uitreikingOnjuist := true } : Betekeningsgebrek).gevolgen = [.kanNietigVerklaren] ∧
    ({ afschriftVerzuimd := true } : Betekeningsgebrek).gevolgen = [.moetSchorsen] := by decide

end Wetgeving.WetboekVanStrafvordering
