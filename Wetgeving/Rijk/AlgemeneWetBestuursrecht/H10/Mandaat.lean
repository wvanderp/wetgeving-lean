import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Boete

/-!
# Awb, titel 10.1: mandaat, delegatie en attributie

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 10:1–10:23.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Afdeling 10.1.1: mandaat -/

/-- Waarvoor een bestuursorgaan een ander namens zich laat optreden (art. 10:1 en 10:12). -/
@[artikel "10:1", artikel "10:12"]
inductive Vertegenwoordigingssoort where
  /-- Art. 10:1: besluiten nemen. -/
  | mandaat
  /-- Art. 10:12: privaatrechtelijke rechtshandelingen. -/
  | volmacht
  /-- Art. 10:12: handelingen die geen van beide zijn. -/
  | machtiging
  deriving DecidableEq, Repr

/-- Art. 10:12: de afdeling geldt overeenkomstig voor volmacht en machtiging, maar alleen aan iemand die onder de
verantwoordelijkheid van het bestuursorgaan werkt. -/
@[artikel "10:12"]
def Vertegenwoordigingssoort.afdelingGeldt (onderVerantwoordelijkheid : Bool) : Vertegenwoordigingssoort → Bool
  | .mandaat => true
  | .volmacht | .machtiging => onderVerantwoordelijkheid

/-- Een bevoegdheid die iemand in mandaat zou uitoefenen (art. 10:3). -/
@[artikel "10:3"]
structure TeMandaterenBevoegdheid where
  /-- Lid 1: een wettelijk voorschrift bepaalt anders, of de aard verzet zich ertegen (oordeel). -/
  bijVoorschriftUitgesloten : Bool := false
  aardVerzetZich : Bool := false
  /-- Lid 2 onder a: vaststellen van algemeen verbindende voorschriften. -/
  algemeenVerbindendVoorschrift : Bool := false
  /-- Lid 2 onder a: bij de verlening van die bevoegdheid is in mandaat voorzien. -/
  inMandaatVoorzien : Bool := false
  /-- Lid 2 onder b: versterkte meerderheid, of een andere procedure die zich tegen mandaat verzet. -/
  versterkteMeerderheidOfProcedure : Bool := false
  /-- Lid 2 onder c: een besluit van een ander orgaan vernietigen, of er goedkeuring aan onthouden. -/
  vernietigenOfGoedkeuringOnthouden : Bool := false
  deriving DecidableEq, Repr

/-- De betrokkenheid van de gemandateerde bij deze zaak (art. 10:3 lid 3 en 4). -/
@[artikel "10:3" 3, artikel "10:3" 4]
structure Mandaatbetrokkenheid where
  /-- Lid 3: het gaat om een beslissing op bezwaar, of op een verzoek om rechtstreeks beroep. -/
  beslissingOpBezwaar : Bool := false
  /-- Lid 3: hij nam het bestreden besluit zelf in mandaat. -/
  namPrimairBesluit : Bool := false
  /-- Lid 4: het gaat om een boete; het maximum in euro. -/
  boeteMaximum : Option Nat := none
  /-- Lid 4: hij maakte zelf het rapport of proces-verbaal op. -/
  maakteRapport : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:3 lid 1–4: mandaat kan worden verleend. Het verbod van lid 4 geldt alleen in de zwaardere boeteprocedure van
art. 5:53. -/
@[artikel "10:3" 1, artikel "10:3" 2, artikel "10:3" 3, artikel "10:3" 4]
def art10_3_mandaatMogelijk (b : TeMandaterenBevoegdheid) (m : Mandaatbetrokkenheid := {}) : Bool :=
  !b.bijVoorschriftUitgesloten && !b.aardVerzetZich && !(b.algemeenVerbindendVoorschrift && !b.inMandaatVoorzien) &&
    !b.versterkteMeerderheidOfProcedure && !b.vernietigenOfGoedkeuringOnthouden &&
    !(m.beslissingOpBezwaar && m.namPrimairBesluit) && !(m.boeteMaximum.any art5_53_geldt && m.maakteRapport)

/-- Wie het besluit nam, mag niet zelf in mandaat op het bezwaar beslissen. -/
theorem art10_3_nietEigenBesluit (b : TeMandaterenBevoegdheid) (m : Mandaatbetrokkenheid)
    (h : m.beslissingOpBezwaar = true) (h' : m.namPrimairBesluit = true) : art10_3_mandaatMogelijk b m = false := by
  simp [art10_3_mandaatMogelijk, h, h']

/-- Wie zelf het rapport opmaakte, mag een kleine boete wel in mandaat opleggen, een grote niet. -/
example : art10_3_mandaatMogelijk {} { boeteMaximum := some 340, maakteRapport := true } = true ∧
    art10_3_mandaatMogelijk {} { boeteMaximum := some 341, maakteRapport := true } = false := by decide

/-- Hoe het mandaat is verleend (art. 10:4, 10:5 en 10:9). -/
@[artikel "10:4", artikel "10:5"]
structure Mandaat where
  /-- Een algemeen mandaat, of een mandaat voor één geval. -/
  algemeen : Bool
  schriftelijk : Bool
  /-- De gemandateerde werkt onder verantwoordelijkheid van de mandaatgever. -/
  onderVerantwoordelijkheid : Bool
  /-- Art. 10:4 lid 1: hij stemt in, en zo nodig ook degene onder wie hij werkt. -/
  instemming : Bool := false
  /-- Art. 10:4 lid 2: een wettelijk voorschrift voorziet in de bevoegdheid tot deze mandaatverlening. -/
  bijVoorschriftVoorzien : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:4 en 10:5: het mandaat is goed verleend. -/
@[artikel "10:4" 1, artikel "10:4" 2, artikel "10:5" 1, artikel "10:5" 2]
def Mandaat.verleend (m : Mandaat) : Bool :=
  (m.onderVerantwoordelijkheid || m.instemming || m.bijVoorschriftVoorzien) &&
    (m.schriftelijk || (!m.algemeen && m.onderVerantwoordelijkheid))

/-- Art. 10:8: het mandaat kan altijd worden ingetrokken; een algemeen mandaat alleen schriftelijk. -/
@[artikel "10:8" 1, artikel "10:8" 2]
def Mandaat.ingetrokken (m : Mandaat) (verklaard schriftelijk : Bool) : Bool :=
  verklaard && (!m.algemeen || schriftelijk)

/-- Art. 10:9 lid 1 en 2: ondermandaat kan alleen met toestemming van de mandaatgever, en moet zelf aan dezelfde regels
voldoen. -/
@[artikel "10:9" 1, artikel "10:9" 2]
def Mandaat.ondermandaat (hoofd onder : Mandaat) (toegestaan : Bool) : Bool :=
  hoofd.verleend && toegestaan && onder.verleend

/-- Art. 10:6 lid 1: de mandaatgever kan instructies geven, algemeen of voor één geval. Lid 2: de gemandateerde geeft
desgevraagd inlichtingen. -/
@[artikel "10:6" 1, artikel "10:6" 2]
def art10_6_voldaan (instructiesOpgevolgd inlichtingenGevraagd inlichtingenGegeven : Bool) : Bool :=
  instructiesOpgevolgd && (!inlichtingenGevraagd || inlichtingenGegeven)

/-- Art. 10:2 en 10:7: van wie is het besluit? Binnen het mandaat van de mandaatgever, ook als een ander het nam. Buiten
die grenzen zegt art. 10:2 niets en is het niet aan hem toe te rekenen (`none`). De mandaatgever zelf blijft bevoegd. -/
@[artikel "10:2", artikel "10:7"]
def besluitVan {O : Type} (mandaatgever : O) (zelfGenomen binnenMandaat : Bool) : Option O :=
  if zelfGenomen || binnenMandaat then some mandaatgever else none

/-- Hoe het besluit is ondertekend (art. 10:10 en 10:11). -/
@[artikel "10:10", artikel "10:11"]
inductive Ondertekening where
  /-- Art. 10:10: in mandaat genomen. `namensVermeld`: het besluit zegt namens welk orgaan. -/
  | besluitInMandaat (namensVermeld : Bool)
  /-- Art. 10:11: het orgaan besliste zelf en een ander tekende. `toegestaan`: het orgaan heeft dat bepaald en
  voorschrift noch aard verzet zich. `blijktZelfGenomen`: het besluit laat zien dat het orgaan zelf besliste. -/
  | alleenOndertekend (toegestaan blijktZelfGenomen : Bool)
  /-- Door het orgaan zelf. -/
  | zelf
  deriving DecidableEq, Repr

@[artikel "10:10", artikel "10:11" 1, artikel "10:11" 2]
def Ondertekening.inOrde : Ondertekening → Bool
  | .besluitInMandaat namens => namens
  | .alleenOndertekend toegestaan blijkt => toegestaan && blijkt
  | .zelf => true

/-! ## Afdeling 10.1.2: delegatie -/

/-- Een overdracht van bevoegdheid (art. 10:13, 10:20 en 10:21). -/
@[artikel "10:13", artikel "10:20", artikel "10:21"]
inductive Overdrachtssoort where
  /-- Art. 10:13: het orgaan draagt zijn eigen bevoegdheid tot het nemen van besluiten over. -/
  | delegatie
  /-- Art. 10:20: het draagt de bevoegdheid van een ander orgaan over aan een derde. -/
  | bevoegdheidVanAnder
  /-- Art. 10:21: het draagt zijn bevoegdheid tot andere handelingen dan besluiten over. -/
  | andereHandelingen
  deriving DecidableEq, Repr

/-- Art. 10:14, 10:15, 10:20 lid 1 en 10:21: de overdracht kan alleen als de wet dat bij die bevoegdheid regelt, en
nooit aan een ondergeschikte. -/
@[artikel "10:14", artikel "10:15", artikel "10:20" 1, artikel "10:21"]
def Overdrachtssoort.mogelijk (_s : Overdrachtssoort) (bijVoorschriftVoorzien ondergeschikte : Bool) : Bool :=
  bijVoorschriftVoorzien && !ondergeschikte

/-- Hoe een orgaan de uitoefening van de bevoegdheid kan sturen (art. 10:6, 10:16, 10:20 en 10:22). -/
@[artikel "10:6", artikel "10:16", artikel "10:22"]
inductive Sturing where
  | beleidsregels
  /-- Een instructie, algemeen of voor één geval. -/
  | instructie
  deriving DecidableEq, Repr

/-- Art. 10:16 lid 1 en 10:20 lid 1 en 2: na overdracht zijn alleen beleidsregels mogelijk. Is de bevoegdheid van een
ander orgaan overgedragen, dan kan dat andere orgaan ze geven als dat is bepaald. -/
@[artikel "10:16" 1, artikel "10:20" 1, artikel "10:20" 2]
def Overdrachtssoort.magSturen (s : Overdrachtssoort) (beleidsregelsVoorzien : Bool) (v : Sturing) : Bool :=
  v == .beleidsregels && (s != .bevoegdheidVanAnder || beleidsregelsVoorzien)

/-- Wie het besluit kan nemen (art. 10:7 en 10:17). -/
@[artikel "10:7", artikel "10:17"]
inductive Bevoegdheidsverdeling where
  | mandaat
  | delegatie
  deriving DecidableEq, Repr

/-- Art. 10:7 en 10:17: na mandaat kan het orgaan de bevoegdheid nog zelf uitoefenen, na delegatie niet. Trekt het de
delegatie in (art. 10:18), dan weer wel. -/
@[artikel "10:7", artikel "10:17", artikel "10:18"]
def Bevoegdheidsverdeling.orgaanZelfBevoegd (v : Bevoegdheidsverdeling) (ingetrokken : Bool) : Bool :=
  v == .mandaat || ingetrokken

/-- Art. 10:16 lid 2 en 10:20 lid 3: wie de bevoegdheid kreeg, geeft op verzoek inlichtingen: aan het overdragende
orgaan, en bij art. 10:20 ook aan het oorspronkelijk bevoegde orgaan. -/
@[artikel "10:16" 2, artikel "10:20" 3]
def Overdrachtssoort.inlichtingenplicht (s : Overdrachtssoort) (gevraagd aanOorspronkelijkOrgaan : Bool) : Bool :=
  gevraagd && (!aanOorspronkelijkOrgaan || s == .bevoegdheidVanAnder)

/-- Art. 10:19 en 10:21: het besluit noemt het delegatiebesluit en de vindplaats. Bij andere handelingen alleen als de
aard van de handeling zich daartegen niet verzet. -/
@[artikel "10:19", artikel "10:21"]
def Overdrachtssoort.vermeldingInOrde (s : Overdrachtssoort) (delegatiebesluit vindplaats aardVerzetZich : Bool) :
    Bool :=
  (delegatiebesluit && vindplaats) || (s == .andereHandelingen && aardVerzetZich)

/-! ## Afdeling 10.1.3: attributie aan een ondergeschikte -/

/-- Art. 10:22 en 10:23: geeft de wet een bevoegdheid rechtstreeks aan iemand die onder een bestuursorgaan werkt, dan
kan dat orgaan instructies geven, ook voor één geval. Dat geldt ook voor andere handelingen dan besluiten. -/
@[artikel "10:22" 1, artikel "10:23"]
def art10_22_instructieMogelijk (onderVerantwoordelijkheid : Bool) (_besluit : Bool) : Bool := onderVerantwoordelijkheid

/-- Art. 10:22 lid 2: hij geeft het orgaan desgevraagd inlichtingen. -/
@[artikel "10:22" 2, artikel "10:23"]
def art10_22_lid2_voldaan (gevraagd gegeven : Bool) : Bool := !gevraagd || gegeven

/-- Een instructie voor één geval kan bij mandaat en bij attributie aan een ondergeschikte, maar nooit na delegatie. -/
theorem delegatie_geenInstructie (s : Overdrachtssoort) (b : Bool) : s.magSturen b .instructie = false := rfl

end Wetgeving.Awb
