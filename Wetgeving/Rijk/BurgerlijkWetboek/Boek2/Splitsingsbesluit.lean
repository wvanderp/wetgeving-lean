import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusiebesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.SplitsingGevolgen

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 4: splitsing, van stukken tot vernietiging (art. 2:334h, 2:334i, 2:334k–2:334n en 2:334u)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Hier staat hoe de gedeelde regels van `Herstructurering.lean` en `HerstructureringBesluit.lean` voor een splitsing gelden, met wat alleen in afdeling 4 staat: de uitzonderingen in faillissement en surseance (art. 2:334b lid 7), verzet van iedere wederpartij en niet alleen van schuldeisers (art. 2:334l), en registers en
aansprakelijkheid voor meer dan één overgebleven rechtspersoon. De gekozen lezingen in de koppen van die bestanden gelden ook hier. De hele weg van voorstel tot akte is `Splitsingstraject.akteMag`.

Is de splitsende rechtspersoon, een verkrijger of een groepsmaatschappij een nv of bv, dan komt afdeling 5 erbij (art. 2:334v–2:334ii: onder meer de accountant, een besluit van het bestuur en de meerderheid van art. 2:334ee). Die staat hier nog niet.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334b lid 7, tweede zin: "kan de curator tot splitsing besluiten" geeft hem een bevoegdheid erbij. Zijn besluit is genoeg; een besluit van de algemene vergadering mag ook. Andere lezing: in faillissement besluit alleen de curator.
- Art. 2:334b lid 7 met 2:334m: voor het besluit van de curator gelden de maand (lid 2), de inhoud van het voorstel (lid 1) en bij een stichting de rechtbank (lid 5), maar niet de regels over stemmen (lid 3). Andere lezing: ook lid 5 is er niet voor een besluit van de curator.
- Art. 2:334b lid 7 met 2:334f lid 2 onder l: bij surseance noemt het voorstel de bewindvoerder als wie het besluit moet goedkeuren. Andere lezing: onderdeel l gaat alleen over goedkeuring volgens de statuten.
- Art. 2:334b lid 7 met 2:334i: in faillissement geldt lid 1 niet; een stichting blijft haar goedkeurders van lid 2 inlichten, zoals bij art. 2:315 lid 3. Andere lezing: lid 2 zegt alleen voor wie lid 1 bij een stichting geldt, en valt mee weg.
- Art. 2:334h lid 2, tweede zin: de stukken liggen tot de splitsing bij elke partij, en daarna nog zes maanden bij de verkrijgers en de gesplitste rechtspersoon als die blijft. De zin mist het woord "en" dat in art. 2:314 lid 2 wel staat. Andere lezing (letterlijk): zij liggen alleen bij die rechtspersonen, ook voor de splitsing al, en
  dus nergens als er twee nieuwe worden opgericht.
- Art. 2:334j lid 1 met 2:334n lid 2: een contract dat in strijd met art. 2:334j wordt verdeeld, houdt de akte niet tegen als de wederpartij niet in verzet komt: dat is de enige sanctie die het lid noemt. Andere lezing: de notaris kan dan niet verklaren dat alle voorschriften zijn nageleefd.
- Art. 2:334l lid 1, derde zin: de rechtbank toetst alleen bij verzet om een waarborg of de schuldeiser slechter af is. Andere lezing (letterlijk): zij wijst elk verzet af als dat niet aannemelijk is, ook een dat over de verdeling van een contract gaat; dan zou art. 2:334j lid 1 bijna nooit werken.
- Art. 2:334l lid 1, derde zin: "de verkrijgende rechtspersoon" is de rechtspersoon die na de splitsing de schuldenaar is, zoals in art. 2:334k, ook als dat de gesplitste rechtspersoon is. Andere lezing: een schuldeiser die bij de gesplitste rechtspersoon blijft, moet toch iets over een verkrijger aantonen.
- Art. 2:334l lid 4: een dwangsom hoort bij "een bevel". Bepaalt de rechter dat rechtspersonen hoofdelijk verbonden zijn, dan beveelt hij niets. Andere lezing: ook daaraan kan een dwangsom worden verbonden.
- Art. 2:334n lid 4, tweede zin: de plicht om de stukken voor een registergoed aan te bieden geldt alleen als het op een "verkrijgende vennootschap" overgaat, dus op een nv of bv. Gaat het naar een vereniging of stichting, dan blijft de opgave van de eerste zin over. Andere lezing: bedoeld is elke verkrijgende rechtspersoon, zoals in art. 2:318 lid 4.
- Art. 2:334u lid 1 onder b: wie volgens art. 2:334b lid 7 in faillissement of surseance mag splitsen, leeft lid 6 na. Andere lezing: lid 6 is naar de letter overtreden, en de splitsing is dan altijd te vernietigen.
- Art. 2:334u lid 1 onder c: het besluit van een curator is geen besluit "van de algemene vergadering of, in een stichting, van het bestuur"; een gebrek daarin is geen grond. Andere lezing: hij treedt in hun plaats, en zijn besluit telt ook.
-/

namespace Wetgeving.BurgerlijkWetboek

attribute [artikel "2:334h" 1] Titel7Boekjaar Titel7Cijfers Titel7Cijfers.stukken titel7RegisterStukken Titel7Neerlegging.registerdag
attribute [artikel "2:334h" 2] titel7KantoorStukken Titel7Plaats.goed Titel7Neerlegging.kantoordag titel7InzageTotEnMet Titel7Inzager.mag titel7InzageBij Titel7Inzager.afschrift Titel7Afschrift.nageleefd
attribute [artikel "2:334h" 1, artikel "2:334h" 2, artikel "2:334h" 6] Titel7Neerlegging.inOrde titel7StukkenLiggen
attribute [artikel "2:334h" 3] Titel7Aankondiging Titel7Aankondiging.telt titel7AllenAangekondigd
attribute [artikel "2:334h" 3, artikel "2:334h" 6] titel7AdresNodig
attribute [artikel "2:334h" 4, artikel "2:334h" 6] Titel7Adviseur.telt Titel7Adviseur.neerleggenOp
attribute [artikel "2:334h" 5] titel7Aangekondigd
attribute [artikel "2:334i" 1, artikel "2:334i" 2] titel7InTeLichten
attribute [artikel "2:334k"] titel7WaarborgNodig
attribute [artikel "2:334l" 1] titel7VerzetTotEnMet Titel7Verzet.tijdig Titel7Verzet.gegrond
attribute [artikel "2:334l" 2] Titel7Verzetbeslissing Titel7Verzetbeslissing.alsnogGegeven
attribute [artikel "2:334l" 3] Titel7Verzetstand titel7VerzetVoorbij
attribute [artikel "2:334l" 4] titel7WaarborgNaAkte
attribute [artikel "2:334m" 1] titel7Beslisser
attribute [artikel "2:334m" 2] titel7BesluitKan
attribute [artikel "2:334m" 3, artikel "2:334m" 4] Titel7Besluit.zoalsStatutenwijziging Titel7Besluit.vereisteGoedkeuringen Titel7Besluit.genomen
attribute [artikel "2:334m" 3] Titel7Besluit.bijzondereBepalingen Wijzigingsonderwerp.inOrdeBijTitel7
attribute [artikel "2:334m" 1, artikel "2:334m" 2, artikel "2:334m" 3] Titel7Besluit.inOrde
attribute [artikel "2:334m" 5] titel7RechtbankNodig titel7RechtbankKeurtGoed titel7GoedgekeurdOp
attribute [artikel "2:334n" 1] titel7AkteUiterlijk titel7AkteMag titel7VanKracht
attribute [artikel "2:334n" 2] Titel7Notarisverklaring Titel7Notarisverklaring.volledig
attribute [artikel "2:334n" 3] titel7Ingeschreven
attribute [artikel "2:334n" 4] titel7AndereRegisters
attribute [artikel "2:334u" 1] Titel7Vernietigingsgrond Titel7Totstandkoming.gronden
attribute [artikel "2:334u" 2] titel7Geldig
attribute [artikel "2:334u" 3, artikel "2:334u" 4] Titel7Vernietigingsvordering.toewijsbaar
attribute [artikel "2:334u" 5] titel7Schadevergoeding titel7Verhaal
attribute [artikel "2:334u" 6] titel7GriffierVan
attribute [artikel "2:334u" 7] titel7Tussentijds
attribute [artikel "2:334u" 8] titel7Uitspraak

/-! ## De stukken inzien en het nieuws (art. 2:334h en 2:334i) -/

/-- De partijen met hun nummer en rechtsvorm. -/
def Splitsing.partijvormen (s : Splitsing) : List (Nat × Rechtsvorm) := s.partijen.map fun p => (p.nummer, p.vorm)

/-- Art. 2:334h lid 2, tweede zin: iemand die bij rechtspersoon `van` hoort, kan de stukken op het adres van rechtspersoon `bij` inzien op dag `op`. Zij liggen "nog zes maanden nadien" bij "elke verkrijgende rechtspersoon en de voortbestaande gesplitste rechtspersoon"; een nieuwe heeft pas vanaf de splitsing een adres.
Bij een stichting is er geen inzage (lid 6). -/
@[artikel "2:334h" 2, artikel "2:334h" 6]
def Splitsing.inzage (s : Splitsing) (bij van : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  let vanKracht := akteOp.map titel7VanKracht
  (s.partijen.any (fun p => p.nummer == bij && p.vorm != .stichting) || s.verkrijgers.any fun v => v.nummer == bij && v.vorm != .stichting && vanKracht.any (· ≤ op)) &&
    titel7InzageBij van bij s.overgebleven (s.partijen.map (·.nummer)) vanKracht op && wie.mag kring neergelegd (s.overgebleven.contains bij) vanKracht op

/-- Art. 2:334h lid 4, tweede zin: inzage in het advies van de werknemers van partij `p`: op haar adres, en na de splitsing bij iedere overgebleven rechtspersoon. -/
@[artikel "2:334h" 4, artikel "2:334h" 6]
def Splitsing.adviesinzage (s : Splitsing) (a : Titel7Adviseur) (concern : Concern) (p : Fusiepartij) (schriftelijk : Bool) (ontvangen voorstelNeergelegd : Dag) (bij van : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (akteOp : Option Dag) (op : Dag) : Bool :=
  (bij == p.nummer || akteOp.any (titel7VanKracht · ≤ op)) && (a.neerleggenOp concern p.nummer p.vorm schriftelijk ontvangen voorstelNeergelegd).any fun d => s.inzage bij van wie kring d akteOp op

/-- Art. 2:334i: wie het bestuur van partij `p` over belangrijk nieuws inlicht. In faillissement geldt lid 1 niet voor de splitsende rechtspersoon (art. 2:334b lid 7). Anders dan bij een fusie (art. 2:315 lid 3) kunnen de leden of aandeelhouders er niet van afzien. -/
@[artikel "2:334i" 1, artikel "2:334i" 2, artikel "2:334b" 7]
def Splitsing.inTeLichten (s : Splitsing) (p : Fusiepartij) (naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting : Bool) : List Titel7Ontvanger :=
  let allen := titel7InTeLichten p.vorm ((s.partijen.filter (·.nummer != p.nummer)).map (·.nummer)) naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting
  if s.inFaillissement && p.nummer == s.splitser.nummer then allen.filter (· == .statutaireGoedkeurders) else allen

/-- **Na een splitsing op 1 juli 2026 liggen de stukken tot en met 31 december bij elke nieuwe bv, en bij de oude als die blijft.** Houdt de oude bv op te bestaan, dan is er bij haar na 30 juni niets meer te zien. Bij een fusie is er maar één adres over. Een buitenstaander mag nooit kijken, en bij een stichting is er niets
in te zien. -/
theorem art2_334h_lid2_adressen : let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let juli := Datum.nr ⟨2026, 7, 1⟩; let eind := Datum.nr ⟨2026, 12, 31⟩; let lid := Titel7Inzager.lidOfAandeelhouder; let z := splitsingZuiver; let u := splitsingUitzakking
    let st : Splitsing := { z with splitser := fusiePartij 1 .stichting [], verkrijgers := [splitsingNieuw 2 .stichting .geen, splitsingNieuw 3 .stichting .geen] }
    [2, 3].all (fun bij => z.inzage bij 1 lid [] n a juli && z.inzage bij 1 lid [] n a eind && !z.inzage bij 1 lid [] n a (eind + 1) && !z.inzage bij 1 lid [] n a (juli - 1)) = true ∧ z.inzage 1 1 lid [] n a (juli - 1) = true ∧ z.inzage 1 1 lid [] n a juli = false ∧
    u.inzage 1 1 lid [] n a eind = true ∧ u.inzage 1 1 lid [] n a (eind + 1) = false ∧ u.inzage 2 1 lid [] n a juli = true ∧ z.inzage 2 7 lid [] n a juli = false ∧ z.inzage 1 1 .ander [] n a n = false ∧ z.inzage 1 1 lid [] n none eind = true ∧ st.inzage 1 1 lid [] n a n = false ∧ st.inzage 2 1 lid [] n a juli = false := by decide +kernel

/-- **Het advies van de ondernemingsraad ligt er zo lang als de andere stukken.** Voor ontvangst is er niets, en voor de splitsing ligt het alleen bij de eigen bv. -/
theorem art2_334h_lid4_advies : let n := Datum.nr ⟨2026, 4, 1⟩; let juli := Datum.nr ⟨2026, 7, 1⟩; let eind := Datum.nr ⟨2026, 12, 31⟩; let z := splitsingZuiver; let o := { z with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    let i (s : Splitsing) (schriftelijk : Bool) (bij van : Nat) (op : Dag) := s.adviesinzage (.ondernemingsraad [1]) voorbeeldConcern s.splitser schriftelijk (n + 9) n bij van .lidOfAandeelhouder [] (some (juli - 1)) op
    i z true 1 1 (n + 9) = true ∧ i z true 1 1 (n + 8) = false ∧ i z false 1 1 (n + 9) = false ∧ i z true 1 1 juli = false ∧ i z true 2 1 juli = true ∧ i z true 3 1 eind = true ∧ i z true 3 1 (eind + 1) = false ∧ i o true 2 2 (n + 9) = false ∧ i o true 2 2 juli = true := by decide +kernel

/-- **Brandt de loods af, dan hoort iedereen dat, behalve in faillissement.** De curator hoeft de aandeelhouders niet bij te praten; een bewindvoerder verandert niets. Een nieuwe bv is geen partij en hoort niets, een bestaande wel. Een failliete stichting licht haar goedkeurders nog wel in. -/
theorem art2_334i_loods : let z := splitsingZuiver; let u := splitsingUitzakking; let o := { z with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    let t (v : Rechtsvorm) (i : Titel7Insolventie) := let s : Splitsing := { u with splitser := { fusiePartij 1 v [] with toestand := { insolventie := i } } }; s.inTeLichten s.splitser true true true false
    z.inTeLichten z.splitser true true true false = [.algemeneVergadering] ∧ o.inTeLichten o.splitser true true false true = [.algemeneVergadering, .anderePartij 2] ∧ z.inTeLichten z.splitser true false true true = [] ∧
    t .beslotenVennootschap .faillissement = [] ∧ t .beslotenVennootschap .surseance = [.algemeneVergadering] ∧ t .stichting .faillissement = [.statutaireGoedkeurders] := by decide

/-! ## Het traject -/

/-- Het voorstel tot splitsing, één voor alle partijen. -/
@[artikel "2:334f" 1, artikel "2:334m" 1]
structure Splitsingsplan where
  /-- Lid 2 onder g: iemand krijgt in verband met de splitsing een voordeel. -/
  voordeelToegekend : Bool
  /-- Lid 2 onder h: de rechtspersonen die na de splitsing een raad van commissarissen hebben. -/
  raadNa : List Nat
  opgesteldDoor : List Nat
  vermeldingen : List Splitsingsvermelding
  /-- Per partij, met haar nummer. -/
  ondertekening : List (Nat × Titel7Ondertekening)
  /-- Wat er in staat, om er elk besluit mee te vergelijken. -/
  inhoud : List String
  deriving DecidableEq, Repr

/-- Een besluit van de curator van de splitsende rechtspersoon (art. 2:334b lid 7). -/
@[artikel "2:334b" 7]
structure Splitsingscurator where
  op : Dag
  inhoud : List String
  deriving DecidableEq, Repr

vereist Faillissementswet art "68" voor Splitsingscurator omdat "art. 2:334b lid 7: de curator"
vereist Faillissementswet art "215" voor Splitsingscurator omdat "art. 2:334b lid 7: de bewindvoerder bij surseance"

/-- Waarom een wederpartij in verzet komt. -/
@[artikel "2:334l" 1]
inductive Splitsingsverzetgrond where
  /-- Het voorstel strijdt "ten aanzien van zijn rechtsverhouding … met artikel 334j". -/
  | rechtsverhouding (naam : String)
  /-- "een krachtens artikel 334k verlangde waarborg" is niet gegeven. `vermeld`: het verzoekschrift "vermeldt … de waarborg die wordt verlangd". -/
  | waarborg (vermeld : Bool)
  deriving DecidableEq, Repr

/-- Een verzet tegen het voorstel tot splitsing. -/
@[artikel "2:334l" 1]
structure Splitsingsverzet where
  ingediend : Dag
  indiener : Nat
  /-- De rechtspersonen waarmee hij een rechtsverhouding heeft die niet in `Splitsingstraject.verhoudingen` staat. -/
  wederpartijVan : List Nat
  /-- Hij heeft een vordering op een van de partijen (art. 2:334k). -/
  schuldeiser : Bool
  /-- "door een verzoekschrift aan de rechtbank". -/
  bijRechtbank : Bool
  gronden : List Splitsingsverzetgrond
  stand : Titel7Verzetstand
  deriving DecidableEq, Repr

/-- De weg van voorstel tot akte. Een functie geeft per partij het antwoord. -/
@[artikel "2:334l" 3, artikel "2:334m" 1, artikel "2:334n" 1]
structure Splitsingstraject where
  splitsing : Splitsing
  /-- Hoe en hoeveel aandelen de houders hebben, als dat niet gewoon voor eigen rekening is (`Splitsing.belangen`). -/
  belangen : List Splitsingsbelang
  /-- De rechtsverhoudingen van de splitsende rechtspersoon, met de verdeling uit het voorstel (art. 2:334j). -/
  verhoudingen : List Splitsingsverhouding
  plan : Splitsingsplan
  /-- De rondes van nederlegging en aankondiging, de oudste eerst (art. 2:334h lid 3 en 5). -/
  rondes : List (List Titel7Ronde)
  verzetten : List Splitsingsverzet
  toelichting : Nat → Fusietoelichting
  /-- Het besluit van elke partij. `none`: zij besloot niet. -/
  besluit : Nat → Option Titel7Besluit
  /-- De curatoren van de splitsende rechtspersoon, als personen. Dit telt alleen in faillissement. -/
  curatoren : List Nat
  curatorbesluit : Option Splitsingscurator
  /-- De dag waarop de bewindvoerder het besluit van de splitsende rechtspersoon goedkeurde. -/
  bewindvoerderOp : Option Dag
  stichting : Nat → Fusiestichting

/-- De dag waarop alle partijen hebben aangekondigd (art. 2:334h lid 3 en 5). -/
@[artikel "2:334h" 3, artikel "2:334h" 5]
def Splitsingstraject.aangekondigd (t : Splitsingstraject) : Option Dag := titel7Aangekondigd t.splitsing.partijvormen t.rondes

/-- Art. 2:334h lid 1, 2 en 5 met 2:334g: van de laatste ronde heeft elke partij op dag `op` alle stukken neergelegd, met de toelichting van elk bestuur en verse cijfers. Een failliete splitsende rechtspersoon hoeft geen verse cijfers te maken (`Splitsing.metVrijstelling`). -/
@[artikel "2:334g" 2, artikel "2:334h" 1, artikel "2:334h" 2, artikel "2:334h" 5, artikel "2:334b" 7]
def Splitsingstraject.stukkenLiggen (t : Splitsingstraject) (op : Dag) : Bool :=
  t.rondes.getLast?.any fun ronde => titel7StukkenLiggen t.splitsing.partijvormen (ronde.map t.splitsing.metVrijstelling) (t.splitsing.partijen.map (·.nummer)) op

/-- Art. 2:334f lid 2 onder e: de dag waarop "de in artikel 334g lid 2 bedoelde jaarrekening of tussentijdse vermogensopstelling van de splitsende rechtspersoon betrekking heeft": die van de verse cijfers als die nodig waren, en anders het eind van het laatste boekjaar met vastgestelde cijfers. -/
@[artikel "2:334f" 2]
def Splitsingstraject.waardePer (t : Splitsingstraject) : Option Dag :=
  (t.rondes.getLast?.bind (titel7RondeVan · t.splitsing.splitser.nummer)).bind fun r =>
    if (t.splitsing.metVrijstelling r).cijfers.stand.tussentijdsNodig then r.cijfers.tussenstand.map (·.standPer) else r.cijfers.stand.eindeLaatsteVastgesteld

/-- Art. 2:334f lid 2 onder l: iemand moet het besluit van partij `p` goedkeuren: wie de statuten aanwijzen, bij een stichting de rechtbank (art. 2:334m lid 3 en 5), of bij surseance de bewindvoerder (art. 2:334b lid 7). -/
@[artikel "2:334f" 2, artikel "2:334m" 3, artikel "2:334m" 5, artikel "2:334b" 7]
def Splitsingstraject.goedkeuringNodig (t : Splitsingstraject) (p : Fusiepartij) : Bool :=
  (t.besluit p.nummer).any (!·.vereisteGoedkeuringen.isEmpty) || titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar || (p.nummer == t.splitsing.splitser.nummer && t.splitsing.inSurseance)

/-- De feiten die bepalen wat het voorstel moet vermelden. -/
@[artikel "2:334f" 2]
def Splitsingstraject.feiten (t : Splitsingstraject) : Splitsingsfeiten :=
  { voordeelToegekend := t.plan.voordeelToegekend, raadNa := t.plan.raadNa, goedkeuringNodig := t.splitsing.partijen.any t.goedkeuringNodig, belangen := t.belangen, waardePer := t.waardePer }

/-- Art. 2:334m lid 1–4: deze partij besloot op dag `op` of eerder zelf goed tot de splitsing, over het voorstel dat voor alle partijen hetzelfde is. -/
@[artikel "2:334m" 1, artikel "2:334m" 2, artikel "2:334m" 3, artikel "2:334m" 4]
def Splitsingstraject.beslootZelf (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  (t.besluit p.nummer).any fun b => b.vorm == p.vorm && decide (b.op ≤ op) && b.voorstel == t.plan.inhoud && b.inOrde t.aangekondigd

/-- Art. 2:334b lid 7, tweede zin: "Indien de splitsende rechtspersoon in faillissement is, kan de curator tot splitsing besluiten": na de maand van art. 2:334m lid 2, en zonder van het voorstel af te wijken. -/
@[artikel "2:334b" 7, artikel "2:334m" 1, artikel "2:334m" 2]
def Splitsingstraject.curatorBesloot (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  p.nummer == t.splitsing.splitser.nummer && t.splitsing.inFaillissement && t.curatorbesluit.any fun c => decide (c.op ≤ op) && titel7BesluitKan t.aangekondigd c.op && !t.plan.inhoud.isEmpty && c.inhoud == t.plan.inhoud

/-- Art. 2:334m lid 1–5 en 2:334b lid 7: voor deze partij is er op dag `op` een goed besluit: van haarzelf of van de curator, zo nodig met goedkeuring van de rechtbank, en bij surseance met goedkeuring van de bewindvoerder. -/
@[artikel "2:334m" 1, artikel "2:334m" 5, artikel "2:334b" 7]
def Splitsingstraject.besloten (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  (t.beslootZelf p op || t.curatorBesloot p op) && (!titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar || (titel7GoedgekeurdOp (t.stichting p.nummer).verzoek).any (· ≤ op)) &&
    (!(p.nummer == t.splitsing.splitser.nummer && t.splitsing.inSurseance) || t.bewindvoerderOp.any (· ≤ op))

/-- Art. 2:334b lid 7, tweede zin: in faillissement "rusten de verplichtingen die … op het bestuur rusten, op de curator": de curatoren tekenen het voorstel waar anders de bestuurders dat doen (art. 2:334f lid 3). Andere verplichtingen van het bestuur, zoals de toelichting, blijven bestaan; de curator voert ze uit. -/
@[artikel "2:334b" 7, artikel "2:334f" 3]
def Splitsingstraject.curatorTekent (t : Splitsingstraject) : Bool :=
  !t.splitsing.inFaillissement || (t.plan.ondertekening.lookup t.splitsing.splitser.nummer).any (·.bestuur == t.curatoren)

/-- Art. 2:334l lid 1: hij is "wederpartij bij een rechtsverhouding van zulk een partij". -/
@[artikel "2:334l" 1]
def Splitsingstraject.isWederpartij (t : Splitsingstraject) (v : Splitsingsverzet) : Bool :=
  v.wederpartijVan.any (t.splitsing.partijen.map (·.nummer)).contains || t.verhoudingen.any (·.wederpartij == v.indiener)

/-- Hetzelfde verzet voor de gedeelde regels over tijdigheid en waarborg. Waar die naar een schuldeiser vragen, telt hier iedere wederpartij (`doorSchuldeiser`). -/
@[artikel "2:334l" 1, artikel "2:334l" 3]
def Splitsingstraject.alsVerzet (t : Splitsingstraject) (v : Splitsingsverzet) : Titel7Verzet :=
  { ingediend := v.ingediend, doorSchuldeiser := t.isWederpartij v, bijRechtbank := v.bijRechtbank, waarborgVermeld := v.gronden.contains (.waarborg true), stand := v.stand }

/-- Art. 2:334a–2:334n: de akte van splitsing mag op deze dag worden verleden: de splitsing is toegestaan, het voorstel is in orde, alle stukken liggen er, elk bestuur gaf een toelichting, voor elke partij is er een goed besluit, en verzet en termijn staan niet in de weg. -/
@[artikel "2:334a" 1, artikel "2:334b" 1, artikel "2:334d", artikel "2:334f" 1, artikel "2:334g" 1, artikel "2:334h" 1, artikel "2:334l" 3, artikel "2:334m" 1, artikel "2:334n" 1, artikel "2:334n" 2]
def Splitsingstraject.akteMag (t : Splitsingstraject) (op : Dag) : Bool :=
  t.splitsing.toegestaan t.belangen && t.splitsing.voorstelInOrde t.feiten t.plan.opgesteldDoor t.plan.vermeldingen t.plan.ondertekening && t.curatorTekent && t.stukkenLiggen op && t.splitsing.partijen.all (splitsingToelichtingInOrde t.toelichting) &&
    t.splitsing.partijen.all (t.besloten · op) && titel7AkteMag t.aangekondigd (t.verzetten.map t.alsVerzet) op

/-- Voor voorbeelden: elke partij kondigt op 1 september 2026 aan en besluit op 2 oktober; het voorstel vermeldt wat nodig is, en er is niets bijzonders. -/
def splitsingTraject (s : Splitsing) : Splitsingstraject :=
  { splitsing := s, belangen := [], verhoudingen := []
    plan := { voordeelToegekend := false, raadNa := [], opgesteldDoor := s.partijen.map (·.nummer), vermeldingen := s.vermeldingen { splitsingKaleFeiten with waardePer := none }, ondertekening := s.partijen.map fun p => (p.nummer, ⟨[4], [(4, .gezet)], none⟩), inhoud := ["splitsing"] }
    rondes := [s.partijen.map fun p => titel7Voorbeeldronde p.nummer (Datum.nr ⟨2026, 9, 1⟩)], verzetten := [], toelichting := fun _ => fusieGewoneToelichting
    besluit := fun n => (s.partijen.find? (·.nummer == n)).map fun p => { titel7Ledenbesluit with vorm := p.vorm, door := if p.vorm == .stichting then .bestuur else .algemeneVergadering, voorstel := ["splitsing"], inhoud := ["splitsing"] }
    curatoren := [4], curatorbesluit := none, bewindvoerderOp := none, stichting := fun _ => { alleBepalingenWijzigbaar := true } }

/-- Bv 1 splitst zich: het pand en de lening gaan naar de bestaande bv 2, de voorraad naar een nieuwe bv 3. -/
def splitsingNaarBestaande : Splitsing := { splitsingZuiver with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }

/-- **Van aankondiging tot splitsing duurt minstens een maand en een dag, net als bij een fusie.** Na een aankondiging op 1 september 2026 kunnen besluit en akte op 2 oktober, en vanaf 3 oktober zijn er twee bv's in plaats van één. De akte kan tot en met 1 maart 2027. Met een gewijzigd voorstel begint alles opnieuw. -/
theorem art2_334n_lid1_heleWeg : let t := splitsingTraject splitsingZuiver; let twee := Datum.nr ⟨2026, 10, 2⟩; let eind := Datum.nr ⟨2027, 3, 1⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩; let later (b : Titel7Besluit) : Titel7Besluit := { b with op := Datum.nr ⟨2026, 10, 21⟩ }
    t.akteMag twee = true ∧ titel7VanKracht twee = Datum.nr ⟨2026, 10, 3⟩ ∧ t.akteMag (twee - 1) = false ∧ t.akteMag eind = true ∧ t.akteMag (eind + 1) = false ∧ fusieVoorbeeldtraject.akteMag twee = true ∧ fusieVoorbeeldtraject.akteMag (eind + 1) = false ∧
    { t with rondes := t.rondes ++ [[titel7Voorbeeldronde 1 twintig]] }.akteMag twee = false ∧ { t with rondes := t.rondes ++ [[titel7Voorbeeldronde 1 twintig]], besluit := fun n => (t.besluit n).map later }.akteMag (Datum.nr ⟨2026, 10, 21⟩) = true := by decide +kernel

/-- **Ook andere gewone splitsingen komen bij de notaris.** Een bv die haar bedrijf in een dochter onderbrengt of een deel aan een bestaande bv geeft, een beurs-nv die haar aandeelhouders niet kent, een vereniging die zich splitst of haar bedrijf in een eigen bv onderbrengt, en een stichting zonder leden. -/
theorem art2_334n_lid1_gewoneGevallen : let kan (s : Splitsing) := (splitsingTraject s).akteMag (Datum.nr ⟨2026, 10, 2⟩); let u := splitsingUitzakking; let z := splitsingZuiver; let in2 (v : Rechtsvorm) (h : List Nat) (k : Splitsingstoekenning) : Splitsing := { z with splitser := fusiePartij 1 v h, verkrijgers := [splitsingNieuw 2 v k, splitsingNieuw 3 v k] }
    kan u = true ∧ kan splitsingNaarBestaande = true ∧ kan (in2 .naamlozeVennootschap [] .aanHouders) = true ∧ kan (in2 .vereniging [7, 9] .aanHouders) = true ∧ kan (in2 .cooperatie [7, 9] .aanHouders) = true ∧ kan (in2 .stichting [] .geen) = true ∧
    kan { u with splitser := fusiePartij 1 .vereniging [7, 9] } = true ∧ kan { u with splitser := fusiePartij 1 .stichting [] } = true ∧ kan (in2 .vereniging [7, 9] .geen) = false ∧ kan { z with beschrijving := splitsingPand none :: z.beschrijving } = true := by decide +kernel

/-- **Elke eis telt.** Zonder aankondiging, toelichting, stukken op kantoor, besluit, handtekening of volledig voorstel is er geen akte. Doet een bestaande verkrijger iets niet, dan ook niet. Dat alle aandeelhouders van de toelichting afzien, helpt niet, anders dan bij een fusie. Het besluit moet over ditzelfde voorstel gaan. -/
theorem art2_334n_lid2_elkeEis : let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let t := splitsingTraject splitsingNaarBestaande; let r := titel7Voorbeeldronde; let leeg (n : Nat) (m : Nat) : Fusietoelichting := if m = n then {} else fusieGewoneToelichting
    let b (f : Titel7Besluit → Titel7Besluit) : Splitsingstraject := { t with besluit := fun n => if n = 2 then (t.besluit 2).map f else t.besluit n }
    t.akteMag twee = true ∧ { t with rondes := [[r 1 een]] }.akteMag twee = false ∧ { t with rondes := [[r 1 een, { r 2 een with aankondiging := none }]] }.akteMag twee = false ∧ { t with rondes := [[r 1 een, { r 2 een with neerlegging := { (r 2 een).neerlegging with opKantoor := [.voorstel, .toelichting 2] } }]] }.akteMag twee = false ∧
    { t with toelichting := leeg 1 }.akteMag twee = false ∧ { t with toelichting := leeg 2 }.akteMag twee = false ∧ { t with besluit := fun n => if n = 2 then none else t.besluit n }.akteMag twee = false ∧ (b fun x => { x with op := twee + 1 }).akteMag twee = false ∧
    (b fun x => { x with voorstel := ["ander plan"], inhoud := ["ander plan"] }).akteMag twee = false ∧ (b fun x => { x with vorm := .naamlozeVennootschap }).akteMag twee = false ∧ (b fun x => { x with stemming := { x.stemming with voor := 4, uitgebracht := 8 } }).akteMag twee = false ∧
    { t with plan := { t.plan with vermeldingen := t.plan.vermeldingen.drop 1 } }.akteMag twee = false ∧ { t with plan := { t.plan with opgesteldDoor := [1] } }.akteMag twee = false ∧ { t with plan := { t.plan with ondertekening := t.plan.ondertekening.take 1 } }.akteMag twee = false ∧
    { t with plan := { t.plan with voordeelToegekend := true } }.akteMag twee = false ∧ { t with plan := { t.plan with raadNa := [3] } }.akteMag twee = false ∧ { t with plan := { t.plan with raadNa := [3], vermeldingen := .raadNaSplitsing 3 :: t.plan.vermeldingen } }.akteMag twee = true := by decide +kernel

/-- **De waarde in het voorstel is die van de dag van de laatste cijfers.** Zijn de cijfers van eind 2025 op 1 september te oud, dan telt de dag van de tussentijdse opstelling, hier 30 juni, en moet die opstelling er ook liggen. Zijn de cijfers van eind maart 2026, dan telt die dag. -/
theorem art2_334f_lid2_e_dag : let een := Datum.nr ⟨2026, 9, 1⟩; let juni := Datum.nr ⟨2026, 6, 30⟩; let z := splitsingZuiver; let r := titel7Voorbeeldronde 1 een; let n := r.neerlegging
    let t (eind : Dag) (tussen : Option Dag) (per : Dag) : Splitsingstraject := let t := splitsingTraject z; { t with
      plan := { t.plan with vermeldingen := z.vermeldingen { splitsingKaleFeiten with waardePer := some per } }
      rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨some eind, een, false⟩, tussenstand := tussen.map (titel7Voorbeeldstand · een) }, neerlegging := if tussen.isSome then { n with bijRegister := [.voorstel, .tussentijds 1], opKantoor := .tussentijds 1 :: n.opKantoor } else n }]] }
    let kan (t : Splitsingstraject) := (t.waardePer, t.akteMag (Datum.nr ⟨2026, 10, 2⟩)); let dec := Datum.nr ⟨2025, 12, 31⟩; let mrt := Datum.nr ⟨2026, 3, 31⟩
    kan (t dec (some juni) juni) = (some juni, true) ∧ kan (t dec (some juni) dec) = (some juni, false) ∧ kan (t dec none dec) = (none, false) ∧ kan (t mrt none mrt) = (some mrt, true) ∧ kan (t mrt none juni) = (some mrt, false) := by decide +kernel

/-- **Een curator kan het bedrijf van een failliete bv in een schone dochter zetten zonder haar aandeelhouders.** Hij besluit zelf, na een maand, over het voorstel zoals het er ligt, en hoeft geen verse cijfers te maken. Is de bv niet failliet, dan telt zijn besluit niet. Met surseance besluit de vergadering, en moet de
bewindvoerder op tijd goedkeuren; het voorstel noemt hem. Krijgen de aandeelhouders aandelen, dan kan het in faillissement niet. -/
theorem art2_334b_lid7_curator : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let c (op : Dag) (i : List String) := some (Splitsingscurator.mk op i); let r := titel7Voorbeeldronde 1 een; let goed := ["splitsing"]
    let t (i : Titel7Insolventie) (curator : Option Splitsingscurator) (zelf : Bool) : Splitsingstraject := let t := splitsingTraject { splitsingUitzakking with splitser := { splitsingUitzakking.splitser with toestand := { insolventie := i } } }
      { t with curatorbesluit := curator, besluit := fun n => if zelf then t.besluit n else none }; let oud (i : Titel7Insolventie) (curator : Option Splitsingscurator) (zelf : Bool) : Splitsingstraject := let t := t i curator zelf; let dec := some (Datum.nr ⟨2025, 12, 31⟩)
      { t with rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨dec, een, false⟩ } }]], plan := { t.plan with vermeldingen := t.splitsing.vermeldingen { splitsingKaleFeiten with waardePer := dec } } }
    let sur (op : Option Dag) (genoemd : Bool) : Splitsingstraject := let t := t .surseance none true; { t with bewindvoerderOp := op, plan := { t.plan with vermeldingen := if genoemd then .goedkeurders :: t.plan.vermeldingen else t.plan.vermeldingen } }
    (t .faillissement (c twee goed) false).akteMag twee = true ∧ (t .faillissement (c (twee - 1) goed) false).akteMag twee = false ∧ (t .faillissement (c (twee + 1) goed) false).akteMag twee = false ∧ (t .faillissement (c twee ["iets anders"]) false).akteMag twee = false ∧ (t .faillissement none false).akteMag twee = false ∧
    (t .faillissement none true).akteMag twee = true ∧ (t .geen (c twee goed) false).akteMag twee = false ∧ (t .surseance (c twee goed) false).besloten (t .surseance none false).splitsing.splitser twee = false ∧
    (oud .faillissement (c twee goed) false).akteMag twee = true ∧ (oud .geen none true).akteMag twee = false ∧
    (sur (some twee) true).akteMag twee = true ∧ (sur none true).akteMag twee = false ∧ (sur (some (twee + 1)) true).akteMag twee = false ∧ (sur (some twee) false).akteMag twee = false ∧
    (let s := { splitsingZuiver with splitser := { splitsingZuiver.splitser with toestand := { insolventie := .faillissement } } }; { splitsingTraject s with curatorbesluit := c twee goed }.akteMag twee = false) := by decide +kernel

/-- **In faillissement tekent de curator het voorstel, niet het oude bestuur.** Tekent bestuurder 4 terwijl persoon 6 curator is, dan is er geen goed voorstel. Zonder faillissement tekent het bestuur gewoon. -/
theorem art2_334b_lid7_curatorTekent : let twee := Datum.nr ⟨2026, 10, 2⟩; let t (i : Titel7Insolventie) (wie : Nat) := let t := splitsingTraject { splitsingUitzakking with splitser := { splitsingUitzakking.splitser with toestand := { insolventie := i } } }
      ({ t with curatoren := [6], curatorbesluit := some ⟨twee, ["splitsing"]⟩, plan := { t.plan with ondertekening := [(1, ⟨[wie], [(wie, .gezet)], none⟩)] } } : Splitsingstraject).akteMag twee
    t .faillissement 6 = true ∧ t .faillissement 4 = false ∧ t .geen 4 = true := by decide +kernel

/-- **Een stichting die haar statuten niet helemaal mag wijzigen, gaat ook voor een splitsing naar de rechter.** Is zij failliet en besluit de curator, dan blijft dat zo. De goedkeuring moet er op de dag van de akte zijn, en het voorstel noemt haar. -/
theorem art2_334m_lid5_rechtbank : let twee := Datum.nr ⟨2026, 10, 2⟩; let t (failliet : Bool) (v : Option Titel7Goedkeuringsverzoek) (genoemd : Bool) := let s : Splitsing := { splitsingUitzakking with splitser := { fusiePartij 1 .stichting [] with toestand := { insolventie := if failliet then .faillissement else .geen } } }; let t := splitsingTraject s
      ({ t with stichting := fun _ => { verzoek := v }, curatorbesluit := some ⟨twee, ["splitsing"]⟩, besluit := fun n => if failliet then none else t.besluit n, plan := { t.plan with vermeldingen := if genoemd then .goedkeurders :: t.plan.vermeldingen else t.plan.vermeldingen } } : Splitsingstraject).akteMag twee
    t false (some { beslistOp := some twee }) true = true ∧ t false none true = false ∧ t false (some {}) true = false ∧ t false (some { beslistOp := some (twee + 1) }) true = false ∧ t false (some { beslistOp := some twee, gegrondeRedenenStrijdMetBelang := true }) true = false ∧ t false (some { beslistOp := some twee }) false = false ∧
    t true (some { beslistOp := some twee }) true = true ∧ t true none true = false := by decide +kernel

/-- **Mag de akte, dan is er echt een splitsing en heeft elke partij de stukken neergelegd en besloten**, hoe de splitsing er ook uitziet. -/
theorem art2_334n_lid2_dusNageleefd (t : Splitsingstraject) (op : Dag) (h : t.akteMag op = true) :
    t.splitsing.soort.isSome = true ∧ t.stukkenLiggen op = true ∧ ∀ p ∈ t.splitsing.partijen, splitsingToelichtingInOrde t.toelichting p = true ∧ t.besloten p op = true := by
  simp only [Splitsingstraject.akteMag, Splitsing.toegestaan, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.2, fun p hp => ⟨h.1.1.2 p hp, h.1.2 p hp⟩⟩

/-! ## Verzet (art. 2:334k en 2:334l) -/

/-- Wat de rechter bij een verzet tegen een splitsing vaststelt. -/
@[artikel "2:334l" 1, artikel "2:334l" 2]
structure Splitsingsverzetbeslissing where
  /-- Over de waarborg, met de dag van de beslissing. -/
  waarborg : Titel7Verzetbeslissing
  /-- Lid 2: tot en met deze dag mochten de partijen "een door hem omschreven wijziging in het voorstel" aanbrengen. `none`: hij gaf die gelegenheid niet. -/
  wijzigenTot : Option Dag
  /-- De dag waarop zij het gewijzigde voorstel "overeenkomstig artikel 334h" openbaar maakten, en of het is zoals hij het omschreef. -/
  gewijzigd : Option (Dag × Bool)
  deriving DecidableEq, Repr

/-- Art. 2:334l lid 2: de partijen wijzigden het voorstel op tijd zoals de rechter het omschreef, "Voordat de rechter beslist". -/
@[artikel "2:334l" 2]
def Splitsingsverzetbeslissing.alsnogGewijzigd (b : Splitsingsverzetbeslissing) : Bool := b.wijzigenTot.any fun tot => b.gewijzigd.any fun (op, omschreven) => omschreven && decide (op ≤ tot) && decide (op ≤ b.waarborg.beslistOp)

/-- Art. 2:334l lid 1 met 2:334j: de indiener beroept zich op een contract van hemzelf dat het voorstel in strijd met art. 2:334j verdeelt. -/
@[artikel "2:334l" 1, artikel "2:334j" 1]
def Splitsingstraject.verdeeltContractFout (t : Splitsingstraject) (v : Splitsingsverzet) : Bool := t.verhoudingen.any fun r => r.wederpartij == v.indiener && v.gronden.contains (.rechtsverhouding r.naam) && t.splitsing.strijdigMet334j r

/-- Art. 2:334k en 2:334l lid 1 en 2: het verzet is gegrond omdat een schuldeiser geen waarborg kreeg die hij wel had moeten krijgen. Dat zijn rechtsverhouding volgens art. 2:334j goed overgaat, maakt niet uit (lid 4 daarvan). In faillissement geldt art. 2:334k niet (art. 2:334b lid 7). -/
@[artikel "2:334k", artikel "2:334j" 4, artikel "2:334l" 1, artikel "2:334l" 2, artikel "2:334b" 7]
def Splitsingstraject.misteWaarborg (t : Splitsingstraject) (v : Splitsingsverzet) (b : Titel7Verzetbeslissing) : Bool := v.schuldeiser && !t.splitsing.inFaillissement && (t.alsVerzet v).gegrond t.aangekondigd b

/-- Art. 2:334l lid 1 en 2: het verzet is gegrond: op tijd, en om een van de twee redenen. -/
@[artikel "2:334l" 1, artikel "2:334l" 2]
def Splitsingstraject.gegrond (t : Splitsingstraject) (v : Splitsingsverzet) (b : Splitsingsverzetbeslissing) : Bool :=
  ((t.alsVerzet v).tijdig t.aangekondigd && t.verdeeltContractFout v && !b.alsnogGewijzigd) || t.misteWaarborg v b.waarborg

/-- Voor voorbeelden: de verhuurder, persoon 20, heeft een contract dat bij het pand hoort; het voorstel verdeelt het over bv 2 en 3 (`half`) of laat het heel. -/
def splitsingHuurtraject (half : Bool) : Splitsingstraject :=
  { splitsingTraject splitsingZuiver with verhoudingen := [{ naam := "huur", wederpartij := 20, verbondenMet := [("pand", 1)], verdeling := if half then [(2, 1), (3, 1)] else [(2, 1)] }] }

/-- Een verzet van de verhuurder op dag `op`. -/
def splitsingHuurverzet (op : Dag) (gronden : List Splitsingsverzetgrond) : Splitsingsverzet := { ingediend := op, indiener := 20, wederpartijVan := [], schuldeiser := true, bijRechtbank := true, gronden, stand := .loopt }

/-- **Wordt het huurcontract in tweeën geknipt, dan kan de verhuurder dat tegenhouden, ook als hij niets tekortkomt.** Blijft het heel, dan niet. Hij moet zich op zijn eigen contract beroepen, en op tijd zijn: tot en met 1 oktober. Wijzigen de partijen het voorstel zoals de rechter zegt en op tijd, dan is het verzet van de baan. -/
theorem art2_334l_lid1_contract : let een := Datum.nr ⟨2026, 9, 1⟩; let g := [Splitsingsverzetgrond.rechtsverhouding "huur"]; let b : Splitsingsverzetbeslissing := ⟨⟨false, false, een + 90, none, []⟩, none, none⟩; let v := splitsingHuurverzet (een + 9) g; let h := splitsingHuurtraject true
    let w (tot op : Dag) (zo : Bool) := h.gegrond v { b with wijzigenTot := some tot, gewijzigd := some (op, zo) }
    h.gegrond v b = true ∧ (splitsingHuurtraject false).gegrond v b = false ∧ h.gegrond { v with indiener := 21, wederpartijVan := [1] } b = false ∧ h.gegrond { v with gronden := [.rechtsverhouding "lease"] } b = false ∧ h.gegrond { v with ingediend := een + 30 } b = true ∧ h.gegrond { v with ingediend := een + 31 } b = false ∧
    h.gegrond { v with bijRechtbank := false } b = false ∧ h.gegrond { v with schuldeiser := false } b = true ∧
    w (een + 60) (een + 60) true = false ∧ w (een + 60) (een + 61) true = true ∧ w (een + 60) (een + 60) false = true ∧ w (een + 95) (een + 90) true = false ∧ w (een + 95) (een + 91) true = true ∧ h.gegrond v { b with gewijzigd := some (een + 20, true) } = true ∧ h.gegrond v { b with wijzigenTot := some (een + 60) } = true := by decide +kernel

/-- **Een schuldeiser krijgt een waarborg als de bv die straks zijn schuldenaar is, minder zeker is.** Hij moet beide punten aannemelijk maken en zeggen welke waarborg hij wil. Geeft een partij hem alsnog een waarborg, dan vervalt het verzet. Wie geen vordering heeft, kan dit niet vragen, en in faillissement kan niemand het. Ook een
schuldeiser van de bestaande verkrijger telt; een van een ander niet. -/
theorem art2_334k_waarborg : let een := Datum.nr ⟨2026, 9, 1⟩; let t := splitsingTraject splitsingNaarBestaande; let b (x y : Bool) : Splitsingsverzetbeslissing := ⟨⟨x, y, een + 90, none, []⟩, none, none⟩; let v : Splitsingsverzet := { splitsingHuurverzet (een + 9) [.waarborg true] with wederpartijVan := [2] }
    let f (i : Titel7Insolventie) := splitsingTraject { splitsingUitzakking with splitser := { splitsingUitzakking.splitser with toestand := { insolventie := i } } }
    t.gegrond v (b true true) = true ∧ t.gegrond v (b true false) = false ∧ t.gegrond v (b false true) = false ∧ t.gegrond { v with gronden := [.waarborg false] } (b true true) = false ∧ t.gegrond { v with schuldeiser := false } (b true true) = false ∧ t.gegrond { v with wederpartijVan := [3] } (b true true) = false ∧
    t.gegrond { v with ingediend := een + 31 } (b true true) = false ∧ t.gegrond v ⟨⟨true, true, een + 90, none, [(een + 80, true)]⟩, none, none⟩ = false ∧
    (f .faillissement).gegrond { v with wederpartijVan := [1] } (b true true) = false ∧ (f .surseance).gegrond { v with wederpartijVan := [1] } (b true true) = true := by decide +kernel

/-- **Ook een verhuurder houdt de akte tegen zolang zijn verzet loopt, niet alleen een schuldeiser.** Trekt hij het in, dan kan de akte. Een te laat verzet, of een van iemand die met geen partij iets te maken heeft, houdt niets tegen. Komt niemand in verzet, dan kan de akte ook met een contract dat verkeerd is verdeeld. -/
theorem art2_334l_lid3_verhuurder : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let v := { splitsingHuurverzet (een + 9) [.rechtsverhouding "huur"] with schuldeiser := false }; let na (v : Splitsingsverzet) := ({ splitsingHuurtraject true with verzetten := [v] } : Splitsingstraject).akteMag twee
    (splitsingHuurtraject true).akteMag twee = true ∧ na v = false ∧ na { v with stand := .ingetrokken twee } = true ∧ na { v with stand := .opgeheven (twee + 1) } = false ∧ na { v with ingediend := twee } = true ∧ na { v with indiener := 21 } = true ∧ na { v with indiener := 21, wederpartijVan := [1] } = false := by decide +kernel

/-- Wat de rechter kan doen als de akte al is verleden. -/
@[artikel "2:334l" 4]
inductive Splitsingsbevel where
  /-- a: dat een contract "geheel of gedeeltelijk wordt overgedragen" aan deze rechtspersonen. -/
  | overdracht (contract : String) (naar : List Nat)
  /-- a: dat "twee of meer van deze rechtspersonen hoofdelijk … verbonden zijn". -/
  | hoofdelijk (contract : String) (wie : List Nat)
  /-- b: "een door hem omschreven waarborg". -/
  | waarborg
  deriving DecidableEq, Repr

/-- Art. 2:334l lid 4: de rechter kan dit "op een ingesteld rechtsmiddel" nog doen nadat de akte is verleden. Een contract kan alleen worden overgedragen als het "in strijd met artikel 334j is overgegaan". Uitkomst: (het kan, met dwangsom). -/
@[artikel "2:334l" 4]
def Splitsingstraject.naAkte (t : Splitsingstraject) (v : Splitsingsverzet) (b : Titel7Verzetbeslissing) (akteVerleden rechtsmiddelIngesteld : Bool) (bevel : Splitsingsbevel) : Bool × Bool :=
  let mag := akteVerleden && rechtsmiddelIngesteld && (t.alsVerzet v).tijdig t.aangekondigd
  let wie := t.splitsing.overgebleven
  let fout (contract : String) := mag && t.verdeeltContractFout { v with gronden := v.gronden.filter (· == .rechtsverhouding contract) }
  match bevel with
  | .overdracht contract naar => let kan := fout contract && !naar.isEmpty && naar.all wie.contains; (kan, kan)
  | .hoofdelijk contract samen => (fout contract && decide samen.Nodup && decide (2 ≤ samen.length) && samen.all wie.contains, false)
  | .waarborg => let (kan, dwangsom) := titel7WaarborgNaAkte akteVerleden rechtsmiddelIngesteld; let mist := t.misteWaarborg v b; (kan && mist, dwangsom && mist)

/-- Art. 2:334l lid 5: wat de overdrager en de verkrijger van zo'n contract elkaar voor hun nadeel betalen. Uitkomst: (aan de overdrager, aan de verkrijger). Bij iets anders dan een overdracht is dat niets. -/
@[artikel "2:334l" 5]
def Splitsingsbevel.nadeel (bevel : Splitsingsbevel) (overdrager verkrijger : Nat) : Nat × Nat := match bevel with
  | .overdracht _ _ => (overdrager, verkrijger)
  | .hoofdelijk _ _ | .waarborg => (0, 0)

/-- **Is de akte er al, dan kan het hof het geknipte huurcontract nog aan één bv geven, of beide bv's voor alles laten instaan.** De oude bv die is verdwenen, kan het niet meer krijgen. Alleen aan een bevel hangt een dwangsom. Ging het contract gewoon heel over, of is er geen rechtsmiddel, dan kan het niet. Lijdt een
bv nadeel door de overdracht, dan betaalt de andere dat. Bij een fusie kan de rechter in zo'n geval alleen een waarborg bevelen (art. 2:316 lid 5). -/
theorem art2_334l_lid4_5_hof : let een := Datum.nr ⟨2026, 9, 1⟩; let v := splitsingHuurverzet (een + 9) [.rechtsverhouding "huur", .waarborg true]; let b : Titel7Verzetbeslissing := ⟨true, true, een + 90, none, []⟩; let n (half : Bool) (x : Splitsingsbevel) := (splitsingHuurtraject half).naAkte v b true true x
    n true (.overdracht "huur" [2]) = (true, true) ∧ n true (.overdracht "huur" [1]) = (false, false) ∧ n true (.overdracht "huur" []) = (false, false) ∧ n false (.overdracht "huur" [2]) = (false, false) ∧ n true (.overdracht "lease" [2]) = (false, false) ∧
    n true (.hoofdelijk "huur" [2, 3]) = (true, false) ∧ n true (.hoofdelijk "huur" [2]) = (false, false) ∧ n true (.hoofdelijk "huur" [2, 2]) = (false, false) ∧ n true (.hoofdelijk "huur" [1, 2]) = (false, false) ∧ n false (.hoofdelijk "huur" [2, 3]) = (false, false) ∧ n false .waarborg = (true, true) ∧
    (splitsingHuurtraject true).naAkte v { b with minderWaarborgAannemelijk := false } true true .waarborg = (false, false) ∧ (splitsingHuurtraject true).naAkte v b false true (.overdracht "huur" [2]) = (false, false) ∧ (splitsingHuurtraject true).naAkte v b true false (.overdracht "huur" [2]) = (false, false) ∧
    (splitsingHuurtraject true).naAkte v b true false .waarborg = (false, false) ∧ (splitsingHuurtraject true).naAkte { v with ingediend := een + 31 } b true true (.overdracht "huur" [2]) = (false, false) ∧
    (Splitsingsbevel.overdracht "huur" [2]).nadeel 10 20 = (10, 20) ∧ Splitsingsbevel.waarborg.nadeel 10 20 = (0, 0) ∧ (Splitsingsbevel.hoofdelijk "huur" [2, 3]).nadeel 10 20 = (0, 0) := by decide +kernel

/-! ## De akte en de registers (art. 2:334n lid 2–4) -/

/-- De akte van splitsing met wat eraan hoort. -/
@[artikel "2:334n" 2]
structure Splitsingsaktestuk where
  verklaring : Titel7Notarisverklaring
  /-- "Aan de akte wordt de in artikel 334f lid 2 onder d bedoelde beschrijving gehecht." -/
  beschrijvingGehecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:334n lid 2: de verklaring van de notaris staat aan de voet en is volledig, en de beschrijving is aangehecht. -/
@[artikel "2:334n" 2]
def Splitsingsaktestuk.volledig (a : Splitsingsaktestuk) : Bool := a.verklaring.volledig && a.beschrijvingGehecht

/-- Art. 2:334n lid 3: "Elke verkrijgende rechtspersoon en de gesplitste rechtspersoon" lieten de splitsing "binnen acht dagen na het verlijden" inschrijven, elk met een afschrift van de akte en de verklaring. Bestaat de gesplitste rechtspersoon niet meer, dan hoeft hij dat niet te doen. -/
@[artikel "2:334n" 3]
def Splitsing.ingeschreven (s : Splitsing) (akteOp : Dag) (inschrijvingen : List Titel7Inschrijving) : Bool := s.overgebleven.all fun n => inschrijvingen.any (titel7Ingeschreven n akteOp)

/-- De goederen die verkrijger `n` bij de splitsing kreeg, ook samen met een ander (art. 2:334s lid 2). -/
@[artikel "2:334n" 4]
def Splitsing.goederenVan (s : Splitsing) (n : Nat) : List Goed := (s.beschrijving.filter fun b => (s.rechthebbenden b).contains n).filterMap fun b => match b.inhoud with
  | .goed g => some g
  | .schuld _ => none

/-- Art. 2:334n lid 4: wie wat bij een ander register moet doen. Opgave: elke verkrijger, "voor zover het goederen betreft die … op hen zijn overgegaan". Stukken aanbieden bij een registergoed dat naar een "verkrijgende vennootschap" ging: de gesplitste rechtspersoon, of "zo deze … is opgehouden te bestaan, elk van de
verkrijgende rechtspersonen in zijn plaats". -/
@[artikel "2:334n" 4]
def Splitsing.registerplichten (s : Splitsing) (r : Titel7Register) (akteOp : Dag) : List Titel7Registerplicht :=
  let gewoon (n : Nat) := titel7AndereRegisters n r (s.goederenVan n) akteOp
  let registergoed := s.verkrijgers.any fun v => titel7NvOfBv v.vorm && (gewoon v.nummer).stukkenAanbieden
  s.ontvangers.map (fun n => { gewoon n with opgave := (gewoon n).opgave && !(s.goederenVan n).isEmpty, stukkenAanbieden := s.houdtOp && registergoed }) ++
    if s.houdtOp then [] else [{ gewoon s.splitser.nummer with opgave := false, stukkenAanbieden := registergoed }]

/-- **Zonder aangehechte beschrijving is de akte niet in orde, want daarin staat wie wat krijgt.** Bij een fusie is zij niet nodig: daar krijgt één rechtspersoon alles. -/
theorem art2_334n_lid2_beschrijving : let v : Titel7Notarisverklaring := ⟨true, true, true⟩; (Splitsingsaktestuk.mk v true).volledig = true ∧ (Splitsingsaktestuk.mk v false).volledig = false ∧ (Splitsingsaktestuk.mk { v with aanDeVoetVanDeAkte := false } true).volledig = false ∧ v.volledig = true := by decide

/-- **Alle bv's die overblijven, schrijven de splitsing in, binnen acht dagen.** Doet één van hen het niet of een dag te laat, dan is het niet goed. Blijft de oude bv bestaan, dan moet zij het ook doen; bij een fusie doet alleen de verkrijger het. -/
theorem art2_334n_lid3_iedereen : let a := Datum.nr ⟨2026, 9, 1⟩; let i (n : Nat) (d : Nat) : Titel7Inschrijving := { door := n, op := some (a + d), afschriftAkte := true, metVerklaring := true }; let z := splitsingZuiver
    z.ingeschreven a [i 2 8, i 3 1] = true ∧ z.ingeschreven a [i 2 9, i 3 1] = false ∧ z.ingeschreven a [i 2 8] = false ∧ splitsingUitzakking.ingeschreven a [i 2 8] = false ∧ splitsingUitzakking.ingeschreven a [i 1 8, i 2 8] = true ∧ z.ingeschreven a [i 2 8, { i 3 1 with afschriftAkte := false }] = false ∧ fusieVoorbeeld.ingeschreven a (i 1 8) = true := by decide +kernel

/-- **Het pand van de oude bv moet op naam van de nieuwe, en de oude bv regelt dat als zij er nog is.** Bestaat zij niet meer, dan moeten beide nieuwe bv's dat doen, ook de bv die het pand niet kreeg. Wie goederen kreeg, meldt dat bij andere registers. Na een akte van 1 september 2026 kan dat tot en met 2 oktober. Gaat het
pand naar een stichting, dan geldt de tweede zin naar de letter niet. -/
theorem art2_334n_lid4_pand : let a := Datum.nr ⟨2026, 9, 1⟩; let u := some (Datum.nr ⟨2026, 10, 2⟩); let z := splitsingZuiver; let w := Titel7Register.mk true false; let st : Splitsing := { z with splitser := fusiePartij 1 .stichting [], verkrijgers := [splitsingNieuw 2 .stichting .geen, splitsingNieuw 3 .stichting .geen] }
    let schuld := { z with beschrijving := [splitsingPand (some 2), splitsingLening (some 3)] }
    z.registerplichten w a = [⟨2, true, true, u⟩, ⟨3, true, true, u⟩] ∧ splitsingUitzakking.registerplichten w a = [⟨2, true, false, u⟩, ⟨1, false, true, u⟩] ∧ st.registerplichten w a = [⟨2, true, false, u⟩, ⟨3, true, false, u⟩] ∧
    schuld.registerplichten w a = [⟨2, true, true, u⟩, ⟨3, false, true, u⟩] ∧ z.registerplichten ⟨false, false⟩ a = [⟨2, false, true, u⟩, ⟨3, false, true, u⟩] ∧ ({ z with beschrijving := [splitsingVoorraad (some 2), splitsingVoorraad (some 3)] } : Splitsing).registerplichten w a = [⟨2, true, false, u⟩, ⟨3, true, false, u⟩] ∧
    ({ z with beschrijving := [splitsingVoorraad (some 2), splitsingVoorraad (some 3), splitsingPand none] } : Splitsing).registerplichten w a = [⟨2, true, true, u⟩, ⟨3, true, true, u⟩] := by decide +kernel

/-! ## Vernietiging (art. 2:334u) -/

/-- Een partij van dit traject, voor de vraag of de splitsing te vernietigen is (art. 2:334u lid 1). Mag de splitsende rechtspersoon volgens art. 2:334b lid 7 in faillissement of surseance splitsen, dan is zijn insolventie geen grond. Besloot de curator, dan is er geen besluit van de algemene vergadering of het
bestuur. -/
@[artikel "2:334u" 1, artikel "2:334b" 7]
def Splitsingstraject.gesplitste (t : Splitsingstraject) (p : Fusiepartij) : Titel7Gefuseerde :=
  let splitser := p.nummer == t.splitsing.splitser.nummer
  { nummer := p.nummer, vorm := p.vorm, toestand := if splitser && t.splitsing.alleenNieuweDochters then { p.toestand with insolventie := .geen } else p.toestand
    beslisser := if splitser && t.splitsing.inFaillissement && t.curatorbesluit.isSome then .ander else titel7Beslisser p.vorm ((t.besluit p.nummer).bind (·.magStatutenWijzigen))
    alleBepalingenWijzigbaar := (t.stichting p.nummer).alleBepalingenWijzigbaar, rechtbankGoedgekeurdOp := titel7GoedgekeurdOp (t.stichting p.nummer).verzoek }

/-- Alle partijen van dit traject (art. 2:334u lid 1). -/
@[artikel "2:334u" 1]
def Splitsingstraject.gesplitsten (t : Splitsingstraject) : List Titel7Gefuseerde := t.splitsing.partijen.map t.gesplitste

/-- **Wie zich aan art. 2:334b, 2:334l en 2:334m houdt, hoeft voor die punten geen vernietiging te vrezen**, ook niet als er in faillissement is gesplitst. -/
theorem art2_334u_lid1_naGeldigeWeg (t : Splitsingstraject) (v : Titel7Totstandkoming) (h : t.akteMag v.akteOp = true) (ha : v.aangekondigd = t.aangekondigd) (hm : v.verzetmaanden = 1)
    (hv : v.verzetten = t.verzetten.map t.alsVerzet) (ht : v.partijen = t.gesplitsten) :
    .uitgekeerdNaOntbinding ∉ v.gronden ∧ .insolventie ∉ v.gronden ∧ .akteTijdensVerzet ∉ v.gronden ∧ .geenRechtbankgoedkeuring ∉ v.gronden := by
  simp only [Splitsingstraject.akteMag, Splitsing.toegestaan, Splitsing.toestandMag, titel7AkteMag, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hb⟩, a, hta, ⟨_, hz⟩, _⟩ := h
  have hz : (titel7VerzetVoorbij v.aangekondigd (t.verzetten.map t.alsVerzet) 1).any (· ≤ v.akteOp) = true := by rw [ha, hta]; simpa [Option.any_eq_true] using hz
  have h1 : v.partijen.any (·.toestand.uitgekeerdNaOntbinding) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hp p hp').1
    simp only [Splitsingstraject.gesplitste]; split <;> simpa [Titel7Toestand.uitgekeerdNaOntbinding] using this
  have h2 : v.partijen.any (·.toestand.insolvent) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hp p hp').2
    simp only [Splitsingstraject.gesplitste]; split
    · simp [Titel7Toestand.insolvent]
    · next hn => simp_all
  have h3 : (v.partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ v.akteOp)) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := hb p hp'
    simp only [Splitsingstraject.besloten, Bool.and_eq_true] at this
    have := this.1.2
    revert this
    cases h : titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar <;> simp [Splitsingstraject.gesplitste, h]
  simp [Titel7Totstandkoming.gronden, h1, h2, h3, hv, hm, hz]

/-- **Een splitsing in faillissement kan blijven staan, een fusie in faillissement niet.** Brengt de failliete bv alles in nieuwe dochters onder, dan is er geen grond, ook zonder besluit van haar vergadering als de curator besloot. Krijgen de aandeelhouders de aandelen, dan is er wel een grond. Dat de beschrijving niet aan de akte is
gehecht, is een fout maar geen grond: art. 2:334u lid 1 onder b noemt alleen "de eerste zin" van art. 2:334n lid 2. Zonder verklaring van de notaris is er wel een grond, en ook als een bestaande verkrijger nooit besloot. -/
theorem art2_334u_lid1_gronden : let f := (fun s : Splitsing => { s with splitser := { s.splitser with toestand := { insolventie := .faillissement } } }); let twee := titel7Gaaf.akteOp; let g (t : Splitsingstraject) (bs : List Titel7BeoordeeldBesluit) := ({ titel7Gaaf with partijen := t.gesplitsten, besluiten := bs } : Titel7Totstandkoming).gronden
    let goed (n : Nat) : Titel7BeoordeeldBesluit := ⟨n, .algemeneVergadering, {}, false, twee⟩; let c (t : Splitsingstraject) : Splitsingstraject := { t with curatorbesluit := some ⟨twee, ["splitsing"]⟩ }; let u := splitsingTraject (f splitsingUitzakking)
    g (c u) [] = [] ∧ g u [] = [.besluitgebrek] ∧ g u [goed 1] = [] ∧ g (splitsingTraject (f splitsingZuiver)) [goed 1] = [.insolventie] ∧ g (c (splitsingTraject splitsingZuiver)) [] = [.besluitgebrek] ∧
    { titel7Gaaf with partijen := [titel7GefuseerdeBv 1 { insolventie := .faillissement }, titel7GefuseerdeBv 2 {}] }.gronden = [.insolventie] ∧
    g (splitsingTraject splitsingNaarBestaande) [goed 1, goed 2] = [] ∧ g (splitsingTraject splitsingNaarBestaande) [goed 1] = [.besluitgebrek] ∧
    (let a : Splitsingsaktestuk := ⟨titel7Gaaf.verklaring, false⟩; a.volledig = false ∧ { titel7Gaaf with verklaring := a.verklaring }.gronden = []) ∧ { titel7Gaaf with verklaring := {} }.gronden = [.geenNotarisverklaring] := by decide +kernel

/-- Art. 2:334u lid 2 en 3: een vordering tot vernietiging van deze splitsing: ingesteld "tegen alle verkrijgende rechtspersonen en de voortbestaande gesplitste rechtspersoon" (`gedaagden`), bij de rechter van de woonplaats van "de gesplitste rechtspersoon" (`v.rechterWoonplaats`), met de termijn vanaf de laatste nederlegging bij de registers
van al deze woonplaatsen. -/
@[artikel "2:334u" 2, artikel "2:334u" 3]
def Splitsing.vordering (s : Splitsing) (v : Titel7Vernietigingsvordering) (gedaagden : List Nat) (neergelegd : Nat → Option Dag) : Titel7Vernietigingsvordering :=
  { v with tegenRechtspersoon := s.overgebleven.all gedaagden.contains, akteNeergelegd := s.akteNeergelegd neergelegd }

/-- **Wie een splitsing wil laten vernietigen, moet iedereen dagvaarden die overblijft.** Vergeet hij de oude bv die blijft bestaan, of een van de nieuwe, dan lukt het niet, en krijgt hij ook geen schadevergoeding. Een bv die niet meer bestaat, kan hij overslaan. De zes maanden lopen vanaf de laatste nederlegging, ook die bij de oude bv. -/
theorem art2_334u_lid2_3_iedereen : let t := titel7Gebrekkig; let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let v : Titel7Vernietigingsvordering := { verzuimen := [{ grond := .besluitgebrek }], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := false, ingesteldOp := e, akteNeergelegd := [] }
    let kan (s : Splitsing) (g : List Nat) (op : Dag) (n : Nat → Option Dag) := (s.vordering { v with ingesteldOp := op } g n).toewijsbaar t; let alle : Nat → Option Dag := fun _ => some d; let u := splitsingUitzakking; let z := splitsingZuiver
    kan z [2, 3] e alle = true ∧ kan z [2] e alle = false ∧ kan u [2] e alle = false ∧ kan u [1, 2] e alle = true ∧ kan z [2, 3] (e + 1) alle = false ∧ kan z [2, 3] (e + 1) (fun n => if n = 1 then some (d + 30) else some d) = true ∧ kan z [2, 3] (e + 1) (fun n => if n = 3 then none else some d) = true ∧
    (z.vordering { v with rechterWoonplaats := false } [2, 3] alle).toewijsbaar t = false ∧ titel7Schadevergoeding (z.vordering { v with bezwaarlijkOngedaan := true, uitspraak := .afgewezen } [2, 3] alle) t 500 = 500 ∧ titel7Schadevergoeding (z.vordering { v with bezwaarlijkOngedaan := true, uitspraak := .afgewezen } [2] alle) t 500 = 0 ∧
    titel7Geldig [z.vordering v [2, 3] alle] = true ∧ titel7Geldig [z.vordering { v with uitspraak := .vernietigd true } [2, 3] alle] = false := by decide +kernel

/-- Art. 2:334u lid 7: wie na vernietiging hoofdelijk verbonden is voor een verbintenis die na de splitsing en voor de inschrijving van de vernietiging "ten laste van de verkrijgende rechtspersonen" ontstond: die verkrijger, en naast hem de gesplitste rechtspersoon. De andere verkrijgers niet. -/
@[artikel "2:334u" 7]
def Splitsing.naVernietiging (s : Splitsing) (tenLasteVan : Nat) (vanKracht : Dag) (vernietiging : Titel7Vernietigingsstand) (ontstaanOp : Dag) : List Nat :=
  if s.ontvangers.contains tenLasteVan && titel7Tussentijds vanKracht vernietiging ontstaanOp then [tenLasteVan, s.splitser.nummer] else []

/-- **Leverde iemand aan de ene nieuwe bv, en vernietigt de rechter de splitsing, dan staat de oude bv ook voor die rekening in, maar de andere nieuwe bv niet.** Bij een fusie zijn alle gefuseerde bv's aansprakelijk (art. 2:323 lid 7). Een schuld van na de inschrijving, van voor de splitsing of van de oude bv zelf valt erbuiten. -/
theorem art2_334u_lid7_leverancier (d : Dag) : let z := splitsingZuiver; let v := Titel7Vernietigingsstand.ingeschreven (d + 100)
    z.naVernietiging 2 d v (d + 50) = [2, 1] ∧ z.naVernietiging 3 d v (d + 50) = [3, 1] ∧ z.naVernietiging 1 d v (d + 50) = [] ∧ z.naVernietiging 2 d v (d + 100) = [] ∧ z.naVernietiging 2 (d + 1) v d = [] ∧ z.naVernietiging 2 d .nietVernietigd (d + 50) = [] ∧
    art2_323_lid7_hoofdelijk fusieVoorbeeld 1 d v (d + 50) = [1, 2] := by
  have h2 : splitsingZuiver.ontvangers = [2, 3] := by decide
  have h1 : splitsingZuiver.splitser.nummer = 1 := by decide
  simp [Splitsing.naVernietiging, h1, h2, titel7Tussentijds, art2_323_lid7_hoofdelijk, fusieVoorbeeld, fusiePartij, Fusieverkrijger.nummer]

end Wetgeving.BurgerlijkWetboek
