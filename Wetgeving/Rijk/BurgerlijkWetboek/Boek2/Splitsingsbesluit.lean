import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusiebesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.SplitsingGevolgen

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 4: splitsing, van stukken tot vernietiging (art. 2:334h, 2:334i, 2:334k–2:334n en 2:334u)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Hier staat hoe de gedeelde regels van `Herstructurering.lean` en `HerstructureringBesluit.lean` voor een splitsing gelden, met wat alleen in afdeling 4 staat: de uitzonderingen in faillissement en surseance (art. 2:334b lid 7), verzet van iedere wederpartij en niet alleen van schuldeisers (art. 2:334l), en registers en
aansprakelijkheid voor meer dan één overgebleven rechtspersoon. De gekozen lezingen in de koppen van die bestanden gelden ook hier. De hele weg van voorstel tot akte is `Splitsingstraject.akteMag`.

Is de splitsende rechtspersoon, een verkrijger of een groepsmaatschappij een nv of bv, dan komt afdeling 5 erbij (art. 2:334v–2:334ii: onder meer de accountant, een besluit van het bestuur en de meerderheid van art. 2:334ee). Die staat in `SplitsingVennootschapBesluit.lean`: `SplitsingVennootschapstraject.akteMag` is dan de hele weg.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334b lid 7, tweede zin: "kan de curator tot splitsing besluiten" geeft hem een bevoegdheid erbij. Zijn besluit is genoeg; een besluit van de algemene vergadering mag ook. Andere lezing: in faillissement besluit alleen de curator.
- Art. 2:334b lid 7 met 2:334m: voor het besluit van de curator gelden de maand (lid 2), de inhoud van het voorstel (lid 1) en bij een stichting de rechtbank (lid 5), maar niet lid 3: niet de regels over stemmen en ook niet de goedkeuring die de statuten
  eisen. Het voorstel hoeft zo'n goedkeurder dan ook niet te noemen. Andere lezing: ook lid 5 is er niet voor een besluit van de curator, of de statutaire goedkeuring blijft juist wel nodig.
- Art. 2:334b lid 7 met 2:334f lid 1 en 3: de curator tekent het voorstel als de rechtspersoon al failliet was op de dag waarop het werd opgesteld, ook op de dag van het faillissement zelf. Tekende het bestuur eerder, dan blijft dat voorstel goed en kan de curator erop besluiten. Andere lezing: hij moet het
  zelf opnieuw tekenen.
- Art. 2:334b lid 7 met 2:334f lid 2 onder l: bij surseance noemt het voorstel de bewindvoerder als wie het besluit moet goedkeuren, als er al surseance was toen het werd opgesteld. Kwam de surseance later, dan hoeft het voorstel daarvoor niet over; de goedkeuring zelf is wel nodig. Andere lezingen: het voorstel
  moet dan worden gewijzigd; of onderdeel l gaat alleen over goedkeuring volgens de statuten.
- Art. 2:334b lid 7: de bewindvoerder keurt goed wat er nu ligt: dit voorstel, niet eerder dan het is opgesteld, en tijdens de surseance. Dat mag ook voor het besluit, zoals bij de rechtbank (art. 2:317 lid 5). Andere lezing: eerst het besluit, dan de goedkeuring.
- Art. 2:334m lid 5: ook de rechtbank keurt alleen goed wat er ligt. Een goedkeuring van voor de dag waarop het (gewijzigde) voorstel is opgesteld, telt niet. Andere lezing: een goedkeuring blijft gelden als de wijziging klein is.
- Art. 2:334b lid 7 met 2:334i: in faillissement geldt lid 1 niet; een stichting blijft haar goedkeurders van lid 2 inlichten, zoals bij art. 2:315 lid 3. Andere lezing: lid 2 zegt alleen voor wie lid 1 bij een stichting geldt, en valt mee weg.
- Art. 2:334i met 2:334n lid 2: wie moest worden ingelicht, moet dat voor de akte zijn. Dat is ook op tijd als het besluit er al was: het nieuws kan van daarna zijn. Andere lezing: nieuws van voor het besluit moet er ook voor het besluit zijn.
- Art. 2:334h lid 4 met 2:334n lid 2: een advies van de werknemers moet voor de akte zijn neergelegd. Gebeurt dat later dan "onmiddellijk na ontvangst", dan is het verzuim daarmee hersteld, zoals bij een ander vergeten stuk. Andere lezing: te laat blijft te laat.
- Art. 2:334p met 2:334n lid 2: wie een bijzonder recht heeft, moet voor de akte een aanbod hebben dat voldoet. Staat alleen de hoogte van het geld nog niet vast, dan kan de akte door: daarvoor zijn er de deskundigen van lid 2. Andere lezing: art. 2:334p geeft hem alleen een vordering, en houdt de akte niet tegen.
- Art. 2:334h lid 2, tweede zin: de stukken liggen tot de splitsing bij elke partij, en daarna nog zes maanden bij de verkrijgers en de gesplitste rechtspersoon als die blijft. De zin mist het woord "en" dat in art. 2:314 lid 2 wel staat. Andere lezing (letterlijk): zij liggen alleen bij die rechtspersonen, ook voor de splitsing al, en
  dus nergens als er twee nieuwe worden opgericht.
- Art. 2:334j lid 1 met 2:334n lid 2: een contract dat in strijd met art. 2:334j wordt verdeeld, houdt de akte niet tegen als de wederpartij niet in verzet komt: dat is de enige sanctie die het lid noemt. Andere lezing: de notaris kan dan niet verklaren dat alle voorschriften zijn nageleefd.
- Art. 2:334l lid 1, derde zin: de rechtbank toetst alleen bij verzet om een waarborg of de schuldeiser slechter af is. Andere lezing (letterlijk): zij wijst elk verzet af als dat niet aannemelijk is, ook een dat over de verdeling van een contract gaat; dan zou art. 2:334j lid 1 bijna nooit werken.
- Art. 2:334l lid 3: verzet is alleen wat zich beroept op een van de twee gronden van lid 1. Of die grond opgaat, maakt voor de akte niet uit: dat beslist de rechter. Een verzoek zonder een van die gronden houdt de akte niet tegen. Andere lezing: elk verzoekschrift doet dat, tot de rechter het afwijst.
- Art. 2:334l lid 1, derde zin: "de verkrijgende rechtspersoon" is de rechtspersoon die na de splitsing de schuldenaar is, zoals in art. 2:334k, ook als dat de gesplitste rechtspersoon is. Andere lezing: een schuldeiser die bij de gesplitste rechtspersoon blijft, moet toch iets over een verkrijger aantonen.
- Art. 2:334l lid 4: een dwangsom hoort bij "een bevel". Bepaalt de rechter dat rechtspersonen hoofdelijk verbonden zijn, dan beveelt hij niets. Andere lezing: ook daaraan kan een dwangsom worden verbonden.
- Art. 2:334n lid 4, tweede zin: de plicht om de stukken voor een registergoed aan te bieden geldt alleen als het op een "verkrijgende vennootschap" overgaat, dus op een nv of bv. Gaat het naar een vereniging of stichting, dan blijft de opgave van de eerste zin over. Andere lezing: bedoeld is elke verkrijgende rechtspersoon, zoals in art. 2:318 lid 4.
- Art. 2:334u lid 1 onder b: wie volgens art. 2:334b lid 7 in faillissement of surseance mag splitsen, leeft lid 6 na. Andere lezing: lid 6 is naar de letter overtreden, en de splitsing is dan altijd te vernietigen.
- Art. 2:334u lid 1 onder c: het besluit van een curator is geen besluit "van de algemene vergadering of, in een stichting, van het bestuur"; een gebrek daarin is geen grond. Dat geldt alleen als het op de dag van de akte een goed
  besluit was; anders moest de vergadering of het bestuur besluiten. Andere lezing: hij treedt in hun plaats, en een gebrek in zijn besluit telt ook.
- Art. 2:334u lid 1 onder c met 2:334b lid 7: zonder de goedkeuring van de bewindvoerder is het besluit "niet van kracht": het "behoeft" die goedkeuring. Andere lezing: de goedkeuring is een voorschrift van art. 2:334b lid 7, en dat lid noemt onderdeel b niet.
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

/-- Wie neerlegt en aankondigt (`Splitsing.deelnemers`), met nummer en rechtsvorm. -/
@[artikel "2:334h" 1, artikel "2:334ii" 3]
def Splitsing.partijvormen (s : Splitsing) : List (Nat × Rechtsvorm) := s.deelnemers.map fun p => (p.nummer, p.vorm)

/-- De rechtsvorm van een partij of verkrijger. `none`: deze rechtspersoon doet niet mee. -/
def Splitsing.vormVan (s : Splitsing) (n : Nat) : Option Rechtsvorm := (s.partijvormen ++ s.verkrijgers.map fun v => (v.nummer, v.vorm)).lookup n

/-- Art. 2:334h lid 2, tweede zin: iemand die bij rechtspersoon `van` hoort, kan de stukken op het adres van rechtspersoon `bij` inzien op dag `op`. Zij liggen "nog zes maanden nadien" bij "elke verkrijgende rechtspersoon en de voortbestaande gesplitste rechtspersoon"; een nieuwe heeft pas vanaf de splitsing een adres.
Bij een stichting is er geen inzage en heeft niemand er recht op (lid 6): splitst een stichting zich, dan ligt er ook bij een nieuwe bv niets. Bij een groepsmaatschappij die aandelen toekent, gaat het als bij een bestaande verkrijger (art. 2:334ii lid 3). -/
@[artikel "2:334h" 2, artikel "2:334h" 6, artikel "2:334ii" 3]
def Splitsing.inzage (s : Splitsing) (bij van : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  let vanKracht := akteOp.map titel7VanKracht; let langer := s.overgebleven ++ s.groepen.map (·.nummer)
  s.deelnemers.any (·.vorm != .stichting) && (s.vormVan van).any (· != .stichting) &&
    (s.deelnemers.any (fun p => p.nummer == bij && p.vorm != .stichting) || s.verkrijgers.any fun v => v.nummer == bij && v.vorm != .stichting && vanKracht.any (· ≤ op)) &&
    titel7InzageBij van bij langer (s.deelnemers.map (·.nummer)) vanKracht op && wie.mag kring neergelegd (langer.contains bij) vanKracht op

/-- Art. 2:334h lid 4, tweede zin: inzage in het advies van de werknemers van partij `p`: op haar adres, en na de splitsing bij iedere overgebleven rechtspersoon. -/
@[artikel "2:334h" 4, artikel "2:334h" 6]
def Splitsing.adviesinzage (s : Splitsing) (a : Titel7Adviseur) (concern : Concern) (p : Fusiepartij) (schriftelijk : Bool) (ontvangen voorstelNeergelegd : Dag) (bij van : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (akteOp : Option Dag) (op : Dag) : Bool :=
  (bij == p.nummer || akteOp.any (titel7VanKracht · ≤ op)) && (a.neerleggenOp concern p.nummer p.vorm schriftelijk ontvangen voorstelNeergelegd).any fun d => s.inzage bij van wie kring d akteOp op

/-- Art. 2:334i: wie het bestuur van partij `p` over belangrijk nieuws inlicht. In faillissement geldt lid 1 niet voor de splitsende rechtspersoon (art. 2:334b lid 7). Anders dan bij een fusie (art. 2:315 lid 3) kunnen de leden of aandeelhouders er niet van afzien. -/
@[artikel "2:334i" 1, artikel "2:334i" 2, artikel "2:334b" 7]
def Splitsing.inTeLichten (s : Splitsing) (p : Fusiepartij) (naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting : Bool) : List Titel7Ontvanger :=
  let allen := titel7InTeLichten p.vorm ((s.deelnemers.filter (·.nummer != p.nummer)).map (·.nummer)) naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting
  if s.inFaillissement && p.nummer == s.splitser.nummer then allen.filter (· == .statutaireGoedkeurders) else allen

/-- **Na een splitsing op 1 juli 2026 liggen de stukken tot en met 31 december bij elke nieuwe bv, en bij de oude als die blijft.** Houdt de oude bv op te bestaan, dan is er bij haar na 30 juni niets meer te zien. Bij een fusie is er maar één adres over. Een buitenstaander mag nooit kijken, en bij een stichting is er niets
in te zien. -/
theorem art2_334h_lid2_adressen : let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let juli := Datum.nr ⟨2026, 7, 1⟩; let eind := Datum.nr ⟨2026, 12, 31⟩; let lid := Titel7Inzager.lidOfAandeelhouder; let z := splitsingZuiver; let u := splitsingUitzakking
    let st : Splitsing := { z with splitser := fusiePartij 1 .stichting [], verkrijgers := [splitsingNieuw 2 .stichting .geen, splitsingNieuw 3 .stichting .geen] }
    [2, 3].all (fun bij => z.inzage bij 1 lid [] n a juli && z.inzage bij 1 lid [] n a eind && !z.inzage bij 1 lid [] n a (eind + 1) && !z.inzage bij 1 lid [] n a (juli - 1)) = true ∧ z.inzage 1 1 lid [] n a (juli - 1) = true ∧ z.inzage 1 1 lid [] n a juli = false ∧
    u.inzage 1 1 lid [] n a eind = true ∧ u.inzage 1 1 lid [] n a (eind + 1) = false ∧ u.inzage 2 1 lid [] n a juli = true ∧ z.inzage 2 7 lid [] n a juli = false ∧ z.inzage 1 1 .ander [] n a n = false ∧ z.inzage 1 1 lid [] n none eind = true ∧ st.inzage 1 1 lid [] n a n = false ∧ st.inzage 2 1 lid [] n a juli = false := by decide +kernel

/-- **Brengt een stichting haar bedrijf onder in een nieuwe bv, dan is er nergens iets in te zien.** De stichting hoefde niets op kantoor te leggen, dus de bv heeft ook niets, en een stichting heeft geen leden die kunnen komen kijken. Doet een vereniging hetzelfde, dan liggen de stukken er wel. -/
theorem art2_334h_lid6_stichting : let n := Datum.nr ⟨2026, 4, 1⟩; let juli := Datum.nr ⟨2026, 7, 1⟩; let s (v : Rechtsvorm) : Splitsing := { splitsingUitzakking with splitser := fusiePartij 1 v [] }
    let i (v : Rechtsvorm) (bij van : Nat) (wie : Titel7Inzager) := (s v).inzage bij van wie [] n (some (juli - 1)) juli
    i .vereniging 2 1 .lidOfAandeelhouder = true ∧ i .stichting 2 1 .lidOfAandeelhouder = false ∧ i .stichting 2 1 .bijzonderGerechtigde = false ∧ i .vereniging 2 2 .lidOfAandeelhouder = true ∧ i .stichting 2 2 .lidOfAandeelhouder = false := by decide +kernel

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
  /-- De dag waarop de besturen het opstelden en tekenden; na een wijziging (art. 2:334h lid 5) de dag daarvan. -/
  op : Dag
  /-- Lid 2 onder e: hoe de waarden zijn berekend. -/
  waardering : Splitsingswaardering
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

/-- De goedkeuring van de bewindvoerder (art. 2:334b lid 7). -/
@[artikel "2:334b" 7]
structure Splitsingsgoedkeuring where
  op : Dag
  /-- Het voorstel dat hij goedkeurde. -/
  inhoud : List String
  deriving DecidableEq, Repr

vereist Faillissementswet art "68" voor Splitsingscurator omdat "art. 2:334b lid 7: de curator"
vereist Faillissementswet art "215" voor Splitsingsgoedkeuring omdat "art. 2:334b lid 7: de bewindvoerder bij surseance"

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
  /-- De rechtspersonen waarop hij een vordering heeft (art. 2:334k). Dat is ook een rechtsverhouding. -/
  schuldeiserVan : List Nat
  /-- De rechtspersonen waarmee hij een andere rechtsverhouding heeft die niet in `Splitsingstraject.verhoudingen` staat. -/
  wederpartijVan : List Nat
  /-- "door een verzoekschrift aan de rechtbank". -/
  bijRechtbank : Bool
  gronden : List Splitsingsverzetgrond
  stand : Titel7Verzetstand
  deriving DecidableEq, Repr

/-- Nieuws bij één partij: een wijziging "in de activa en de passiva" (art. 2:334i lid 1). -/
@[artikel "2:334i" 1]
structure Splitsingsnieuws where
  partij : Nat
  geblekenOp : Dag
  belangrijk : Bool
  beinvloedtVoorstel : Bool
  beinvloedtToelichting : Bool
  /-- Wie het bestuur inlichtte, en wanneer. -/
  ingelicht : List (Titel7Ontvanger × Dag)
  deriving DecidableEq, Repr

/-- Een advies of opmerkingen van de werknemers van één partij (art. 2:334h lid 4). -/
@[artikel "2:334h" 4]
structure Splitsingsadvies where
  partij : Nat
  van : Titel7Adviseur
  schriftelijk : Bool
  ontvangen : Dag
  /-- De dag waarop het op het adres van de partij is neergelegd. -/
  neergelegdOp : Option Dag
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
  /-- De dag waarop het faillissement of de surseance van de splitsende rechtspersoon begon. `none`: die is er niet, of de dag is niet bekend; dan telt een besluit van de curator of een goedkeuring van de bewindvoerder niet. -/
  insolventieSinds : Option Dag
  bewindvoerder : Option Splitsingsgoedkeuring
  stichting : Nat → Fusiestichting
  /-- Bij een stichting: wie volgens haar statuten die statuten mag wijzigen. `none`: niemand. -/
  magStatutenWijzigen : Nat → Option Ontbindingsorgaan
  nieuws : List Splitsingsnieuws
  adviezen : List Splitsingsadvies
  /-- Van wie dochters zijn: een vakbond met leden bij een dochter telt ook (art. 2:334h lid 4). -/
  concern : Concern
  /-- Wat iemand met een bijzonder recht krijgt aangeboden (art. 2:334p lid 1), en welk bedrag vaststaat (`art2_334p_lid2_bedrag`). -/
  aanbod : Nat → Option Splitsingsaanbod
  vastgesteld : Nat → Option Nat

/-- De dag waarop alle partijen hebben aangekondigd (art. 2:334h lid 3 en 5). -/
@[artikel "2:334h" 3, artikel "2:334h" 5]
def Splitsingstraject.aangekondigd (t : Splitsingstraject) : Option Dag := titel7Aangekondigd t.splitsing.partijvormen t.rondes

/-- De dag waarop partij `n` in de laatste ronde het voorstel bij het handelsregister neerlegde. -/
@[artikel "2:334h" 1, artikel "2:334h" 5]
def Splitsingstraject.voorstelNeergelegd (t : Splitsingstraject) (n : Nat) : Option Dag := (t.rondes.getLast?.bind (titel7RondeVan · n)).bind (·.neerlegging.registerdag .voorstel)

/-- Art. 2:334h lid 1, 2 en 5 met 2:334g: van de laatste ronde heeft elke partij op dag `op` alle stukken neergelegd, met de toelichting van elk bestuur en verse cijfers. Een failliete splitsende rechtspersoon hoeft geen verse cijfers te maken (`Splitsing.metVrijstelling`). Is het voorstel na de nederlegging nog
gewijzigd, dan ligt dit voorstel er niet. `zonder334g`: toelichtingen en verse cijfers zijn niet nodig (art. 2:334hh lid 2). -/
@[artikel "2:334g" 2, artikel "2:334h" 1, artikel "2:334h" 2, artikel "2:334h" 5, artikel "2:334b" 7]
def Splitsingstraject.stukkenLiggen (t : Splitsingstraject) (op : Dag) (zonder334g : Bool := false) : Bool :=
  t.splitsing.deelnemers.all (fun p => (t.voorstelNeergelegd p.nummer).any (t.plan.op ≤ ·)) && t.rondes.getLast?.any fun ronde => titel7StukkenLiggen t.splitsing.partijvormen (ronde.map (t.splitsing.metVrijstelling · zonder334g)) (if zonder334g then [] else t.splitsing.deelnemers.map (·.nummer)) op

/-- Art. 2:334f lid 2 onder e: de dag waarop "de in artikel 334g lid 2 bedoelde jaarrekening of tussentijdse vermogensopstelling van de splitsende rechtspersoon betrekking heeft": die van de verse cijfers als die nodig waren, en anders het eind van het laatste boekjaar met vastgestelde cijfers. Is er
nog nooit een jaarrekening vastgesteld, dan telt de opstelling die het bestuur of de curator toch maakte. `zonder334g`: als bij `Splitsingstraject.stukkenLiggen`. -/
@[artikel "2:334f" 2]
def Splitsingstraject.waardePer (t : Splitsingstraject) (zonder334g : Bool := false) : Option Dag :=
  (t.rondes.getLast?.bind (titel7RondeVan · t.splitsing.splitser.nummer)).bind fun r =>
    if (t.splitsing.metVrijstelling r zonder334g).cijfers.stand.tussentijdsNodig then r.cijfers.tussenstand.map (·.standPer) else r.cijfers.stand.eindeLaatsteVastgesteld.or (r.cijfers.tussenstand.map (·.standPer))

/-- Art. 2:334m lid 1–4: deze partij besloot op dag `op` of eerder zelf goed tot de splitsing, over het voorstel dat voor alle partijen hetzelfde is. -/
@[artikel "2:334m" 1, artikel "2:334m" 2, artikel "2:334m" 3, artikel "2:334m" 4]
def Splitsingstraject.beslootZelf (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  (t.besluit p.nummer).any fun b => b.vorm == p.vorm && (p.vorm != .stichting || b.magStatutenWijzigen == t.magStatutenWijzigen p.nummer) && decide (b.op ≤ op) && b.voorstel == t.plan.inhoud && b.inOrde t.aangekondigd

/-- Art. 2:334b lid 7, tweede zin: "Indien de splitsende rechtspersoon in faillissement is, kan de curator tot splitsing besluiten": na de maand van art. 2:334m lid 2, en zonder van het voorstel af te wijken, en niet voordat
hij curator was. -/
@[artikel "2:334b" 7, artikel "2:334m" 1, artikel "2:334m" 2]
def Splitsingstraject.curatorBesloot (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  p.nummer == t.splitsing.splitser.nummer && t.splitsing.inFaillissement && t.curatorbesluit.any fun c => decide (c.op ≤ op) && t.insolventieSinds.any (· ≤ c.op) && titel7BesluitKan t.aangekondigd c.op && !t.plan.inhoud.isEmpty && c.inhoud == t.plan.inhoud

/-- Art. 2:334m lid 5: de dag waarop de rechtbank dit voorstel van een stichting goedkeurde. Een goedkeuring van voor het (gewijzigde) voorstel telt niet. -/
@[artikel "2:334m" 5]
def Splitsingstraject.rechtbankGoedgekeurdOp (t : Splitsingstraject) (p : Fusiepartij) : Option Dag := (titel7GoedgekeurdOp (t.stichting p.nummer).verzoek).filter (t.plan.op ≤ ·)

/-- Art. 2:334b lid 7, tweede zin: bij surseance van de splitsende rechtspersoon "behoeft het besluit tot splitsing de goedkeuring van de bewindvoerder": op dag `op` heeft rechtspersoon `n` die, voor dit voorstel, of hij heeft haar niet nodig. -/
@[artikel "2:334b" 7]
def Splitsingstraject.bewindvoerderAkkoord (t : Splitsingstraject) (n : Nat) (op : Dag) : Bool :=
  !(n == t.splitsing.splitser.nummer && t.splitsing.inSurseance) || t.bewindvoerder.any fun g => decide (g.op ≤ op) && decide (t.plan.op ≤ g.op) && t.insolventieSinds.any (· ≤ g.op) && g.inhoud == t.plan.inhoud

/-- Art. 2:334m lid 1–5 en 2:334b lid 7: voor deze partij is er op dag `op` een goed besluit: van haarzelf of van de curator, zo nodig met goedkeuring van de rechtbank, en bij surseance met goedkeuring van de bewindvoerder. -/
@[artikel "2:334m" 1, artikel "2:334m" 5, artikel "2:334b" 7]
def Splitsingstraject.besloten (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  (t.beslootZelf p op || t.curatorBesloot p op) && (!titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar || (t.rechtbankGoedgekeurdOp p).any (· ≤ op)) && t.bewindvoerderAkkoord p.nummer op

/-- Art. 2:334f lid 2 onder l: iemand moet het besluit van partij `p` goedkeuren: wie de statuten aanwijzen, bij een stichting de rechtbank (art. 2:334m lid 3 en 5), of de bewindvoerder als er al surseance was toen het voorstel werd opgesteld (art. 2:334b lid 7). Besloot de curator voor dag `op`, dan
is de goedkeuring uit de statuten niet nodig. -/
@[artikel "2:334f" 2, artikel "2:334m" 3, artikel "2:334m" 5, artikel "2:334b" 7]
def Splitsingstraject.goedkeuringNodig (t : Splitsingstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  (!t.curatorBesloot p op && (t.besluit p.nummer).any (!·.vereisteGoedkeuringen.isEmpty)) || titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar ||
    (p.nummer == t.splitsing.splitser.nummer && t.splitsing.inSurseance && t.insolventieSinds.all (· ≤ t.plan.op))

/-- De feiten die bepalen wat het voorstel moet vermelden, zoals zij op dag `op` zijn. -/
@[artikel "2:334f" 2]
def Splitsingstraject.feiten (t : Splitsingstraject) (op : Dag) : Splitsingsfeiten :=
  { voordeelToegekend := t.plan.voordeelToegekend, raadNa := t.plan.raadNa, goedkeuringNodig := t.splitsing.deelnemers.any (t.goedkeuringNodig · op), belangen := t.belangen, waardePer := t.waardePer, waardering := t.plan.waardering }

/-- Art. 2:334b lid 7, tweede zin: in faillissement "rusten de verplichtingen die … op het bestuur rusten, op de curator": alle curatoren tekenen het voorstel waar anders de bestuurders dat doen (art. 2:334f lid 3), als de
rechtspersoon al failliet was toen het werd opgesteld. In welke volgorde zij staan, maakt niet uit. Is niet bekend sinds wanneer hij failliet is, dan is ook niet te zeggen of de goede mensen tekenden. Andere verplichtingen van het bestuur, zoals de toelichting, blijven bestaan; de curator voert ze uit. -/
@[artikel "2:334b" 7, artikel "2:334f" 3]
def Splitsingstraject.curatorTekent (t : Splitsingstraject) : Bool :=
  !t.splitsing.inFaillissement || (t.insolventieSinds.any fun sinds => decide (t.plan.op < sinds) ||
    (t.plan.ondertekening.lookup t.splitsing.splitser.nummer).any fun o => o.bestuur.all t.curatoren.contains && t.curatoren.all o.bestuur.contains)

/-- Art. 2:334i met 2:334n lid 2: al het nieuws van na het voorstel dat op dag `op` bekend is, is dan gemeld aan ieder die het moest horen (`Splitsing.inTeLichten`). -/
@[artikel "2:334i" 1, artikel "2:334i" 2, artikel "2:334n" 2]
def Splitsingstraject.nieuwsGemeld (t : Splitsingstraject) (op : Dag) : Bool :=
  (t.nieuws.filter fun n => decide (n.geblekenOp ≤ op)).all fun n => (t.splitsing.deelnemers.filter (·.nummer == n.partij)).all fun p =>
    (t.splitsing.inTeLichten p (decide (t.plan.op < n.geblekenOp)) n.belangrijk n.beinvloedtVoorstel n.beinvloedtToelichting).all fun wie => n.ingelicht.any fun (ander, d) => ander == wie && decide (d ≤ op)

/-- Art. 2:334h lid 4 met 2:334n lid 2: elk advies van werknemers dat op dag `op` op het adres van een partij hoort te liggen (`Titel7Adviseur.neerleggenOp`), ligt er dan ook. -/
@[artikel "2:334h" 4, artikel "2:334h" 6, artikel "2:334n" 2]
def Splitsingstraject.adviezenLiggen (t : Splitsingstraject) (op : Dag) : Bool :=
  t.adviezen.all fun a => (t.splitsing.deelnemers.filter (·.nummer == a.partij)).all fun p =>
    (a.van.neerleggenOp t.concern p.nummer p.vorm a.schriftelijk a.ontvangen ((t.voorstelNeergelegd p.nummer).getD t.plan.op)).all fun d => decide (op < d) || a.neergelegdOp.any (· ≤ op)

/-- Art. 2:334p met 2:334n lid 2: ieder met een bijzonder recht kreeg een aanbod dat voldoet (`Splitsing.bijzonderRecht`), of hem is geld aangeboden en alleen de hoogte staat nog niet vast (lid 2). -/
@[artikel "2:334p" 1, artikel "2:334p" 2, artikel "2:334n" 2]
def Splitsingstraject.bijzonderInOrde (t : Splitsingstraject) : Bool :=
  t.splitsing.splitser.bijzonderGerechtigden.all fun wie => (t.aanbod wie).any fun a => (t.splitsing.bijzonderRecht wie a (t.vastgesteld wie)).isSome || (a.schadeloosstelling.isSome && (t.vastgesteld wie).isNone)

/-- Art. 2:334l lid 1: hij is "wederpartij bij een rechtsverhouding van zulk een partij". Wie een vordering heeft, is dat ook. -/
@[artikel "2:334l" 1]
def Splitsingstraject.isWederpartij (t : Splitsingstraject) (v : Splitsingsverzet) : Bool :=
  (v.schuldeiserVan ++ v.wederpartijVan).any (t.splitsing.partijen.map (·.nummer)).contains || t.verhoudingen.any (·.wederpartij == v.indiener)

/-- Hetzelfde verzet voor de gedeelde regels over tijdigheid en waarborg. Waar die naar een schuldeiser vragen, telt hier iedere wederpartij (`doorSchuldeiser`), maar
alleen als hij een van de gronden van lid 1 noemt. -/
@[artikel "2:334l" 1, artikel "2:334l" 3]
def Splitsingstraject.alsVerzet (t : Splitsingstraject) (v : Splitsingsverzet) : Titel7Verzet :=
  { ingediend := v.ingediend, doorSchuldeiser := t.isWederpartij v && !v.gronden.isEmpty, bijRechtbank := v.bijRechtbank, waarborgVermeld := v.gronden.contains (.waarborg true), stand := v.stand }

/-- Art. 2:334a–2:334n: de akte van splitsing mag op deze dag worden verleden: de splitsing is toegestaan, het voorstel is in orde, alle stukken liggen er, elk bestuur gaf een toelichting, voor elke partij is er een goed besluit, nieuws is gemeld,
adviezen van werknemers zijn neergelegd, wie een bijzonder recht heeft kreeg een aanbod, en verzet en termijn staan niet in de weg. Dat het een notariële akte moet zijn, staat in `Splitsingstraject.akteInOrde`. -/
@[artikel "2:334a" 1, artikel "2:334b" 1, artikel "2:334d", artikel "2:334f" 1, artikel "2:334g" 1, artikel "2:334h" 1, artikel "2:334h" 4, artikel "2:334i" 1, artikel "2:334l" 3, artikel "2:334m" 1, artikel "2:334n" 1, artikel "2:334n" 2, artikel "2:334p" 1]
def Splitsingstraject.akteMag (t : Splitsingstraject) (op : Dag) : Bool :=
  t.splitsing.toegestaan t.belangen && t.splitsing.voorstelInOrde (t.feiten op) t.plan.opgesteldDoor t.plan.vermeldingen t.plan.ondertekening && t.curatorTekent && t.stukkenLiggen op && t.splitsing.deelnemers.all (splitsingToelichtingInOrde t.toelichting) &&
    t.splitsing.deelnemers.all (t.besloten · op) && t.nieuwsGemeld op && t.adviezenLiggen op && t.bijzonderInOrde && titel7AkteMag t.aangekondigd (t.verzetten.map t.alsVerzet) op

/-- Een ronde van één partij die op dag `op` alles neerlegt en aankondigt, met vastgestelde cijfers tot en met maart 2026. -/
def splitsingRonde (partij : Nat) (op : Dag) : Titel7Ronde := let r := titel7Voorbeeldronde partij op; { r with cijfers := { r.cijfers with stand := ⟨some (Datum.nr ⟨2026, 3, 31⟩), op, false⟩ } }

/-- Voor voorbeelden: elke partij stelt op 1 september 2026 het voorstel op, kondigt het die dag aan en besluit op 2 oktober; het voorstel vermeldt wat nodig is, en er is niets bijzonders. Is de splitsende rechtspersoon insolvent, dan is hij dat sinds 1 augustus. -/
def splitsingTraject (s : Splitsing) : Splitsingstraject :=
  { splitsing := s, belangen := [], verhoudingen := []
    plan := { op := Datum.nr ⟨2026, 9, 1⟩, waardering := splitsingGewoneWaardering, voordeelToegekend := false, raadNa := [], opgesteldDoor := s.deelnemers.map (·.nummer), vermeldingen := s.vermeldingen { splitsingKaleFeiten with waardePer := some (Datum.nr ⟨2026, 3, 31⟩) }
              ondertekening := s.deelnemers.map fun p => (p.nummer, ⟨[4], [(4, .gezet)], none⟩), inhoud := ["splitsing"] }
    rondes := [s.deelnemers.map fun p => splitsingRonde p.nummer (Datum.nr ⟨2026, 9, 1⟩)], verzetten := [], toelichting := fun _ => fusieGewoneToelichting
    besluit := fun n => (s.deelnemers.find? (·.nummer == n)).map fun p => { titel7Ledenbesluit with vorm := p.vorm, door := if p.vorm == .stichting then .bestuur else .algemeneVergadering, voorstel := ["splitsing"], inhoud := ["splitsing"] }
    curatoren := [4], curatorbesluit := none, insolventieSinds := if s.splitser.toestand.insolvent then some (Datum.nr ⟨2026, 8, 1⟩) else none, bewindvoerder := none, stichting := fun _ => { alleBepalingenWijzigbaar := true }, magStatutenWijzigen := fun _ => none
    nieuws := [], adviezen := [], concern := ⟨[], []⟩, aanbod := fun _ => none, vastgesteld := fun _ => none }

/-- Dezelfde splitsing, maar de splitsende rechtspersoon is failliet of heeft surseance. -/
def Splitsing.metInsolventie (s : Splitsing) (i : Titel7Insolventie) : Splitsing := { s with splitser := { s.splitser with toestand := { insolventie := i } } }

/-- Bv 1 splitst zich: het pand en de lening gaan naar de bestaande bv 2, de voorraad naar een nieuwe bv 3. -/
def splitsingNaarBestaande : Splitsing := { splitsingZuiver with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }

/-- **Van aankondiging tot splitsing duurt minstens een maand en een dag, net als bij een fusie.** Na een aankondiging op 1 september 2026 kunnen besluit en akte op 2 oktober, en vanaf 3 oktober zijn er twee bv's in plaats van één. De akte kan tot en met 1 maart 2027. Met een gewijzigd voorstel begint alles opnieuw. -/
theorem art2_334n_lid1_heleWeg : let t := splitsingTraject splitsingZuiver; let twee := Datum.nr ⟨2026, 10, 2⟩; let eind := Datum.nr ⟨2027, 3, 1⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩; let later (b : Titel7Besluit) : Titel7Besluit := { b with op := Datum.nr ⟨2026, 10, 21⟩ }
    t.akteMag twee = true ∧ titel7VanKracht twee = Datum.nr ⟨2026, 10, 3⟩ ∧ t.akteMag (twee - 1) = false ∧ t.akteMag eind = true ∧ t.akteMag (eind + 1) = false ∧ fusieVoorbeeldtraject.akteMag twee = true ∧ fusieVoorbeeldtraject.akteMag (eind + 1) = false ∧
    { t with rondes := t.rondes ++ [[splitsingRonde 1 twintig]] }.akteMag twee = false ∧ { t with rondes := t.rondes ++ [[splitsingRonde 1 twintig]], besluit := fun n => (t.besluit n).map later }.akteMag (Datum.nr ⟨2026, 10, 21⟩) = true := by decide +kernel

/-- **Ook andere gewone splitsingen komen bij de notaris.** Een bv die haar bedrijf in een dochter onderbrengt of een deel aan een bestaande bv geeft, een beurs-nv die haar aandeelhouders niet kent, een vereniging die zich splitst of haar bedrijf in een eigen bv onderbrengt, en een stichting zonder leden. -/
theorem art2_334n_lid1_gewoneGevallen : let kan (s : Splitsing) := (splitsingTraject s).akteMag (Datum.nr ⟨2026, 10, 2⟩); let u := splitsingUitzakking; let z := splitsingZuiver; let in2 (v : Rechtsvorm) (h : List Nat) (k : Splitsingstoekenning) : Splitsing := { z with splitser := fusiePartij 1 v h, verkrijgers := [splitsingNieuw 2 v k, splitsingNieuw 3 v k] }
    kan u = true ∧ kan splitsingNaarBestaande = true ∧ kan (in2 .naamlozeVennootschap [] .aanHouders) = true ∧ kan (in2 .vereniging [7, 9] .aanHouders) = true ∧ kan (in2 .cooperatie [7, 9] .aanHouders) = true ∧ kan (in2 .stichting [] .geen) = true ∧
    kan { u with splitser := fusiePartij 1 .vereniging [7, 9] } = true ∧ kan { u with splitser := fusiePartij 1 .stichting [] } = true ∧ kan (in2 .vereniging [7, 9] .geen) = false ∧ kan { z with beschrijving := splitsingPand none :: z.beschrijving } = true := by decide +kernel

/-- **Elke eis telt.** Zonder aankondiging, toelichting, stukken op kantoor, besluit, handtekening of volledig voorstel is er geen akte. Doet een bestaande verkrijger iets niet, dan ook niet. Dat alle aandeelhouders van de toelichting afzien, helpt niet, anders dan bij een fusie. Het besluit moet over ditzelfde voorstel gaan.
Wie het voorstel na de nederlegging wijzigt, moet het opnieuw neerleggen. Nieuws dat niet is gemeld, een advies dat nergens ligt, een vergeten winstrecht en lopend verzet houden de akte ook tegen. -/
theorem art2_334n_lid2_elkeEis : let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let t := splitsingTraject splitsingNaarBestaande; let r := splitsingRonde; let leeg (n : Nat) (m : Nat) : Fusietoelichting := if m = n then {} else fusieGewoneToelichting
    let b (f : Titel7Besluit → Titel7Besluit) : Splitsingstraject := { t with besluit := fun n => if n = 2 then (t.besluit 2).map f else t.besluit n }
    t.akteMag twee = true ∧ { t with rondes := [[r 1 een]] }.akteMag twee = false ∧ { t with rondes := [[r 1 een, { r 2 een with aankondiging := none }]] }.akteMag twee = false ∧ { t with rondes := [[r 1 een, { r 2 een with neerlegging := { (r 2 een).neerlegging with opKantoor := [.voorstel, .toelichting 2] } }]] }.akteMag twee = false ∧
    { t with toelichting := leeg 1 }.akteMag twee = false ∧ { t with toelichting := leeg 2 }.akteMag twee = false ∧ { t with besluit := fun n => if n = 2 then none else t.besluit n }.akteMag twee = false ∧ (b fun x => { x with op := twee + 1 }).akteMag twee = false ∧
    (b fun x => { x with voorstel := ["ander plan"], inhoud := ["ander plan"] }).akteMag twee = false ∧ (b fun x => { x with vorm := .naamlozeVennootschap }).akteMag twee = false ∧ (b fun x => { x with stemming := { x.stemming with voor := 4, uitgebracht := 8 } }).akteMag twee = false ∧
    { t with plan := { t.plan with vermeldingen := t.plan.vermeldingen.drop 1 } }.akteMag twee = false ∧ { t with plan := { t.plan with opgesteldDoor := [1] } }.akteMag twee = false ∧ { t with plan := { t.plan with ondertekening := t.plan.ondertekening.take 1 } }.akteMag twee = false ∧
    { t with plan := { t.plan with op := een + 1 } }.akteMag twee = false ∧ { t with plan := { t.plan with waardering := ⟨true, false, false, true⟩ } }.akteMag twee = false ∧
    { t with nieuws := [⟨2, een + 9, true, true, false, []⟩] }.akteMag twee = false ∧ { t with adviezen := [⟨2, .ondernemingsraad [2], true, een + 9, none⟩] }.akteMag twee = false ∧ (splitsingTraject { splitsingNaarBestaande with splitser := { splitsingNaarBestaande.splitser with bijzonderGerechtigden := [5] } }).akteMag twee = false ∧
    { t with verzetten := [{ ingediend := een + 9, indiener := 20, schuldeiserVan := [2], wederpartijVan := [], bijRechtbank := true, gronden := [.waarborg true], stand := .loopt }] }.akteMag twee = false ∧
    { t with plan := { t.plan with voordeelToegekend := true } }.akteMag twee = false ∧ { t with plan := { t.plan with raadNa := [3] } }.akteMag twee = false ∧ { t with plan := { t.plan with raadNa := [3], vermeldingen := .raadNaSplitsing 3 :: t.plan.vermeldingen } }.akteMag twee = true := by decide +kernel

/-- **Brandt na het voorstel de loods van bv 1 af, dan kan de akte pas als de aandeelhouders en bv 2 dat weten.** Alleen de aandeelhouders inlichten, of de ander een dag na de akte, is niet genoeg. Nieuws van voor het voorstel, een kleinigheid en nieuws dat pas na de akte blijkt, houden niets tegen. Een curator hoeft niemand
in te lichten. -/
theorem art2_334n_lid2_nieuws : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let t := splitsingTraject splitsingNaarBestaande; let kan (op : Dag) (belangrijk : Bool) (wie : List (Titel7Ontvanger × Dag)) := { t with nieuws := [⟨1, op, belangrijk, true, false, wie⟩] }.akteMag twee
    let av := Titel7Ontvanger.algemeneVergadering; let bv2 := Titel7Ontvanger.anderePartij 2; let f := splitsingTraject (splitsingUitzakking.metInsolventie .faillissement)
    kan (een + 9) true [] = false ∧ kan (een + 9) true [(av, een + 10)] = false ∧ kan (een + 9) true [(av, een + 10), (bv2, twee)] = true ∧ kan (een + 9) true [(av, een + 10), (bv2, twee + 1)] = false ∧ kan een true [] = true ∧ kan (een + 1) true [] = false ∧
    kan twee true [] = false ∧ kan (twee + 1) true [] = true ∧ kan (een + 9) false [] = true ∧
    { f with curatorbesluit := some ⟨twee, ["splitsing"]⟩, nieuws := [⟨1, een + 9, true, true, false, []⟩] }.akteMag twee = true ∧ { splitsingTraject splitsingUitzakking with nieuws := [⟨1, een + 9, true, true, false, []⟩] }.akteMag twee = false := by decide +kernel

/-- **Ligt het advies van de ondernemingsraad nergens, dan kan de akte niet.** Alsnog neerleggen op de dag van de akte helpt. Een advies van de ondernemingsraad van een ander, een mondeling advies en een advies dat pas na de akte komt, tellen niet. Ook dat van een vakbond met leden bij een dochter telt. Bij een stichting hoeft
er niets te liggen. -/
theorem art2_334n_lid2_advies : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let kan (s : Splitsing) (van : Titel7Adviseur) (schriftelijk : Bool) (ontvangen : Dag) (op : Option Dag) := { splitsingTraject s with concern := voorbeeldConcern, adviezen := [⟨1, van, schriftelijk, ontvangen, op⟩] }.akteMag twee
    let z := splitsingZuiver; let u := splitsingUitzakking; let or := Titel7Adviseur.ondernemingsraad [1]
    kan z or true (een + 9) none = false ∧ kan z or true (een + 9) (some twee) = true ∧ kan z or true (een + 9) (some (twee + 1)) = false ∧ kan z or true (een - 9) none = false ∧ kan z or false (een + 9) none = true ∧ kan z (.ondernemingsraad [7]) true (een + 9) none = true ∧
    kan z or true twee none = false ∧ kan z or true (twee + 1) none = true ∧ kan z (.werknemersvereniging [3]) true (een + 9) none = false ∧ kan { u with splitser := fusiePartij 1 .stichting [] } or true (een + 9) none = true := by decide +kernel

/-- **Wie een winstrecht in de gesplitste bv had, moet voor de akte weten wat hij krijgt.** Krijgt hij niets of te weinig aangeboden, dan kan de akte niet. Is alleen het bedrag nog niet vastgesteld, dan houdt dat haar niet op. Ook van twee winstrechten mag er geen worden vergeten. -/
theorem art2_334n_lid2_winstrecht : let twee := Datum.nr ⟨2026, 10, 2⟩; let kan (wie : List Nat) (a : Option Splitsingsaanbod) (v : Option Nat) := { splitsingTraject { splitsingZuiver with splitser := { splitsingZuiver.splitser with bijzonderGerechtigden := wie } } with aanbod := fun n => if n = 5 then a else none, vastgesteld := fun _ => v }.akteMag twee
    let recht (gelijk : Bool) : Splitsingsaanbod := ⟨[2], gelijk, false, none⟩; let geld (b : Nat) : Splitsingsaanbod := ⟨[], false, false, some b⟩
    kan [5] none none = false ∧ kan [5] (some (recht true)) none = true ∧ kan [5] (some (recht false)) none = false ∧ kan [5] (some (geld 800)) (some 800) = true ∧ kan [5] (some (geld 799)) (some 800) = false ∧ kan [5] (some (geld 799)) none = true ∧
    kan [5, 6] (some (recht true)) none = false ∧ kan [] none none = true := by decide +kernel

/-- **De waarde in het voorstel is die van de dag van de laatste cijfers.** Zijn de cijfers van eind 2025 op 1 september te oud, dan telt de dag van de tussentijdse opstelling, hier 30 juni, en moet die opstelling er ook liggen; is zij er niet, dan is er geen dag en geen goed voorstel. Zijn de cijfers van eind maart 2026, dan telt die dag. -/
theorem art2_334f_lid2_e_dag : let een := Datum.nr ⟨2026, 9, 1⟩; let juni := Datum.nr ⟨2026, 6, 30⟩; let z := splitsingZuiver; let r := titel7Voorbeeldronde 1 een; let n := r.neerlegging
    let t (eind : Dag) (tussen : Option Dag) (per : Dag) : Splitsingstraject := let t := splitsingTraject z; { t with
      plan := { t.plan with vermeldingen := z.vermeldingen { splitsingKaleFeiten with waardePer := some per } }
      rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨some eind, een, false⟩, tussenstand := tussen.map (titel7Voorbeeldstand · een) }, neerlegging := if tussen.isSome then { n with bijRegister := [.voorstel, .tussentijds 1], opKantoor := .tussentijds 1 :: n.opKantoor } else n }]] }
    let kan (t : Splitsingstraject) := (t.waardePer, t.akteMag (Datum.nr ⟨2026, 10, 2⟩)); let dec := Datum.nr ⟨2025, 12, 31⟩; let mrt := Datum.nr ⟨2026, 3, 31⟩
    kan (t dec (some juni) juni) = (some juni, true) ∧ kan (t dec (some juni) dec) = (some juni, false) ∧ kan (t dec none dec) = (none, false) ∧ kan { t dec none dec with plan := { (t dec none dec).plan with vermeldingen := z.vermeldingen { splitsingKaleFeiten with waardePer := none } } } = (none, false) ∧ kan (t mrt none mrt) = (some mrt, true) ∧ kan (t mrt none juni) = (some mrt, false) := by decide +kernel

/-- **Een jonge bv zonder jaarrekening kan zich splitsen als zij een opstelling maakt.** De waarden in het voorstel horen dan bij de dag van die opstelling, ook als zij failliet is. Zonder opstelling is er geen dag, en dan kan het niet. -/
theorem art2_334f_lid2_e_jongeBv : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let juni := Datum.nr ⟨2026, 6, 30⟩; let r := splitsingRonde 1 een
    let t (i : Titel7Insolventie) (tussen : Option Dag) : Splitsingstraject := let t := splitsingTraject (splitsingUitzakking.metInsolventie i); { t with curatorbesluit := some ⟨twee, ["splitsing"]⟩, plan := { t.plan with vermeldingen := t.splitsing.vermeldingen { splitsingKaleFeiten with waardePer := tussen } }, rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨none, een, false⟩, tussenstand := tussen.map (titel7Voorbeeldstand · een) } }]] }
    let kan (t : Splitsingstraject) := (t.waardePer, t.akteMag twee)
    kan (t .geen (some juni)) = (some juni, true) ∧ kan (t .geen none) = (none, false) ∧ kan (t .faillissement (some juni)) = (some juni, true) ∧ kan (t .faillissement none) = (none, false) := by decide +kernel

/-- **Een curator kan het bedrijf van een failliete bv in een schone dochter zetten zonder haar aandeelhouders.** Hij besluit zelf, na een maand, over het voorstel zoals het er ligt, en hoeft geen verse cijfers te maken. Is de bv niet failliet of heeft zij surseance, dan telt zijn besluit niet, en een besluit van voor zijn
benoeming ook niet. Krijgen de aandeelhouders aandelen, dan kan het in faillissement niet. -/
theorem art2_334b_lid7_curator : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let c (op : Dag) (i : List String) := some (Splitsingscurator.mk op i); let r := splitsingRonde 1 een; let goed := ["splitsing"]
    let t (i : Titel7Insolventie) (curator : Option Splitsingscurator) (zelf : Bool) : Splitsingstraject := let t := splitsingTraject (splitsingUitzakking.metInsolventie i)
      { t with curatorbesluit := curator, besluit := fun n => if zelf then t.besluit n else none, bewindvoerder := some ⟨twee, goed⟩, plan := { t.plan with vermeldingen := .goedkeurders :: t.plan.vermeldingen } }
    let oud (i : Titel7Insolventie) (curator : Option Splitsingscurator) (zelf : Bool) : Splitsingstraject := let t := t i curator zelf; let dec := some (Datum.nr ⟨2025, 12, 31⟩)
      { t with rondes := [[{ r with cijfers := { r.cijfers with stand := ⟨dec, een, false⟩ } }]], plan := { t.plan with vermeldingen := t.splitsing.vermeldingen { splitsingKaleFeiten with waardePer := dec } } }
    (t .faillissement (c twee goed) false).akteMag twee = true ∧ (t .faillissement (c (twee - 1) goed) false).akteMag twee = false ∧ (t .faillissement (c (twee + 1) goed) false).akteMag twee = false ∧ (t .faillissement (c twee ["iets anders"]) false).akteMag twee = false ∧ (t .faillissement none false).akteMag twee = false ∧
    { t .faillissement (c twee goed) false with insolventieSinds := some (twee + 1) }.akteMag twee = false ∧ { t .faillissement (c twee goed) false with insolventieSinds := none }.akteMag twee = false ∧
    (t .faillissement none true).akteMag twee = true ∧ (t .geen (c twee goed) false).akteMag twee = false ∧ (t .surseance (c twee goed) false).akteMag twee = false ∧ (t .surseance none true).akteMag twee = true ∧
    (oud .faillissement (c twee goed) false).akteMag twee = true ∧ (oud .geen none true).akteMag twee = false ∧
    { splitsingTraject (splitsingZuiver.metInsolventie .faillissement) with curatorbesluit := c twee goed }.akteMag twee = false := by decide +kernel

/-- **Met surseance besluit de vergadering, en keurt de bewindvoerder dit voorstel goed.** Doet hij dat te laat, voor het voorstel er was, voor de surseance of voor een ander voorstel, dan telt het niet. Het voorstel noemt hem, behalve als de surseance pas later kwam: dan hoeft het niet over, maar keurt hij nog wel goed. -/
theorem art2_334b_lid7_bewindvoerder : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let goed := ["splitsing"]
    let sur (sinds : Dag) (g : Option Splitsingsgoedkeuring) (genoemd : Bool) := let t := splitsingTraject (splitsingUitzakking.metInsolventie .surseance); { t with insolventieSinds := some sinds, bewindvoerder := g, plan := { t.plan with vermeldingen := if genoemd then .goedkeurders :: t.plan.vermeldingen else t.plan.vermeldingen } }.akteMag twee
    sur een (some ⟨twee, goed⟩) true = true ∧ sur een none true = false ∧ sur een (some ⟨twee + 1, goed⟩) true = false ∧ sur een (some ⟨een, goed⟩) true = true ∧ sur (een - 300) (some ⟨een - 1, goed⟩) true = false ∧ sur een (some ⟨twee, ["ander plan"]⟩) true = false ∧
    sur een (some ⟨twee, goed⟩) false = false ∧ sur (een + 1) (some ⟨twee, goed⟩) false = true ∧ sur (een + 1) none false = false ∧ sur (een + 9) (some ⟨een + 8, goed⟩) false = false ∧ sur (een + 9) (some ⟨een + 9, goed⟩) false = true := by decide +kernel

/-- **In faillissement tekenen de curatoren het voorstel, niet het oude bestuur.** Tekent bestuurder 4 terwijl persoon 6 curator is, dan is er geen goed voorstel. Zijn er twee curatoren, dan tekenen zij allebei, in welke volgorde ook. Ging de bv pas failliet nadat het bestuur had getekend, dan kan de curator op dat voorstel
besluiten. Zonder faillissement tekent het bestuur gewoon. -/
theorem art2_334b_lid7_curatorTekent : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let t (i : Titel7Insolventie) (sinds : Dag) (curatoren wie : List Nat) := let t := splitsingTraject (splitsingUitzakking.metInsolventie i)
      { t with curatoren, insolventieSinds := some sinds, curatorbesluit := some ⟨twee, ["splitsing"]⟩, plan := { t.plan with ondertekening := [(1, ⟨wie, wie.map (·, .gezet), none⟩)] } }.akteMag twee
    t .faillissement een [6] [6] = true ∧ t .faillissement een [6] [4] = false ∧ t .faillissement (een + 1) [6] [4] = true ∧ t .geen een [6] [4] = true ∧
    t .faillissement een [6, 7] [7, 6] = true ∧ t .faillissement een [6, 7] [6] = false ∧ t .faillissement een [6] [6, 4] = false ∧ t .faillissement een [] [] = false := by decide +kernel

/-- **Besluit de curator, dan hoeft de federatie die de statuten noemen niets goed te keuren.** Het voorstel hoeft haar dan ook niet te noemen. Besluit de vergadering zelf, dan moet zij wel worden genoemd en goedkeuren. -/
theorem art2_334b_lid7_statutaireGoedkeuring : let twee := Datum.nr ⟨2026, 10, 2⟩; let t (curator akkoord genoemd : Bool) := let t := splitsingTraject (splitsingUitzakking.metInsolventie .faillissement)
      { t with curatorbesluit := if curator then some ⟨twee, ["splitsing"]⟩ else none, besluit := fun n => (t.besluit n).map fun b : Titel7Besluit => { b with goedkeuringen := [akkoord] }, plan := { t.plan with vermeldingen := if genoemd then .goedkeurders :: t.plan.vermeldingen else t.plan.vermeldingen } }.akteMag twee
    t true false false = true ∧ t false true true = true ∧ t false true false = false ∧ t false false true = false := by decide +kernel

/-- **Een stichting die haar statuten niet helemaal mag wijzigen, gaat ook voor een splitsing naar de rechter.** Is zij failliet en besluit de curator, dan blijft dat zo. De goedkeuring moet er op de dag van de akte zijn, en het voorstel noemt haar. Keurde de rechtbank een ouder voorstel goed, dan telt dat na een wijziging niet
meer. -/
theorem art2_334m_lid5_rechtbank : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let t (failliet : Bool) (v : Option Titel7Goedkeuringsverzoek) (genoemd : Bool) := let t := splitsingTraject (({ splitsingUitzakking with splitser := fusiePartij 1 .stichting [] } : Splitsing).metInsolventie (if failliet then .faillissement else .geen))
      ({ t with stichting := fun _ => { verzoek := v }, curatorbesluit := some ⟨twee, ["splitsing"]⟩, besluit := fun n => if failliet then none else t.besluit n, plan := { t.plan with vermeldingen := if genoemd then .goedkeurders :: t.plan.vermeldingen else t.plan.vermeldingen } } : Splitsingstraject).akteMag twee
    t false (some { beslistOp := some twee }) true = true ∧ t false none true = false ∧ t false (some {}) true = false ∧ t false (some { beslistOp := some (twee + 1) }) true = false ∧ t false (some { beslistOp := some twee, gegrondeRedenenStrijdMetBelang := true }) true = false ∧ t false (some { beslistOp := some twee }) false = false ∧
    t false (some { beslistOp := some een }) true = true ∧ t false (some { beslistOp := some (een - 1) }) true = false ∧ t true (some { beslistOp := some twee }) true = true ∧ t true none true = false := by decide +kernel

/-- **Wie bij een stichting de statuten mag wijzigen, besluit ook over de splitsing.** Mag de raad van toezicht dat, dan is een besluit van het bestuur niet genoeg, ook niet als in dat besluit staat dat niemand de statuten mag wijzigen. -/
theorem art2_334m_lid1_stichting : let twee := Datum.nr ⟨2026, 10, 2⟩; let t (statuten volgensBesluit : Option Ontbindingsorgaan) (door : Ontbindingsorgaan) := let t := splitsingTraject { splitsingUitzakking with splitser := fusiePartij 1 .stichting [] }
      { t with magStatutenWijzigen := fun _ => statuten, besluit := fun n => (t.besluit n).map fun b : Titel7Besluit => { b with magStatutenWijzigen := volgensBesluit, door } }.akteMag twee
    t none none .bestuur = true ∧ t (some .ander) (some .ander) .ander = true ∧ t (some .ander) (some .ander) .bestuur = false ∧ t (some .ander) none .bestuur = false ∧ t none (some .ander) .ander = false := by decide +kernel

/-- **Mag de akte, dan is er echt een splitsing, heeft elke partij de stukken neergelegd en besloten, en is niemand vergeten die iets moest horen of krijgen**, hoe de splitsing er ook uitziet. -/
theorem art2_334n_lid2_dusNageleefd (t : Splitsingstraject) (op : Dag) (h : t.akteMag op = true) :
    t.splitsing.soort.isSome = true ∧ t.stukkenLiggen op = true ∧ t.nieuwsGemeld op = true ∧ t.adviezenLiggen op = true ∧ t.bijzonderInOrde = true ∧ ∀ p ∈ t.splitsing.deelnemers, splitsingToelichtingInOrde t.toelichting p = true ∧ t.besloten p op = true := by
  simp only [Splitsingstraject.akteMag, Splitsing.toegestaan, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, _⟩, _⟩, hl⟩, ht⟩, hb⟩, hn⟩, ha⟩, hr⟩, _⟩ := h
  exact ⟨hs.1.1.1.1.2, hl, hn, ha, hr, fun p hp => ⟨ht p hp, hb p hp⟩⟩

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
def Splitsingstraject.misteWaarborg (t : Splitsingstraject) (v : Splitsingsverzet) (b : Titel7Verzetbeslissing) : Bool := v.schuldeiserVan.any (t.splitsing.partijen.map (·.nummer)).contains && !t.splitsing.inFaillissement && (t.alsVerzet v).gegrond t.aangekondigd b

/-- Art. 2:334l lid 1 en 2: het verzet is gegrond: op tijd, en om een van de twee redenen. -/
@[artikel "2:334l" 1, artikel "2:334l" 2]
def Splitsingstraject.gegrond (t : Splitsingstraject) (v : Splitsingsverzet) (b : Splitsingsverzetbeslissing) : Bool :=
  ((t.alsVerzet v).tijdig t.aangekondigd && t.verdeeltContractFout v && !b.alsnogGewijzigd) || t.misteWaarborg v b.waarborg

/-- Voor voorbeelden: de verhuurder, persoon 20, heeft een contract dat bij het pand hoort; het voorstel verdeelt het over bv 2 en 3 (`half`) of laat het heel. -/
def splitsingHuurtraject (half : Bool) : Splitsingstraject :=
  { splitsingTraject splitsingZuiver with verhoudingen := [{ naam := "huur", wederpartij := 20, verbondenMet := [("pand", 1)], verdeling := if half then [(2, 1), (3, 1)] else [(2, 1)] }] }

/-- Een verzet van de verhuurder op dag `op`. -/
def splitsingHuurverzet (op : Dag) (gronden : List Splitsingsverzetgrond) : Splitsingsverzet := { ingediend := op, indiener := 20, schuldeiserVan := [1], wederpartijVan := [], bijRechtbank := true, gronden, stand := .loopt }

/-- **Wordt het huurcontract in tweeën geknipt, dan kan de verhuurder dat tegenhouden, ook als hij niets tekortkomt.** Blijft het heel, dan niet. Hij moet zich op zijn eigen contract beroepen, en op tijd zijn: tot en met 1 oktober. Wijzigen de partijen het voorstel zoals de rechter zegt en op tijd, dan is het verzet van de baan. -/
theorem art2_334l_lid1_contract : let een := Datum.nr ⟨2026, 9, 1⟩; let g := [Splitsingsverzetgrond.rechtsverhouding "huur"]; let b : Splitsingsverzetbeslissing := ⟨⟨false, false, een + 90, none, []⟩, none, none⟩; let v := splitsingHuurverzet (een + 9) g; let h := splitsingHuurtraject true
    let w (tot op : Dag) (zo : Bool) := h.gegrond v { b with wijzigenTot := some tot, gewijzigd := some (op, zo) }
    h.gegrond v b = true ∧ (splitsingHuurtraject false).gegrond v b = false ∧ h.gegrond { v with indiener := 21 } b = false ∧ h.gegrond { v with gronden := [.rechtsverhouding "lease"] } b = false ∧ h.gegrond { v with ingediend := een + 30 } b = true ∧ h.gegrond { v with ingediend := een + 31 } b = false ∧
    h.gegrond { v with bijRechtbank := false } b = false ∧ h.gegrond { v with schuldeiserVan := [] } b = true ∧
    w (een + 60) (een + 60) true = false ∧ w (een + 60) (een + 61) true = true ∧ w (een + 60) (een + 60) false = true ∧ w (een + 95) (een + 90) true = false ∧ w (een + 95) (een + 91) true = true ∧ h.gegrond v { b with gewijzigd := some (een + 20, true) } = true ∧ h.gegrond v { b with wijzigenTot := some (een + 60) } = true := by decide +kernel

/-- **Een schuldeiser krijgt een waarborg als de bv die straks zijn schuldenaar is, minder zeker is.** Hij moet beide punten aannemelijk maken en zeggen welke waarborg hij wil. Geeft een partij hem alsnog een waarborg, dan vervalt het verzet. Wie geen vordering heeft, kan dit niet vragen, en in faillissement kan niemand het. Ook een
schuldeiser van de bestaande verkrijger telt; een van een ander niet. -/
theorem art2_334k_waarborg : let een := Datum.nr ⟨2026, 9, 1⟩; let t := splitsingTraject splitsingNaarBestaande; let b (x y : Bool) : Splitsingsverzetbeslissing := ⟨⟨x, y, een + 90, none, []⟩, none, none⟩; let v : Splitsingsverzet := { splitsingHuurverzet (een + 9) [.waarborg true] with schuldeiserVan := [2] }
    let f (i : Titel7Insolventie) := splitsingTraject { splitsingUitzakking with splitser := { splitsingUitzakking.splitser with toestand := { insolventie := i } } }
    t.gegrond v (b true true) = true ∧ t.gegrond v (b true false) = false ∧ t.gegrond v (b false true) = false ∧ t.gegrond { v with gronden := [.waarborg false] } (b true true) = false ∧ t.gegrond { v with schuldeiserVan := [], wederpartijVan := [2] } (b true true) = false ∧ t.gegrond { v with schuldeiserVan := [3] } (b true true) = false ∧
    t.gegrond { v with ingediend := een + 31 } (b true true) = false ∧ t.gegrond v ⟨⟨true, true, een + 90, none, [(een + 80, true)]⟩, none, none⟩ = false ∧
    (f .faillissement).gegrond { v with schuldeiserVan := [1] } (b true true) = false ∧ (f .surseance).gegrond { v with schuldeiserVan := [1] } (b true true) = true := by decide +kernel

/-- **Ook een verhuurder houdt de akte tegen zolang zijn verzet loopt, niet alleen een schuldeiser.** Trekt hij het in, dan kan de akte. Een te laat verzet, of een van iemand die met geen partij iets te maken heeft, houdt niets tegen, en een verzoek zonder een van de gronden van art. 2:334l lid 1
ook niet. Wie een vordering heeft, is altijd wederpartij. Komt niemand in verzet, dan kan de akte ook met een contract dat verkeerd is verdeeld. -/
theorem art2_334l_lid3_verhuurder : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let v := { splitsingHuurverzet (een + 9) [.rechtsverhouding "huur"] with schuldeiserVan := [] }; let na (v : Splitsingsverzet) := ({ splitsingHuurtraject true with verzetten := [v] } : Splitsingstraject).akteMag twee
    (splitsingHuurtraject true).akteMag twee = true ∧ na v = false ∧ na { v with stand := .ingetrokken twee } = true ∧ na { v with stand := .opgeheven (twee + 1) } = false ∧ na { v with ingediend := twee } = true ∧ na { v with indiener := 21 } = true ∧ na { v with indiener := 21, wederpartijVan := [1] } = false ∧ na { v with indiener := 21, schuldeiserVan := [1] } = false ∧
    na { v with gronden := [] } = true ∧ na { v with gronden := [.waarborg false] } = false := by decide +kernel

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
  /-- De akte als geschrift (art. 156 Wetboek van Burgerlijke Rechtsvordering). -/
  geschrift : WetboekVanBurgerlijkeRechtsvordering.Geschrift
  doorNotarisOndertekend : Bool
  /-- De dag waarop zij is verleden. -/
  op : Dag
  verklaring : Titel7Notarisverklaring
  /-- "Aan de akte wordt de in artikel 334f lid 2 onder d bedoelde beschrijving gehecht." -/
  beschrijvingGehecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:334n lid 1: het is een "notariële akte": een notaris ondertekende haar en zij is authentiek. -/
@[artikel "2:334n" 1]
def Splitsingsaktestuk.notarieel (a : Splitsingsaktestuk) : Bool := a.doorNotarisOndertekend && a.geschrift.akte == some .authentiek

/-- Art. 2:334n lid 1 en 2: het is een notariële akte, de verklaring van de notaris staat aan de voet en is volledig, en de beschrijving is aangehecht. -/
@[artikel "2:334n" 1, artikel "2:334n" 2]
def Splitsingsaktestuk.volledig (a : Splitsingsaktestuk) : Bool := a.notarieel && a.verklaring.volledig && a.beschrijvingGehecht

/-- Art. 2:334n lid 1 en 2: deze akte van splitsing is zoals het hoort: volledig, en op een dag waarop zij mocht worden verleden. -/
@[artikel "2:334n" 1, artikel "2:334n" 2]
def Splitsingstraject.akteInOrde (t : Splitsingstraject) (a : Splitsingsaktestuk) : Bool := a.volledig && t.akteMag a.op

/-- Art. 2:334n lid 1 met 2:334u lid 1 en 2: vanaf welke dag de splitsing werkt. Zonder een akte die een notaris ondertekende, is er geen splitsing (`none`). Heeft zo'n akte een gebrek, ook als zij niet authentiek is, dan werkt zij tot de rechter haar vernietigt. -/
@[artikel "2:334n" 1, artikel "2:334u" 2]
def Splitsingsaktestuk.vanKracht (a : Splitsingsaktestuk) : Option Dag := if a.geschrift.ondertekend && a.doorNotarisOndertekend then some (titel7VanKracht a.op) else none

/-- Voor voorbeelden: een akte van dag `op` zonder gebreken. -/
def splitsingGaveAkte (op : Dag) : Splitsingsaktestuk := { geschrift := titel7Gaaf.akte, doorNotarisOndertekend := true, op, verklaring := titel7Gaaf.verklaring, beschrijvingGehecht := true }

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
theorem art2_334n_lid2_beschrijving (op : Dag) : let a := splitsingGaveAkte op; a.volledig = true ∧ { a with beschrijvingGehecht := false }.volledig = false ∧ { a with verklaring := { a.verklaring with aanDeVoetVanDeAkte := false } }.volledig = false ∧ a.verklaring.volledig = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **Zonder notaris is er geen splitsing.** Tekenen de bestuurders zelf een stuk, dan verandert er niets, hoe goed alles ook is voorbereid. Maakt de notaris een vormfout, of is de akte een dag te laat, dan is zij niet in orde, maar werkt de splitsing wel vanaf de volgende dag; alleen de vormfout is een grond om haar te vernietigen. -/
theorem art2_334n_lid1_notaris : let twee := Datum.nr ⟨2026, 10, 2⟩; let laat := Datum.nr ⟨2027, 3, 2⟩; let t := splitsingTraject splitsingZuiver; let a := splitsingGaveAkte twee; let onderhands := { a with doorNotarisOndertekend := false }; let fout := { a with geschrift := { a.geschrift with vereisteVorm := false } }
    t.akteInOrde a = true ∧ a.vanKracht = some (twee + 1) ∧ t.akteInOrde onderhands = false ∧ onderhands.vanKracht = none ∧ t.akteInOrde fout = false ∧ fout.vanKracht = some (twee + 1) ∧ t.akteInOrde (splitsingGaveAkte laat) = false ∧ (splitsingGaveAkte laat).vanKracht = some (laat + 1) ∧
    { titel7Gaaf with akte := fout.geschrift }.gronden = [.geenAuthentiekeAkte] ∧ { titel7Gaaf with akteOp := laat }.gronden = [] := by decide +kernel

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

/-- Een partij van dit traject, voor de vraag of de splitsing met een akte van dag `akteOp` te vernietigen is (art. 2:334u lid 1). Mag de splitsende rechtspersoon volgens art. 2:334b lid 7 in faillissement of surseance splitsen, dan is zijn insolventie geen grond. Was er op die dag een goed besluit van de
curator, dan is er geen besluit van de algemene vergadering of het bestuur vereist. -/
@[artikel "2:334u" 1, artikel "2:334b" 7, artikel "2:334m" 1]
def Splitsingstraject.gesplitste (t : Splitsingstraject) (akteOp : Dag) (p : Fusiepartij) : Titel7Gefuseerde :=
  { nummer := p.nummer, vorm := p.vorm, toestand := if p.nummer == t.splitsing.splitser.nummer && t.splitsing.alleenNieuweDochters then { p.toestand with insolventie := .geen } else p.toestand
    beslisser := if t.curatorBesloot p akteOp then .ander else titel7Beslisser p.vorm (t.magStatutenWijzigen p.nummer)
    alleBepalingenWijzigbaar := (t.stichting p.nummer).alleBepalingenWijzigbaar, rechtbankGoedgekeurdOp := t.rechtbankGoedgekeurdOp p }

/-- Art. 2:334u lid 1 onder c met 2:334b lid 7: een besluit zoals de rechter het beoordeelt. Mist het de goedkeuring van de bewindvoerder die het "behoeft", dan is het "niet van kracht". -/
@[artikel "2:334u" 1, artikel "2:334b" 7]
def Splitsingstraject.beoordeeld (t : Splitsingstraject) (akteOp : Dag) (b : Titel7BeoordeeldBesluit) : Titel7BeoordeeldBesluit := { b with nogNietVanKracht := b.nogNietVanKracht || !t.bewindvoerderAkkoord b.van akteOp }

/-- Hoe deze splitsing met akte `a` tot stand kwam, voor de gronden van art. 2:334u lid 1. `besluiten`: de besluiten die er zijn, met hun gebreken. -/
@[artikel "2:334u" 1]
def Splitsingstraject.totstandkoming (t : Splitsingstraject) (a : Splitsingsaktestuk) (besluiten : List Titel7BeoordeeldBesluit) : Titel7Totstandkoming :=
  { akte := a.geschrift, doorNotarisOndertekend := a.doorNotarisOndertekend, akteOp := a.op, partijen := t.splitsing.deelnemers.map (t.gesplitste a.op), aangekondigd := t.aangekondigd, verzetten := t.verzetten.map t.alsVerzet, verzetmaanden := 1, verklaring := a.verklaring
    besluiten := besluiten.map (t.beoordeeld a.op) }

/-- **Wie zich aan art. 2:334b, 2:334l, 2:334m en 2:334n houdt, hoeft geen vernietiging te vrezen**, ook niet als er in faillissement is gesplitst. Mocht de akte op die dag worden verleden, dan zijn de gronden over uitkering na ontbinding, insolventie, lopend verzet en de rechtbank er niet. Hebben de besluiten waarop het traject rust zelf geen
gebrek (art. 2:14 en 2:15), dan is ook onderdeel c er niet; is de akte zelf in orde, dan is er geen enkele grond. `besluiten`: de besluiten zoals de rechter ze beoordeelt, met in elk geval die van het traject. -/
theorem art2_334u_lid1_naGeldigeWeg (t : Splitsingstraject) (a : Splitsingsaktestuk) (besluiten : List Titel7BeoordeeldBesluit) (h : t.akteMag a.op = true) :
    let v := t.totstandkoming a besluiten
    (.uitgekeerdNaOntbinding ∉ v.gronden ∧ .insolventie ∉ v.gronden ∧ .akteTijdensVerzet ∉ v.gronden ∧ .geenRechtbankgoedkeuring ∉ v.gronden) ∧
    ((∀ b ∈ besluiten, b.gebrekkig = false) → (∀ p ∈ t.splitsing.deelnemers, ∀ x, t.besluit p.nummer = some x → ∃ b ∈ besluiten, b.van = p.nummer ∧ b.door = x.door ∧ b.op = x.op) →
      .besluitgebrek ∉ v.gronden ∧ (t.akteInOrde a = true → v.gronden = [])) := by
  simp only [Splitsingstraject.akteMag, Splitsing.toegestaan, Splitsing.toestandMag, titel7AkteMag, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, w, hta, ⟨_, hz⟩, _⟩ := h
  have hz : (titel7VerzetVoorbij t.aangekondigd (t.verzetten.map t.alsVerzet) 1).any (· ≤ a.op) = true := by rw [hta]; simpa [Option.any_eq_true] using hz
  have h1 : (t.totstandkoming a besluiten).partijen.any (·.toestand.uitgekeerdNaOntbinding) = false := by
    rw [List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hp p hp').1
    simp only [Splitsingstraject.gesplitste]; split <;> simpa [Titel7Toestand.uitgekeerdNaOntbinding] using this
  have h2 : (t.totstandkoming a besluiten).partijen.any (·.toestand.insolvent) = false := by
    rw [List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hp p hp').2
    simp only [Splitsingstraject.gesplitste]; split
    · simp [Titel7Toestand.insolvent]
    · next hn => simp_all
  have h3 : ((t.totstandkoming a besluiten).partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ a.op)) = false := by
    rw [List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := hb p hp'
    simp only [Splitsingstraject.besloten, Bool.and_eq_true] at this
    have := this.1.2
    revert this
    cases h : titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar <;> simp [Splitsingstraject.gesplitste, h]
  have hop : (t.totstandkoming a besluiten).akteOp = a.op := rfl
  have hv : (titel7VerzetVoorbij (t.totstandkoming a besluiten).aangekondigd (t.totstandkoming a besluiten).verzetten (t.totstandkoming a besluiten).verzetmaanden).any (· ≤ a.op) = true := hz
  refine ⟨by simp [Titel7Totstandkoming.gronden, h1, h2, h3, hv, hop], fun hg hd => ?_⟩
  have hbew (n : Nat) : t.bewindvoerderAkkoord n a.op = true := by
    by_cases hn : n = t.splitsing.splitser.nummer
    · have := hb t.splitsing.splitser (by simp [Splitsing.deelnemers, Splitsing.partijen])
      simp only [Splitsingstraject.besloten, Bool.and_eq_true] at this
      rw [hn]; exact this.2
    · simp [Splitsingstraject.bewindvoerderAkkoord, hn]
  have hg' : ∀ b ∈ besluiten.map (t.beoordeeld a.op), b.gebrekkig = false := by
    intro x hx; obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx
    simpa [Titel7BeoordeeldBesluit.gebrekkig, Splitsingstraject.beoordeeld, hbew] using hg b hb'
  have h4 : (t.totstandkoming a besluiten).partijen.any (·.besluitgebrek (t.totstandkoming a besluiten).besluiten a.op) = false := by
    rw [List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    rw [Bool.not_eq_true]
    by_cases hc : t.curatorBesloot p a.op = true
    · simp [Titel7Gefuseerde.besluitgebrek, Titel7Gefuseerde.orgaanTelt, Splitsingstraject.gesplitste, hc]
    · have := hb p hp'
      simp only [Splitsingstraject.besloten, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true, or_false] at this
      have := this.1.1
      simp only [Splitsingstraject.beslootZelf, Option.any_eq_true, Bool.and_eq_true, Titel7Besluit.inOrde, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at this
      obtain ⟨x, hx, ⟨⟨⟨hvorm, hmag⟩, hxop⟩, _⟩, ⟨⟨⟨hdoor, _⟩, _⟩, _⟩, _⟩ := this
      obtain ⟨b, hb1, hb2, hb3, hb4⟩ := hd p hp' x hx
      refine art2_323_lid1_goedBesluit _ _ _ hg' (t.beoordeeld a.op b) (List.mem_map.2 ⟨b, hb1, rfl⟩) hb2 ?_ (by simpa [Splitsingstraject.beoordeeld, hb4] using hxop)
      simp only [Splitsingstraject.beoordeeld, Splitsingstraject.gesplitste, hc, hb3, hdoor, hvorm, titel7Beslisser]
      rcases hmag with hm | hm
      · simp [hm]
      · simp [hm]
  refine ⟨by simp [Titel7Totstandkoming.gronden, h4, hop], fun ha => ?_⟩
  simp only [Splitsingstraject.akteInOrde, Splitsingsaktestuk.volledig, Splitsingsaktestuk.notarieel, Bool.and_eq_true, beq_iff_eq] at ha
  have h5 : (t.totstandkoming a besluiten).verklaring.volledig = true := ha.1.1.2
  have h6 : (t.totstandkoming a besluiten).akte.akte = some .authentiek := ha.1.1.1.2
  simp [Titel7Totstandkoming.gronden, h1, h2, h3, h4, h5, h6, hv, hop]

/-- **Een splitsing in faillissement kan blijven staan, een fusie in faillissement niet.** Brengt de failliete bv alles in nieuwe dochters onder, dan is er geen grond, ook zonder besluit van haar vergadering als de curator goed besloot. Week hij van het voorstel af of besloot hij te laat, dan had de vergadering moeten besluiten.
Krijgen de aandeelhouders de aandelen, dan is er wel een grond. Dat de beschrijving niet aan de akte is gehecht, is een fout maar geen grond: art. 2:334u lid 1 onder b noemt alleen "de eerste zin" van art. 2:334n lid 2. Zonder verklaring van de notaris is er wel een grond, en ook als een bestaande verkrijger nooit besloot. -/
theorem art2_334u_lid1_gronden : let f := fun s : Splitsing => s.metInsolventie .faillissement; let twee := titel7Gaaf.akteOp; let a := splitsingGaveAkte twee; let g (t : Splitsingstraject) (bs : List Titel7BeoordeeldBesluit) := (t.totstandkoming a bs).gronden
    let goed (n : Nat) : Titel7BeoordeeldBesluit := ⟨n, .algemeneVergadering, {}, false, twee⟩; let c (t : Splitsingstraject) (op : Dag) (i : String) : Splitsingstraject := { t with curatorbesluit := some ⟨op, [i]⟩ }; let u := splitsingTraject (f splitsingUitzakking); let s := "splitsing"
    g (c u twee s) [] = [] ∧ g u [] = [.besluitgebrek] ∧ g u [goed 1] = [] ∧ g (c u twee "ander plan") [] = [.besluitgebrek] ∧ g (c u (twee - 1) s) [] = [.besluitgebrek] ∧ g (c u (twee + 1) s) [] = [.besluitgebrek] ∧ g (c u twee s) [{ goed 1 with nogNietVanKracht := true }] = [] ∧
    g (c u twee "ander plan") [{ goed 1 with nogNietVanKracht := true }] = [.besluitgebrek] ∧ g (splitsingTraject (f splitsingZuiver)) [goed 1] = [.insolventie] ∧ g (c (splitsingTraject splitsingZuiver) twee s) [] = [.besluitgebrek] ∧
    { titel7Gaaf with partijen := [titel7GefuseerdeBv 1 { insolventie := .faillissement }, titel7GefuseerdeBv 2 {}] }.gronden = [.insolventie] ∧
    g (splitsingTraject splitsingNaarBestaande) [goed 1, goed 2] = [] ∧ g (splitsingTraject splitsingNaarBestaande) [goed 1] = [.besluitgebrek] ∧
    (let los := { a with beschrijvingGehecht := false }; los.volledig = false ∧ (u.totstandkoming los [goed 1]).gronden = []) ∧ (u.totstandkoming { a with verklaring := {} } [goed 1]).gronden = [.geenNotarisverklaring] := by decide +kernel

/-- **Zonder de bewindvoerder is een splitsing in surseance te vernietigen.** Keurde hij voor de akte goed, dan niet; een dag later is te laat, en een goedkeuring van een ander voorstel helpt niet. Bij een stichting hangt het ervan af wie moest besluiten: het bestuur, dan is een ontbrekend besluit een grond; mag een ander orgaan de
statuten wijzigen, dan valt dat buiten onderdeel c, ook als er helemaal geen besluit is. -/
theorem art2_334u_lid1_c_bewindvoerderEnStichting : let twee := titel7Gaaf.akteOp; let a := splitsingGaveAkte twee; let u := splitsingTraject (splitsingUitzakking.metInsolventie .surseance); let g (b : Option Splitsingsgoedkeuring) := ({ u with bewindvoerder := b }.totstandkoming a [⟨1, .algemeneVergadering, {}, false, twee⟩]).gronden
    let st (statuten : Option Ontbindingsorgaan) := ({ splitsingTraject { splitsingUitzakking with splitser := fusiePartij 1 .stichting [] } with magStatutenWijzigen := fun _ => statuten, besluit := fun _ => none }.totstandkoming a []).gronden
    g (some ⟨twee, ["splitsing"]⟩) = [] ∧ g none = [.besluitgebrek] ∧ g (some ⟨twee + 1, ["splitsing"]⟩) = [.besluitgebrek] ∧ g (some ⟨twee, ["ander plan"]⟩) = [.besluitgebrek] ∧ st none = [.besluitgebrek] ∧ st (some .bestuur) = [.besluitgebrek] ∧ st (some .ander) = [] := by decide +kernel

/-- Art. 2:334u lid 2 en 3: een vordering tot vernietiging van deze splitsing: ingesteld "tegen alle verkrijgende rechtspersonen en de voortbestaande gesplitste rechtspersoon" (`gedaagden`), bij de rechter van de woonplaats van "de gesplitste rechtspersoon" (`v.rechterWoonplaats`), met de termijn vanaf de laatste nederlegging bij de registers
van de rechtspersonen die er nog zijn (`Splitsing.akteNeergelegd`). -/
@[artikel "2:334u" 2, artikel "2:334u" 3]
def Splitsing.vordering (s : Splitsing) (v : Titel7Vernietigingsvordering) (gedaagden : List Nat) (neergelegd : Nat → Option Dag) : Titel7Vernietigingsvordering :=
  { v with tegenRechtspersoon := s.overgebleven.all gedaagden.contains, akteNeergelegd := s.akteNeergelegd neergelegd }

/-- **Wie een splitsing wil laten vernietigen, moet iedereen dagvaarden die overblijft.** Vergeet hij de oude bv die blijft bestaan, of een van de nieuwe, dan lukt het niet, en krijgt hij ook geen schadevergoeding. Een bv die niet meer bestaat, kan hij overslaan. De zes maanden lopen vanaf de laatste nederlegging, ook die bij de oude bv als
zij nog bestaat. Is zij er niet meer, dan loopt de termijn ook als de akte daar nooit is neergelegd. -/
theorem art2_334u_lid2_3_iedereen : let t := titel7Gebrekkig; let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let v : Titel7Vernietigingsvordering := { verzuimen := [{ grond := .besluitgebrek }], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := false, ingesteldOp := e, akteNeergelegd := [] }
    let kan (s : Splitsing) (g : List Nat) (op : Dag) (n : Nat → Option Dag) := (s.vordering { v with ingesteldOp := op } g n).toewijsbaar t; let alle : Nat → Option Dag := fun _ => some d; let u := splitsingUitzakking; let z := splitsingZuiver
    kan z [2, 3] e alle = true ∧ kan z [2] e alle = false ∧ kan u [2] e alle = false ∧ kan u [1, 2] e alle = true ∧ kan z [2, 3] (e + 1) alle = false ∧ kan z [2, 3] (e + 1) (fun n => if n = 1 then some (d + 30) else some d) = false ∧ kan z [2, 3] (e + 1) (fun n => if n = 1 then none else some d) = false ∧
    kan u [1, 2] (e + 1) (fun n => if n = 1 then some (d + 30) else some d) = true ∧ kan u [1, 2] (e + 1) alle = false ∧ kan z [2, 3] (e + 1) (fun n => if n = 3 then none else some d) = true ∧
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
