import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.GrensoverschrijdendeMedezeggenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.GrensoverschrijdendNotaris

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 3A: fusie over de grens (art. 2:333b–2:333l)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Deze regels komen naast die van afdeling 2 en 3. Wat splitsing en omzetting straks ook gebruiken, staat in `Grensoverschrijdend.lean`, `GrensoverschrijdendNotaris.lean` en `GrensoverschrijdendeMedezeggenschap.lean`. Hier staat wie mag fuseren, wat het voorstel extra vermeldt,
wanneer de eisen van afdeling 3 anders zijn, en de hele weg: naar de verklaring van de notaris als de verkrijger in een andere lidstaat zit (`Grensfusietraject.verklaringMag`), en naar de akte als zij Nederlands is (`Grensfusietraject.akteMag`).

Het Nederlandse recht zegt niet wat een buitenlandse vennootschap in haar eigen land moet doen; dat blijkt uit het attest (art. 2:333ia lid 1). De eisen hieronder gelden daarom per Nederlandse vennootschap. Alleen de aankondiging moet van alle vennootschappen komen.

**Wat ontbreekt.** Verordening (EU) 2015/848 (insolventie) staat niet in Lean: of een buitenlandse vennootschap in zo'n procedure zit, is invoer. Hetzelfde geldt voor richtlijn (EU) 2017/1132: de geldelijke vergoedingen van art. 126bis zijn een bedrag. De traject-regels
zijn er voor nv's en bv's. Voor een Europese coöperatieve vennootschap is alleen uitgewerkt met wie zij mag fuseren: hoe zij besluit, volgt uit verordening (EG) 1435/2003, en die staat ook niet in Lean. Haar traject slaagt hier dus nooit.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333b en 2:333c lid 1: er is een fusie over de grens als er ten minste één vennootschap uit een andere lidstaat fuseert, en één Nederlandse vennootschap fuseert of verkrijgt. Richten twee bv's samen een Duitse GmbH op, dan fuseert geen van beide "met" een buitenlandse vennootschap en kan het
  niet. Andere lezing: de nieuwe verkrijger telt mee als degene met wie wordt gefuseerd.
- Art. 2:333c lid 4: een icbe die een nv is, kan alleen met een andere icbe fuseren, maar die hoeft geen kapitaalvennootschap te zijn. Andere lezing: lid 4 voegt alleen een mogelijkheid toe, en lid 1 geldt voor haar ook.
- Art. 2:333c lid 5 noemt alleen kapitaalvennootschappen. Een buitenlandse coöperatieve vennootschap in een insolventieprocedure valt er niet onder. Andere lezing: dat is een vergissing, en het verbod geldt ook daar.
- Art. 2:333d onder c, f en g: wat er niet is (geen procedure, geen uittreders, geen waarborgen), hoeft het voorstel niet te noemen, net als bij art. 2:312 en 2:326. Andere lezing: het voorstel zegt dan dat het er niet is.
- Art. 2:333d onder e: van elke vennootschap met bruikbare cijfers staat de dag van die cijfers in het voorstel. Andere lezing: één dag is genoeg.
- Art. 2:333e lid 3 en 2:333ha lid 1: alle vennootschappen, ook de buitenlandse, kondigen in de Staatscourant aan; pas dan lopen de maand voor het besluit en de drie maanden voor verzet. Andere lezing: de buitenlandse kondigt aan zoals haar eigen recht dat vraagt.
- Art. 2:333ga lid 2: art. 2:333d onder f, 2:333f en 2:333g vallen alleen weg als elke verdwijnende vennootschap een geval van art. 2:333 lid 1 of 2 is, zoals bij art. 2:326–2:328. Dan gelden voor de toelichting art. 2:313 lid 1, 3 en 4 weer gewoon. Andere lezing: per verdwijnende vennootschap.
- Art. 2:333g lid 1: de verklaring over de dekking is nodig bij een Nederlandse nv als verkrijger, of als een Nederlandse nv als groepsmaatschappij de aandelen toekent (zie art. 2:328 lid 1 in `FusieVennootschap.lean`). Andere lezing: alleen de verkrijger telt.
- Art. 2:333h lid 1: de maand begint op "de datum van het besluit" van de eigen vennootschap. Heeft niemand tegengestemd en zijn er geen stemrechtloze aandelen, dan hoeft de notaris die maand niet af te wachten, want dan kan niemand een verzoek doen. Andere lezing: de maand geldt altijd.
- Art. 2:333i lid 1 met 2:325 lid 1: op de dag van de verklaring staat de dag waarop de fusie gaat werken vaak nog niet vast. Dan telt voor de koersafspraken de dag na de verklaring, de vroegst mogelijke. Andere lezing: die toets wacht op de echte datum.
- Art. 2:333k lid 11: het voorbehoud van de algemene vergadering houdt de akte tegen, maar niet de verklaring voor een fusie naar het buitenland: daarvoor hoeft de procedure alleen "van start" te zijn (art. 2:333i lid 3). Andere lezing: ook de verklaring wacht.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie met wie (art. 2:333b en 2:333c) -/

/-- Een vennootschap bij een fusie over de grens. -/
@[artikel "2:333b" 1, artikel "2:333b" 2, artikel "2:333c" 5]
structure Grensvennootschap where
  nummer : Nat
  soort : Titel7Vennootschap
  /-- De lidstaat van haar statutaire zetel, voor de registers. -/
  lidstaat : String
  /-- Zij is een icbe als bedoeld in de Wet op het financieel toezicht, of in haar lidstaat. -/
  icbe : Bool
  /-- Van een Nederlandse: ontbonden, failliet of in surseance (art. 2:310 lid 5 en 6). -/
  toestand : Titel7Toestand
  /-- Van een buitenlandse: zij zit in een insolventieprocedure in de zin van verordening (EU) 2015/848. -/
  insolventieprocedure : Bool
  houders : List Nat
  bijzonderGerechtigden : List Nat
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "1:1" voor Grensvennootschap omdat "art. 2:333b lid 2: wat een icbe is"

/-- Wie verkrijgt: een van de fuserende vennootschappen, of een nieuwe. -/
@[artikel "2:333c" 1, artikel "2:333c" 2]
inductive Grensverkrijger where
  | partij (nummer : Nat)
  | nieuw (nummer : Nat) (soort : Titel7Vennootschap) (lidstaat : String) (icbe : Bool)
  deriving DecidableEq, Repr

/-- Een (voorgenomen) fusie over de grens. -/
@[artikel "2:333b" 1]
structure Grensfusie where
  partijen : List Grensvennootschap
  verkrijger : Grensverkrijger
  deriving DecidableEq, Repr

/-- Soort, lidstaat en icbe van de verkrijger. `none`: hij is geen van de partijen. -/
@[artikel "2:333c" 1, artikel "2:333c" 2]
def Grensfusie.verkrijgend (f : Grensfusie) : Option (Titel7Vennootschap × String × Bool) := match f.verkrijger with
  | .partij n => (f.partijen.find? (·.nummer == n)).map fun p => (p.soort, p.lidstaat, p.icbe)
  | .nieuw _ s l i => some (s, l, i)

/-- Een kapitaalvennootschap naar het recht van een andere lidstaat. -/
@[artikel "2:333c" 1]
def Titel7Vennootschap.kapitaalUitLidstaat (s : Titel7Vennootschap) : Bool := s == .buitenlandseKapitaalvennootschap true

/-- Een coöperatieve vennootschap naar het recht van een andere lidstaat. -/
@[artikel "2:333c" 2]
def Titel7Vennootschap.cooperatieUitLidstaat (s : Titel7Vennootschap) : Bool := s == .buitenlandseCooperatie true

/-- Art. 2:333c lid 2: "Een Europese coöperatieve vennootschap met zetel in Nederland". -/
@[artikel "2:333c" 2]
def grensEuropeseCooperatie (s : Titel7Vennootschap) (lidstaat : String) : Bool := s == .europeseCooperatie && lidstaat == "Nederland"

/-- Art. 2:333c lid 1, 2 en 4: de soorten passen: nv's en bv's met kapitaalvennootschappen, en Europese coöperatieve vennootschappen met coöperatieve vennootschappen, steeds met ten minste één fuserende vennootschap uit een andere lidstaat en één Nederlandse die fuseert of verkrijgt. Doet er
een nv mee die icbe is, dan zijn de anderen dat ook en maakt hun soort niet uit. -/
@[artikel "2:333b" 1, artikel "2:333b" 2, artikel "2:333c" 1, artikel "2:333c" 2, artikel "2:333c" 4]
def Grensfusie.soortenPassen (f : Grensfusie) : Bool := f.verkrijgend.any fun v =>
  let allen := v :: f.partijen.map fun p => (p.soort, p.lidstaat, p.icbe)
  let gemengd (eigen : Titel7Vennootschap × String × Bool → Bool) (ander : Titel7Vennootschap → Bool) := allen.all (fun x => eigen x || ander x.1) && allen.any eigen && f.partijen.any fun p => ander p.soort
  if allen.any fun x => x.1 == .nederlands .naamlozeVennootschap && x.2.2 then allen.all (·.2.2) && gemengd (·.1.nvOfBv) fun s => s.kapitaalUitLidstaat || s.cooperatieUitLidstaat
  else gemengd (·.1.nvOfBv) (·.kapitaalUitLidstaat) || gemengd (fun x => grensEuropeseCooperatie x.1 x.2.1) (·.cooperatieUitLidstaat)

/-- Art. 2:333c lid 5 en 2:310 lid 5 en 6: geen vennootschap staat door haar toestand in de weg: een kapitaalvennootschap uit een andere lidstaat zit niet in een insolventieprocedure, en een Nederlandse is niet failliet of in surseance en keerde na ontbinding niets uit. -/
@[artikel "2:333c" 5, artikel "2:310" 5, artikel "2:310" 6]
def Grensvennootschap.toestandMag (p : Grensvennootschap) : Bool := match p.soort with
  | .buitenlandseKapitaalvennootschap _ => !p.insolventieprocedure
  | .buitenlandseCooperatie _ => true
  | .nederlands _ | .europeseCooperatie => !p.toestand.uitgekeerdNaOntbinding && !p.toestand.insolvent

/-- De rechtsvorm waarmee de regels van afdeling 2 en 3 rekenen. Een buitenlandse vennootschap telt daar als nv: een vennootschap met aandelen, zonder de bijzondere aandelen van de bv. Waar het verschil tussen een nv en een buitenlandse vennootschap telt, kijkt afdeling 3A naar de soort zelf. -/
@[artikel "2:333c" 1, artikel "2:333c" 2]
def Titel7Vennootschap.rekenvorm : Titel7Vennootschap → Rechtsvorm
  | .nederlands v => v
  | .europeseCooperatie => .cooperatie
  | .buitenlandseKapitaalvennootschap _ | .buitenlandseCooperatie _ => .naamlozeVennootschap

/-- De verkrijger is "een vennootschap naar het recht van een andere lidstaat" (art. 2:333h lid 1 en 2:333i lid 1). -/
@[artikel "2:333h" 1, artikel "2:333i" 1]
def Grensfusie.naarAndereLidstaat (f : Grensfusie) : Bool := f.verkrijgend.any (fusieNaarAndereLidstaat ·.1)

/-- Dezelfde fusie voor de regels van afdeling 2 en 3. -/
@[artikel "2:333b" 1]
def Grensfusie.alsFusie (f : Grensfusie) : Fusie :=
  { partijen := f.partijen.map fun p => { fusiePartij p.nummer p.soort.rekenvorm p.houders with toestand := p.toestand, bijzonderGerechtigden := p.bijzonderGerechtigden }
    verkrijger := match f.verkrijger with | .partij n => .partij n | .nieuw n s _ _ => .nieuw n s.rekenvorm
    richting := if f.naarAndereLidstaat then .naarAndereLidstaat else .naarNederland }

/-- Art. 2:333c lid 3: aandelen van een groepsmaatschappij kunnen, "mits de verkrijgende vennootschap en de groepsmaatschappij … vennootschappen met zetel in Nederland zijn". `t`: wie de aandelen toekent; `groep`: de soort van die groepsmaatschappij. -/
@[artikel "2:333c" 3]
def Grensfusie.groepMag (f : Grensfusie) (t : Fusietoekenning) (groep : Option Titel7Vennootschap) : Bool :=
  t.groep.isNone || (f.verkrijgend.any (·.1.nvOfBv) && groep.any fun g => g.nvOfBv && t.groep.any fun p => g == .nederlands p.vorm)

/-- Art. 2:333b en 2:333c: deze fusie over de grens mag. -/
@[artikel "2:333b" 1, artikel "2:333c" 1, artikel "2:333c" 2, artikel "2:333c" 3, artikel "2:333c" 4, artikel "2:333c" 5]
def Grensfusie.toegestaan (f : Grensfusie) (t : Fusietoekenning) (groep : Option Titel7Vennootschap) : Bool := art2_309_isFusie f.alsFusie && f.soortenPassen && f.partijen.all (·.toestandMag) && f.groepMag t groep

/-- Art. 2:333c lid 2, laatste zin: art. 2:324–2:333 gelden ook: bij een nv of bv door art. 2:324, en bij een Europese coöperatieve vennootschap door dit lid. -/
@[artikel "2:333c" 2, artikel "2:324"]
def Grensfusie.afdeling3Geldt (f : Grensfusie) : Bool := (f.partijen.map (·.soort) ++ f.verkrijgend.toList.map (·.1)).any fun s => s.nvOfBv || s == .europeseCooperatie

/-- Voor voorbeelden: een Nederlandse vennootschap. -/
def grensNederlands (nummer : Nat) (vorm : Rechtsvorm) (houders : List Nat) : Grensvennootschap :=
  { nummer, soort := .nederlands vorm, lidstaat := "Nederland", icbe := false, toestand := {}, insolventieprocedure := false, houders, bijzonderGerechtigden := [] }

/-- Voor voorbeelden: een Duitse GmbH. -/
def grensDuits (nummer : Nat) (houders : List Nat) : Grensvennootschap := { grensNederlands nummer .naamlozeVennootschap houders with soort := .buitenlandseKapitaalvennootschap true, lidstaat := "Duitsland" }

/-- **Een bv kan opgaan in een Duitse GmbH, en omgekeerd; in een Zwitserse niet.** Ook twee Duitse vennootschappen kunnen samen een bv oprichten, maar twee bv's geen GmbH. Een coöperatie of stichting kan de grens niet over, en in Nederland kan een bv nooit met een GmbH fuseren. -/
theorem art2_333c_lid1_wie : let nl := grensNederlands 2 .beslotenVennootschap [9]; let de := grensDuits 1 [8]; let mag (ps : List Grensvennootschap) (v : Grensverkrijger) := (Grensfusie.mk ps v).toegestaan .verkrijger none; let bv := Titel7Vennootschap.nederlands .beslotenVennootschap
    let gmbh := Titel7Vennootschap.buitenlandseKapitaalvennootschap true
    mag [de, nl] (.partij 1) = true ∧ mag [de, nl] (.partij 2) = true ∧ mag [{ de with soort := .buitenlandseKapitaalvennootschap false }, nl] (.partij 1) = false ∧ mag [de, grensDuits 3 []] (.nieuw 4 bv "Nederland" false) = true ∧
    mag [nl, grensNederlands 3 .beslotenVennootschap []] (.nieuw 4 gmbh "Duitsland" false) = false ∧ mag [de, grensDuits 3 []] (.partij 1) = false ∧ mag [nl, grensNederlands 3 .beslotenVennootschap []] (.partij 2) = false ∧ mag [de, grensNederlands 2 .cooperatie [9]] (.partij 1) = false ∧
    mag [de, grensNederlands 2 .stichting []] (.partij 1) = false ∧ mag [de, grensNederlands 2 .naamlozeVennootschap []] (.partij 1) = true ∧ mag [{ de with soort := .buitenlandseCooperatie true }, nl] (.partij 1) = false ∧ mag [de, nl] (.partij 7) = false := by decide

/-- **Een Europese coöperatie met zetel in Nederland fuseert met coöperaties uit andere lidstaten, niet met een GmbH.** Ligt haar zetel elders, dan is Nederland er niet bij. Ook voor haar gelden de regels over ruilverhouding en accountant. -/
theorem art2_333c_lid2_sce : let sce (l : String) : Grensvennootschap := { grensNederlands 2 .cooperatie [] with soort := .europeseCooperatie, lidstaat := l }; let co : Grensvennootschap := { grensDuits 1 [] with soort := .buitenlandseCooperatie true }; let f (ps : List Grensvennootschap) : Grensfusie := ⟨ps, .partij 2⟩
    (f [co, sce "Nederland"]).toegestaan .verkrijger none = true ∧ (f [co, sce "Duitsland"]).toegestaan .verkrijger none = false ∧ (f [grensDuits 1 [], sce "Nederland"]).toegestaan .verkrijger none = false ∧ (f [{ co with soort := .buitenlandseCooperatie false }, sce "Nederland"]).toegestaan .verkrijger none = false ∧
    (Grensfusie.mk [co, { co with nummer := 3 }] (.nieuw 4 .europeseCooperatie "Nederland" false)).toegestaan .verkrijger none = true ∧ (f [co, sce "Nederland"]).afdeling3Geldt = true ∧ art2_324_geldt (f [co, { sce "Nederland" with soort := .nederlands .cooperatie }]).alsFusie = true ∧
    (Grensfusie.mk [co, { co with nummer := 3 }] (.partij 3)).afdeling3Geldt = false := by decide

/-- **Een Nederlandse moeder kan de aandelen alleen geven als ook de verkrijger Nederlands is.** -/
theorem art2_333c_lid3_moeder : let nl := grensNederlands 2 .beslotenVennootschap [5]; let de := grensDuits 1 [8]; let m := fusieMoeder .beslotenVennootschap; let bv := some (Titel7Vennootschap.nederlands .beslotenVennootschap)
    (Grensfusie.mk [de, nl] (.partij 2)).toegestaan m bv = true ∧ (Grensfusie.mk [de, nl] (.partij 1)).toegestaan m bv = false ∧ (Grensfusie.mk [de, nl] (.partij 2)).toegestaan m (some (.buitenlandseKapitaalvennootschap true)) = false ∧ (Grensfusie.mk [de, nl] (.partij 2)).toegestaan m none = false := by decide

/-- **Een beleggingsfonds fuseert alleen met een beleggingsfonds**, ook als dat in de andere lidstaat geen kapitaalvennootschap is. -/
theorem art2_333c_lid4_icbe : let nl : Grensvennootschap := { grensNederlands 2 .naamlozeVennootschap [] with icbe := true }; let de := grensDuits 1 []; let mag (ps : List Grensvennootschap) := (Grensfusie.mk ps (.partij 1)).toegestaan .verkrijger none
    mag [{ de with icbe := true }, nl] = true ∧ mag [de, nl] = false ∧ mag [{ de with icbe := true, soort := .buitenlandseCooperatie true }, nl] = true ∧ mag [{ de with soort := .buitenlandseCooperatie true }, { nl with icbe := false }] = false ∧ mag [{ de with icbe := true }, { nl with icbe := false }] = true := by decide

/-- **Een failliete partij doet niet mee, in welk land dan ook.** Voor een buitenlandse coöperatie zegt de wet dat niet. -/
theorem art2_333c_lid5_insolventie : let nl := grensNederlands 2 .beslotenVennootschap [9]; let de := grensDuits 1 [8]; let mag (ps : List Grensvennootschap) (v : Grensverkrijger) := (Grensfusie.mk ps v).toegestaan .verkrijger none; let bv := Titel7Vennootschap.nederlands .beslotenVennootschap
    mag [{ de with insolventieprocedure := true }, nl] (.partij 2) = false ∧ mag [{ de with insolventieprocedure := true }, grensDuits 3 []] (.nieuw 4 bv "Nederland" false) = false ∧ mag [de, { nl with toestand := { insolventie := .faillissement } }] (.partij 1) = false ∧
    mag [de, { nl with toestand := { insolventie := .surseance } }] (.partij 1) = false ∧ mag [de, { nl with toestand := { ontbonden := true, uitkeringUitVereffening := true } }] (.partij 1) = false ∧ mag [de, { nl with toestand := { ontbonden := true } }] (.partij 1) = true ∧
    mag [{ de with soort := .buitenlandseCooperatie true, insolventieprocedure := true }, { nl with soort := .europeseCooperatie }] (.partij 2) = true := by decide

/-! ## Het voorstel (art. 2:333d) -/

/-- Wat een voorstel voor een fusie over de grens daarbij vermeldt. -/
@[artikel "2:333d"]
inductive Grensfusievermelding where
  /-- a: "de rechtsvorm, naam en statutaire zetel van de verkrijgende vennootschap". -/
  | rechtsvormVerkrijger | naamVerkrijger | zetelVerkrijger
  /-- b. -/
  | werkgelegenheid
  /-- c: de procedure van art. 2:333k. -/
  | medezeggenschap
  /-- d. -/
  | waardering
  /-- e: van welke dag de gebruikte cijfers van deze vennootschap zijn. -/
  | cijfersVan (vennootschap : Nat) (dag : Dag)
  /-- f: de schadeloosstelling voor een aandeel van deze soort en aanduiding. -/
  | schadeloosstelling (vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) (perAandeel : Nat)
  /-- g: "zoals garanties of pandrechten". -/
  | waarborgen
  /-- h: "het voorgestelde indicatieve tijdschema". -/
  | tijdschema
  deriving DecidableEq, Repr

/-- De schadeloosstelling die het voorstel voor deze aandelen noemt. Staan er twee verschillende bedragen, of geen, dan is er niets voorgesteld. -/
@[artikel "2:333d"]
def grensVoorgesteld (ms : List Grensfusievermelding) (vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Option Nat :=
  match (ms.filterMap fun | .schadeloosstelling v s a b => if v == vennootschap && s == soort && a == aanduiding then some b else none | _ => none).eraseDups with
  | [b] => some b
  | _ => none

/-- Art. 2:333d onder a–e, g en h: het voorstel vermeldt wat nodig is. Onder e: van elke vennootschap met bruikbare cijfers een dag die klopt (`Titel7Cijfers.peildagen`). Onderdeel f staat in `Grensfusietraject.schadeloosstellingVermeld`. -/
@[artikel "2:333d"]
def grensVermeldingenVolledig (ms : List Grensfusievermelding) (medezeggenschap waarborgenGeboden : Bool) (cijfers : List Titel7Cijfers) : Bool :=
  [Grensfusievermelding.rechtsvormVerkrijger, .naamVerkrijger, .zetelVerkrijger, .werkgelegenheid, .waardering, .tijdschema].all ms.contains && (!medezeggenschap || ms.contains .medezeggenschap) && (!waarborgenGeboden || ms.contains .waarborgen) &&
    cijfers.all fun c => c.peildagen.isEmpty || c.peildagen.any fun d => ms.contains (.cijfersVan c.partij d)

/-- Voor voorbeelden: wat er altijd in moet. -/
def grensVermeldingen : List Grensfusievermelding := [.rechtsvormVerkrijger, .naamVerkrijger, .zetelVerkrijger, .werkgelegenheid, .waardering, .tijdschema]

/-- **Zonder tijdschema, waardering of gevolgen voor het werk is het voorstel niet af.** Medezeggenschap en waarborgen alleen als die er zijn. De dag van de cijfers moet de echte zijn. -/
theorem art2_333d_vermeldingen : let ms := grensVermeldingen; let juni := Datum.nr ⟨2026, 6, 30⟩; let c : Titel7Cijfers := { partij := 2, boekjaren := [], stand := ⟨some juni, Datum.nr ⟨2026, 9, 1⟩, false⟩, jaarrekeningMoetTerInzage := true }
    grensVermeldingenVolledig ms false false [] = true ∧ ms.all (fun m => grensVermeldingenVolledig (ms.filter (· != m)) false false [] == false) = true ∧ grensVermeldingenVolledig ms true false [] = false ∧ grensVermeldingenVolledig (.medezeggenschap :: ms) true false [] = true ∧
    grensVermeldingenVolledig ms false true [] = false ∧ grensVermeldingenVolledig (.waarborgen :: ms) false true [] = true ∧ grensVermeldingenVolledig ms false false [c] = false ∧ grensVermeldingenVolledig (.cijfersVan 2 juni :: ms) false false [c] = true ∧
    grensVermeldingenVolledig (.cijfersVan 2 (juni + 1) :: ms) false false [c] = false ∧ grensVermeldingenVolledig (.cijfersVan 1 juni :: ms) false false [c] = false ∧
    grensVoorgesteld [.schadeloosstelling 2 .gewoon "" 100] 2 .gewoon "" = some 100 ∧ grensVoorgesteld [.schadeloosstelling 2 .gewoon "" 100, .schadeloosstelling 2 .gewoon "" 90] 2 .gewoon "" = none ∧ grensVoorgesteld [.schadeloosstelling 2 .gewoon "" 100] 2 .gewoon "B" = none := by decide +kernel

/-! ## De hele weg (art. 2:333e–2:333ia) -/

/-- Wat één Nederlandse vennootschap extra deed. -/
@[artikel "2:333e" 1, artikel "2:333f" 6, artikel "2:333i" 4]
structure Grensstappen where
  heeftOndernemingsraad : Bool
  kennisgeving : Grenskennisgeving
  opmerkingen : List Grensopmerking
  toelichting : Grenstoelichting
  toegang : Grenstoegang
  adviezen : List Grensadvies
  /-- Art. 2:333h lid 1: waar een verzoek om schadeloosstelling heen kan. -/
  elektronischAdres : Option String
  /-- Art. 2:333k lid 11. `none`: de algemene vergadering maakte geen voorbehoud. -/
  voorbehoud : Option Grensvoorbehoud
  /-- De aanvraag bij de notaris. Alleen nodig als de verkrijger in een andere lidstaat zit. -/
  aanvraag : Option Grensaanvraag

/-- De weg van een fusie over de grens. -/
@[artikel "2:333b" 1, artikel "2:333i" 3, artikel "2:333ia" 1]
structure Grensfusietraject where
  fusie : Grensfusie
  /-- Alles van afdeling 2 en 3. Wie er fuseert, wie een icbe is en wat de accountants deden, staat hier niet: dat vult `Grensfusietraject.binnen` in. Bij `verkrijgerVoldoet` staan de vennootschappen die besloten dat de verkrijger de schadeloosstelling betaalt, en bij `uittreders` alleen wie art. 2:330a gebruikt. -/
  basis : FusieVennootschapstraject
  /-- Art. 2:333c lid 3: de soort van een groepsmaatschappij die de aandelen toekent. -/
  groep : Option Titel7Vennootschap
  vermeldingen : List Grensfusievermelding
  /-- Art. 2:333d onder g: er zijn schuldeisers waarborgen geboden. -/
  waarborgenGeboden : Bool
  stappen : Nat → Grensstappen
  accountants : List Grensaccountant
  personeel : List Grenspersoneel
  /-- Art. 2:333g lid 1: de "geldelijke vergoedingen" voor aandeelhouders van buitenlandse vennootschappen. -/
  vergoedingenElders : Nat
  /-- Art. 2:333h lid 1, en de bepalingen van deskundigen volgens lid 4 en lid 6. -/
  uittreders : List Grensuittreder
  hoogtebepalingen : List (Grensdeskundigenbepaling Nat)
  ruilbepalingen : List (Grensdeskundigenbepaling (Nat × Nat))
  /-- Art. 2:333k. De dag van het voorstel en of de verkrijger Nederlands is, volgen uit het traject (`Grensfusietraject.overleg`). -/
  medezeggenschap : Grensmedezeggenschap
  /-- Art. 2:333i lid 3: de vennootschappen vermelden dat de procedure is begonnen; en art. 2:333k lid 10: de uitkomst staat in de statuten. -/
  procedureVermeld : Bool
  inStatuten : Bool
  /-- Art. 2:333i lid 1: de dag waarop de fusie volgens het recht van de verkrijger gaat werken. `none`: nog niet bekend. -/
  vanKrachtElders : Option Dag
  /-- Art. 2:333ia: de attesten, wat elke vennootschap de notaris gaf, en of bij een buitenlandse haar vergadering moest besluiten. -/
  attesten : List Grensattest
  instemming : Nat → List Grensinstemmingsstuk
  vergaderingElders : Nat → Bool

/-- Hetzelfde traject voor de regels van afdeling 2 en 3, met de partijen, de icbe's en de accountants van de fusie over de grens. -/
@[artikel "2:333b" 1]
def Grensfusietraject.binnen (t : Grensfusietraject) : FusieVennootschapstraject :=
  { t.basis with accountants := t.accountants.map (·.basis), basis := { t.basis.basis with fusie := t.fusie.alsFusie, icbe := fun n => t.fusie.partijen.any fun p => p.nummer == n && p.icbe } }

/-- De Nederlandse nv's en bv's die fuseren, met een groepsmaatschappij die de aandelen toekent (art. 2:333a lid 3). Op hen rusten de eisen van deze titel. -/
@[artikel "2:333b" 1, artikel "2:333e" 1]
def Grensfusietraject.nederlandse (t : Grensfusietraject) : List Fusiepartij :=
  (t.fusie.alsFusie.partijen.filter fun p => t.fusie.partijen.any fun q => q.nummer == p.nummer && q.soort.nvOfBv) ++ (t.fusie.alsFusie.groep t.basis.toekenning).toList

/-- Wie de aandelen heeft, met de houders uit de partijen. -/
@[artikel "2:333f" 3]
def Grensfusietraject.concern (t : Grensfusietraject) : Concern := t.fusie.alsFusie.concern t.basis.toekenning t.basis.concern

/-- Art. 2:333e lid 3 en 2:333ha lid 1: de dag waarop alle vennootschappen in de Staatscourant hadden aangekondigd. -/
@[artikel "2:333e" 3, artikel "2:333ha" 1]
def Grensfusietraject.aangekondigd (t : Grensfusietraject) : Option Dag := t.binnen.metGroep.aangekondigd

/-- Art. 2:333ga lid 2: elke verdwijnende vennootschap is een geval van art. 2:333 lid 1 of 2. Dan gelden art. 2:333d onder f, 2:333f en 2:333g niet. -/
@[artikel "2:333ga" 2]
def Grensfusietraject.vereenvoudigd (t : Grensfusietraject) : Bool := let f := t.fusie.alsFusie; f.verdwijnend.all (f.geval333 t.basis.toekenning t.basis.concern)

/-- Art. 2:333k: de medezeggenschap, met de dag van het voorstel en de zetel van de verkrijger uit het traject. -/
@[artikel "2:333k" 3, artikel "2:333k" 13]
def Grensfusietraject.overleg (t : Grensfusietraject) : Grensmedezeggenschap :=
  { t.medezeggenschap with neergelegdOp := (((t.basis.basis.rondes.getLastD []).filterMap fun r => r.neerlegging.registerdag .voorstel).min?).getD 0, structuur := if t.fusie.naarAndereLidstaat then none else t.medezeggenschap.structuur }

/-- Art. 2:333k: van elke fuserende vennootschap is opgegeven hoe het met haar medezeggenschap staat, en van een Nederlandse verkrijger of zij een structuurvennootschap is. -/
@[artikel "2:333k" 3]
def Grensfusietraject.overlegBekend (t : Grensfusietraject) : Bool :=
  t.medezeggenschap.werkgevers.map (·.vennootschap) == t.fusie.partijen.map (·.nummer) && (t.fusie.naarAndereLidstaat || t.medezeggenschap.structuur.isSome)

/-! ### Het besluit (art. 2:333ga en 2:333gb) -/

/-- Art. 2:331 en 2:333ga lid 1: of het bestuur zelf kan besluiten: ook bij een verdwijnende vennootschap als alles van één persoon is en er geen aandelen worden toegekend (art. 2:333 lid 2), "tenzij de statuten anders bepalen". -/
@[artikel "2:333ga" 1, artikel "2:331" 1, artikel "2:331" 4]
def Fusie.bestuursrolOverDeGrens (f : Fusie) (t : Fusietoekenning) (c : Concern) (p : Fusiepartij) : Titel7Bestuursrol := if f.verdwijnend.contains p && f.inEenHand t c then .volleDochter else f.bestuursrol p

/-- **Is alles van één persoon, dan hoeft er over de grens niemand te vergaderen; in Nederland moet de verdwijnende vennootschap dat wel.** Zodra er toch aandelen worden toegekend, of een ander aandelen heeft, valt dat weg. -/
theorem art2_333ga_lid1_zusters : let f (h : Nat) : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [9], fusiePartij 2 .beslotenVennootschap [h]], verkrijger := .partij 1, richting := .naarAndereLidstaat }; let p (h : Nat) := fusiePartij 2 .beslotenVennootschap [h]
    (f 9).bestuursrolOverDeGrens .geen ⟨[], []⟩ (p 9) = .volleDochter ∧ (f 9).bestuursrol (p 9) = .geen ∧ (f 9).bestuursrolOverDeGrens .verkrijger ⟨[], []⟩ (p 9) = .geen ∧ (f 8).bestuursrolOverDeGrens .geen ⟨[], []⟩ (p 8) = .geen ∧
    (f 1).bestuursrolOverDeGrens .verkrijger ⟨[], []⟩ (p 1) = .volleDochter ∧ (f 9).bestuursrolOverDeGrens .geen ⟨[], []⟩ (fusiePartij 1 .naamlozeVennootschap [9]) = .verkrijgend := by decide +kernel

/-- Hoe vennootschap `n` besloot: de groepsmaatschappij die de aandelen toekent, of een partij. `none`: de groepsmaatschappij nam geen besluit. -/
@[artikel "2:333gb" 1]
def Grensfusietraject.besluitVan (t : Grensfusietraject) (n : Nat) : Option (Titel7Besluit × Titel7Besluitweg) :=
  if (t.fusie.alsFusie.groep t.basis.toekenning).any (·.nummer == n) then t.basis.moeder.map fun m => (m.besluit, m.weg) else some (t.basis.basis.besluit n, t.basis.weg n)

/-- De dag waarop vennootschap `n` besloot. -/
@[artikel "2:333e" 1, artikel "2:333h" 1]
def Grensfusietraject.besluitOp (t : Grensfusietraject) (n : Nat) : Option Dag := (t.besluitVan n).map fun (b, w) => match w with
  | .vergadering _ => b.op
  | .bestuur d => d.op

/-- Art. 2:317, 2:330, 2:331, 2:333ga en 2:333gb: deze Nederlandse vennootschap besloot op dag `op` of eerder goed. Van de groepsmaatschappij geldt bovendien art. 2:333a lid 1 en 2. -/
@[artikel "2:333gb" 1, artikel "2:333gb" 2, artikel "2:333ga" 1, artikel "2:333a" 2]
def Grensfusietraject.besloten (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let f := t.fusie.alsFusie; let isGroep := (f.groep t.basis.toekenning).any (· == p); let icbe := if isGroep then t.basis.moeder.any (·.icbe) else t.binnen.basis.icbe p.nummer
  (!isGroep || t.basis.moeder.any fun m => f.viaGroepMag t.basis.toekenning t.basis.concern m.groepVan) && (t.besluitVan p.nummer).any fun (b, w) =>
    titel7VennootschapBesloot p.vorm b w (if isGroep then .verkrijgend else f.bestuursrolOverDeGrens t.basis.toekenning t.basis.concern p) (t.binnen.stand p.nummer) icbe op (fun b w => grensVergaderingBesloot b w t.aangekondigd icbe t.fusie.naarAndereLidstaat)

/-! ### Uittreden (art. 2:333h) -/

/-- Art. 2:333h lid 1: in deze verdwijnende Nederlandse vennootschap kunnen aandeelhouders schadeloosstelling vragen: de verkrijger zit in een andere lidstaat. -/
@[artikel "2:333h" 1]
def Grensfusietraject.uittredenKan (t : Grensfusietraject) (n : Nat) : Bool := t.fusie.naarAndereLidstaat && t.fusie.alsFusie.verdwijnend.any (·.nummer == n) && t.nederlandse.any (·.nummer == n)

/-- In de vergadering van vennootschap `n` is tegen het voorstel gestemd. -/
@[artikel "2:333h" 1]
def Grensfusietraject.tegenstemmen (t : Grensfusietraject) (n : Nat) : Bool := (t.besluitVan n).any fun (b, w) => match w with
  | .vergadering _ => decide (b.stemming.voor < b.stemming.uitgebracht)
  | .bestuur _ => false

/-- Vennootschap `n` is een nv, of een bv. -/
def Grensfusietraject.isVorm (t : Grensfusietraject) (n : Nat) (v : Rechtsvorm) : Bool := t.nederlandse.any fun p => p.nummer == n && p.vorm == v

/-- Art. 2:333h lid 1–3: de geldige verzoeken in vennootschap `n` die er op dag `op` zijn. Is bekend wie haar houders zijn, dan moet de uittreder er een zijn, of certificaten van een van hen hebben; aandelen die door art. 2:325 lid 4 vervallen, tellen niet. -/
@[artikel "2:333h" 1, artikel "2:333h" 3, artikel "2:325" 4]
def Grensfusietraject.verzoeken (t : Grensfusietraject) (n : Nat) (op : Dag) : List Grensuittreder :=
  let bekend := t.concern.belangen.filter (·.van == n)
  if !t.uittredenKan n then [] else t.uittreders.filter fun u => u.vennootschap == n && u.gevraagdOp.any (· ≤ op) && (t.besluitOp n).any (u.geldig (t.isVorm n .naamlozeVennootschap) (t.tegenstemmen n) ·) &&
    (bekend.isEmpty || bekend.any fun b => u.betreft b && !t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b)

/-- Art. 2:333h lid 2: hoeveel van deze aandelen vervallen als de fusie op dag `vanKracht` gaat werken. -/
@[artikel "2:333h" 2]
def Grensfusietraject.vervallenDoor333h (t : Grensfusietraject) (vanKracht : Dag) (b : Belang) : Nat := (((t.verzoeken b.van (vanKracht - 1)).filter (·.betreft b)).map (·.aantal)).sum

/-- Art. 2:333h lid 1, 4 en 5: wat vennootschap `n` op dag `op` aan schadeloosstelling verschuldigd is, met wat is betaald. Per verzoek het aantal aandelen maal het bedrag per aandeel; niemand krijgt geld voor meer aandelen dan er op die naam staan. `none`: het bedrag staat niet vast. -/
@[artikel "2:333h" 1, artikel "2:333h" 4, artikel "2:333h" 5]
def Grensfusietraject.vorderingen (t : Grensfusietraject) (n : Nat) (op : Dag) : List (Option Nat × Nat) :=
  let us := t.verzoeken n op; let bekend := t.concern.belangen.filter (·.van == n)
  us.map fun u =>
    let samen := ((us.filter fun v => v.opNaamVan == u.opNaamVan && v.soort == u.soort && v.aanduiding == u.aanduiding).map (·.aantal)).sum
    let genoeg := bekend.isEmpty || (titel7AantalVan (bekend.filter u.betreft)).any (samen ≤ ·)
    (if genoeg then (u.perAandeel (grensVoorgesteld t.vermeldingen n u.soort u.aanduiding) t.hoogtebepalingen (us.map (·.houder)) ((t.besluitOp n).getD op) [n, t.fusie.alsFusie.verkrijger.nummer]).map (u.aantal * ·) else none, u.betaald)

/-- Art. 2:333h lid 1 met 2:333i lid 5: niemand in vennootschap `n` kan op dag `op` nog schadeloosstelling vragen: zijn maand is voorbij, of er is niemand die het kan. -/
@[artikel "2:333h" 1, artikel "2:333i" 5]
def Grensfusietraject.uittredenVoorbij (t : Grensfusietraject) (n : Nat) (op : Dag) : Bool :=
  let bekend := t.concern.belangen.filter (·.van == n); let stemloos := t.isVorm n .beslotenVennootschap && (bekend.isEmpty || bekend.any (·.titel7Soort == .stemrechtloos))
  !t.uittredenKan n || (!t.tegenstemmen n && !stemloos) || (t.besluitOp n).any (grensUittreedmaandVoorbij · op)

/-- Art. 2:333i lid 5: de schadeloosstelling van vennootschap `n` houdt de verklaring op dag `op` niet tegen. -/
@[artikel "2:333i" 5]
def Grensfusietraject.schadeloosgesteld (t : Grensfusietraject) (n : Nat) (op : Dag) : Bool :=
  t.uittredenVoorbij n op && grensSchadeloosgesteld (t.vorderingen n op) (((t.fusie.alsFusie.fuserend t.basis.toekenning).map (·.nummer)).filter (· != n)) t.basis.verkrijgerVoldoet

/-- Art. 2:333d onder f: het voorstel noemt voor elk aandeel waarvoor schadeloosstelling kan worden gevraagd een bedrag. Is niet bekend wie de houders zijn, dan ten minste voor gewone aandelen. In de gevallen van art. 2:333ga lid 2 hoeft het niet. -/
@[artikel "2:333d", artikel "2:333ga" 2]
def Grensfusietraject.schadeloosstellingVermeld (t : Grensfusietraject) (n : Nat) : Bool :=
  let bekend := t.concern.belangen.filter fun b => b.van == n
  t.vereenvoudigd || !t.uittredenKan n || if bekend.isEmpty then (grensVoorgesteld t.vermeldingen n .gewoon "").isSome
    else bekend.all fun b => t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b || (grensVoorgesteld t.vermeldingen n b.titel7Soort b.aanduiding).isSome

/-- Art. 2:333h lid 6 en 7: wat deze houder met `aantal` aandelen in vennootschap `v` aan bijbetaling krijgt. Wie geld vroeg in plaats van aandelen, krijgt dit niet. Dat staat los van de verklaring en de akte. -/
@[artikel "2:333h" 6, artikel "2:333h" 7]
def Grensfusietraject.bijbetaling (t : Grensfusietraject) (v houder : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) (aantal waardeNieuwAandeel : Nat) (op : Dag) : Option Nat :=
  let bekend := (t.concern.belangen.filter (·.van == v)).map (·.houder); let houders := if bekend.isEmpty then houder :: t.ruilbepalingen.map (·.verzoeker) else bekend
  ((t.basis.aandelen.groepen.find? fun g => g.vennootschap == v && g.soort == soort && g.aanduiding == aanduiding).bind (·.verhouding)).bind fun voorstel => (t.besluitOp v).map fun besluit =>
    grensBijbetaling aantal waardeNieuwAandeel voorstel (grensRuilverhouding voorstel t.ruilbepalingen houders ((t.verzoeken v op).map (·.houder)) besluit ((t.fusie.alsFusie.partijen.map (·.nummer)) ++ [t.fusie.alsFusie.verkrijger.nummer]) houder v soort aanduiding)

/-! ### Toelichting en accountant (art. 2:333f en 2:333g) -/

/-- De houders van partij `n`. -/
def Grensfusietraject.houdersVan (t : Grensfusietraject) (n : Nat) : List Nat := (t.fusie.alsFusie.fuserend t.basis.toekenning).flatMap fun p => if p.nummer == n then p.houders else []

/-- Art. 2:333f lid 3 en 5 met 2:333ga lid 2 en 2:313 lid 3: welke delen van de toelichting het bestuur van vennootschap `n` moet geven: (voor de aandeelhouders, voor de werknemers). Alleen als art. 2:333f geldt. -/
@[artikel "2:333f" 3, artikel "2:333f" 5, artikel "2:333ga" 2, artikel "2:313" 3]
def Grensfusietraject.delen (t : Grensfusietraject) (p : Fusiepartij) : Bool × Bool :=
  let nodig := !t.vereenvoudigd && art2_313_toelichtingNodig t.fusie.alsFusie p t.basis.toekenning t.basis.concern []
  (nodig && grensAandeelhoudersdeelNodig t.concern p.nummer (t.houdersVan p.nummer) t.basis.basis.zonderToelichting, nodig && grensWerknemersdeelNodig t.concern p.nummer t.personeel)

/-- Art. 2:333f lid 8, of in de gevallen van art. 2:333ga lid 2 art. 2:313: het bestuur van deze vennootschap moet een toelichting geven. -/
@[artikel "2:333f" 8, artikel "2:333ga" 2]
def Grensfusietraject.toelichtingNodig (t : Grensfusietraject) (p : Fusiepartij) : Bool := if t.vereenvoudigd then t.binnen.toelichtingNodig p.nummer else (t.delen p).1 || (t.delen p).2

/-- Art. 2:313, 2:327 en 2:333f: de toelichting van deze vennootschap is in orde. -/
@[artikel "2:333f" 1, artikel "2:333f" 2, artikel "2:333f" 4, artikel "2:327"]
def Grensfusietraject.toelichtingInOrde (t : Grensfusietraject) (p : Fusiepartij) : Bool :=
  let x := t.basis.basis.toelichting p.nummer; let f := t.fusie.alsFusie
  if t.vereenvoudigd then f.toelichtingMetRuil t.basis.toekenning t.basis.concern p x t.basis.basis.zonderToelichting
  else (t.stappen p.nummer).toelichting.inOrde (t.delen p).1 (t.delen p).2 (t.uittredenKan p.nummer) (!(t.concern.dochters p.nummer).isEmpty) (titel7ToelichtingVolledig x.schriftelijk x.onderdelen)
    (!f.afdeling3 t.basis.toekenning t.basis.concern .toelichting327 || titel7RuilmededelingenVolledig x.methoden x.bijzondereMoeilijkheden x.overRuil)

/-- Art. 2:333g lid 1: wat de eigen vermogens van de verdwijnende vennootschappen ten minste moeten zijn: het gestorte op de nieuwe aandelen, de betalingen, de schadeloosstelling van art. 2:330a (art. 2:328 lid 1) en van art. 2:333h, en de geldelijke vergoedingen uit andere lidstaten. -/
@[artikel "2:333g" 1, artikel "2:328" 1]
def art2_333g_lid1_bedrag (nominaalGestort betalingen door330a door333h elders : Nat) : Nat := nominaalGestort + betalingen + door330a + door333h + elders

/-- Art. 2:333g lid 1: de verklaring over de dekking is "alleen vereist indien de verkrijgende vennootschap een naamloze vennootschap is met haar statutaire zetel in Nederland". -/
@[artikel "2:333g" 1]
def Grensfusietraject.dekkingNodig (t : Grensfusietraject) : Bool := !t.vereenvoudigd && !t.fusie.naarAndereLidstaat && t.fusie.alsFusie.dekkingsverklaringNodig t.basis.toekenning

/-- Art. 2:333g lid 1: er is genoeg eigen vermogen. De schadeloosstelling van art. 2:333h is hier altijd nul: die is er alleen bij een verkrijger in een andere lidstaat, en dan is deze verklaring niet nodig. -/
@[artikel "2:333g" 1, artikel "2:328" 1]
def Grensfusietraject.gedekt (t : Grensfusietraject) : Bool :=
  let f := t.fusie.alsFusie; let k := t.basis.toekenning; let c := t.basis.concern; let a := t.basis.aandelen
  (f.toegekend k c a fun _ => 0).any fun nominaal => (titel7SchadeloosstellingHoogstens (f.uittreedgroepen k c a.groepen)).any fun door330a =>
    titel7VermogensGenoeg t.basis.vermogens (f.verdwijnend.map (·.nummer)) ((t.basis.basis.rondes.getLastD []).map (·.cijfers)) 0 0 (art2_333g_lid1_bedrag (nominaal - a.nogTeStorten) a.betalingen door330a 0 t.vergoedingenElders)

/-- Art. 2:333g lid 2–4 met 2:328 lid 6 en 2:333ga lid 2: wat de accountant van deze vennootschap moet onderzoeken. -/
@[artikel "2:333g" 4, artikel "2:328" 6, artikel "2:333ga" 2]
def Grensfusietraject.onderzoek (t : Grensfusietraject) (p : Fusiepartij) : Grensonderzoek :=
  grensOnderzoekNodig (t.vereenvoudigd || grensEnigeAandeelhouder t.concern p.nummer) (t.fusie.alsFusie.zonderRuilonderzoek t.basis.toekenning t.basis.zonderAccountant) (t.delen p).1 (t.uittredenKan p.nummer)

/-- Art. 2:328 lid 5: de stukken van de accountants van de Nederlandse vennootschappen die op dag `op` bij vennootschap `p` moeten liggen, liggen er. Na een wijziging van het voorstel moet een verklaring opnieuw, een verslag niet. -/
@[artikel "2:333g" 1, artikel "2:333g" 3, artikel "2:328" 5]
def Grensfusietraject.accountantsstukkenLiggen (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let nodig (gewijzigd : Bool) := t.nederlandse.flatMap fun q => titel7Accountantsstukken [(q.nummer, (t.onderzoek q).ruilverslag)] (!(t.onderzoek q).ruil) t.dekkingNodig gewijzigd; let rondes := t.basis.basis.rondes
  let ligt (s : Titel7Accountantsstuk) (ps : List Titel7Ronde) := (titel7RondeVan ps p.nummer).any (s.ligt · p.vorm op .staatscourant)
  (nodig false).all (rondes.any <| ligt ·) && (nodig true).all (rondes.getLast?.any <| ligt ·)

/-- Art. 2:328 en 2:333g: een accountant deed voor deze vennootschap wat nodig is. -/
@[artikel "2:333g" 1, artikel "2:333g" 2, artikel "2:333g" 3, artikel "2:328" 3]
def Grensfusietraject.accountantInOrde (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let o := t.onderzoek p
  ((!o.ruil && !t.dekkingNodig) || t.accountants.any fun a => a.basis.partij == p.nummer && t.aangekondigd.any (a.deed o) && (!t.dekkingNodig || (a.basis.aangewezen && a.basis.verklaartDekking && t.gedekt))) &&
    titel7ZelfdeAccountantMag (t.nederlandse.map fun q => (q.nummer, q.vorm)) (t.accountants.map (·.basis)) t.basis.gedeeldeAccountant && t.accountantsstukkenLiggen p op

/-! ### De voorbereiding, de verklaring en de akte -/

/-- Art. 2:312–2:314, 2:326–2:328 en 2:333d–2:333g: deze Nederlandse vennootschap bereidde de fusie goed voor: het voorstel, de kennisgeving en de opmerkingen, de toelichting, zes weken toegang, de adviezen, de stukken en de accountant. -/
@[artikel "2:333d", artikel "2:333e" 1, artikel "2:333e" 2, artikel "2:333f" 1, artikel "2:333f" 6, artikel "2:333f" 7, artikel "2:333g" 2]
def Grensfusietraject.voorbereid (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let s := t.stappen p.nummer; let rondes := t.basis.basis.rondes; let laatste := rondes.getLastD []
  let toelichtingen := t.binnen.metGroep.toelichtingen fun n => t.nederlandse.any fun q => q.nummer == n && t.toelichtingNodig q
  t.binnen.voorstelInOrde op && grensVermeldingenVolledig t.vermeldingen t.overleg.procedureNodig t.waarborgenGeboden (laatste.map (·.cijfers)) && t.schadeloosstellingVermeld p.nummer &&
    titel7StukkenLiggen [(p.nummer, p.vorm)] laatste toelichtingen op && t.toelichtingInOrde p && t.accountantInOrde p op && grensAdresInOrde (t.uittredenKan p.nummer) s.elektronischAdres &&
    grensAdviezenGehecht (if t.vereenvoudigd then [] else s.adviezen) t.concern p.nummer && (t.besluitOp p.nummer).any fun besluit =>
      s.kennisgeving.volledig s.heeftOndernemingsraad && (titel7RondeVan laatste p.nummer).any (fun r => grensKennisgevingLigt r.neerlegging p.nummer besluit) && grensOpmerkingenNeergelegd s.opmerkingen s.heeftOndernemingsraad besluit &&
        (t.vereenvoudigd || s.toegang.inOrde (t.toelichtingNodig p) s.heeftOndernemingsraad besluit)

/-- Art. 2:333i lid 1: de dag waarop de fusie gaat werken: bij een verkrijger in een andere lidstaat zegt haar recht dat, en anders is het de dag na de akte (art. 2:318 lid 1). -/
@[artikel "2:333i" 1, artikel "2:318" 1]
def grensVanKracht (naarAndereLidstaat : Bool) (volgensAndereLidstaat akteOp : Option Dag) : Option Dag := if naarAndereLidstaat then volgensAndereLidstaat else akteOp.map titel7VanKracht

/-- Art. 2:333i lid 1 en 2: dit lid van art. 2:318 geldt. Bij een verkrijger in een andere lidstaat gelden lid 1 en 2 niet: geen zes maanden voor een akte, en geen verklaring aan de voet daarvan. -/
@[artikel "2:333i" 1, artikel "2:333i" 2]
def art2_333i_geldt318 (naarAndereLidstaat : Bool) (lid : Nat) : Bool := !(naarAndereLidstaat && (lid == 1 || lid == 2))

/-- **De Duitse wet bepaalt wanneer een fusie naar Duitsland werkt, niet een Nederlandse akte.** In Nederland werkt zij de dag na de akte. -/
theorem art2_333i_lid1_2_vanKracht : grensVanKracht true (some 90) (some 50) = some 90 ∧ grensVanKracht true none (some 50) = none ∧ grensVanKracht false (some 90) (some 50) = some 51 ∧ art2_333i_geldt318 true 1 = false ∧ art2_333i_geldt318 true 2 = false ∧
    art2_333i_geldt318 true 3 = true ∧ art2_333i_geldt318 false 1 = true ∧ art2_333i_geldt318 false 2 = true := by decide

/-- Art. 2:325 en 2:311 lid 2: de ruilverhouding is in orde, als de fusie op dag `vanKracht` gaat werken. Aandelen waarvoor schadeloosstelling is gevraagd, vervallen (art. 2:330a lid 3 en 2:333h lid 2). -/
@[artikel "2:333h" 2, artikel "2:325" 1, artikel "2:325" 2, artikel "2:311" 2]
def Grensfusietraject.ruilInOrde (t : Grensfusietraject) (vanKracht : Dag) : Bool :=
  let f := t.fusie.alsFusie; let k := t.basis.toekenning; let c := t.basis.concern; let vervallen (b : Belang) := f.vervallenDoor330a k c t.basis.uittreders vanKracht b + t.vervallenDoor333h vanKracht b
  !f.afdeling3 k c .ruilverhouding325 || (f.ruilMag k c t.basis.aandelen vervallen t.basis.genoteerd vanKracht && f.toekenningMag k c t.basis.aandelen vervallen)

/-- Art. 2:333i lid 4: welke stukken er bij de aanvraag van deze vennootschap horen. -/
@[artikel "2:333i" 4]
def Grensfusietraject.beschikbaar (t : Grensfusietraject) (p : Fusiepartij) : Grensbeschikbaar :=
  let s := t.stappen p.nummer; let o := t.onderzoek p
  { toelichting := t.toelichtingNodig p || (t.basis.basis.toelichting p.nummer).schriftelijk, advies := s.adviezen.any fun a => a.schriftelijk && a.van.telt t.concern p.nummer, accountantsverklaring := o.ruil || t.dekkingNodig, accountantsverslag := o.ruilverslag
    opmerkingen := (t.besluitOp p.nummer).any fun d => s.opmerkingen.any (·.telt s.heeftOndernemingsraad d), vergaderingBesloot := (t.besluitVan p.nummer).any fun (_, w) => match w with | .vergadering _ => true | .bestuur _ => false }

/-- Art. 2:333i lid 3 en 5–9 met 2:333ha lid 3: de notaris mag op dag `op` voor deze verdwijnende Nederlandse vennootschap verklaren dat alles in orde is. De verkrijger zit in een andere lidstaat. -/
@[artikel "2:333i" 3, artikel "2:333i" 5, artikel "2:333i" 6, artikel "2:333i" 7, artikel "2:333i" 9, artikel "2:333ha" 3, artikel "2:333c" 5]
def Grensfusietraject.verklaringMag (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  t.fusie.toegestaan t.basis.toekenning t.groep && t.fusie.naarAndereLidstaat && t.nederlandse.contains p && t.voorbereid p op && t.besloten p op && t.ruilInOrde (t.vanKrachtElders.getD (op + 1)) && t.schadeloosgesteld p.nummer op &&
    grensVerzetVoorbij t.aangekondigd t.basis.basis.verzetten op && t.overlegBekend && grensMedezeggenschapVermeld t.overleg.procedureNodig t.procedureVermeld && (t.stappen p.nummer).aanvraag.any fun a => a.mag (grensAanvraagstukken (t.beschikbaar p)) op

/-- Art. 2:333i lid 5: wat er aan verzoeken is, voor de vermeldingen in de verklaring. -/
@[artikel "2:333i" 5]
def Grensfusietraject.verzoekenstand (t : Grensfusietraject) (n : Nat) (op : Dag) : Grensverzoekenstand :=
  let us := t.verzoeken n op
  { verkrijgerVoldoet := titel7VerkrijgerVoldoet (((t.fusie.alsFusie.fuserend t.basis.toekenning).map (·.nummer)).filter (· != n)) t.basis.verkrijgerVoldoet, uittreedverzoek := !us.isEmpty
    deskundigenverzoek := t.hoogtebepalingen.any fun x => x.vennootschap == n && us.any (·.houder == x.verzoeker), ruilverzoek := t.ruilbepalingen.any (·.vennootschap == n) }

/-- Art. 2:333i lid 3 en 5: de notaris gaf voor deze vennootschap op dag `op` een goede verklaring af. -/
@[artikel "2:333i" 3, artikel "2:333i" 5]
def Grensfusietraject.verklaringGoed (t : Grensfusietraject) (p : Fusiepartij) (v : Grensverklaring) (op : Dag) : Bool := t.verklaringMag p op && v.volledig (t.verzoekenstand p.nummer op) t.aangekondigd

/-- Art. 2:333ia en 2:318 met 2:333ha lid 1: de akte mag op dag `op` worden verleden. De verkrijger is Nederlands. Elke Nederlandse vennootschap deed en besloot alles goed, van elke buitenlandse is er een attest, tijdig verzet (drie maanden) is voorbij, en de medezeggenschap is zo nodig geregeld. -/
@[artikel "2:333ia" 1, artikel "2:333ia" 2, artikel "2:333ha" 1, artikel "2:318" 1, artikel "2:333k" 11]
def Grensfusietraject.akteMag (t : Grensfusietraject) (op : Dag) : Bool :=
  t.fusie.toegestaan t.basis.toekenning t.groep && !t.fusie.naarAndereLidstaat && t.binnen.voorstelInOrde op && t.nederlandse.all (fun p => t.voorbereid p op && t.besloten p op && grensVoorbehoudVervuld (t.stappen p.nummer).voorbehoud op) &&
    t.fusie.partijen.all (fun p => p.soort.nvOfBv || grensAttestBewijst t.attesten p.nummer) && t.ruilInOrde (titel7VanKracht op) && t.binnen.schadeloosgesteld op && titel7AkteMag t.aangekondigd t.basis.basis.verzetten op grensVerzetmaanden &&
    t.overlegBekend && t.overleg.vastgesteld t.inStatuten op && (t.fusie.alsFusie.fuserend t.basis.toekenning).all fun p =>
      grensInstemmingGedeeld (if t.nederlandse.contains p then (t.beschikbaar p).vergaderingBesloot else t.vergaderingElders p.nummer) (t.instemming p.nummer)

/-- Art. 2:333ia lid 1: de verklaring aan de voet van de akte is goed: de akte mocht, en er staat in wat erin moet. -/
@[artikel "2:333ia" 1]
def Grensfusietraject.akteverklaringGoed (t : Grensfusietraject) (v : Grensontvangstverklaring) (op : Dag) : Bool := t.akteMag op && v.volledig (!t.fusie.alsFusie.verkrijger.bestaat) t.overleg.procedureNodig

/-- Art. 2:333ia lid 3 met 2:318 lid 3: de verkrijger liet de fusie goed inschrijven, en gaf "binnen acht dagen na het verlijden van de akte" van elke verdwijnende vennootschap haar register en inschrijvingsnummer op. -/
@[artikel "2:333ia" 3, artikel "2:318" 3]
def Grensfusie.opgaveGedaan (f : Grensfusie) (akteOp : Dag) (i : Titel7Inschrijving) (registers : List (Nat × String × String)) (opgaveOp : Option Dag) : Bool :=
  f.alsFusie.ingeschreven akteOp i && binnenTermijn akteOp (.dagen 8) opgaveOp && f.alsFusie.verdwijnend.all fun p => (registers.lookup p.nummer).any fun (register, nummer) => register != "" && nummer != ""

/-- Art. 2:333i lid 10: de verklaring is neergelegd en gedeeld met het register van de lidstaat van de verkrijger. -/
@[artikel "2:333i" 10]
def Grensfusie.verklaringGedeeld (f : Grensfusie) (neergelegdOp : Option Dag) (gedeeldMet : List String) : Bool := grensVerklaringGedeeld neergelegdOp (f.verkrijgend.toList.map (·.2.1)) gedeeldMet

/-- Art. 2:333j lid 2 en 3: de regel in het register noemt de oorzaak, de dag, en alle verdwijnende en verkrijgende vennootschappen. -/
@[artikel "2:333j" 2, artikel "2:333j" 3]
def Grensfusie.registerregelGoed (f : Grensfusie) (r : Grensregisterregel) (gebeurdOp : Dag) : Bool := r.volledig gebeurdOp (f.alsFusie.verkrijger.nummer :: f.alsFusie.verdwijnend.map (·.nummer))

/-- Art. 2:333l: de rechter kan deze fusie vernietigen. Een fusie waar titel 7 deze afdeling op toepast, gaat altijd over de grens. -/
@[artikel "2:333l"]
def Fusie.vernietigbaar (f : Fusie) (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : Bool := grensVernietigbaar (f.richting != .binnenNederland) v t

/-- **Geen enkele fusie over de grens is te vernietigen, welke kant zij ook op gaat.** Voor een fusie in Nederland blijft art. 2:323 gewoon gelden. -/
theorem art2_333l_fusie (f : Grensfusie) (g : Fusie) (hg : g.richting = .binnenNederland) (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : f.alsFusie.vernietigbaar v t = false ∧ g.vernietigbaar v t = v.toewijsbaar t := by
  refine ⟨?_, by simp [Fusie.vernietigbaar, grensVernietigbaar, hg]⟩
  have h : (f.alsFusie.richting != .binnenNederland) = true := by
    simp only [Grensfusie.alsFusie]
    split <;> rfl
  simp [Fusie.vernietigbaar, grensVernietigbaar, h]

/-! ## Een bv gaat op in een Duitse GmbH -/

/-- Voor voorbeelden: een ronde waarin een vennootschap op 1 september 2026 alles neerlegt en in de Staatscourant aankondigt. -/
def grensRonde (n : Nat) : Titel7Ronde :=
  let r := (fusieAccountantsronde [1, 2] (titel7Voorbeeldronde n (Datum.nr ⟨2026, 9, 1⟩))).metStukken [.kennisgeving n] [.kennisgeving n]
  { r with aankondiging := some { titel7Goedeaankondiging (Datum.nr ⟨2026, 9, 1⟩) with blad := .staatscourant } }

/-- Voor voorbeelden: wat een vennootschap zonder ondernemingsraad deed. De notaris ontving haar stukken op 16 november. -/
def grensStappen : Grensstappen :=
  let een := Datum.nr ⟨2026, 9, 1⟩; let kring := [(Grenskring.aandeelhouders, een), (.werknemers, een)]
  { heeftOndernemingsraad := false, kennisgeving := ⟨[.aandeelhouders, .schuldeisers, .werknemers], true, true⟩, opmerkingen := [], toelichting := grensToelichting, toegang := ⟨kring, kring, een⟩, adviezen := [], elektronischAdres := some "fusie@voorbeeld.nl"
    voorbehoud := none, aanvraag := some (grensAanvraag (Datum.nr ⟨2026, 11, 16⟩)) }

/-- Voor voorbeelden: bv 2 besluit op 13 oktober 2026, met 80 stemmen voor en 20 tegen. -/
def grensBesluit : Titel7Besluit := { fusieBvBesluit with op := Datum.nr ⟨2026, 10, 13⟩, stemming := { voor := 80, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }, alleStemmen := 100 }

/-- Bv 2 gaat op in de Duitse GmbH 1. Persoon 9 heeft 20 aandelen in de bv en stemde tegen, persoon 10 heeft er 80. Voor een aandeel krijgt men één nieuw aandeel van nominaal 100, of 150 in geld. -/
def grensfusieVoorbeeld : Grensfusietraject :=
  let fusie : Grensfusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [9, 10]], .partij 1⟩
  { fusie
    basis := { fusieVennootschapsvoorbeeld with
      basis := { fusieVoorbeeldtraject with
        concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨2, 100, 0, 0, 100⟩], [fusieAandelen 9 .gewoon 20, fusieAandelen 10 .gewoon 80]⟩, toelichting := fun _ => fusieToelichting, rondes := [[grensRonde 1, grensRonde 2]], besluit := fun _ => grensBesluit }
      aandelen := { fusieAandelenKaal with nominaalToegekend := some 10000, groepen := [{ vennootschap := 2, soort := .gewoon, ruil := some (1, 1), nominaalNieuw := some 100 }] } }
    groep := none, vermeldingen := .schadeloosstelling 2 .gewoon "" 150 :: grensVermeldingen, waarborgenGeboden := false, stappen := fun _ => grensStappen, accountants := [grensAccountant 1 71, grensAccountant 2 72], personeel := [⟨2, 50, 1⟩], vergoedingenElders := 0
    uittreders := [], hoogtebepalingen := [], ruilbepalingen := [], medezeggenschap := { grensMedezeggenschap with werkgevers := [⟨1, [], none, ⟨0, 3⟩, 200, 0⟩, ⟨2, [], some 500, ⟨0, 3⟩, 50, 0⟩] }, procedureVermeld := false, inStatuten := false
    vanKrachtElders := none, attesten := [], instemming := fun _ => [.besluitVergadering], vergaderingElders := fun _ => true }

/-- Bv 2 in het voorbeeld. -/
def grensBv : Fusiepartij := fusiePartij 2 .beslotenVennootschap [9, 10]

/-- **Zo komt een bv de grens over.** Aankondigen op 1 september, besluiten op 13 oktober, de maand voor uittreders afwachten tot en met 13 november, en op 16 november kan de notaris verklaren, al loopt de verzettermijn nog tot 1 december. Een akte komt er in Nederland niet. -/
theorem art2_333i_heleWeg : let t := grensfusieVoorbeeld; let nov := Datum.nr ⟨2026, 11, 16⟩; let met (d : Dag) := { t with stappen := fun _ => { grensStappen with aanvraag := some (grensAanvraag d) } }; let vr := Datum.nr ⟨2026, 11, 13⟩
    t.verklaringMag grensBv nov = true ∧ (met (nov - 20)).verklaringMag grensBv vr = false ∧ (met (nov - 20)).verklaringMag grensBv (vr + 1) = true ∧ t.akteMag nov = false ∧ t.verklaringMag (fusiePartij 1 .naamlozeVennootschap [8]) nov = false ∧
    t.verklaringGoed grensBv ⟨true, true, false, false, some (Datum.nr ⟨2026, 12, 1⟩), false⟩ nov = true ∧ t.verklaringGoed grensBv ⟨true, true, false, false, some (Datum.nr ⟨2026, 10, 1⟩), false⟩ nov = false := by decide +kernel

/-- **Duitsland krijgt de verklaring, en beide registers noemen beide vennootschappen.** -/
theorem art2_333i_333j_registers : let f := grensfusieVoorbeeld.fusie; let g (ns : List Nat) : Grensregisterregel := ⟨true, some 9, ns.flatMap fun n => [(n, .inschrijvingsnummer), (n, .naam), (n, .rechtsvorm)]⟩
    f.verklaringGedeeld (some 5) ["Duitsland"] = true ∧ f.verklaringGedeeld (some 5) ["België"] = false ∧ f.registerregelGoed (g [1, 2]) 9 = true ∧ f.registerregelGoed (g [1]) 9 = false ∧ f.registerregelGoed (g [2]) 9 = false := by decide

/-- Het voorbeeld, met andere gegevens uit afdeling 2 (rondes, besluit, verzet). -/
def grensfusieMet (wijzig : Fusietraject → Fusietraject) : Grensfusietraject := { grensfusieVoorbeeld with basis := { grensfusieVoorbeeld.basis with basis := wijzig grensfusieVoorbeeld.basis.basis } }

/-- **Elke stap telt.** Ontbreekt de brief aan de schuldeisers, het elektronische adres, de toelichting zes weken vooraf, het deel voor de werknemers, een gehecht advies, een neergelegde opmerking of de aanvraag, dan verklaart de notaris niets. -/
theorem art2_333e_333f_stappen : let nov := Datum.nr ⟨2026, 11, 16⟩; let g := grensStappen; let mag (s : Grensstappen) := { grensfusieVoorbeeld with stappen := fun _ => s }.verklaringMag grensBv nov
    mag g = true ∧ mag { g with kennisgeving := ⟨[.aandeelhouders, .werknemers], true, true⟩ } = false ∧ mag { g with elektronischAdres := none } = false ∧ mag { g with toegang := { g.toegang with toelichting := [] } } = false ∧ mag { g with toelichting := { g.toelichting with voorWerknemers := [] } } = false ∧
    mag { g with adviezen := [⟨.werknemersvereniging [2], true, false⟩] } = false ∧ mag { g with opmerkingen := [⟨.werknemers, Datum.nr ⟨2026, 10, 6⟩, none⟩] } = false ∧ mag { g with opmerkingen := [⟨.werknemers, Datum.nr ⟨2026, 10, 7⟩, none⟩] } = true ∧ mag { g with aanvraag := none } = false ∧ mag { g with heeftOndernemingsraad := true } = false := by decide +kernel

/-- **De Duitse partij wordt niet vergeten, en een landelijk dagblad is niet genoeg.** Zonder haar aankondiging in de Staatscourant begint er geen termijn. Ook zonder kennisgeving bij het register blijft het steken. Bij een fusie in Nederland is het dagblad juist nodig. -/
theorem art2_333e_lid3_staatscourant : let nov := Datum.nr ⟨2026, 11, 16⟩; let krant (r : Titel7Ronde) : Titel7Ronde := { r with aankondiging := some (titel7Goedeaankondiging (Datum.nr ⟨2026, 9, 1⟩)) }; let met (rs : List Titel7Ronde) := grensfusieMet fun b => { b with rondes := [rs] }
    (met [grensRonde 1, grensRonde 2]).aangekondigd = some (Datum.nr ⟨2026, 9, 1⟩) ∧ (met [grensRonde 2]).aangekondigd = none ∧ (met [krant (grensRonde 1), grensRonde 2]).aangekondigd = none ∧ (met [grensRonde 1, krant (grensRonde 2)]).verklaringMag grensBv nov = false ∧
    { fusieVoorbeeldtraject with rondes := [[grensRonde 1, grensRonde 2]] }.aangekondigd = none ∧ { fusieVoorbeeldtraject with rondes := [[krant (grensRonde 1), krant (grensRonde 2)]] }.aangekondigd = some (Datum.nr ⟨2026, 9, 1⟩) ∧
    (met [grensRonde 1, (fusieAccountantsronde [1, 2] (titel7Voorbeeldronde 2 (Datum.nr ⟨2026, 9, 1⟩)))]).verklaringMag grensBv nov = false := by decide +kernel

/-- **67 van de 100 stemmen, niet 66.** In Nederland is een gewone meerderheid hier genoeg, want de hele vergadering was er. -/
theorem art2_333gb_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let met (voor : Nat) := grensfusieMet fun b => { b with besluit := fun _ => { grensBesluit with stemming := { grensBesluit.stemming with voor } } }; let t := grensfusieVoorbeeld
    (met 67).verklaringMag grensBv nov = true ∧ (met 66).verklaringMag grensBv nov = false ∧
    titel7VennootschapBesloot .beslotenVennootschap { grensBesluit with stemming := { grensBesluit.stemming with voor := 66 } } (.vergadering fusieVergaderweg) .geen (t.binnen.stand 2) false nov = true := by decide +kernel

/-- **Verzet van november houdt de notaris tegen**, ook al is het in Nederland dan al te laat. Ingetrokken verzet niet meer. -/
theorem art2_333ha_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let met (v : List Titel7Verzet) := (grensfusieMet fun b => { b with verzetten := v }).verklaringMag grensBv nov
    met [] = true ∧ met [{ ingediend := nov - 2 }] = false ∧ met [{ ingediend := nov - 2, stand := .ingetrokken nov }] = true ∧ titel7AkteMag grensfusieVoorbeeld.aangekondigd [{ ingediend := nov - 2 }] nov = true := by decide +kernel

/-- **Zonder oordeel van de accountant of bedrag in het voorstel komt er geen verklaring.** De accountant van de Duitse partij valt onder het Duitse recht. Is er een procedure over medezeggenschap, dan staat die in het voorstel en vermelden de vennootschappen dat zij is begonnen. -/
theorem art2_333g_333k_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieVoorbeeld; let mag (t : Grensfusietraject) := t.verklaringMag grensBv nov; let ongelijk := { t.medezeggenschap with recht := ⟨⟨0, 3⟩, false⟩ }
    mag { t with accountants := [] } = false ∧ mag { t with accountants := [grensAccountant 2 72] } = true ∧ mag { t with accountants := [{ grensAccountant 2 72 with schadeloosstellingRedelijk := none }] } = false ∧ mag { t with vermeldingen := grensVermeldingen } = false ∧
    mag { t with vermeldingen := t.vermeldingen.filter (· != .tijdschema) } = false ∧ mag { t with waarborgenGeboden := true } = false ∧ mag { t with medezeggenschap := { t.medezeggenschap with werkgevers := [] } } = false ∧ mag { t with medezeggenschap := ongelijk } = false ∧
    mag { t with medezeggenschap := ongelijk, vermeldingen := .medezeggenschap :: t.vermeldingen } = false ∧ mag { t with medezeggenschap := ongelijk, procedureVermeld := true } = false ∧
    mag { t with medezeggenschap := ongelijk, procedureVermeld := true, vermeldingen := .medezeggenschap :: t.vermeldingen } = true := by decide +kernel

/-- Het voorbeeld, waarin persoon 9 op deze dag geld vroeg voor zijn 20 aandelen. -/
def grensfusieUittreder (gevraagdOp : Dag) (betaald : Nat) (door : List Nat) (hoogte : List (Grensdeskundigenbepaling Nat)) : Grensfusietraject :=
  { grensfusieVoorbeeld with uittreders := [{ grensUittreder (some gevraagdOp) with aantal := 20, betaald }], hoogtebepalingen := hoogte, basis := { grensfusieVoorbeeld.basis with verkrijgerVoldoet := door } }

/-- **Eerst betalen, dan verklaren.** Persoon 9 stemde tegen en vraagt op de laatste dag 20 keer 150. Pas als hij alles heeft, of als de Duitse partij besloot dat zij betaalt, gaat de verklaring af. Bepalen de deskundigen 180, dan moet er meer worden betaald. Wie een dag te laat vraagt, voor stemde, geen aandelen heeft of er te veel opgeeft,
krijgt niets of houdt alles open. -/
theorem art2_333i_lid5_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let vr := Datum.nr ⟨2026, 11, 13⟩; let mag (t : Grensfusietraject) := t.verklaringMag grensBv nov; let x : Grensdeskundigenbepaling Nat := { grensBepaling (some 180) with verzochtOp := vr }; let u := grensfusieUittreder
    let wie (v : Grensuittreder) := { u vr 0 [] [] with uittreders := [v] }
    mag (u vr 0 [] []) = false ∧ mag (u vr 2999 [] []) = false ∧ mag (u vr 3000 [] []) = true ∧ mag (u vr 0 [1] []) = true ∧ mag (u vr 0 [2] []) = false ∧ mag (u (vr + 1) 0 [] []) = true ∧ mag (u vr 3000 [] [x]) = false ∧ mag (u vr 3600 [] [x]) = true ∧
    mag (u vr 9999 [] [{ x with uitkomst := none }]) = false ∧ mag (u vr 0 [1] [{ x with uitkomst := none }]) = true ∧ mag (wie { grensUittreder (some vr) with houder := 10, stemdeTegen := false }) = true ∧ mag (wie { grensUittreder (some vr) with houder := 77 }) = true ∧
    mag (wie { grensUittreder (some vr) with aantal := 21, betaald := 99999 }) = false := by decide +kernel

/-- **Betaalt de verkrijger later, dan staat in de verklaring wat er nog loopt.** -/
theorem art2_333i_lid5_vermelding : let nov := Datum.nr ⟨2026, 11, 16⟩; let vr := Datum.nr ⟨2026, 11, 13⟩; let t := { grensfusieUittreder vr 0 [1] [{ grensBepaling none with verzochtOp := vr }] with ruilbepalingen := [grensBepaling none] }; let v : Grensverklaring := ⟨true, true, true, true, some (Datum.nr ⟨2026, 12, 1⟩), true⟩
    t.verzoekenstand 2 nov = ⟨true, true, true, true⟩ ∧ t.verklaringGoed grensBv v nov = true ∧ t.verklaringGoed grensBv { v with uittreedverzoek := false } nov = false ∧ t.verklaringGoed grensBv { v with deskundigenverzoek := false } nov = false ∧ t.verklaringGoed grensBv { v with ruilverzoek := false } nov = false := by decide +kernel

/-- **Wie geld vroeg, wordt geen aandeelhouder in Duitsland.** Zijn 20 aandelen vervallen als de fusie gaat werken, en er komen voor 2.000 euro minder nieuwe aandelen. Bij een fusie in Nederland kan dat met gewone aandelen niet: daar wordt hij gewoon aandeelhouder. -/
theorem art2_333h_lid2_vervalt : let vr := Datum.nr ⟨2026, 11, 13⟩; let t := grensfusieUittreder vr 0 [] []; let f := t.fusie.alsFusie; let c := t.basis.basis.concern; let a := t.basis.aandelen; let na (d : Dag) (b : Belang) := f.opvolging (f.fusiebelang .verkrijger c a.groepen (t.vervallenDoor333h d) b)
    na (vr + 1) (fusieAandelen 9 .gewoon 20) = .niets ∧ na vr (fusieAandelen 9 .gewoon 20) = .lidOfAandeelhouderVan 1 ∧ na (vr + 1) (fusieAandelen 10 .gewoon 80) = .lidOfAandeelhouderVan 1 ∧ f.toegekend .verkrijger c a (t.vervallenDoor333h (vr + 1)) = some 8000 ∧
    f.toegekend .verkrijger c a (t.vervallenDoor333h vr) = some 10000 ∧ ({ f with richting := .binnenNederland }).uittreedbaar .verkrijger c = [] ∧ { f with richting := .binnenNederland }.afdeling3 .verkrijger c .schadeloosstelling330a = true ∧ f.afdeling3 .verkrijger c .schadeloosstelling330a = false := by decide +kernel

/-- **Ruzie over de ruilverhouding houdt de fusie niet op (art. 2:333h lid 6, laatste zin).** Wat er ook is gevraagd of bepaald: de verklaring en de akte hangen er niet van af. -/
theorem art2_333h_lid6_houdtNietOp (t : Grensfusietraject) (xs : List (Grensdeskundigenbepaling (Nat × Nat))) (p : Fusiepartij) (op : Dag) : { t with ruilbepalingen := xs }.verklaringMag p op = t.verklaringMag p op ∧ { t with ruilbepalingen := xs }.akteMag op = t.akteMag op := ⟨rfl, rfl⟩

/-- **Wie blijft, krijgt het verschil in geld.** Vroeg persoon 10 om een nieuwe ruilverhouding en wordt die zes voor vijf, dan krijgt hij voor 80 aandelen 16 keer de waarde van een nieuw aandeel. Persoon 9, die geld vroeg, krijgt dit niet; vroeg hij niets, dan wel. Ook de Duitse partij moet zijn opgeroepen. -/
theorem art2_333h_lid7_bijbetaling : let nov := Datum.nr ⟨2026, 11, 16⟩; let vr := Datum.nr ⟨2026, 11, 13⟩; let x : Grensdeskundigenbepaling (Nat × Nat) := { grensBepaling (some (6, 5)) with verzoeker := 10, verzochtOp := vr }; let met (t : Grensfusietraject) (x : Grensdeskundigenbepaling (Nat × Nat)) := { t with ruilbepalingen := [x] }
    (met grensfusieVoorbeeld x).bijbetaling 2 10 .gewoon "" 80 100 nov = some 1600 ∧ (met grensfusieVoorbeeld x).bijbetaling 2 9 .gewoon "" 20 100 nov = some 400 ∧ (met (grensfusieUittreder vr 0 [] []) x).bijbetaling 2 9 .gewoon "" 20 100 nov = some 0 ∧
    (met grensfusieVoorbeeld { x with opgeroepen := [2] }).bijbetaling 2 10 .gewoon "" 80 100 nov = some 0 ∧ (met grensfusieVoorbeeld { x with verzoeker := 77 }).bijbetaling 2 10 .gewoon "" 80 100 nov = some 0 := by decide +kernel

/-- **Een verklaring of een akte, nooit allebei.** Waar de verkrijger zit, bepaalt welke weg er is. -/
theorem art2_333i_333ia_eenWeg (t : Grensfusietraject) (p : Fusiepartij) (d e : Dag) (h : t.verklaringMag p d = true) : t.akteMag e = false ∧ t.dekkingNodig = false := by
  have hn : t.fusie.naarAndereLidstaat = true := by
    simp only [Grensfusietraject.verklaringMag, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  exact ⟨by simp [Grensfusietraject.akteMag, hn], by simp [Grensfusietraject.dekkingNodig, hn]⟩

/-- **De schadeloosstelling van art. 2:333h telt nooit mee in de verklaring over de dekking**, al noemt art. 2:333g lid 1 haar wel. Die verklaring is er alleen bij een Nederlandse verkrijger, en dan kan niemand op grond van art. 2:333h uittreden. -/
theorem art2_333g_lid1_333hNooit (t : Grensfusietraject) (n : Nat) (op : Dag) (h : t.dekkingNodig = true) : t.uittredenKan n = false ∧ t.verzoeken n op = [] := by
  have hn : t.fusie.naarAndereLidstaat = false := by
    simp only [Grensfusietraject.dekkingNodig, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.2
  have hu : t.uittredenKan n = false := by simp [Grensfusietraject.uittredenKan, hn]
  exact ⟨hu, by simp [Grensfusietraject.verzoeken, hu]⟩

/-! ## Een dochter, een beurs-nv en de andere kant op -/

/-- Bv 2 is een volle dochter van de Duitse GmbH 1, en haar bestuur besluit. De toelichting, de toegang en het bedrag van de schadeloosstelling ontbreken. -/
def grensfusieDochter : Grensfusietraject :=
  let t := grensfusieMet fun b => { b with concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨2, 100, 0, 0, 100⟩], [fusieAandelen 1 .gewoon 100]⟩, toelichting := fun _ => {} }
  { t with
    fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [1]], .partij 1⟩, vermeldingen := grensVermeldingen, accountants := [], basis := { t.basis with weg := fun _ => .bestuur (fusieBestuursbesluit (Datum.nr ⟨2026, 10, 13⟩)) }
    stappen := fun _ => { grensStappen with toelichting := ⟨[], none, [], false, false, [], none⟩, toegang := ⟨[], [], Datum.nr ⟨2026, 9, 1⟩⟩, aanvraag := some { grensAanvraag (Datum.nr ⟨2026, 10, 13⟩) with stukken := [.voorstel, .aantalWerknemers, .dochters, .overheidsinstanties] } } }

/-- **Gaat een volle dochter op in haar buitenlandse moeder, dan is het veel eenvoudiger (art. 2:333ga lid 2).** Geen toelichting, geen accountant, geen bedrag voor uittreders, en op de dag van het bestuursbesluit kan de notaris verklaren. De kennisgeving blijft wel nodig. Heeft een ander ook maar een paar aandelen, dan geldt alles weer. -/
theorem art2_333ga_lid2_dochter : let okt := Datum.nr ⟨2026, 10, 13⟩; let t := grensfusieDochter; let p := fusiePartij 2 .beslotenVennootschap [1]; let g := t.stappen 2
    t.vereenvoudigd = true ∧ t.verklaringMag p okt = true ∧ t.verklaringMag p (okt - 1) = false ∧ { t with stappen := fun _ => { g with kennisgeving := ⟨[], true, true⟩ } }.verklaringMag p okt = false ∧
    { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [1, 9]], .partij 1⟩ }.vereenvoudigd = false ∧ { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [1, 9]], .partij 1⟩ }.verklaringMag (fusiePartij 2 .beslotenVennootschap [1, 9]) okt = false ∧
    grensfusieVoorbeeld.vereenvoudigd = false := by decide +kernel

/-- Bv 2 is nu een nv op de beurs, en niemand weet wie al haar aandeelhouders zijn. -/
def grensfusieBeurs : Grensfusietraject :=
  let t := grensfusieMet fun b => { b with concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨2, 100, 0, 0, 100⟩], []⟩, besluit := fun _ => { grensBesluit with vorm := .naamlozeVennootschap, oproep := { dagen := some 42, notering := .gereglementeerdeMarkt } } }
  { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .naamlozeVennootschap []], .partij 1⟩ }

/-- **Ook een beurs-nv met onbekende aandeelhouders kan vertrekken.** Zij wacht de maand na het besluit af. Meldt zich een tegenstemmer, of iemand met certificaten, dan krijgt die eerst zijn geld. -/
theorem art2_333h_beurs : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieBeurs; let p := fusiePartij 2 .naamlozeVennootschap []; let met (u : Grensuittreder) := { t with uittreders := [u] }.verklaringMag p nov; let u := grensUittreder (some (nov - 9))
    let c (medewerking : Bool) := some { kantoor := 7, metMedewerking := medewerking, notering := Notering.gereglementeerdeMarkt : Grenscertificaten }
    t.verklaringMag p nov = true ∧ t.verklaringMag p (Datum.nr ⟨2026, 11, 13⟩) = false ∧ met u = false ∧ met { u with betaald := 1500 } = true ∧ met { u with betaald := 1499 } = false ∧ met { u with certificaten := c true } = false ∧ met { u with certificaten := c false } = true := by decide +kernel

/-- De Duitse GmbH 1 gaat op in de Nederlandse vennootschap 2, een bv of nv. -/
def grensfusieNaarNederland (vorm : Rechtsvorm) : Grensfusietraject :=
  let fusie : Grensfusie := ⟨[grensDuits 1 [8], grensNederlands 2 vorm [9, 10]], .partij 2⟩; let t := grensfusieMet fun b => { b with besluit := fun _ => { grensBesluit with vorm }, voorstel := { b.voorstel with vermeldingen := fusie.alsFusie.vermeldingen fusieVoorstelKaal } }
  { t with fusie, vermeldingen := grensVermeldingen, attesten := [⟨1, true, true, true⟩], basis := { t.basis with overAandelen := [.ruilverhouding, .winstVanaf 2, .winstMate 2], aandelen := { fusieAandelenKaal with nominaalToegekend := some 10000 } } }

/-- **Komt een GmbH naar Nederland, dan is het attest uit Duitsland genoeg bewijs, en komt er een gewone akte.** Zonder attest niet, en ook niet zonder het besluit van beide vergaderingen, zolang de vergadering haar goedkeuring over de medezeggenschap nog voorbehoudt, of tijdens verzet uit de derde maand. De akte kan tot zes maanden na de
aankondiging. Een verklaring van art. 2:333i is er niet, en niemand kan uittreden. -/
theorem art2_333ia_heleWeg : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieNaarNederland .beslotenVennootschap; let maart := Datum.nr ⟨2027, 3, 1⟩
    t.akteMag nov = true ∧ { t with attesten := [] }.akteMag nov = false ∧ { t with instemming := fun _ => [] }.akteMag nov = false ∧ { t with vergaderingElders := fun _ => false }.akteMag nov = false ∧
    { t with vergaderingElders := fun _ => false, instemming := fun n => if n == 1 then [.goedgekeurdVoorstel] else [.besluitVergadering] }.akteMag nov = true ∧ { t with stappen := fun _ => { grensStappen with voorbehoud := some ⟨none, false⟩ } }.akteMag nov = false ∧
    { t with stappen := fun _ => { grensStappen with voorbehoud := some ⟨some nov, false⟩ } }.akteMag nov = true ∧ { t with stappen := fun _ => { grensStappen with aanvraag := none, elektronischAdres := none } }.akteMag nov = true ∧
    { t with basis := { t.basis with basis := { t.basis.basis with verzetten := [{ ingediend := nov }] } } }.akteMag nov = false ∧ t.akteMag maart = true ∧ t.akteMag (maart + 1) = false ∧ t.akteMag (Datum.nr ⟨2026, 10, 12⟩) = false ∧
    t.verklaringMag (fusiePartij 2 .beslotenVennootschap [9, 10]) nov = false ∧ t.uittredenKan 2 = false := by decide +kernel

/-- **Is de medezeggenschap nog niet geregeld, dan komt er geen akte.** Kent Duitsland werknemerscommissarissen en Nederland niet, dan moeten de referentievoorschriften of een overeenkomst vaststaan, en in de statuten staan. Ook de verklaring bij de akte zegt dat. -/
theorem art2_333ia_medezeggenschap : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := { grensfusieNaarNederland .beslotenVennootschap with vermeldingen := .medezeggenschap :: grensVermeldingen }
    let m := { t.medezeggenschap with werkgevers := [⟨1, [], some 500, ⟨1, 3⟩, 200, 200⟩, ⟨2, [], none, ⟨0, 3⟩, 50, 0⟩] }; let klaar := { m with referentieAfgesproken := true }; let v : Grensontvangstverklaring := ⟨⟨true, true, true⟩, false, true⟩
    { t with medezeggenschap := m }.akteMag nov = false ∧ { t with medezeggenschap := klaar }.akteMag nov = false ∧ { t with medezeggenschap := klaar, inStatuten := true }.akteMag nov = true ∧ { t with medezeggenschap := klaar, inStatuten := true }.akteverklaringGoed v nov = true ∧
    { t with medezeggenschap := klaar, inStatuten := true }.akteverklaringGoed { v with medezeggenschap := false } nov = false ∧ { t with medezeggenschap := { klaar with structuur := none }, inStatuten := true }.akteMag nov = false := by decide +kernel

/-- **Wordt een Nederlandse nv de verkrijger, dan moet er genoeg eigen vermogen binnenkomen**: het nominale bedrag van de nieuwe aandelen, en ook wat Duitse aandeelhouders volgens hun eigen recht in geld krijgen. Bij een bv of een Duitse verkrijger is die verklaring er niet. De dag van de Duitse cijfers staat in het voorstel. -/
theorem art2_333g_lid1_dekking : let nov := Datum.nr ⟨2026, 11, 16⟩; let juni := Datum.nr ⟨2026, 6, 30⟩; let t := grensfusieNaarNederland .naamlozeVennootschap
    let metCijfers (r : Titel7Ronde) : Titel7Ronde := { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with eindeLaatsteVastgesteld := some juni } } }; let a := grensAccountant 2 72
    let met (bedrag : Int) (elders : Nat) (verklaart : Bool) : Grensfusietraject := { t with
      vergoedingenElders := elders, vermeldingen := .cijfersVan 1 juni :: .cijfersVan 2 juni :: grensVermeldingen, accountants := [{ a with basis := { a.basis with verklaartDekking := verklaart } }]
      basis := { t.basis with vermogens := [⟨1, bedrag, juni, true⟩], basis := { t.basis.basis with rondes := [[metCijfers (grensRonde 1), metCijfers (grensRonde 2)]] } } }
    t.dekkingNodig = true ∧ (grensfusieNaarNederland .beslotenVennootschap).dekkingNodig = false ∧ grensfusieBeurs.dekkingNodig = false ∧ (met 10000 0 true).akteMag nov = true ∧ (met 9999 0 true).akteMag nov = false ∧ (met 10000 1 true).akteMag nov = false ∧ (met 10500 500 true).akteMag nov = true ∧
    (met 10000 0 false).akteMag nov = false ∧ { met 10000 0 true with vermeldingen := .cijfersVan 2 juni :: grensVermeldingen }.akteMag nov = false ∧ art2_333g_lid1_bedrag 1 10 100 1000 10000 = 11111 := by decide +kernel

/-- **Na de akte heeft de verkrijger acht dagen om ook de Duitse inschrijving op te geven.** De akte was op maandag 16 november 2026: tot en met dinsdag 24 november. Het register én het nummer moeten erbij. -/
theorem art2_333ia_lid3_opgave : let akte := Datum.nr ⟨2026, 11, 16⟩; let f := (grensfusieNaarNederland .beslotenVennootschap).fusie; let i : Titel7Inschrijving := { door := 2, op := some akte, afschriftAkte := true, metVerklaring := true }; let hrb := [(1, "Handelsregister B", "12345")]
    f.opgaveGedaan akte i hrb (some (akte + 8)) = true ∧ f.opgaveGedaan akte i hrb (some (akte + 9)) = false ∧ f.opgaveGedaan akte i hrb none = false ∧ f.opgaveGedaan akte i [] (some akte) = false ∧ f.opgaveGedaan akte i [(1, "", "12345")] (some akte) = false ∧ f.opgaveGedaan akte i [(1, "Handelsregister B", "")] (some akte) = false ∧
    f.opgaveGedaan akte { i with door := 1 } hrb (some akte) = false := by decide +kernel

/-- De GmbH 1 gaat op in bv 2, en de moeder van bv 2, bv 5 van persoon 4 en 6, geeft haar aandelen. -/
def grensfusieMoeder : Grensfusietraject :=
  let t := grensfusieNaarNederland .beslotenVennootschap
  let ronde (n : Nat) := (grensRonde n).metStukken [.accountant (.verklaring 5)] [.toelichting 5, .accountant (.verklaring 5), .accountant (.verslag 5)]
  let hand : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩
  { t with
    fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [5]], .partij 2⟩, groep := some (.nederlands .beslotenVennootschap), accountants := [grensAccountant 2 72, grensAccountant 5 75], personeel := [⟨2, 50, 1⟩, ⟨5, 3, 1⟩]
    basis := { t.basis with
      overAandelen := [.ruilverhouding, .winstVanaf 5, .winstMate 5, .statutenNu 5, .statutenNaFusie 5, .bestuurNaFusie 5, .goodwill 5, .uitkeerbareReserves 5], moeder := some { besluit := grensBesluit, weg := .vergadering fusieVergaderweg, groepVan := fun _ => some 1 }
      basis := { t.basis.basis with
        toekenning := .groepsmaatschappij (fusiePartij 5 .beslotenVennootschap [4, 6]), concern := ⟨[], []⟩, rondes := [[ronde 1, ronde 2, ronde 5]]
        voorstel := { t.basis.basis.voorstel with opgesteldDoor := [1, 2, 5], ondertekening := [hand, hand, hand], vermeldingen := .rechtsvormNaamEnZetel 5 :: t.basis.basis.voorstel.vermeldingen } } } }

/-- **De Nederlandse moeder die de aandelen geeft, doet zelf ook alles**: zij kondigt aan, licht toe en besluit met twee derden. Zonder haar is er geen akte. -/
theorem art2_333c_lid3_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieMoeder; let b := t.basis
    t.akteMag nov = true ∧ { t with groep := none }.akteMag nov = false ∧ { t with accountants := [grensAccountant 2 72] }.akteMag nov = false ∧ { t with basis := { b with moeder := none } }.akteMag nov = false ∧
    { t with basis := { b with moeder := b.moeder.map (fun (m : Fusiemoeder) => { m with besluit := { grensBesluit with stemming := { grensBesluit.stemming with voor := 66 } } }) } }.akteMag nov = false ∧
    { t with basis := { b with basis := { b.basis with rondes := b.basis.rondes.map fun (ps : List Titel7Ronde) => ps.filter (·.cijfers.partij != 5) } } }.akteMag nov = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
