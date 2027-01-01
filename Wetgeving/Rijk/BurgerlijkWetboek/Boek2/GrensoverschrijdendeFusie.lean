import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.GrensoverschrijdendeMedezeggenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.GrensoverschrijdendNotaris

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 3A: fusie over de grens (art. 2:333b–2:333l)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Deze regels komen naast die van afdeling 2 en 3. Wat splitsing en omzetting straks ook gebruiken, staat in `Grensoverschrijdend.lean`, `GrensoverschrijdendNotaris.lean` en `GrensoverschrijdendeMedezeggenschap.lean`. Hier staat wie mag fuseren, wat het voorstel extra vermeldt,
wanneer de eisen van afdeling 3 anders zijn, en de hele weg: naar de verklaring van de notaris als de verkrijger in een andere lidstaat zit (`Grensfusietraject.verklaringMag`), en naar de akte als zij Nederlands is (`Grensfusietraject.akteMag`).

Het Nederlandse recht zegt niet wat een buitenlandse vennootschap in haar eigen land moet doen; dat blijkt uit het attest (art. 2:333ia lid 1). De eisen hieronder gelden daarom per Nederlandse vennootschap. Wat zij samen doen, moet van alle vennootschappen komen: het voorstel is "gezamenlijk" (art. 2:333d), dus
ook de buitenlandse besturen stellen het op en tekenen het (art. 2:312 lid 1 en 3), en allen kondigen het aan (art. 2:333e lid 3).

**Wat ontbreekt.** Verordening (EU) 2015/848 (insolventie) staat niet in Lean: of een buitenlandse vennootschap in zo'n procedure zit, is invoer. Hetzelfde geldt voor richtlijn (EU) 2017/1132: de geldelijke vergoedingen van art. 126bis zijn een bedrag. 

**De Europese coöperatieve vennootschap (SCE) is niet uitgewerkt.** Alleen met wie zij mag fuseren staat hier. Hoe zij besluit, volgt uit verordening (EG) 1435/2003, en die staat niet in Lean. Ook moet voor haar nog worden uitgezocht hoe art. 2:333c lid 2, laatste zin, uitpakt: art. 2:333 lid 1 (het
enige lid) en 2:333ga gelden, maar art. 2:333 lid 3 niet; art. 2:330, 2:331 en 2:333gb gelden ook voor haar leden; en art. 2:333a niet, want art. 2:333c lid 3 noemt alleen nv's en bv's. Zodra een SCE meedoet of wordt opgericht, zegt het traject daarom altijd nee: geen verklaring en geen akte
(`Grensfusie.uitgewerkt`). Dat betekent niet dat zij niet mag fuseren.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333b en 2:333c lid 1: er is een fusie over de grens als er ten minste één vennootschap uit een andere lidstaat fuseert, en één Nederlandse vennootschap fuseert of verkrijgt. Richten twee bv's samen een Duitse GmbH op, dan fuseert geen van beide "met" een buitenlandse vennootschap en kan het
  niet. Andere lezing: de nieuwe verkrijger telt mee als degene met wie wordt gefuseerd.
- Art. 2:333c lid 2: een SCE met zetel in een andere lidstaat telt als coöperatieve vennootschap uit die lidstaat, zodat een Nederlandse SCE met haar kan fuseren. Andere lezing: een SCE is opgericht naar Europees recht en niet "naar het recht van een … andere" lidstaat.
- Art. 2:333c lid 4: een icbe die een nv is, kan alleen met een andere icbe fuseren, maar die hoeft geen kapitaalvennootschap te zijn. Andere lezing: lid 4 voegt alleen een mogelijkheid toe, en lid 1 geldt voor haar ook.
- Art. 2:333c lid 5 noemt alleen kapitaalvennootschappen. Een buitenlandse coöperatieve vennootschap in een insolventieprocedure valt er niet onder. Andere lezing: dat is een vergissing, en het verbod geldt ook daar.
- Art. 2:333d onder c, f en g: wat er niet is (geen procedure, geen uittreders, geen waarborgen), hoeft het voorstel niet te noemen, net als bij art. 2:312 en 2:326. Andere lezing: het voorstel zegt dan dat het er niet is.
- Art. 2:333d onder e: van elke vennootschap met bruikbare cijfers staat de dag van die cijfers in het voorstel. Andere lezing: één dag is genoeg.
- Art. 2:313 lid 2, 2:314 lid 1 onder d en 2:333d onder e: of het bestuur van een buitenlandse vennootschap verse cijfers moet maken, zegt haar eigen recht. Haar laatst vastgestelde cijfers tellen dus ook als zij oud zijn, en hun dag staat in het voorstel. Andere lezing: art. 2:313 lid 2 geldt ook
  voor haar.
- Art. 2:326 onder d: ook als de buitenlandse partij aandelen zonder stem of zonder winst heeft, noemt het voorstel de gevolgen voor die houders. Andere lezing: het gaat alleen om de aandelen van een bv (art. 2:216 lid 7 en 2:228 lid 5).
- Art. 2:329: certificaten van een buitenlandse vennootschap geven geen recht op inzage: het artikel noemt alleen de nv en de bv. Andere lezing: zij telt als nv.
- Art. 2:311 lid 2 en 2:325: een buitenlandse verkrijger kan aandelen zonder nominale waarde hebben. Dan is genoeg dat voor alle aandelen een ruilverhouding is bepaald. Voor een bijbetaling blijft het nominale bedrag nodig, want art. 2:325 lid 2 rekent daarmee. Andere lezing: zonder nominaal bedrag is er
  niets toegekend.
- Art. 2:333e lid 3 en 2:333ha lid 1: alle vennootschappen, ook de buitenlandse, kondigen in de Staatscourant aan; pas dan lopen de maand voor het besluit en de drie maanden voor verzet. Andere lezing: de buitenlandse kondigt aan zoals haar eigen recht dat vraagt.
- Art. 2:333ga lid 2: art. 2:333d onder f, 2:333f en 2:333g vallen alleen weg als elke verdwijnende vennootschap een geval van art. 2:333 lid 1 of 2 is, zoals bij art. 2:326–2:328. Dan gelden voor de toelichting art. 2:313 lid 1, 3 en 4 weer gewoon. Andere lezing: per verdwijnende vennootschap.
- Art. 2:333g lid 1: de verklaring over de dekking is er "alleen" als de verkrijger zelf een Nederlandse nv is, dus niet als een bv verkrijgt en haar moeder-nv de aandelen toekent. Art. 2:333a lid 3 legt op de moeder plichten uit art. 2:312–2:329, en art. 2:333g hoort daar niet bij. Andere lezing:
  zoals art. 2:328 lid 1 in `FusieVennootschap.lean`, waar een toekennende nv ook telt.
- Art. 2:333h lid 6 en 7: alleen de aandeelhouders van Nederlandse vennootschappen hebben dit recht. Wat een aandeelhouder van een buitenlandse partij kan, zegt haar eigen recht (vergelijk art. 2:333g lid 1). Andere lezing: "de fuserende vennootschap" is elke partij.
- Art. 2:333h lid 1: de maand begint op "de datum van het besluit" van de eigen vennootschap. Heeft niemand tegengestemd en is bekend dat er geen aandelen zonder stemrecht zijn, dan hoeft de notaris die maand niet af te wachten, want dan kan niemand een verzoek doen. Andere lezing: de maand geldt altijd.
- Art. 2:333i lid 1 met 2:325 lid 1: op de dag van de verklaring staat de dag waarop de fusie gaat werken vaak nog niet vast. Dan telt voor de koersafspraken de dag na de verklaring, de vroegst mogelijke. Andere lezing: die toets wacht op de echte datum.
- Art. 2:333k lid 11: het voorbehoud van de algemene vergadering houdt de akte tegen, maar niet de verklaring voor een fusie naar het buitenland: daarvoor hoeft de procedure alleen "van start" te zijn (art. 2:333i lid 3). Andere lezing: ook de verklaring wacht.
- Art. 2:333k lid 15: of een volgende fusie binnen de vier jaar valt, hangt af van de dag waarop zij gaat werken. Andere lezing: de dag van het voorstel of van het besluit.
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

/-- Een coöperatieve vennootschap uit een andere lidstaat, ook een Europese coöperatieve vennootschap met haar zetel daar. -/
@[artikel "2:333c" 2]
def Titel7Vennootschap.cooperatieUitLidstaat (s : Titel7Vennootschap) (lidstaat : String) : Bool := s == .buitenlandseCooperatie true || (s == .europeseCooperatie && lidstaat != "Nederland")

/-- Art. 2:333c lid 2: "Een Europese coöperatieve vennootschap met zetel in Nederland". -/
@[artikel "2:333c" 2]
def grensEuropeseCooperatie (s : Titel7Vennootschap) (lidstaat : String) : Bool := s == .europeseCooperatie && lidstaat == "Nederland"

/-- Art. 2:333c lid 1, 2 en 4: de soorten passen: nv's en bv's met kapitaalvennootschappen, en Europese coöperatieve vennootschappen met coöperatieve vennootschappen, steeds met ten minste één fuserende vennootschap uit een andere lidstaat en één Nederlandse die fuseert of verkrijgt. Doet er
een nv mee die icbe is, dan zijn de anderen dat ook en maakt hun soort niet uit. -/
@[artikel "2:333b" 1, artikel "2:333b" 2, artikel "2:333c" 1, artikel "2:333c" 2, artikel "2:333c" 4]
def Grensfusie.soortenPassen (f : Grensfusie) : Bool := f.verkrijgend.any fun v =>
  let allen := v :: f.partijen.map fun p => (p.soort, p.lidstaat, p.icbe)
  let gemengd (eigen ander : Titel7Vennootschap × String × Bool → Bool) := allen.all (fun x => eigen x || ander x) && allen.any eigen && f.partijen.any fun p => ander (p.soort, p.lidstaat, p.icbe)
  if allen.any fun x => x.1 == .nederlands .naamlozeVennootschap && x.2.2 then allen.all (·.2.2) && gemengd (·.1.nvOfBv) fun x => x.1.kapitaalUitLidstaat || x.1.cooperatieUitLidstaat x.2.1
  else gemengd (·.1.nvOfBv) (·.1.kapitaalUitLidstaat) || gemengd (fun x => grensEuropeseCooperatie x.1 x.2.1) fun x => x.1.cooperatieUitLidstaat x.2.1

/-- Art. 2:333c lid 2: de weg naar de verklaring of de akte is hier uitgewerkt: er doet geen Europese coöperatieve vennootschap mee, en er wordt er geen opgericht (zie de kop). -/
@[artikel "2:333c" 2]
def Grensfusie.uitgewerkt (f : Grensfusie) : Bool := (f.partijen.map (·.soort) ++ f.verkrijgend.toList.map (·.1)).all (· != .europeseCooperatie)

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

/-- **Een Europese coöperatie met zetel in Nederland fuseert met coöperaties uit andere lidstaten, niet met een GmbH.** Ligt haar zetel elders, dan telt zij als een van die coöperaties. Ook voor haar gelden de regels over ruilverhouding en accountant. -/
theorem art2_333c_lid2_sce : let sce (l : String) : Grensvennootschap := { grensNederlands 2 .cooperatie [] with soort := .europeseCooperatie, lidstaat := l }; let co : Grensvennootschap := { grensDuits 1 [] with soort := .buitenlandseCooperatie true }; let f (ps : List Grensvennootschap) : Grensfusie := ⟨ps, .partij 2⟩
    (f [co, sce "Nederland"]).toegestaan .verkrijger none = true ∧ (f [co, sce "Duitsland"]).toegestaan .verkrijger none = false ∧ (f [grensDuits 1 [], sce "Nederland"]).toegestaan .verkrijger none = false ∧ (f [{ co with soort := .buitenlandseCooperatie false }, sce "Nederland"]).toegestaan .verkrijger none = false ∧
    (Grensfusie.mk [co, { co with nummer := 3 }] (.nieuw 4 .europeseCooperatie "Nederland" false)).toegestaan .verkrijger none = true ∧ (f [co, sce "Nederland"]).afdeling3Geldt = true ∧ art2_324_geldt (f [co, { sce "Nederland" with soort := .nederlands .cooperatie }]).alsFusie = true ∧
    (Grensfusie.mk [co, { co with nummer := 3 }] (.partij 3)).afdeling3Geldt = false ∧ (f [{ sce "Duitsland" with nummer := 1 }, sce "Nederland"]).toegestaan .verkrijger none = true ∧ (f [{ sce "Nederland" with nummer := 1 }, sce "Nederland"]).toegestaan .verkrijger none = false := by decide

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
  /-- Art. 2:333g lid 2 en 2:333h lid 4 en 6: wat haar statuten, of een overeenkomst met aandeelhouders, zelf over waarde, schadeloosstelling en ruilverhouding bepalen. -/
  waarderegels : List Grenswaarderegel
  /-- Art. 2:333k lid 16. -/
  heeftVertegenwoordigers : Bool
  mededeling : Grensmededeling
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
  /-- Art. 2:333i lid 3: de vennootschappen vermelden dat de procedure is begonnen; en art. 2:333k lid 10: voor hoeveel leden de statuten de werknemers zeggenschap geven (`none`: zij zwijgen). -/
  procedureVermeld : Bool
  inStatuten : Option Nat
  /-- Art. 2:333i lid 1: de dag waarop de fusie volgens het recht van de verkrijger gaat werken. `none`: nog niet bekend. -/
  vanKrachtElders : Option Dag
  /-- Art. 2:333ia: de attesten, wat elke vennootschap de notaris gaf, en of bij een buitenlandse haar vergadering moest besluiten. -/
  attesten : List Grensattest
  instemming : Nat → List Grensinstemmingsstuk
  vergaderingElders : Nat → Bool
  /-- Art. 2:333ia lid 1: de vennootschappen die de notaris om de verklaring vroegen. -/
  aangevraagdDoor : List Nat

/-- Hetzelfde traject voor de regels van afdeling 2 en 3, met de partijen, de icbe's en de accountants van de fusie over de grens. -/
@[artikel "2:333b" 1]
def Grensfusietraject.binnen (t : Grensfusietraject) : FusieVennootschapstraject :=
  { t.basis with accountants := t.accountants.map (·.basis), basis := { t.basis.basis with fusie := t.fusie.alsFusie, icbe := fun n => t.fusie.partijen.any fun p => p.nummer == n && p.icbe } }

/-- De Nederlandse nv's en bv's die partij zijn. -/
@[artikel "2:333b" 1, artikel "2:328" 3, artikel "2:333a" 3]
def Grensfusietraject.nederlandsePartijen (t : Grensfusietraject) : List Fusiepartij := t.fusie.alsFusie.partijen.filter fun p => t.fusie.partijen.any fun q => q.nummer == p.nummer && q.soort.nvOfBv

/-- De Nederlandse nv's en bv's die fuseren, met een groepsmaatschappij die de aandelen toekent (art. 2:333a lid 3). Op hen rusten de eisen van deze titel. -/
@[artikel "2:333b" 1, artikel "2:333e" 1]
def Grensfusietraject.nederlandse (t : Grensfusietraject) : List Fusiepartij := t.nederlandsePartijen ++ (t.fusie.alsFusie.groep t.basis.toekenning).toList

/-- Partij `n` is een vennootschap naar het recht van een andere lidstaat. -/
@[artikel "2:333b" 1]
def Grensfusietraject.buitenlands (t : Grensfusietraject) (n : Nat) : Bool := t.fusie.partijen.any fun p => p.nummer == n && !p.soort.nvOfBv

/-- De laatste ronde. Art. 2:313 lid 2 geldt niet voor de cijfers van een buitenlandse vennootschap. Lid 5 zet dat lid ook opzij, en daarom staat zij hier zoals een vennootschap op wie dat lid past. -/
@[artikel "2:313" 2, artikel "2:314" 1, artikel "2:333d"]
def Grensfusietraject.laatsteRonde (t : Grensfusietraject) : List Titel7Ronde := (t.basis.basis.rondes.getLastD []).map fun r =>
  if t.buitenlands r.cijfers.partij then { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with halfjaarlijksVerslagWft := true } } } else r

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

/-- Art. 2:333k: van elke fuserende vennootschap is opgegeven hoe het met haar medezeggenschap staat, het is bekend of de procedure nodig is, en van een Nederlandse verkrijger of zij een structuurvennootschap is. -/
@[artikel "2:333k" 3]
def Grensfusietraject.overlegBekend (t : Grensfusietraject) : Bool :=
  t.medezeggenschap.werkgevers.map (·.vennootschap) == t.fusie.partijen.map (·.nummer) && t.overleg.procedureNodig.isSome && (t.fusie.naarAndereLidstaat || t.medezeggenschap.structuur.isSome)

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

/-- Art. 2:333h lid 1 met 2:24d: voor deze aandelen kan niemand stemmen. -/
@[artikel "2:333h" 1, artikel "2:24d" 1]
def Grensfusietraject.zonderStem (t : Grensfusietraject) (b : Belang) : Bool := t.concern.stemrechtVoorTelling b != .stemgerechtigd

/-- Art. 2:333h lid 1–3: de geldige verzoeken in vennootschap `n` die er op dag `op` zijn. Is bekend wie haar houders zijn, dan moet de uittreder er een zijn, of certificaten van een van hen hebben; aandelen die door art. 2:325 lid 4 vervallen, tellen niet. -/
@[artikel "2:333h" 1, artikel "2:333h" 3, artikel "2:325" 4]
def Grensfusietraject.verzoeken (t : Grensfusietraject) (n : Nat) (op : Dag) : List Grensuittreder :=
  let bekend := t.concern.belangen.filter (·.van == n)
  if !t.uittredenKan n then [] else t.uittreders.filter fun u => u.vennootschap == n && u.gevraagdOp.any (· ≤ op) && (t.besluitOp n).any (u.geldig (t.isVorm n .naamlozeVennootschap) (t.tegenstemmen n) (bekend.any fun b => u.betreft b && t.zonderStem b) ·) &&
    (bekend.isEmpty || bekend.any fun b => u.betreft b && !t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b)

/-- Art. 2:333h lid 2: hoeveel van deze aandelen vervallen als de fusie op dag `vanKracht` gaat werken. -/
@[artikel "2:333h" 2]
def Grensfusietraject.vervallenDoor333h (t : Grensfusietraject) (vanKracht : Dag) (b : Belang) : Nat := (((t.verzoeken b.van (vanKracht - 1)).filter (·.betreft b)).map (·.aantal)).sum

/-- Art. 2:333h lid 1, 4 en 5: wat vennootschap `n` op dag `op` aan schadeloosstelling verschuldigd is, met wat is betaald. Per verzoek het aantal aandelen maal het bedrag per aandeel; niemand krijgt geld voor meer aandelen dan er op die naam staan. Een verkrijger die pas bij de fusie ontstaat, kan niet worden opgeroepen. `none`: het bedrag staat niet vast. -/
@[artikel "2:333h" 1, artikel "2:333h" 4, artikel "2:333h" 5]
def Grensfusietraject.vorderingen (t : Grensfusietraject) (n : Nat) (op : Dag) : List (Option Nat × Nat) :=
  let us := t.verzoeken n op; let bekend := t.concern.belangen.filter (·.van == n)
  us.map fun u =>
    let samen := ((us.filter fun v => v.opNaamVan == u.opNaamVan && v.soort == u.soort && v.aanduiding == u.aanduiding).map (·.aantal)).sum
    let genoeg := bekend.isEmpty || (titel7AantalVan (bekend.filter u.betreft)).any (samen ≤ ·)
    let oproepen := if t.fusie.alsFusie.verkrijger.bestaat then [n, t.fusie.alsFusie.verkrijger.nummer] else [n]
    (if genoeg then (u.perAandeel (grensVoorgesteld t.vermeldingen n u.soort u.aanduiding) (t.hoogtebepalingen.filter (·.verzochtOp ≤ op)) (us.map (·.houder)) ((t.besluitOp n).getD op) (t.stappen n).waarderegels oproepen).map (u.aantal * ·) else none, u.betaald)

/-- Art. 2:333h lid 1 met 2:333i lid 5: niemand in vennootschap `n` kan op dag `op` nog schadeloosstelling vragen: zijn maand is voorbij, of er is niemand die het kan. Zijn de houders niet bekend, dan kan er een aandeel zonder stem zijn. -/
@[artikel "2:333h" 1, artikel "2:333i" 5]
def Grensfusietraject.uittredenVoorbij (t : Grensfusietraject) (n : Nat) (op : Dag) : Bool :=
  let bekend := t.concern.belangen.filter (·.van == n); let stemloos := bekend.isEmpty || bekend.any fun b => t.zonderStem b && !t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b
  !t.uittredenKan n || (!t.tegenstemmen n && !stemloos) || (t.besluitOp n).any (grensUittreedmaandVoorbij · op)

/-- Art. 2:333i lid 5: de schadeloosstelling van vennootschap `n` houdt de verklaring op dag `op` niet tegen. -/
@[artikel "2:333i" 5]
def Grensfusietraject.schadeloosgesteld (t : Grensfusietraject) (n : Nat) (op : Dag) : Bool :=
  grensSchadeloosgesteld (t.uittredenVoorbij n op) (t.vorderingen n op) (((t.fusie.alsFusie.fuserend t.basis.toekenning).map (·.nummer)).filter (· != n)) t.basis.verkrijgerVoldoet

/-- Art. 2:333d onder f: het voorstel noemt voor elk aandeel waarvoor schadeloosstelling kan worden gevraagd een bedrag. Is niet bekend wie de houders zijn, dan voor elke soort en aanduiding waarvoor een ruilverhouding of een bedrag is opgegeven. In de gevallen van art. 2:333ga lid 2 hoeft het niet. -/
@[artikel "2:333d", artikel "2:333ga" 2]
def Grensfusietraject.schadeloosstellingVermeld (t : Grensfusietraject) (n : Nat) : Bool :=
  let bekend := t.concern.belangen.filter fun b => b.van == n
  let soorten := ((t.basis.aandelen.groepen.filter (·.vennootschap == n)).map fun g => (g.soort, g.aanduiding)) ++ t.vermeldingen.filterMap fun | .schadeloosstelling v s a _ => if v == n then some (s, a) else none | _ => none
  t.vereenvoudigd || !t.uittredenKan n || if bekend.isEmpty then !soorten.isEmpty && soorten.all fun (s, a) => (grensVoorgesteld t.vermeldingen n s a).isSome
    else bekend.all fun b => t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b || (grensVoorgesteld t.vermeldingen n b.titel7Soort b.aanduiding).isSome

/-- De ruilverhouding die het voorstel voor deze aandelen noemt. -/
@[artikel "2:333h" 6, artikel "2:326"]
def Grensfusietraject.voorgesteldeRuil (t : Grensfusietraject) (v : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Option (Nat × Nat) :=
  (t.basis.aandelen.groepen.find? fun g => g.vennootschap == v && g.soort == soort && g.aanduiding == aanduiding).bind (·.verhouding)

/-- Hoeveel van deze aandelen iemand in vennootschap `v` heeft die door de fusie worden geruild. `houder`: `none` voor alle houders samen. Uitkomst `none`: niet opgegeven. -/
@[artikel "2:333h" 7, artikel "2:325" 4]
def Grensfusietraject.geruild (t : Grensfusietraject) (v : Nat) (houder : Option Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Option Nat :=
  titel7AantalVan (t.concern.belangen.filter fun b => b.van == v && houder.all (· == b.houder) && b.titel7Soort == soort && b.aanduiding == aanduiding && !t.fusie.alsFusie.belangVervaltDoor325 t.basis.toekenning b)

/-- Art. 2:333h lid 6 en 7: wat deze houder met `aantal` aandelen in de verdwijnende Nederlandse vennootschap `v` op dag `op` aan bijbetaling krijgt. Wie geld vroeg in plaats van aandelen, krijgt dit niet, en wie geen aandeelhouder is ook niet. Zijn de houders bekend, dan telt hij hooguit voor wat hij
heeft. `none`: de ruilverhouding of zijn aantal is niet opgegeven. Dat staat los van de verklaring en de akte. -/
@[artikel "2:333h" 6, artikel "2:333h" 7]
def Grensfusietraject.bijbetaling (t : Grensfusietraject) (v houder : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) (aantal waardeNieuwAandeel : Nat) (op : Dag) : Option Nat :=
  let f := t.fusie.alsFusie; let bekend := (t.concern.belangen.filter (·.van == v)).map (·.houder); let houders := if bekend.isEmpty then houder :: t.ruilbepalingen.map (·.verzoeker) else bekend
  if !(t.nederlandse.any (·.nummer == v) && f.verdwijnend.any (·.nummer == v)) then some 0
  else (t.voorgesteldeRuil v soort aanduiding).bind fun voorstel => (t.besluitOp v).bind fun besluit => (if bekend.isEmpty then some aantal else (t.geruild v (some houder) soort aanduiding).map (min aantal)).map fun aantal =>
    grensBijbetaling aantal waardeNieuwAandeel voorstel (grensRuilverhouding .verdwijnend voorstel (t.ruilbepalingen.filter (·.verzochtOp ≤ op)) houders ((t.verzoeken v op).map (·.houder)) besluit (t.stappen v).waarderegels (f.partijen.map (·.nummer)) houder v soort aanduiding none)

/-- Art. 2:333h lid 6 en 7: wat een aandeelhouder van de Nederlandse vennootschap die de aandelen toekent op dag `op` aan geld krijgt, als de deskundigen voor de aandelen `soort` en `aanduiding` in vennootschap `v` een verhouding bepaalden die voor hem beter is. `eigenSoort` en `eigenAanduiding`: zijn eigen
aandelen. Hij kan nooit schadeloosstelling van lid 1 vragen. `waarde`: van een aandeel na de fusie volgens het voorstel. `none`: een aantal of de ruilverhouding is niet opgegeven, of zij besloot niet. -/
@[artikel "2:333h" 6, artikel "2:333h" 7]
def Grensfusietraject.bijbetalingToekennend (t : Grensfusietraject) (v : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) (houder : Nat) (eigenSoort : Titel7Aandeelsoort) (eigenAanduiding : String) (waarde : Nat) (op : Dag) : Option Nat :=
  let f := t.fusie.alsFusie; let n := ((f.groep t.basis.toekenning).map (·.nummer)).getD f.verkrijger.nummer; let bekend := t.concern.belangen.filter (·.van == n)
  if !t.nederlandse.any (·.nummer == n) then some 0
  else if bekend.isEmpty then none
  else (t.voorgesteldeRuil v soort aanduiding).bind fun voorstel => (t.besluitOp n).bind fun besluit => (titel7AantalVan bekend).bind fun eigen => (t.geruild v none soort aanduiding).bind fun oud => (t.geruild n (some houder) eigenSoort eigenAanduiding).map fun aantal =>
    grensVerwatering aantal waarde eigen oud voorstel (grensRuilverhouding .toekennend voorstel (t.ruilbepalingen.filter (·.verzochtOp ≤ op)) (bekend.map (·.houder)) [] besluit (t.stappen n).waarderegels (f.partijen.map (·.nummer)) houder n eigenSoort eigenAanduiding (some (v, soort, aanduiding)))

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
def Grensfusietraject.dekkingNodig (t : Grensfusietraject) : Bool := !t.vereenvoudigd && !t.fusie.naarAndereLidstaat && t.fusie.verkrijgend.any (·.1 == .nederlands .naamlozeVennootschap)

/-- Art. 2:333g lid 1: er is genoeg eigen vermogen. De schadeloosstelling van art. 2:333h is hier altijd nul: die is er alleen bij een verkrijger in een andere lidstaat, en dan is deze verklaring niet nodig. -/
@[artikel "2:333g" 1, artikel "2:328" 1]
def Grensfusietraject.gedekt (t : Grensfusietraject) : Bool :=
  let f := t.fusie.alsFusie; let k := t.basis.toekenning; let c := t.basis.concern; let a := t.basis.aandelen
  (f.toegekend k c a fun _ => 0).any fun nominaal => (titel7SchadeloosstellingHoogstens (f.uittreedgroepen k c a.groepen)).any fun door330a =>
    titel7VermogensGenoeg t.basis.vermogens (f.verdwijnend.map (·.nummer)) (t.laatsteRonde.map (·.cijfers)) 0 0 (art2_333g_lid1_bedrag (nominaal - a.nogTeStorten) a.betalingen door330a 0 t.vergoedingenElders)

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

/-- Art. 2:328 en 2:333g: een accountant deed voor deze vennootschap wat nodig is. Of twee nv's dezelfde accountant mogen hebben, hangt niet af van een groepsmaatschappij die de aandelen toekent: die "blijft … buiten beschouwing" (art. 2:333a lid 3). -/
@[artikel "2:333a" 3, artikel "2:333g" 1, artikel "2:333g" 2, artikel "2:333g" 3, artikel "2:328" 3]
def Grensfusietraject.accountantInOrde (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let o := t.onderzoek p
  ((!o.ruil && !t.dekkingNodig) || t.accountants.any fun a => a.basis.partij == p.nummer && (grensEersteAankondiging t.basis.basis.rondes).any (a.deed o · (t.stappen p.nummer).waarderegels (t.houdersVan p.nummer)) && (!t.dekkingNodig || (a.basis.aangewezen && a.basis.verklaartDekking && t.gedekt))) &&
    titel7ZelfdeAccountantMag (t.nederlandsePartijen.map fun q => (q.nummer, q.vorm)) (t.accountants.map (·.basis)) t.basis.gedeeldeAccountant && t.accountantsstukkenLiggen p op

/-! ### De voorbereiding, de verklaring en de akte -/

/-- Art. 2:326 onder d: het voorstel noemt de gevolgen voor houders van stemrechtloze of winstrechtloze aandelen, ook als de buitenlandse partij die heeft. Voor een bv vraagt `Fusie.aandelenvermeldingen` dat al. -/
@[artikel "2:326"]
def Grensfusietraject.bijzondereAandelenVermeld (t : Grensfusietraject) : Bool :=
  t.vereenvoudigd || !t.concern.belangen.any (fun b => t.buitenlands b.van && b.titel7Soort != .gewoon) || t.basis.overAandelen.contains .gevolgenStemOfWinstrechtloos

/-- Art. 2:312–2:314, 2:326–2:328 en 2:333d–2:333g: deze Nederlandse vennootschap had op dag `op` de fusie goed voorbereid: het voorstel, de kennisgeving en de opmerkingen, de toelichting, zes weken toegang, de adviezen, de stukken en de accountant. `hersteld`: tot en met welke dag een verzuim met
opmerkingen en adviezen mag zijn hersteld (`none`: herstel telt niet). -/
@[artikel "2:333d", artikel "2:333e" 1, artikel "2:333e" 2, artikel "2:333f" 1, artikel "2:333f" 6, artikel "2:333f" 7, artikel "2:333g" 2, artikel "2:314" 4]
def Grensfusietraject.voorbereid (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) (hersteld : Option Dag) : Bool :=
  let s := t.stappen p.nummer; let laatste := t.laatsteRonde; let voorstelOp := (titel7RondeVan laatste p.nummer).bind (·.neerlegging.registerdag .voorstel)
  let toelichtingen := t.binnen.metGroep.toelichtingen fun n => t.nederlandse.any fun q => q.nummer == n && t.toelichtingNodig q
  t.binnen.voorstelInOrde op && grensVermeldingenVolledig t.vermeldingen (t.overleg.procedureNodig == some true) t.waarborgenGeboden (laatste.map (·.cijfers)) && t.schadeloosstellingVermeld p.nummer && t.bijzondereAandelenVermeld &&
    titel7StukkenLiggen [(p.nummer, p.vorm)] laatste toelichtingen op && t.toelichtingInOrde p && t.accountantInOrde p op && grensAdresInOrde (t.uittredenKan p.nummer) s.elektronischAdres &&
    grensAdviezenNeergelegd s.adviezen t.concern p.nummer p.vorm voorstelOp hersteld && (t.besluitOp p.nummer).any fun besluit =>
      grensAdviezenGehecht s.adviezen s.opmerkingen t.concern p.nummer (!t.vereenvoudigd && t.toelichtingNodig p) s.heeftOndernemingsraad besluit &&
      s.kennisgeving.volledig s.heeftOndernemingsraad && (titel7RondeVan laatste p.nummer).any (fun r => grensKennisgevingLigt r.neerlegging p.nummer besluit) && grensOpmerkingenNeergelegd s.opmerkingen s.heeftOndernemingsraad besluit hersteld &&
        (t.vereenvoudigd || s.toegang.inOrde (t.toelichtingNodig p) s.heeftOndernemingsraad voorstelOp besluit)

/-- Art. 2:333i lid 1: de dag waarop de fusie gaat werken: bij een verkrijger in een andere lidstaat zegt haar recht dat, en anders is het de dag na de akte (art. 2:318 lid 1). -/
@[artikel "2:333i" 1, artikel "2:318" 1]
def grensVanKracht (naarAndereLidstaat : Bool) (volgensAndereLidstaat akteOp : Option Dag) : Option Dag := if naarAndereLidstaat then volgensAndereLidstaat else akteOp.map titel7VanKracht

/-- Art. 2:333i lid 1 en 2: dit lid van art. 2:318 geldt. Bij een verkrijger in een andere lidstaat gelden lid 1 en 2 niet: geen zes maanden voor een akte, en geen verklaring aan de voet daarvan. -/
@[artikel "2:333i" 1, artikel "2:333i" 2]
def art2_333i_geldt318 (naarAndereLidstaat : Bool) (lid : Nat) : Bool := !(naarAndereLidstaat && (lid == 1 || lid == 2))

/-- **De Duitse wet bepaalt wanneer een fusie naar Duitsland werkt, niet een Nederlandse akte.** In Nederland werkt zij de dag na de akte. -/
theorem art2_333i_lid1_2_vanKracht : grensVanKracht true (some 90) (some 50) = some 90 ∧ grensVanKracht true none (some 50) = none ∧ grensVanKracht false (some 90) (some 50) = some 51 ∧ art2_333i_geldt318 true 1 = false ∧ art2_333i_geldt318 true 2 = false ∧
    art2_333i_geldt318 true 3 = true ∧ art2_333i_geldt318 false 1 = true ∧ art2_333i_geldt318 false 2 = true := by decide

/-- Art. 2:311 lid 2: wie aandelen moet krijgen, krijgt ze. Kent een buitenlandse verkrijger geen nominale waarde, dan is er geen nominaal bedrag dat dat laat zien, en moet voor alle aandelen die worden geruild een verhouding zijn bepaald. Krijgt niemand iets, dan geldt `Fusie.toekenningMag`. -/
@[artikel "2:311" 2, artikel "2:333i" 1]
def Grensfusietraject.toekenningMag (t : Grensfusietraject) (vervallen : Belang → Nat) : Bool :=
  let f := t.fusie.alsFusie; let k := t.basis.toekenning; let c := t.basis.concern; let gs := t.basis.aandelen.groepen
  f.toekenningMag k c t.basis.aandelen vervallen || (t.fusie.naarAndereLidstaat && k == .verkrijger && !f.niemandKrijgtAandelen k c gs vervallen && f.verdwijnend.all fun p =>
    if p.houders.isEmpty then gs.any (·.vennootschap == p.nummer) && gs.all fun g => g.vennootschap != p.nummer || g.verhouding.isSome
    else (f.alleBezit c).all fun b => b.van != p.nummer || f.belangVervaltDoor325 k b || ((titel7GroepVan gs b).bind (·.verhouding)).isSome)

/-- Art. 2:325 en 2:311 lid 2: de ruilverhouding is in orde, als de fusie op dag `vanKracht` gaat werken. Aandelen waarvoor schadeloosstelling is gevraagd, vervallen (art. 2:330a lid 3 en 2:333h lid 2). -/
@[artikel "2:333h" 2, artikel "2:325" 1, artikel "2:325" 2, artikel "2:311" 2]
def Grensfusietraject.ruilInOrde (t : Grensfusietraject) (vanKracht : Dag) : Bool :=
  let f := t.fusie.alsFusie; let k := t.basis.toekenning; let c := t.basis.concern; let vervallen (b : Belang) := f.vervallenDoor330a k c t.basis.uittreders vanKracht b + t.vervallenDoor333h vanKracht b
  !f.afdeling3 k c .ruilverhouding325 || (f.ruilMag k c t.basis.aandelen vervallen t.basis.genoteerd vanKracht && t.toekenningMag vervallen)

/-- Art. 2:333i lid 4: welke stukken er bij de aanvraag van deze vennootschap horen, als de notaris haar op dag `op` ontving: ook een toelichting, verklaring of verslag dat niet hoefde maar er wel is, elk advies dat er toen was, en elke opmerking die telt. -/
@[artikel "2:333i" 4]
def Grensfusietraject.beschikbaar (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Grensbeschikbaar :=
  let s := t.stappen p.nummer; let o := t.onderzoek p; let van := t.accountants.filter (·.basis.partij == p.nummer)
  { toelichting := t.toelichtingNodig p || (t.basis.basis.toelichting p.nummer).schriftelijk, adviezen := (s.adviezen.zipIdx.filter fun (a, _) => a.schriftelijk && a.van.telt t.concern p.nummer && decide (a.ontvangenOp ≤ op)).map (·.2)
    accountantsverklaring := o.ruil || t.dekkingNodig || van.any fun a => a.basis.ruilverhoudingRedelijk.isSome || a.schadeloosstellingRedelijk.isSome || a.basis.verklaartDekking, accountantsverslag := o.ruilverslag || van.any fun a => a.basis.oordeelMededelingen.isSome || a.oordeelSchadeloosstelling.isSome
    opmerkingen := (t.besluitOp p.nummer).elim [] fun d => (s.opmerkingen.zipIdx.filter fun (o, _) => o.telt s.heeftOndernemingsraad d).map (·.2), vergaderingBesloot := (t.besluitVan p.nummer).any fun (_, w) => match w with | .vergadering _ => true | .bestuur _ => false }

/-- Art. 2:333i lid 3 en 5–9 met 2:333ha lid 3: de notaris mag op dag `op` voor deze verdwijnende Nederlandse vennootschap verklaren dat alles in orde is. De verkrijger zit in een andere lidstaat. De voorbereiding en het besluit waren in orde toen hij de aanvraag ontving, of zijn binnen zijn termijn
hersteld (`Grensaanvraag.toetsdag`). Is er een procedure over medezeggenschap, dan is die echt begonnen. -/
@[artikel "2:333i" 3, artikel "2:333i" 5, artikel "2:333i" 6, artikel "2:333i" 7, artikel "2:333i" 9, artikel "2:333ha" 3, artikel "2:333c" 5, artikel "2:333k" 16]
def Grensfusietraject.verklaringMag (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let m := t.overleg; let s := t.stappen p.nummer
  t.fusie.uitgewerkt && t.fusie.naarAndereLidstaat && t.fusie.toegestaan t.basis.toekenning t.groep && t.nederlandse.contains p && t.ruilInOrde (t.vanKrachtElders.getD (op + 1)) && t.schadeloosgesteld p.nummer op &&
    grensVerzetVoorbij t.aangekondigd t.basis.basis.verzetten op && t.overlegBekend && m.begonnen s.mededeling s.heeftVertegenwoordigers op && grensMedezeggenschapVermeld (m.procedureNodig == some true && !m.zonderOnderhandelen op) t.procedureVermeld &&
    s.aanvraag.any fun a => t.voorbereid p (a.toetsdag op) (a.hersteldTot op) && t.besloten p (a.toetsdag op) && a.mag (grensAanvraagstukken (t.beschikbaar p a.ontvangenOp)) op

/-- Art. 2:333i lid 5: wat er op dag `op` aan verzoeken is, voor de vermeldingen in de verklaring. -/
@[artikel "2:333i" 5]
def Grensfusietraject.verzoekenstand (t : Grensfusietraject) (n : Nat) (op : Dag) : Grensverzoekenstand :=
  let us := t.verzoeken n op
  { verkrijgerVoldoet := titel7VerkrijgerVoldoet (((t.fusie.alsFusie.fuserend t.basis.toekenning).map (·.nummer)).filter (· != n)) t.basis.verkrijgerVoldoet, uittreedverzoek := !us.isEmpty
    deskundigenverzoek := t.hoogtebepalingen.any fun x => x.vennootschap == n && decide (x.verzochtOp ≤ op) && us.any (·.houder == x.verzoeker), ruilverzoek := t.ruilbepalingen.any fun x => x.vennootschap == n && decide (x.verzochtOp ≤ op) }

/-- Art. 2:333i lid 3 en 5: de notaris gaf voor deze vennootschap op dag `op` een goede verklaring af. -/
@[artikel "2:333i" 3, artikel "2:333i" 5]
def Grensfusietraject.verklaringGoed (t : Grensfusietraject) (p : Fusiepartij) (v : Grensverklaring) (op : Dag) : Bool := t.verklaringMag p op && v.volledig (t.verzoekenstand p.nummer op) t.aangekondigd

/-- Art. 2:333ia en 2:318 met 2:333ha lid 1: de akte mag op dag `op` worden verleden. De verkrijger is Nederlands. Alle fuserende vennootschappen vroegen de notaris om zijn verklaring, elke Nederlandse deed en besloot alles goed en lichtte haar werknemers in, van elke buitenlandse is er een attest, tijdig
verzet (drie maanden) is voorbij, en de medezeggenschap is zo nodig geregeld. -/
@[artikel "2:333ia" 1, artikel "2:333ia" 2, artikel "2:333ha" 1, artikel "2:318" 1, artikel "2:333k" 11, artikel "2:333k" 16]
def Grensfusietraject.akteMag (t : Grensfusietraject) (op : Dag) : Bool :=
  let m := t.overleg
  t.fusie.uitgewerkt && !t.fusie.naarAndereLidstaat && t.fusie.toegestaan t.basis.toekenning t.groep && t.binnen.voorstelInOrde op && t.nederlandse.all (fun p => let s := t.stappen p.nummer
      t.voorbereid p op (some op) && t.besloten p op && grensVoorbehoudVervuld s.voorbehoud m op && m.begonnen s.mededeling s.heeftVertegenwoordigers op) &&
    t.fusie.partijen.all (fun p => p.soort.nvOfBv || grensAttestBewijst t.attesten p.nummer) && t.ruilInOrde (titel7VanKracht op) && t.binnen.schadeloosgesteld op && titel7AkteMag t.aangekondigd t.basis.basis.verzetten op grensVerzetmaanden &&
    t.overlegBekend && m.vastgesteld t.inStatuten op && (t.fusie.alsFusie.fuserend t.basis.toekenning).all fun p =>
      t.aangevraagdDoor.contains p.nummer && grensInstemmingGedeeld (if t.nederlandse.contains p then (t.beschikbaar p op).vergaderingBesloot else t.vergaderingElders p.nummer) (t.instemming p.nummer)

/-- Art. 2:333ia lid 1: de verklaring aan de voet van de akte is goed: de akte mocht, en er staat in wat erin moet. -/
@[artikel "2:333ia" 1]
def Grensfusietraject.akteverklaringGoed (t : Grensfusietraject) (v : Grensontvangstverklaring) (op : Dag) : Bool := t.akteMag op && v.volledig (!t.fusie.alsFusie.verkrijger.bestaat) (t.overleg.procedureNodig == some true)

/-- Art. 2:333k lid 15: een gewone Nederlandse fusie van een vennootschap die eerder bij fusies over de grens verkrijger was (`eerder`: de dagen waarop die gingen werken) mag op dag `op` in een akte. Binnen vier jaar geldt art. 2:333k ook daarvoor, en moet de medezeggenschap zijn vastgesteld. Bij een
volgende fusie over de grens geldt dat artikel al; bij omzetting en splitsing hoort dezelfde toets in hun eigen traject. -/
@[artikel "2:333k" 15]
def grensVervolgfusieMag (eerder : List Dag) (m : Grensmedezeggenschap) (inStatuten : Option Nat) (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  t.akteMag op && (!eerder.any (grensOpnieuwOnderhandelen · (titel7VanKracht op)) || m.vastgesteld inStatuten op)

/-- Art. 2:329: deze persoon, die bij vennootschap `eigen` hoort, kan de stukken inzien op het adres van `bij` (`Fusie.inzageMeekijker`). Dat kan alleen via een Nederlandse nv of bv. -/
@[artikel "2:329"]
def Grensfusie.inzageMeekijker (f : Grensfusie) (t : Fusietoekenning) (c : Concern) (eigen : Fusiepartij) (bij : Nat) (m : Titel7Meekijker) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  !f.partijen.any (fun p => p.nummer == eigen.nummer && !p.soort.nvOfBv) && f.alsFusie.inzageMeekijker t c eigen bij m neergelegd akteOp op

/-- Art. 2:333ia lid 3 met 2:318 lid 3: de verkrijger liet de fusie goed inschrijven, en gaf "binnen acht dagen na het verlijden van de akte" van elke verdwijnende vennootschap haar register en inschrijvingsnummer op. -/
@[artikel "2:333ia" 3, artikel "2:318" 3]
def Grensfusie.opgaveGedaan (f : Grensfusie) (akteOp : Dag) (i : Titel7Inschrijving) (registers : List (Nat × String × String)) (opgaveOp : Option Dag) : Bool :=
  f.alsFusie.ingeschreven akteOp i && binnenTermijn akteOp (.dagen 8) opgaveOp && f.alsFusie.verdwijnend.all fun p => (registers.lookup p.nummer).any fun (register, nummer) => register != "" && nummer != ""

/-- Art. 2:333i lid 10: de verklaring is neergelegd en gedeeld met het register van de lidstaat van de verkrijger. -/
@[artikel "2:333i" 10]
def Grensfusie.verklaringGedeeld (f : Grensfusie) (neergelegdOp : Option Dag) (gedeeldMet : List String) : Bool := grensVerklaringGedeeld neergelegdOp (f.verkrijgend.toList.map (·.2.1)) gedeeldMet

/-- Art. 2:333j lid 1: elke verdwijnende vennootschap is in haar eigen register doorgehaald, na de mededeling van het register van de verkrijger. -/
@[artikel "2:333j" 1]
def Grensfusie.doorgehaald (f : Grensfusie) (r : Grensregistergang) : Bool := r.inOrde (f.alsFusie.verdwijnend.map (·.nummer))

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
  { heeftOndernemingsraad := false, kennisgeving := ⟨[.aandeelhouders, .schuldeisers, .werknemers], true, true⟩, opmerkingen := [], toelichting := grensToelichting, toegang := ⟨kring, kring⟩, adviezen := [], elektronischAdres := some "fusie@voorbeeld.nl"
    voorbehoud := none, waarderegels := [], heeftVertegenwoordigers := false, mededeling := ⟨[], []⟩, aanvraag := some (grensAanvraag (Datum.nr ⟨2026, 11, 16⟩)) }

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
    uittreders := [], hoogtebepalingen := [], ruilbepalingen := [], medezeggenschap := { grensMedezeggenschap with werkgevers := [⟨1, [], none, grensOrgaan 0 3, 200, 0⟩, ⟨2, [(Datum.nr ⟨2026, 8, 1⟩, 50)], some 500, grensOrgaan 0 3, 50, 0⟩] }, procedureVermeld := false, inStatuten := none
    vanKrachtElders := none, attesten := [], instemming := fun _ => [.besluitVergadering], vergaderingElders := fun _ => true, aangevraagdDoor := [] }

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
    mag { g with adviezen := [⟨.werknemersvereniging [2], true, Datum.nr ⟨2026, 9, 9⟩, some (Datum.nr ⟨2026, 9, 9⟩), false⟩] } = false ∧ mag { g with opmerkingen := [⟨.werknemers, Datum.nr ⟨2026, 10, 6⟩, none, true, false⟩] } = false ∧ mag { g with opmerkingen := [⟨.werknemers, Datum.nr ⟨2026, 10, 7⟩, none, true, false⟩] } = true ∧ mag { g with aanvraag := none } = false ∧ mag { g with heeftOndernemingsraad := true } = false := by decide +kernel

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

/-- **Zonder oordeel van de accountant of bedrag in het voorstel komt er geen verklaring.** De accountant van de Duitse partij valt onder het Duitse recht. Is er een procedure over medezeggenschap, dan staat die in het voorstel, vermelden de vennootschappen dat zij is begonnen, en is zij dat ook echt: er is een
onderhandelingsgroep en de werknemers zijn ingelicht. Is niet bekend hoeveel werknemers er waren, dan kan de notaris niet zeggen of de procedure nodig is. -/
theorem art2_333g_333k_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieVoorbeeld; let mag (t : Grensfusietraject) := t.verklaringMag grensBv nov; let ongelijk := { t.medezeggenschap with recht := ⟨grensOrgaan 0 3, false⟩ }
    let weten (k : Grenswerknemerskring) := fun (_ : Nat) => { grensStappen with mededeling := ⟨[(k, nov)], []⟩ }; let begonnen := { t with medezeggenschap := ongelijk, procedureVermeld := true, vermeldingen := .medezeggenschap :: t.vermeldingen, stappen := weten .werknemers }
    mag { t with accountants := [] } = false ∧ mag { t with accountants := [grensAccountant 2 72] } = true ∧ mag { t with accountants := [{ grensAccountant 2 72 with schadeloosstellingRedelijk := none }] } = false ∧ mag { t with vermeldingen := grensVermeldingen } = false ∧
    mag { t with vermeldingen := t.vermeldingen.filter (· != .tijdschema) } = false ∧ mag { t with waarborgenGeboden := true } = false ∧ mag { t with medezeggenschap := { t.medezeggenschap with werkgevers := [] } } = false ∧
    mag begonnen = true ∧ mag { begonnen with vermeldingen := t.vermeldingen } = false ∧ mag { begonnen with procedureVermeld := false } = false ∧ mag { begonnen with stappen := t.stappen } = false ∧ mag { begonnen with stappen := weten .vertegenwoordigers } = false ∧
    mag { begonnen with medezeggenschap := { ongelijk with groep := none } } = false ∧ mag { t with medezeggenschap := { t.medezeggenschap with werkgevers := t.medezeggenschap.werkgevers.map fun (w : Grenswerkgever) => { w with tellingen := [] } } } = false := by decide +kernel

/-- **Zien alle vergaderingen van onderhandelen af, dan valt er niets te vermelden over een procedure die begon.** De werknemers moeten die keuze wel horen. -/
theorem art2_333i_lid3_afzien : let nov := Datum.nr ⟨2026, 11, 16⟩; let okt := Datum.nr ⟨2026, 10, 13⟩; let t := grensfusieVoorbeeld; let w : List Grenswerkgever := [⟨1, [], none, grensOrgaan 0 3, 200, 0⟩, ⟨2, [], none, grensOrgaan 1 3, 50, 50⟩]
    let x := { t with medezeggenschap := { t.medezeggenschap with werkgevers := w, vergaderingenZienAf := [(1, okt), (2, okt)], groep := none }, vermeldingen := .medezeggenschap :: t.vermeldingen, stappen := fun _ => { grensStappen with mededeling := ⟨[(.werknemers, okt)], []⟩ } }
    x.verklaringMag grensBv nov = true ∧ { x with stappen := t.stappen }.verklaringMag grensBv nov = false ∧ { x with medezeggenschap := { x.medezeggenschap with vergaderingenZienAf := [(1, okt)] } }.verklaringMag grensBv nov = false := by decide +kernel

/-- **Een opmerking die bleef liggen of een vergeten verslag houdt de fusie niet voorgoed tegen, als de notaris tijd geeft voor herstel.** Hij ontving de aanvraag op 16 november en geeft tot 1 december; op 20 november wordt het goedgemaakt. Zonder die tijd, of op 2 december, komt er geen verklaring. -/
theorem art2_333i_lid6_herstelTraject : let nov := Datum.nr ⟨2026, 11, 16⟩; let dec := Datum.nr ⟨2026, 12, 1⟩; let okt := Datum.nr ⟨2026, 10, 6⟩; let a := grensAanvraag nov; let v := Titel7Stuk.accountant (.verslag 2)
    let opm (tot : Option Dag) (neer : Dag) (op : Dag) := { grensfusieVoorbeeld with stappen := fun _ => { grensStappen with opmerkingen := [⟨.werknemers, okt, some neer, true, false⟩], aanvraag := some { a with hersteltermijnTot := tot, stukken := .opmerking 0 :: a.stukken } } }.verklaringMag grensBv op
    let later (d : Dag) (r : Titel7Ronde) : Titel7Ronde := { r with neerlegging := { r.neerlegging with opKantoor := r.neerlegging.opKantoor.filter (· != v), aanvullingen := [⟨d, [], [v]⟩] } }
    let stuk (tot : Option Dag) (d op : Dag) := { grensfusieMet fun b => { b with rondes := [[grensRonde 1, later d (grensRonde 2)]] } with stappen := fun _ => { grensStappen with aanvraag := some { a with hersteltermijnTot := tot } } }.verklaringMag grensBv op
    opm none okt nov = true ∧ opm none (nov + 4) (nov + 4) = false ∧ opm (some dec) (nov + 4) (nov + 4) = true ∧ opm (some dec) (nov + 4) (nov + 3) = false ∧ opm (some dec) (dec + 1) (dec + 1) = false ∧
    stuk none nov nov = true ∧ stuk none (nov + 4) (nov + 4) = false ∧ stuk (some dec) (nov + 4) (nov + 4) = true ∧ stuk (some dec) (nov + 4) (nov + 3) = false ∧ stuk (some dec) (dec + 1) (dec + 1) = false := by decide +kernel

/-- **Alle opmerkingen gaan naar de notaris, niet één ervan**, en ook het advies van een medezeggenschapsraad, als dat op kantoor ligt. Een brief van de ondernemingsraad hoort aan de toelichting vast. -/
theorem art2_333i_lid4_stukkenTraject : let nov := Datum.nr ⟨2026, 11, 16⟩; let okt := Datum.nr ⟨2026, 10, 6⟩; let a := grensAanvraag nov; let o (k : Grenskring) (vast : Bool) : Grensopmerking := ⟨k, okt, some okt, true, vast⟩; let raad (d : Option Dag) : Grensadvies := ⟨.medezeggenschapsraad [2], true, okt, d, false⟩
    let mag (s : Grensstappen) (stukken : List Grensaanvraagstuk) := { grensfusieVoorbeeld with stappen := fun _ => { s with aanvraag := some { a with stukken := stukken ++ a.stukken } } }.verklaringMag grensBv nov; let g := grensStappen; let twee := { g with opmerkingen := [o .schuldeisers false, o .werknemers false] }
    let kring := [(Grenskring.aandeelhouders, Datum.nr ⟨2026, 9, 1⟩), (.ondernemingsraad, Datum.nr ⟨2026, 9, 1⟩)]
    let or (vast : Bool) := { g with heeftOndernemingsraad := true, kennisgeving := ⟨[.aandeelhouders, .schuldeisers, .ondernemingsraad], true, true⟩, toegang := ⟨kring, kring⟩, opmerkingen := [o .ondernemingsraad vast] }
    mag twee [.opmerking 0, .opmerking 1] = true ∧ mag twee [.opmerking 0] = false ∧ mag twee [.opmerking 1] = false ∧ mag { g with adviezen := [raad (some okt)] } [.advies 0] = true ∧ mag { g with adviezen := [raad (some okt)] } [] = false ∧
    mag { g with adviezen := [raad none] } [.advies 0] = false ∧ mag (or true) [.opmerking 0] = true ∧ mag (or false) [.opmerking 0] = false := by decide +kernel

/-- **Ook een buitenlandse partij telt mee waar het voorstel over alle partijen gaat.** Heeft de Duitse partij aandelen zonder stem, dan noemt het voorstel de gevolgen. Haar cijfers mogen naar Nederlands recht oud zijn, maar hun dag staat erin; bij de Nederlandse bv houden zulke oude cijfers alles tegen. Een
certificaat van de GmbH geeft geen recht op inzage, al zou zij volgens de regels voor de nv meetellen. -/
theorem art2_326_329_buitenlands : let nov := Datum.nr ⟨2026, 11, 16⟩; let oud := Datum.nr ⟨2025, 6, 30⟩; let sep := Datum.nr ⟨2026, 9, 1⟩; let t := grensfusieVoorbeeld; let f := t.fusie
    let stemloos := grensfusieMet fun b => { b with concern := { b.concern with belangen := { houder := 8, van := 1, lidOfAandeelhouder := true, stemrecht := .statutairStemloosBv } :: b.concern.belangen } }
    let oude (wie : Nat) (r : Titel7Ronde) : Titel7Ronde := if r.cijfers.partij == wie then { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with eindeLaatsteVastgesteld := some oud } } } else r
    let cijfers (wie : Nat) (ms : List Grensfusievermelding) := { grensfusieMet fun b => { b with rondes := [[oude wie (grensRonde 1), oude wie (grensRonde 2)]] } with vermeldingen := ms ++ t.vermeldingen }.verklaringMag grensBv nov
    let gmbh := fusiePartij 1 .naamlozeVennootschap [8]; let c := Titel7Meekijker.certificaathouderNv true
    stemloos.verklaringMag grensBv nov = false ∧ { stemloos with basis := { stemloos.basis with overAandelen := .gevolgenStemOfWinstrechtloos :: stemloos.basis.overAandelen } }.verklaringMag grensBv nov = true ∧
    cijfers 1 [.cijfersVan 1 oud] = true ∧ cijfers 1 [] = false ∧ cijfers 2 [.cijfersVan 2 oud] = false ∧
    f.inzageMeekijker .verkrijger ⟨[], []⟩ gmbh 1 c sep none sep = false ∧ f.alsFusie.inzageMeekijker .verkrijger ⟨[], []⟩ gmbh 1 c sep none sep = true ∧ f.inzageMeekijker .verkrijger ⟨[], []⟩ grensBv 2 (.inBv (.certificaathouder true)) sep none sep = true := by decide +kernel

/-- **Een Duitse GmbH hoeft geen nominaal bedrag op te geven, een bv die verkrijgt wel.** Dan moet wel vaststaan hoeveel aandelen iedereen krijgt. -/
theorem art2_325_zonderNominaal : let nov := Datum.nr ⟨2026, 11, 16⟩; let zonder (t : Grensfusietraject) (ruil : Option (Nat × Nat)) : Grensfusietraject := { t with basis := { t.basis with aandelen := { t.basis.aandelen with nominaalToegekend := none, groepen := [{ vennootschap := 2, soort := .gewoon, ruil, nominaalNieuw := none }] } } }
    (zonder grensfusieVoorbeeld (some (1, 1))).verklaringMag grensBv nov = true ∧ (zonder grensfusieVoorbeeld none).verklaringMag grensBv nov = false ∧ (zonder grensfusieVoorbeeld (some (0, 1))).verklaringMag grensBv nov = false := by decide +kernel

/-- **Ook na een nieuw voorstel telt alleen een koers van voor de allereerste aankondiging.** Het eerste voorstel was van 1 juni, het tweede van 1 september. Een koers van augustus deugt dan niet. De eigen regels van de statuten gelden ook hier. -/
theorem art2_333g_lid2_traject : let nov := Datum.nr ⟨2026, 11, 16⟩; let jun := Datum.nr ⟨2026, 6, 1⟩; let eerst (r : Titel7Ronde) : Titel7Ronde := { r with aankondiging := r.aankondiging.map fun (a : Titel7Aankondiging) => { a with op := jun } }; let nu := [grensRonde 1, grensRonde 2]
    let mag (rs : List (List Titel7Ronde)) (d : Dag) := { grensfusieMet fun b => { b with rondes := rs } with accountants := [{ grensAccountant 2 72 with waarderingen := [.marktprijs d] }] }.verklaringMag grensBv nov; let st : Grenswaarderegel := ⟨.ruilverhouding, none⟩
    let eigen (g : List Grenswaarderegel) := { grensfusieVoorbeeld with accountants := [{ grensAccountant 2 72 with gevolgd := g }], stappen := fun _ => { grensStappen with waarderegels := [st] } }.verklaringMag grensBv nov
    mag [nu] (jun + 70) = true ∧ mag [nu.map eerst, nu] (jun + 70) = false ∧ mag [nu.map eerst, nu] (jun - 1) = true ∧ eigen [st] = true ∧ eigen [] = false := by decide +kernel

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

/-- **Betaalt de Duitse partij later, dan hoeft de notaris de maand voor verzoeken niet af te wachten.** Op 20 oktober, een week na het besluit, kan hij dan al verklaren. Anders moet hij wachten, ook als er nog niets is gevraagd. -/
theorem art2_333i_lid5_nietWachten : let okt := Datum.nr ⟨2026, 10, 20⟩; let t := grensfusieVoorbeeld; let met (door : List Nat) := { t with basis := { t.basis with verkrijgerVoldoet := door }, stappen := fun _ => { grensStappen with aanvraag := some (grensAanvraag okt) } }.verklaringMag grensBv okt
    met [1] = true ∧ met [] = false ∧ met [2] = false := by decide +kernel

/-- **Een verkrijger die nog niet bestaat, kan niemand oproepen.** Richten de partijen samen een nieuwe GmbH op, dan hoeft alleen de eigen vennootschap in het geding te komen. Bestaat de verkrijger al, dan hoort zij erbij. Een verzoek van morgen telt vandaag nog niet. -/
theorem art2_333h_lid4_oproepen : let nov := Datum.nr ⟨2026, 11, 13⟩; let x : Grensdeskundigenbepaling Nat := { grensBepaling (some 180) with verzochtOp := nov, opgeroepen := [2] }; let t := grensfusieUittreder (nov - 1) 0 [] [x]
    let nieuw := { t with fusie := { t.fusie with verkrijger := .nieuw 4 (.buitenlandseKapitaalvennootschap true) "Duitsland" false } }
    t.vorderingen 2 nov = [(none, 0)] ∧ nieuw.vorderingen 2 nov = [(some 3600, 0)] ∧ nieuw.vorderingen 2 (nov - 1) = [(some 3000, 0)] ∧ (nieuw.verzoekenstand 2 nov).deskundigenverzoek = true ∧ (nieuw.verzoekenstand 2 (nov - 1)).deskundigenverzoek = false := by decide +kernel

/-- Bv 2 heeft een dochter, bv 3, die 20 aandelen in haar heeft. Niemand stemde tegen. -/
def grensfusieDochterHoudt : Grensfusietraject :=
  let t := grensfusieMet fun b => { b with
    concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨2, 100, 0, 0, 100⟩, ⟨3, 100, 0, 0, 100⟩], [fusieAandelen 3 .gewoon 20, fusieAandelen 10 .gewoon 80, { houder := 2, van := 3, lidOfAandeelhouder := true, stemmen := 100 }]⟩
    besluit := fun _ => { grensBesluit with stemming := { voor := 80, uitgebracht := 80, vertegenwoordigd := 80, geplaatst := 80 } } }
  { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [3, 10]], .partij 1⟩ }

/-- **Wie niet mag stemmen, kan ook niet tegenstemmen, en mag er daarom altijd uit.** Dat geldt ook voor een dochter met aandelen in haar moeder: voor die aandelen kan niemand stemmen (art. 2:24d). Persoon 10 kon wel stemmen, en krijgt niets. De notaris wacht de maand dus af, ook al stemde niemand tegen. -/
theorem art2_333h_lid1_zonderStem : let nov := Datum.nr ⟨2026, 11, 13⟩; let t := grensfusieDochterHoudt; let u (h : Nat) := { t with uittreders := [{ grensUittreder (some nov) with houder := h, stemdeTegen := false }] }
    ((u 3).verzoeken 2 nov).length = 1 ∧ (u 10).verzoeken 2 nov = [] ∧ t.uittredenVoorbij 2 nov = false ∧ t.uittredenVoorbij 2 (nov + 1) = true ∧
    { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [10]], .partij 1⟩ }.uittredenVoorbij 2 nov = true := by decide +kernel

/-- **Betaalt de verkrijger later, dan staat in de verklaring wat er nog loopt.** -/
theorem art2_333i_lid5_vermelding : let nov := Datum.nr ⟨2026, 11, 16⟩; let vr := Datum.nr ⟨2026, 11, 13⟩; let t := { grensfusieUittreder vr 0 [1] [{ grensBepaling none with verzochtOp := vr }] with ruilbepalingen := [grensBepaling none] }; let v : Grensverklaring := ⟨true, true, true, true, some (Datum.nr ⟨2026, 12, 1⟩), true⟩
    t.verzoekenstand 2 nov = ⟨true, true, true, true⟩ ∧ t.verklaringGoed grensBv v nov = true ∧ t.verklaringGoed grensBv { v with uittreedverzoek := false } nov = false ∧ t.verklaringGoed grensBv { v with deskundigenverzoek := false } nov = false ∧ t.verklaringGoed grensBv { v with ruilverzoek := false } nov = false ∧
    { t with ruilbepalingen := [{ grensBepaling none with verzochtOp := nov + 1 }] }.verzoekenstand 2 nov = ⟨true, true, true, false⟩ := by decide +kernel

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

/-- **Niemand krijgt geld voor aandelen die hij niet heeft.** Persoon 10 heeft 80 aandelen; vraagt hij voor 500, dan krijgt hij voor 80. Persoon 77 is geen aandeelhouder. En voor aandeelhouders van de Duitse partij geldt het Duitse recht. -/
theorem art2_333h_lid7_grenzen : let nov := Datum.nr ⟨2026, 11, 16⟩; let x : Grensdeskundigenbepaling (Nat × Nat) := { grensBepaling (some (6, 5)) with verzoeker := 10 }; let t := { grensfusieVoorbeeld with ruilbepalingen := [x] }; let krijgt (v h n : Nat) := t.bijbetaling v h .gewoon "" n 100 nov
    krijgt 2 10 80 = some 1600 ∧ krijgt 2 10 500 = some 1600 ∧ krijgt 2 10 5 = some 100 ∧ krijgt 2 77 80 = some 0 ∧ krijgt 1 8 80 = some 0 ∧ t.bijbetaling 2 10 .gewoon "" 80 100 (Datum.nr ⟨2026, 11, 1⟩) = some 0 := by decide +kernel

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
    stappen := fun _ => { grensStappen with toelichting := ⟨[], none, [], false, false, [], none⟩, toegang := ⟨[], []⟩, aanvraag := some { grensAanvraag (Datum.nr ⟨2026, 10, 13⟩) with stukken := [.voorstel, .aantalWerknemers, .dochters, .overheidsinstanties] } } }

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

/-- **Heeft de beurs-nv aandelen A en B, dan noemt het voorstel voor allebei een bedrag**, en niet voor een aandeel zonder letter dat er niet is. -/
theorem art2_333d_f_aanduidingen : let nov := Datum.nr ⟨2026, 11, 16⟩; let g (a : String) : Titel7Aandelengroep := { vennootschap := 2, soort := .gewoon, aanduiding := a, ruil := some (1, 1), nominaalNieuw := some 100 }; let t := { grensfusieBeurs with basis := { grensfusieBeurs.basis with aandelen := { grensfusieBeurs.basis.aandelen with groepen := [g "A", g "B"] } } }
    let p := fusiePartij 2 .naamlozeVennootschap []; let met (as : List String) := { t with vermeldingen := as.map (fun a => Grensfusievermelding.schadeloosstelling 2 .gewoon a 150) ++ grensVermeldingen }.verklaringMag p nov
    met ["A", "B"] = true ∧ met ["A"] = false ∧ met ["B"] = false ∧ met [] = false := by decide +kernel

/-- De Duitse GmbH 1 gaat op in de Nederlandse vennootschap 2, een bv of nv. -/
def grensfusieNaarNederland (vorm : Rechtsvorm) : Grensfusietraject :=
  let fusie : Grensfusie := ⟨[grensDuits 1 [8], grensNederlands 2 vorm [9, 10]], .partij 2⟩; let t := grensfusieMet fun b => { b with besluit := fun _ => { grensBesluit with vorm }, voorstel := { b.voorstel with vermeldingen := fusie.alsFusie.vermeldingen fusieVoorstelKaal } }
  { t with fusie, vermeldingen := grensVermeldingen, attesten := [⟨1, true, true, true⟩], aangevraagdDoor := [1, 2], basis := { t.basis with overAandelen := [.ruilverhouding, .winstVanaf 2, .winstMate 2], aandelen := { fusieAandelenKaal with nominaalToegekend := some 10000 } } }

/-- **Komt een GmbH naar Nederland, dan is het attest uit Duitsland genoeg bewijs, en komt er een gewone akte.** Zonder attest niet, en ook niet zonder het besluit van beide vergaderingen, zolang de vergadering haar goedkeuring over de medezeggenschap nog voorbehoudt, of tijdens verzet uit de derde maand. De akte kan tot zes maanden na de
aankondiging. Een verklaring van art. 2:333i is er niet, en niemand kan uittreden. -/
theorem art2_333ia_heleWeg : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieNaarNederland .beslotenVennootschap; let maart := Datum.nr ⟨2027, 3, 1⟩
    t.akteMag nov = true ∧ { t with attesten := [] }.akteMag nov = false ∧ { t with instemming := fun _ => [] }.akteMag nov = false ∧ { t with vergaderingElders := fun _ => false }.akteMag nov = false ∧
    { t with vergaderingElders := fun _ => false, instemming := fun n => if n == 1 then [.goedgekeurdVoorstel] else [.besluitVergadering] }.akteMag nov = true ∧ { t with stappen := fun _ => { grensStappen with voorbehoud := some ⟨none, false⟩ } }.akteMag nov = false ∧
    { t with stappen := fun _ => { grensStappen with voorbehoud := some ⟨some nov, false⟩ } }.akteMag nov = true ∧ { t with stappen := fun _ => { grensStappen with aanvraag := none, elektronischAdres := none } }.akteMag nov = true ∧
    { t with basis := { t.basis with basis := { t.basis.basis with verzetten := [{ ingediend := nov }] } } }.akteMag nov = false ∧ t.akteMag maart = true ∧ t.akteMag (maart + 1) = false ∧ t.akteMag (Datum.nr ⟨2026, 10, 12⟩) = false ∧
    t.verklaringMag (fusiePartij 2 .beslotenVennootschap [9, 10]) nov = false ∧ t.uittredenKan 2 = false := by decide +kernel

/-- **Is de medezeggenschap nog niet geregeld, dan komt er geen akte.** Kent Duitsland werknemerscommissarissen en Nederland niet, dan moeten de referentievoorschriften of een overeenkomst vaststaan, met het goede aantal zetels in de statuten, en moeten de werknemers de uitslag weten. Ook de verklaring bij de akte
zegt dat. Praten zij zes maanden zonder resultaat, dan staat de medezeggenschap een akte daarna niet meer in de weg. Maar dan zijn
meestal ook de zes maanden van art. 2:318 lid 1 voorbij: hier kan het alleen nog omdat er verzet was dat pas in maart werd ingetrokken. -/
theorem art2_333ia_medezeggenschap : let nov := Datum.nr ⟨2026, 11, 16⟩; let sep := Datum.nr ⟨2026, 9, 20⟩; let w : List (Grenswerknemerskring × Dag) := [(.werknemers, sep)]
    let t := { grensfusieNaarNederland .beslotenVennootschap with vermeldingen := .medezeggenschap :: grensVermeldingen, inStatuten := some 1, stappen := fun _ => { grensStappen with mededeling := ⟨w, w⟩ } }
    let m := { t.medezeggenschap with werkgevers := [⟨1, [], none, grensOrgaan 1 3, 200, 200⟩, ⟨2, [], none, grensOrgaan 0 3, 50, 0⟩] }; let klaar := { t with medezeggenschap := { m with referentieafspraak := grensReferentieafspraak sep } }; let v : Grensontvangstverklaring := ⟨⟨true, true, true⟩, false, true⟩
    let sept := Datum.nr ⟨2026, 9, 1⟩; let praten := { t with medezeggenschap := { m with groep := some (grensGroep sept (some sept)) }, inStatuten := none }; let maart := Datum.nr ⟨2027, 3, 1⟩
    { t with medezeggenschap := m }.akteMag nov = false ∧ klaar.akteMag nov = true ∧ { klaar with inStatuten := none }.akteMag nov = false ∧ { klaar with inStatuten := some 2 }.akteMag nov = false ∧ klaar.akteverklaringGoed v nov = true ∧
    klaar.akteverklaringGoed { v with medezeggenschap := false } nov = false ∧ { klaar with medezeggenschap := { klaar.medezeggenschap with structuur := none } }.akteMag nov = false ∧ { klaar with stappen := fun _ => { grensStappen with mededeling := ⟨w, []⟩ } }.akteMag nov = false ∧
    { klaar with stappen := fun _ => { grensStappen with mededeling := ⟨w, w⟩, voorbehoud := some ⟨some (sep - 1), false⟩ } }.akteMag nov = false ∧ { klaar with stappen := fun _ => { grensStappen with mededeling := ⟨w, w⟩, voorbehoud := some ⟨some sep, false⟩ } }.akteMag nov = true ∧
    praten.akteMag maart = false ∧ praten.akteMag (maart + 1) = false ∧ praten.overleg.vastgesteld none (maart + 1) = true ∧
    { praten with basis := { praten.basis with basis := { praten.basis.basis with verzetten := [{ ingediend := nov, stand := .ingetrokken (maart + 1) }] } } }.akteMag (maart + 1) = true := by decide +kernel

/-- **De notaris verklaart op aanvraag van alle fuserende vennootschappen**, ook de Duitse. En bij twee verdwijnende vennootschappen moeten beide registers de doorhaling krijgen. -/
theorem art2_333ia_lid1_aanvraag : let nov := Datum.nr ⟨2026, 11, 16⟩; let t := grensfusieNaarNederland .beslotenVennootschap; let k (n : Nat) : Grensdoorhaling := ⟨n, some 10, true, some 11, true⟩; let f : Grensfusie := ⟨[grensDuits 1 [8], grensDuits 3 [7], grensNederlands 2 .beslotenVennootschap [9]], .partij 2⟩
    t.akteMag nov = true ∧ { t with aangevraagdDoor := [2] }.akteMag nov = false ∧ { t with aangevraagdDoor := [1] }.akteMag nov = false ∧ f.doorgehaald ⟨10, [k 1, k 3]⟩ = true ∧ f.doorgehaald ⟨10, [k 1]⟩ = false ∧ f.doorgehaald ⟨10, [k 3]⟩ = false := by decide +kernel

/-- **Ook de aandeelhouder van de bv die overneemt, kan de ruil te duur vinden.** Bepalen de deskundigen één nieuw aandeel voor twee Duitse in plaats van één voor één, dan krijgt persoon 9 voor zijn 20 aandelen van 15 euro 100 euro. Zes voor vijf is voor hem slechter, en verandert niets. -/
theorem art2_333h_lid6_toekennend : let nov := Datum.nr ⟨2026, 11, 16⟩; let n := grensfusieNaarNederland .beslotenVennootschap; let b := n.basis
    let t : Grensfusietraject := { n with basis := { b with
      aandelen := { b.aandelen with groepen := [{ vennootschap := 1, soort := .gewoon, ruil := some (1, 1) }] }
      basis := { b.basis with concern := { b.basis.concern with belangen := { houder := 8, van := 1, lidOfAandeelhouder := true, aantal := some 100 } :: b.basis.concern.belangen } } } }
    let krijgt (u : Nat × Nat) (van : Option (Nat × Titel7Aandeelsoort × String)) (h : Nat) := { t with ruilbepalingen := [{ grensBepaling (some u) with ruilVan := van }] }.bijbetalingToekennend 1 .gewoon "" h .gewoon "" 15 nov; let duits := some (1, Titel7Aandeelsoort.gewoon, "")
    krijgt (1, 2) duits 9 = some 100 ∧ krijgt (1, 2) duits 10 = some 400 ∧ krijgt (6, 5) duits 9 = some 0 ∧ krijgt (1, 2) none 9 = some 0 ∧ krijgt (1, 2) duits 77 = some 0 ∧ n.bijbetalingToekennend 1 .gewoon "" 9 .gewoon "" 15 nov = none ∧
    grensfusieVoorbeeld.bijbetalingToekennend 2 .gewoon "" 8 .gewoon "" 15 nov = some 0 := by decide +kernel

/-- **Wie binnen vier jaar na een fusie over de grens opnieuw fuseert, ook gewoon in Nederland, moet eerst de medezeggenschap regelen.** Was de eerdere fusie langer geleden, dan gelden alleen de gewone regels. -/
theorem art2_333k_lid15_traject : let okt := Datum.nr ⟨2026, 10, 2⟩; let t := fusieVennootschapsvoorbeeld; let m := grensMedezeggenschap; let mag (eerder : List Dag) (m : Grensmedezeggenschap) := grensVervolgfusieMag eerder m (some 1) t okt
    t.akteMag okt = true ∧ mag [] m = true ∧ mag [Datum.nr ⟨2024, 1, 1⟩] m = false ∧ mag [Datum.nr ⟨2024, 1, 1⟩] { m with referentieafspraak := grensReferentieafspraak (okt - 5) } = true ∧ mag [Datum.nr ⟨2022, 10, 3⟩] m = false ∧ mag [Datum.nr ⟨2022, 10, 2⟩] m = true := by decide +kernel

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
    fusie := ⟨[grensDuits 1 [8], grensNederlands 2 .beslotenVennootschap [5]], .partij 2⟩, groep := some (.nederlands .beslotenVennootschap), aangevraagdDoor := [1, 2, 5], accountants := [grensAccountant 2 72, grensAccountant 5 75], personeel := [⟨2, 50, 1⟩, ⟨5, 3, 1⟩]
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

/-- **Zijn de moeder en haar dochter allebei een nv, dan mogen zij dezelfde accountant hebben**: de moeder die de aandelen toekent, telt voor die regel niet mee. Verkrijgt een bv en geeft haar moeder-nv de aandelen, dan is er geen verklaring over de dekking: "alleen" een verkrijgende nv heeft die nodig. Bij een fusie in
Nederland is zij er dan wel. -/
theorem art2_333a_lid3_accountant : let nov := Datum.nr ⟨2026, 11, 16⟩; let juni := Datum.nr ⟨2026, 6, 30⟩; let nv := Rechtsvorm.naamlozeVennootschap; let t := grensfusieMoeder; let b := t.basis
    let met (dochter : Rechtsvorm) : Grensfusietraject := { t with fusie := ⟨[grensDuits 1 [8], grensNederlands 2 dochter [5]], .partij 2⟩, groep := some (.nederlands nv), basis := { b with basis := { b.basis with toekenning := .groepsmaatschappij (fusiePartij 5 nv [4, 6]) } } }
    let a (n : Nat) := let x := grensAccountant n 72; { x with basis := { x.basis with verklaartDekking := true } }; let metCijfers (r : Titel7Ronde) : Titel7Ronde := { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with eindeLaatsteVastgesteld := some juni } } }; let x := met nv
    let samen : Grensfusietraject := { x with accountants := [a 2, a 5], basis := { x.basis with vermogens := [⟨1, 10000, juni, true⟩], basis := { x.basis.basis with rondes := x.basis.basis.rondes.map (·.map metCijfers) } } }
    samen.accountantInOrde (fusiePartij 2 nv [5]) nov = true ∧ titel7ZelfdeAccountantMag (samen.nederlandse.map fun q => (q.nummer, q.vorm)) (samen.accountants.map (·.basis)) none = false ∧ samen.dekkingNodig = true ∧
    (met .beslotenVennootschap).dekkingNodig = false ∧ (met .beslotenVennootschap).fusie.alsFusie.dekkingsverklaringNodig (met .beslotenVennootschap).basis.toekenning = true := by decide +kernel

/-- **Doet er een Europese coöperatieve vennootschap mee, dan zegt dit model altijd nee.** Haar weg is niet uitgewerkt (zie de kop), en mag dus niet per ongeluk slagen, ook niet als twee buitenlandse coöperaties haar oprichten. -/
theorem art2_333c_lid2_nietUitgewerkt (t : Grensfusietraject) (p : Fusiepartij) (op : Dag) (h : (∃ q ∈ t.fusie.partijen, q.soort = .europeseCooperatie) ∨ ∃ n l i, t.fusie.verkrijger = .nieuw n .europeseCooperatie l i) : t.verklaringMag p op = false ∧ t.akteMag op = false := by
  have hu : t.fusie.uitgewerkt = false := by
    rw [Bool.eq_false_iff]
    intro hw
    simp only [Grensfusie.uitgewerkt, List.all_eq_true] at hw
    rcases h with ⟨q, hq, hs⟩ | ⟨n, l, i, hv⟩
    · exact absurd (hw q.soort (List.mem_append_left _ (List.mem_map_of_mem hq))) (by simp [hs])
    · exact absurd (hw .europeseCooperatie (List.mem_append_right _ (by simp [Grensfusie.verkrijgend, hv]))) (by simp)
  exact ⟨by simp [Grensfusietraject.verklaringMag, hu], by simp [Grensfusietraject.akteMag, hu]⟩

/-- **Verder dan de vraag met wie zij mag fuseren, komt zij dus niet.** -/
theorem art2_333c_lid2_welToegestaan : let co : Grensvennootschap := { grensDuits 1 [] with soort := .buitenlandseCooperatie true }; let f : Grensfusie := ⟨[co, { co with nummer := 3 }], .nieuw 4 .europeseCooperatie "Nederland" false⟩
    f.toegestaan .verkrijger none = true ∧ f.uitgewerkt = false ∧ grensfusieVoorbeeld.fusie.uitgewerkt = true := by decide

end Wetgeving.BurgerlijkWetboek
