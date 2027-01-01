import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.BouwenEnToegang

/-!
# Burgerlijk Wetboek Boek 5, titel 5: mandeligheid (art. 5:60–5:69)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Een mandelige zaak is een gemeenschap van Boek 3 (`Deelgenootschap`) die aan de erven vastzit. Dikte en diepte in millimeters.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Ontstaan en einde (art. 5:60–5:62) -/

/-- Wat een zaak die volgens art. 5:60 mandelig wordt van elkaar scheidt; van belang voor art. 5:66 lid 3. -/
@[artikel "5:66" 3]
inductive Scheiding where
  /-- Niets, zoals een pad of een put. -/
  | geen
  /-- Een muur, hek of heg waardoor twee erven van elkaar worden gescheiden. -/
  | tweeErven
  /-- Een muur die twee gebouwen of werken gemeen hebben. -/
  | tweeGebouwen
  deriving DecidableEq, Repr

/-- De bestemming van een gemeenschappelijke zaak tot nut van de erven (art. 5:60). -/
@[artikel "5:60"]
structure Mandeligebestemming where
  zaak : Object
  /-- De gemeenschap waarin de zaak valt. -/
  gemeenschap : Deelgenootschap
  /-- Per erf de eigenaar, of de eigenaars als het erf van meer mensen samen is. -/
  erven : List (List String)
  /-- "tot gemeenschappelijk nut van die erven … bestemd" -/
  totNutVanDeErven : Bool := true
  /-- "een tussen hun opgemaakte notariële akte" -/
  notarieleAkte : Bool := true
  ingeschreven : Bool := true
  scheiding : Scheiding := .geen
  deriving DecidableEq, Repr

/-- Art. 5:60: is de zaak "gemeenschappelijk eigendom … van de eigenaars van twee of meer erven"? Zij valt dan in de gemeenschap, elke deelgenoot heeft een erf en de eigenaars van elk erf doen mee. `Object` zegt niet wélk perceel het is; dat de zaak in de gemeenschap dezelfde is, moet de lezer dus zelf nagaan. -/
@[artikel "5:60"]
def Mandeligebestemming.vanDeErfeigenaars (b : Mandeligebestemming) : Bool :=
  b.gemeenschap.isGemeenschap && b.gemeenschap.goederen.contains (.zaak b.zaak false) && decide (2 ≤ b.erven.length) &&
    b.gemeenschap.deelgenoten.all (fun d => b.erven.any (·.contains d.naam)) && b.erven.all fun erf => !erf.isEmpty && erf.all fun e => b.gemeenschap.deelgenoten.any (·.naam == e)

/-- Hoe een zaak mandelig wordt (art. 5:60 en 5:62). -/
@[artikel "5:60", artikel "5:62" 1, artikel "5:62" 2]
inductive OntstaanMandeligheid where
  /-- Art. 5:60: een zaak van de eigenaars van twee of meer erven, bij akte bestemd tot gemeenschappelijk nut van die erven. -/
  | bestemming (b : Mandeligebestemming)
  /-- Art. 5:62 lid 1: een vrijstaande scheidsmuur, hek of heg waar de grens in de lengte onderdoor loopt. -/
  | vrijstaandeAfscheiding (a : Afscheiding) (grensEronderdoor verschillendeEigenaars : Bool)
  /-- Art. 5:62 lid 2: de scheidsmuur die twee gebouwen of werken gemeen hebben. -/
  | gemeneMuur (verschillendeEigenaars : Bool)
  deriving DecidableEq, Repr

/-- Is de zaak mandelig? Een muur die maar aan één kant iets steunt staat niet vrij. -/
@[artikel "5:60", artikel "5:62" 1, artikel "5:62" 2]
def OntstaanMandeligheid.mandelig : OntstaanMandeligheid → Bool
  | .bestemming b => art3_3_onroerend b.zaak && b.vanDeErfeigenaars && b.totNutVanDeErven && b.notarieleAkte && b.ingeschreven
  | .vrijstaandeAfscheiding a grens verschillend => grens && verschillend && match a with
    | .muur steunt => !steunt
    | .hek | .heg => true
    | .greppel | .watergang _ => false
  | .gemeneMuur verschillend => verschillend

/-- Een pad van A en B samen, die elk een erf hebben, bij ingeschreven akte bestemd tot nut van die erven. -/
def voorbeeldPad : Mandeligebestemming := { zaak := voorbeeldPerceel, gemeenschap := { deelgenoten := [{ naam := "A" }, { naam := "B" }], goederen := [voorbeeldGrond] }, erven := [["A"], ["B"]] }

/-- **De schutting op de grens is van allebei, zonder dat iemand iets hoeft te regelen; het gezamenlijke pad pas na notaris en register.** Een sloot op de grens wordt nooit mandelig; daar geldt art. 5:59. -/
theorem art5_62_schutting (b : Mandeligebestemming) : (OntstaanMandeligheid.vrijstaandeAfscheiding .hek true true).mandelig = true ∧ (OntstaanMandeligheid.bestemming { b with ingeschreven := false }).mandelig = false ∧
    (OntstaanMandeligheid.bestemming { b with notarieleAkte := false }).mandelig = false ∧ (OntstaanMandeligheid.bestemming { b with totNutVanDeErven := false }).mandelig = false ∧ (OntstaanMandeligheid.bestemming voorbeeldPad).mandelig = true ∧
    (OntstaanMandeligheid.vrijstaandeAfscheiding (.watergang false) true true).mandelig = false ∧ Grenssloot.gemeenschappelijkGebruik {} = true := by
  refine ⟨rfl, by simp [OntstaanMandeligheid.mandelig], by simp [OntstaanMandeligheid.mandelig], by simp [OntstaanMandeligheid.mandelig], by decide, rfl, rfl⟩

/-- **Alleen wat de erfeigenaars samen bezitten, kan mandelig worden** (art. 5:60). Een perceel waarvan zij niet samen eigenaar zijn wordt het niet, een gezamenlijke fiets ook niet, en evenmin een pad waarvan een van de deelgenoten geen erf heeft of waarvan een erfeigenaar geen deelgenoot is.
Is een erf van een echtpaar, dan moeten beiden meedoen. Twee deelgenoten met samen maar één erf kunnen het niet. -/
theorem art5_60_gemeenschap : let mandelig (b : Mandeligebestemming) := (OntstaanMandeligheid.bestemming b).mandelig; let van (namen : List String) : Deelgenootschap := { deelgenoten := namen.map ({ naam := · }), goederen := [voorbeeldGrond] }
    mandelig { voorbeeldPad with gemeenschap := { van ["A", "B"] with goederen := [voorbeeldFiets] } } = false ∧ mandelig { voorbeeldPad with zaak := {}, gemeenschap := { van ["A", "B"] with goederen := [voorbeeldFiets] } } = false ∧
    mandelig { voorbeeldPad with gemeenschap := van ["A", "B", "C"] } = false ∧ mandelig { voorbeeldPad with erven := [["A"], ["B"], ["C"]] } = false ∧ mandelig { voorbeeldPad with erven := [["A"], ["B"], []] } = false ∧
    mandelig { voorbeeldPad with gemeenschap := van ["A", "A2", "B"], erven := [["A", "A2"], ["B"]] } = true ∧ mandelig { voorbeeldPad with erven := [["A", "A2"], ["B"]] } = false ∧ mandelig { voorbeeldPad with erven := [["A", "B"]] } = false ∧ mandelig { voorbeeldPad with gemeenschap := van ["A"], erven := [["A"], ["A"]] } = false := by decide

/-- **Staat een muur, hek of heg vermoedelijk op de grens (art. 5:36), dan is hij vermoedelijk ook mandelig.** De uitzondering is dezelfde: een muur die maar aan één kant een gebouw steunt. -/
theorem art5_36_en_62 (a : Afscheiding) (hg : a ≠ .greppel) (hw : ∀ b, a ≠ .watergang b) : (OntstaanMandeligheid.vrijstaandeAfscheiding a a.middenIsGrens true).mandelig = a.middenIsGrens := by
  cases a <;> simp_all [OntstaanMandeligheid.mandelig, Afscheiding.middenIsGrens]

/-- Waardoor mandeligheid uit art. 5:60 eindigt (art. 5:61 lid 1). -/
@[artikel "5:61" 1]
inductive EindeMandeligheid where
  /-- a -/
  | gemeenschapEindigt
  /-- b: opheffing van de bestemming door de mede-eigenaars. -/
  | bestemmingOpgeheven (notarieleAkte ingeschreven : Bool)
  /-- c: het nut is geëindigd; `voorElkErf`: voor elk van de erven. -/
  | nutGeeindigd (voorElkErf : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:61 lid 1: eindigt de mandeligheid hierdoor? Alleen als zij "is ontstaan ingevolge het vorige artikel", dus door bestemming. Een muur, hek of heg van art. 5:62 blijft mandelig zolang aan dat artikel is voldaan. -/
@[artikel "5:61" 1]
def EindeMandeligheid.eindigt (e : EindeMandeligheid) (m : OntstaanMandeligheid) : Bool := (match m with | .bestemming _ => m.mandelig | _ => false) && match e with
  | .gemeenschapEindigt => true
  | .bestemmingOpgeheven akte ingeschreven => akte && ingeschreven
  | .nutGeeindigd elk => elk

/-- Art. 5:61 lid 2: het einde van het nut kan worden ingeschreven, maar hoeft niet voor het einde zelf. Is het niet ingeschreven, dan beschermt art. 3:24 een koper die er niets van wist en zijn eigen koop wel liet inschrijven. -/
@[artikel "5:61" 2]
def art5_61_tegenKoper (e : EindeMandeligheid) (m : OntstaanMandeligheid) (ingeschreven : Bool) (koper : Registerverkrijger) : Bool := e.eindigt m && (ingeschreven || art3_24_tegenwerpbaar .anderInschrijfbaar koper)

/-- **Een gezamenlijke waterput die niemand meer nodig heeft, houdt vanzelf op mandelig te zijn, maar een onwetende koper merkt daar niets van.** Heeft één erf er nog nut van, dan blijft alles zoals het was. -/
theorem art5_61_put : let put := OntstaanMandeligheid.bestemming voorbeeldPad; let weg := EindeMandeligheid.nutGeeindigd true
    art5_61_tegenKoper weg put false ⟨true, true, false⟩ = false ∧ art5_61_tegenKoper weg put true ⟨true, true, false⟩ = true ∧ art5_61_tegenKoper weg put false ⟨true, true, true⟩ = true ∧ art5_61_tegenKoper weg put false ⟨true, false, false⟩ = true ∧
    (EindeMandeligheid.nutGeeindigd false).eindigt put = false ∧ (EindeMandeligheid.bestemmingOpgeheven true false).eindigt put = false ∧ (EindeMandeligheid.bestemmingOpgeheven false true).eindigt put = false ∧
    (EindeMandeligheid.bestemmingOpgeheven true true).eindigt put = true ∧ EindeMandeligheid.gemeenschapEindigt.eindigt put = true := by decide

/-- **Een muur tussen twee huizen blijft mandelig, ook als niemand er nog iets aan heeft en zelfs als de buren bij de notaris iets anders afspreken**: art. 5:61 lid 1 gaat alleen over mandeligheid door bestemming (art. 5:60). Hetzelfde geldt voor het hek op de grens. -/
theorem art5_61_nietBijMuur (e : EindeMandeligheid) (a : Afscheiding) (g v : Bool) : e.eindigt (.gemeneMuur v) = false ∧ e.eindigt (.vrijstaandeAfscheiding a g v) = false := ⟨rfl, rfl⟩

/-! ## Vast aan het erf (art. 5:63 en 5:66) -/

/-- Art. 5:63 lid 2: een vordering tot verdeling van een mandelige zaak is uitgesloten; de aard verzet zich (art. 3:178 lid 1). -/
@[artikel "5:63" 2]
def art5_63_kanVerdelingVorderen (m : OntstaanMandeligheid) (e : Verdelingseiser) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool := e.kanVorderen m.mandelig uitsluitingen op

/-- **Van een gewone gemeenschap kan niemand worden vastgehouden, van een gezamenlijke muur komt niemand af**, ook een schuldeiser niet. -/
theorem art5_63_muur (e : Verdelingseiser) (u : List Verdelingsuitsluiting) (op : Dag) : art5_63_kanVerdelingVorderen (.gemeneMuur true) e u op = false ∧
    art5_63_kanVerdelingVorderen (.gemeneMuur false) (.deelgenoot "A") [] op = true := by
  refine ⟨by cases e <;> simp [art5_63_kanVerdelingVorderen, OntstaanMandeligheid.mandelig, Verdelingseiser.kanVorderen], rfl⟩

/-- Wat een mede-eigenaar van zijn erf en zijn aandeel in de mandelige zaak wil overdragen, en aan wie (art. 5:63 lid 1 en 5:66 lid 1). -/
@[artikel "5:63" 1, artikel "5:66" 1]
inductive Aandeeloverdracht where
  /-- Het aandeel samen met zijn erf. -/
  | metHetErf
  /-- Zijn erf, terwijl hij het aandeel zelf houdt. -/
  | erfZonderAandeel
  /-- Los, aan de overige mede-eigenaars. -/
  | aanOverigen
  /-- Los, aan een ander. -/
  | aanBuitenstaander
  deriving DecidableEq, Repr

/-- Art. 5:66 lid 3: een muur die twee gebouwen gemeen hebben, en muren, hekken en heggen tussen erven in een aaneengebouwd gedeelte van een gemeente. Hoe de zaak mandelig werd, maakt niet uit. -/
@[artikel "5:66" 3]
def OntstaanMandeligheid.zonderUitweg (m : OntstaanMandeligheid) (aaneengebouwdGedeelte : Bool) : Bool := match m with
  | .bestemming b => match b.scheiding with
    | .geen => false
    | .tweeErven => aaneengebouwdGedeelte
    | .tweeGebouwen => true
  | .vrijstaandeAfscheiding .. => aaneengebouwdGedeelte
  | .gemeneMuur _ => true

/-- Art. 5:63 lid 1 en 5:66 lid 1 en 3: is deze overdracht mogelijk? Is de zaak niet mandelig, dan verbieden deze artikelen niets. -/
@[artikel "5:63" 1, artikel "5:66" 1, artikel "5:66" 3]
def OntstaanMandeligheid.aandeelOverdraagbaar (m : OntstaanMandeligheid) (aaneengebouwdGedeelte : Bool) : Aandeeloverdracht → Bool
  | .metHetErf => true
  | .aanOverigen => !(m.mandelig && m.zonderUitweg aaneengebouwdGedeelte)
  | .erfZonderAandeel | .aanBuitenstaander => !m.mandelig

/-- De regels tussen mede-eigenaars van een mandelige zaak. -/
@[artikel "5:69"]
inductive Mandeligheidsregel where
  /-- Art. 5:63: het aandeel zit aan het erf vast en verdeling kan niet. -/
  | onscheidbaarheid
  /-- Art. 5:64. -/
  | toegang
  /-- Art. 5:65. -/
  | onderhoud
  /-- Art. 5:66 lid 1. -/
  | losseOverdracht
  /-- Art. 5:66 lid 2. -/
  | medewerkingAfstand
  /-- Art. 5:67. -/
  | aanbouwen
  /-- Art. 5:68. -/
  | goot
  deriving DecidableEq, Repr

/-- Art. 5:69: geldt de wettelijke regel, naast een beheersregeling volgens art. 3:168? Alleen van art. 5:64, 5:65, 5:66 lid 2, 5:67 en 5:68 kan die afwijken. -/
@[artikel "5:69"]
def Mandeligheidsregel.geldt (m : Mandeligheidsregel) (r : Beheersregeling) (regelingBepaaltAnders : Bool) : Bool := match m with
  | .onscheidbaarheid | .losseOverdracht => true
  | _ => !(r != .geen && regelingBepaaltAnders)

/-- Art. 5:69: wat er geldt "voorzover een … regeling anders bepaalt": wat de beheersregeling zegt (`volgensRegeling`; `none`: niets), of anders wat de wet zegt (`wet`). -/
@[artikel "5:69"]
def Mandeligheidsregel.uitkomst (m : Mandeligheidsregel) (r : Beheersregeling) (volgensRegeling : Option Bool) (wet : Bool) : Bool := if m.geldt r volgensRegeling.isSome then wet else volgensRegeling.getD wet

/-- Art. 5:66 lid 2: moeten de anderen meewerken als hij van de onderhoudslasten van een mandelige zaak af wil? Hij betaalt de overdracht en geeft zo nodig een opstalrecht of erfdienstbaarheid, zodat zij de zaak kunnen blijven gebruiken. Een beheersregeling kan anders bepalen (art. 5:69), maar niet voor een zaak
die volgens lid 3 niet los overdraagbaar is. -/
@[artikel "5:66" 2, artikel "5:66" 3, artikel "5:69"]
def OntstaanMandeligheid.moetenMeewerken (m : OntstaanMandeligheid) (aaneengebouwdGedeelte vanwegeToekomstigeLasten opEigenKosten rechtNodig rechtVerleend : Bool) (r : Beheersregeling := .geen) (volgensRegeling : Option Bool := none) : Bool :=
  m.mandelig && m.aandeelOverdraagbaar aaneengebouwdGedeelte .aanOverigen && Mandeligheidsregel.medewerkingAfstand.uitkomst r volgensRegeling (vanwegeToekomstigeLasten && opEigenKosten && (!rechtNodig || rechtVerleend))

/-- **Op het platteland kan een eigenaar van zijn helft van de heg af, in de rijtjeswijk alleen samen met zijn erf.** Aan een vreemde kan hij hem nergens los overdragen, en zijn erf verkopen zonder de heg kan ook niet (art. 5:63 lid 1). Staat de heg op zijn grond, dan moet hij de buren een recht geven om erbij te kunnen. -/
theorem art5_66_heg (b : Bool) : let heg := OntstaanMandeligheid.vrijstaandeAfscheiding .heg true true
    heg.moetenMeewerken false true true true true = true ∧ heg.moetenMeewerken true true true b b = false ∧ heg.moetenMeewerken false true true true false = false ∧ heg.moetenMeewerken false false true false b = false ∧ heg.moetenMeewerken false true false false b = false ∧
    heg.aandeelOverdraagbaar b .aanBuitenstaander = false ∧ heg.aandeelOverdraagbaar b .metHetErf = true ∧ heg.aandeelOverdraagbaar b .erfZonderAandeel = false := by cases b <;> decide

/-- **Staat het hek niet op de grens, dan is het niet mandelig en hoeft niemand mee te werken om het van de eigenaar over te nemen**: art. 5:66 gaat alleen over "een mandelige zaak". -/
theorem art5_66_alleenMandelig (m : OntstaanMandeligheid) (h : m.mandelig = false) (a l k n v : Bool) (r : Beheersregeling) (z : Option Bool) : m.moetenMeewerken a l k n v r z = false ∧ (OntstaanMandeligheid.vrijstaandeAfscheiding .hek false true).mandelig = false := by
  exact ⟨by simp [OntstaanMandeligheid.moetenMeewerken, h], rfl⟩

/-- **Een tuinmuur in de rijtjeswijk blijft bij beide huizen, ook als hij op gezamenlijke grond staat en bij de notaris mandelig is gemaakt** (art. 5:66 lid 3). Buiten de bebouwing kan het aandeel daarin wel los naar de buren, en dat van een gezamenlijk pad overal. Een muur die twee gebouwen dragen, blijft altijd. -/
theorem art5_66_tuinmuur (b : Bool) : let los (s : Scheiding) (rij : Bool) := (OntstaanMandeligheid.bestemming { voorbeeldPad with scheiding := s }).aandeelOverdraagbaar rij .aanOverigen
    los .tweeErven true = false ∧ los .tweeErven false = true ∧ los .geen b = true ∧ los .tweeGebouwen b = false ∧ (OntstaanMandeligheid.gemeneMuur true).aandeelOverdraagbaar b .aanOverigen = false := by cases b <;> decide

/-- **De buren kunnen afspreken dat niemand van zijn aandeel in de heg af kan** (art. 5:69), maar alleen in een beheersregeling. Van het verbod op losse overdracht in de rijtjeswijk kan zo'n regeling niet afwijken. -/
theorem art5_66_afspraak : let heg := OntstaanMandeligheid.vrijstaandeAfscheiding .heg true true; let afspraak := Beheersregeling.overeenkomst {}
    heg.moetenMeewerken false true true false false afspraak (some false) = false ∧ heg.moetenMeewerken false true true false false .geen (some false) = true ∧ heg.moetenMeewerken true true true false false afspraak (some true) = false := by decide

/-! ## Gebruik en onderhoud (art. 5:64, 5:65 en 5:67–5:69) -/

/-- Art. 5:64: moet een mede-eigenaar de anderen toegang tot de mandelige zaak geven? -/
@[artikel "5:64"]
def art5_64_toegang (m : OntstaanMandeligheid) (r : Beheersregeling) (regelingBepaaltAnders : Bool) : Bool := m.mandelig && Mandeligheidsregel.toegang.geldt r regelingBepaaltAnders

/-- Art. 5:65: het deel van onderhoud, reiniging en zo nodig vernieuwing dat een mede-eigenaar draagt, naar zijn aandeel (art. 3:172). `volgensRegeling`: wat een beheersregeling hem laat betalen. -/
@[artikel "5:65"]
def art5_65_bijdrage (g : Deelgenootschap) (kosten : Nat) (d : Deelgenoot) (r : Beheersregeling) (volgensRegeling : Option Nat) : Nat :=
  if Mandeligheidsregel.onderhoud.geldt r volgensRegeling.isSome then g.deel kosten d else volgensRegeling.getD 0

/-- **Buren kunnen afspreken wie de heg knipt, maar niet dat een van hen de muur mag laten verdelen.** Zonder afspraak betaalt ieder zijn deel. -/
theorem art5_69_afspraak : let buren : Deelgenootschap := { deelgenoten := [{ naam := "A" }, { naam := "B" }], goederen := [voorbeeldGrond] }; let afspraak := Beheersregeling.overeenkomst { beheer := [["A"]] }
    art5_65_bijdrage buren 30000 { naam := "A" } .geen none = 15000 ∧ art5_65_bijdrage buren 30000 { naam := "A" } afspraak (some 0) = 0 ∧
    art5_64_toegang (.gemeneMuur true) afspraak true = false ∧ art5_64_toegang (.gemeneMuur true) .geen true = true ∧
    Mandeligheidsregel.onscheidbaarheid.geldt afspraak true = true ∧ Mandeligheidsregel.losseOverdracht.geldt afspraak true = true := by decide

/-- Werk aan de mandelige scheidsmuur (art. 5:67 lid 1 en 5:68). -/
@[artikel "5:67" 1, artikel "5:68"]
inductive Muurwerk where
  /-- Art. 5:67: tegen de muur aanbouwen; `nadeel`: voor de muur of voor wat er bevoegd aan vastzit. -/
  | aanbouw (nadeel : Bool)
  /-- Art. 5:67: balken, ribben, ankers en andere werken in de muur; `nadeel` als bij aanbouwen. -/
  | inDeMuur (diepte : Nat) (nadeel : Bool)
  /-- Art. 5:68: een goot op de muur; `loostOpBuurerf`: het water komt op het erf van de ander. -/
  | gootErop (breedte : Nat) (loostOpBuurerf : Bool)
  deriving DecidableEq, Repr

/-- Bij welke regel van art. 5:69 het werk hoort. -/
@[artikel "5:69"]
def Muurwerk.regel : Muurwerk → Mandeligheidsregel
  | .aanbouw _ | .inDeMuur .. => .aanbouwen
  | .gootErop .. => .goot

/-- Art. 5:67 lid 1 en 5:68: mag een mede-eigenaar dit volgens de wet? Aanbouwen mag, werk in of op de muur tot de helft van de dikte. -/
@[artikel "5:67" 1, artikel "5:68"]
def Muurwerk.magVolgensWet (w : Muurwerk) (dikteMuur : Nat) : Bool := match w with
  | .aanbouw nadeel => !nadeel
  | .inDeMuur diepte nadeel => decide (2 * diepte ≤ dikteMuur) && !nadeel
  | .gootErop breedte loost => decide (2 * breedte ≤ dikteMuur) && !loost

/-- Art. 5:67 lid 1, 5:68 en 5:69: mag een mede-eigenaar dit? Een beheersregeling kan anders bepalen (`volgensRegeling`). -/
@[artikel "5:67" 1, artikel "5:68", artikel "5:69"]
def Muurwerk.mag (w : Muurwerk) (dikteMuur : Nat) (r : Beheersregeling := .geen) (volgensRegeling : Option Bool := none) : Bool := w.regel.uitkomst r volgensRegeling (w.magVolgensWet dikteMuur)

/-- Art. 5:67 lid 2: kan de ander verlangen dat eerst deskundigen vaststellen hoe het zonder nadeel kan? Alleen vooraf, niet in een noodgeval, en als een beheersregeling niet anders bepaalt (art. 5:69). Leeskeuze: "aanbrengen van het werk" slaat op de "andere werken" die lid 1 in de muur laat aanbrengen; andere lezing: ook op aanbouwen. -/
@[artikel "5:67" 2, artikel "5:69"]
def Muurwerk.eerstDeskundigen (w : Muurwerk) (alBegonnen noodgeval : Bool) (r : Beheersregeling := .geen) (volgensRegeling : Option Bool := none) : Bool := match w with
  | .inDeMuur .. => w.regel.uitkomst r volgensRegeling (!alBegonnen && !noodgeval)
  | .aanbouw _ | .gootErop .. => false

/-- **Een balk mag tot het hart van de muur en geen millimeter verder**, zodat de buurman aan zijn kant hetzelfde kan doen. Een goot die bij de buren loost mag niet, net als een dak dat daar afwatert (art. 5:52). -/
theorem art5_67_balk (d a b : Nat) (ha : (Muurwerk.inDeMuur a false).mag d = true) (hb : (Muurwerk.inDeMuur b false).mag d = true) : a + b ≤ d ∧ (Muurwerk.inDeMuur 100 false).mag 200 = true ∧ (Muurwerk.inDeMuur 101 false).mag 200 = false ∧ (Muurwerk.inDeMuur 100 true).mag 200 = false ∧
    (Muurwerk.gootErop a true).mag d = Wateraanvoer.dakOpBuurerf.toegestaan none ∧ (Muurwerk.gootErop 100 false).mag 200 = true ∧ (Muurwerk.gootErop 101 false).mag 200 = false ∧
    (Muurwerk.inDeMuur a false).eerstDeskundigen false false = true ∧ (Muurwerk.inDeMuur a false).eerstDeskundigen false true = false ∧ (Muurwerk.inDeMuur a false).eerstDeskundigen true false = false := by
  simp only [Muurwerk.mag, Mandeligheidsregel.uitkomst, Mandeligheidsregel.geldt, Muurwerk.regel, Muurwerk.magVolgensWet, Option.isSome_none, Bool.and_false, Bool.not_false, Bool.and_true, ite_true, decide_eq_true_eq] at ha hb
  refine ⟨by omega, by decide, by decide, by decide, by simp [Muurwerk.mag, Muurwerk.magVolgensWet, Mandeligheidsregel.uitkomst, Wateraanvoer.toegestaan], by decide, by decide, rfl, rfl, rfl⟩

/-- **De serre tegen de gezamenlijke muur mag zonder te vragen, hoe dun de muur ook is, zolang de muur er niet onder lijdt** (art. 5:67 lid 1). Deskundigen vooraf kan de buurman alleen eisen bij werk in de muur. -/
theorem art5_67_aanbouw (d : Nat) (b n : Bool) : (Muurwerk.aanbouw false).mag d = true ∧ (Muurwerk.aanbouw true).mag d = false ∧ (Muurwerk.aanbouw n).eerstDeskundigen b n = false := ⟨rfl, rfl, rfl⟩

/-- **Spreken de buren af dat er geen balken in de muur komen en geen goot erop, dan mag dat ook niet** (art. 5:69). Zij kunnen ook meer toestaan dan de wet, en de deskundigen overslaan. Zonder beheersregeling geldt de wet. -/
theorem art5_69_muur (w : Muurwerk) (d diep : Nat) (n : Bool) (i : Regelingsinhoud) : w.mag d (.overeenkomst i) (some n) = n ∧ w.mag d .geen (some n) = w.mag d ∧ (Muurwerk.inDeMuur diep n).eerstDeskundigen false false (.overeenkomst i) (some false) = false := by
  cases w <;> exact ⟨rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
