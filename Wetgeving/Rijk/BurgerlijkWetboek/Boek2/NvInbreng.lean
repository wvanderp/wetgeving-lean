import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 3: handelen voor de oprichting en inbreng (art. 2:93–2:94c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Bedragen zijn hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De dag die `n` maanden vóór dagnummer `d` ligt, geklemd op de laatste dag van die maand: 31 augustus min 18 maanden is
28 februari. Zo wordt teruggerekend waar de tekst een termijn vóór een dag stelt: "ten vroegste vijf maanden voor de oprichting"
(art. 2:93a lid 1), "niet eerder dan zes maanden voor" (art. 2:94a, 2:94b, 2:204a en 2:204b) en "achttien maanden voor" (art. 2:359b lid 4).
Andere lezing: vooruitrekenen vanaf de vroegere dag; dan is 28 februari te vroeg voor 31 augustus min zes maanden. -/
def maandenEerder (d : Dag) (n : Nat) : Dag :=
  let dat := Kalender.datumVan d
  let totaal := dat.jaar * 12 + (dat.maand - 1) - n
  let j := totaal / 12
  let m := totaal % 12 + 1
  (⟨j, m, min dat.dag (Kalender.maandLengte j m)⟩ : Datum).nr

/-- Hoe een rechtshandeling van art. 2:94 lid 1 bij de oprichting is vastgelegd. -/
@[artikel "2:94" 1]
inductive Akteopname where
  | niet
  /-- In de akte van oprichting. `inHaarGeheel`: niet alleen een deel of een samenvatting. -/
  | inAkte (inHaarGeheel : Bool)
  /-- In een geschrift dat aan de akte is gehecht. `origineelOfAuthentiek`: het origineel of een authentiek afschrift;
  `akteVerwijst`: de akte verwijst ernaar. -/
  | aangehecht (inHaarGeheel origineelOfAuthentiek akteVerwijst : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:94 lid 1: "in haar geheel … opgenomen in de akte van oprichting of in een geschrift dat daaraan in origineel of in
authentiek afschrift wordt gehecht en waarnaar de akte van oprichting verwijst". -/
@[artikel "2:94" 1]
def Akteopname.volstaat : Akteopname → Bool
  | .niet => false
  | .inAkte geheel => geheel
  | .aangehecht geheel origineel verwijst => geheel && origineel && verwijst

/-! ## Namens een nv in oprichting (art. 2:93) -/

/-- Een rechtshandeling die de oprichters de nv in de akte kunnen laten doen (art. 2:93 lid 4). -/
@[artikel "2:93" 4]
inductive Oprichtershandeling where
  | aandelenUitgeven | stortingAanvaarden | bestuurderAanstellen | commissarisBenoemen | oprichtingskostenBetalen
  /-- De rechtshandelingen van art. 2:94 lid 1. -/
  | bijzondereHandeling
  /-- Bijvoorbeeld een pand huren of personeel aannemen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:93 lid 4: de akte van oprichting zelf bindt de nv aan deze handeling. -/
@[artikel "2:93" 4]
def Oprichtershandeling.inAkte (h : Oprichtershandeling) : Bool := h != .anders

/-- Een rechtshandeling namens een nv die nog moet worden opgericht. -/
@[artikel "2:93" 1, artikel "2:93" 2, artikel "2:93" 3]
structure Voorhandeling where
  handeling : Oprichtershandeling := .anders
  /-- Of en hoe zij in de akte van oprichting is opgenomen. -/
  opname : Akteopname := .niet
  /-- De nv bekrachtigde haar na de oprichting, uitdrukkelijk of stilzwijgend. -/
  bekrachtigd : Bool := false
  /-- Er is uitdrukkelijk bedongen dat de handelende personen niet zelf vastzitten. -/
  uitdrukkelijkAnders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:93 lid 1 en 4 en 2:94 lid 1: de nv heeft rechten en verplichtingen uit de handeling: zij bekrachtigt haar, of de oprichters
verbonden haar in de akte. Voor een handeling van art. 2:94 lid 1 die niet volgens dat lid in de akte staat, "kunnen voor de
vennootschap … geen rechten of verplichtingen ontstaan"; bekrachtigen helpt dan niet. -/
@[artikel "2:93" 1, artikel "2:93" 4, artikel "2:94" 1]
def Voorhandeling.bindtVennootschap (v : Voorhandeling) : Bool :=
  match v.handeling with
  | .bijzondereHandeling => v.opname.volstaat
  | h => v.bekrachtigd || (h.inAkte && v.opname matches .inAkte _)

/-- Art. 2:93 lid 1 en 2:94 lid 1: de bekrachtiging heeft gevolg. Een handeling van art. 2:94 lid 1 die niet volgens dat lid in de akte staat, kan niet worden bekrachtigd. -/
@[artikel "2:93" 1, artikel "2:94" 1]
def Voorhandeling.geldigBekrachtigd (v : Voorhandeling) : Bool :=
  v.bekrachtigd && (v.handeling != .bijzondereHandeling || v.opname.volstaat)

/-- Art. 2:93 lid 2: wie handelde, is zelf hoofdelijk verbonden, tot de nv bekrachtigt. Kan zij niet bekrachtigen, dan blijft hij verbonden. -/
@[artikel "2:93" 2, artikel "2:94" 1]
def Voorhandeling.bindtHandelenden (v : Voorhandeling) : Bool := !v.uitdrukkelijkAnders && !v.geldigBekrachtigd

/-- Art. 2:93 lid 3: wie handelde, moet na de bekrachtiging de schade vergoeden als de nv niet nakomt en hij wist of kon weten dat zij dat niet zou kunnen. Bij een faillissement binnen een jaar na de oprichting wordt die
wetenschap vermoed. `wist`: wat daarover is bewezen of weerlegd; `none`: niets. -/
@[artikel "2:93" 3]
def Voorhandeling.schadeDoorHandelenden (v : Voorhandeling) (nagekomen : Bool) (wist : Option Bool) (opgericht : Dag) (failliet : Option Dag) : Bool :=
  v.geldigBekrachtigd && !nagekomen && wist.getD (failliet.any (· ≤ Kalender.jarenLater opgericht 1))

/-- Art. 2:93 lid 3, slot: "onverminderd de aansprakelijkheid terzake van de bestuurders wegens de bekrachtiging": de bestuurders die bekrachtigden, kunnen naast
wie handelde aansprakelijk zijn. Gekozen lezing: naar art. 2:9, tegenover de vennootschap. Andere lezing: tegenover de derde, uit onrechtmatige daad (art. 6:162), omdat de
zin over diens schade gaat. Uitkomst: (wie handelde, tegenover de derde; de bestuurders). -/
@[artikel "2:93" 3]
def Voorhandeling.aansprakelijkNaBekrachtiging (v : Voorhandeling) (nagekomen : Bool) (wist : Option Bool) (opgericht : Dag) (failliet : Option Dag)
    (onbehoorlijk ernstigVerwijt nalatig : Bool) : Bool × Bool :=
  (v.schadeDoorHandelenden nagekomen wist opgericht failliet, v.geldigBekrachtigd && art2_9_aansprakelijk onbehoorlijk ernstigVerwijt nalatig)

/-- Art. 2:93 lid 4, tweede zin: een oprichter die bij de handelingen in de akte onzorgvuldig was, is aansprakelijk zoals een bestuurder volgens art. 2:9. Voor art. 2:138: `art2_93_lid4_boedeltekort` in BvVermogen.lean. -/
@[artikel "2:93" 4]
def art2_93_lid4_oprichterAansprakelijk (h : Oprichtershandeling) (onvoldoendeZorgvuldig ernstigVerwijt nalatig : Bool) : Bool :=
  h.inAkte && art2_9_aansprakelijk onvoldoendeZorgvuldig ernstigVerwijt nalatig

/-- **Wie een winkelpand huurt voor een nv die nog niet bestaat, is zelf huurder tot de nv het overneemt.** De oprichters kunnen dat niet in de akte regelen: huren staat niet in de lijst. Een bestuurder aanstellen wel. -/
theorem art2_93_winkelpand : let h : Voorhandeling := {}
    h.bindtHandelenden = true ∧ h.bindtVennootschap = false ∧ ({ h with opname := .inAkte true } : Voorhandeling).bindtVennootschap = false ∧ ({ h with bekrachtigd := true } : Voorhandeling).bindtVennootschap = true ∧
    ({ h with bekrachtigd := true } : Voorhandeling).bindtHandelenden = false ∧ ({ h with uitdrukkelijkAnders := true } : Voorhandeling).bindtHandelenden = false ∧
    ({ handeling := .bestuurderAanstellen, opname := .inAkte true } : Voorhandeling).bindtVennootschap = true ∧ ({ handeling := .bestuurderAanstellen } : Voorhandeling).bindtVennootschap = false := by decide

/-- **Een bonus voor de oprichter die niet in de akte staat, kan de nv ook niet later bekrachtigen** (art. 2:94 lid 1 gaat voor op art. 2:93 lid 1).
Een aangehecht stuk telt alleen als de akte ernaar verwijst en het een origineel of authentiek afschrift is. -/
theorem art2_93_geenBekrachtiging (b : Bool) :
    let bindt := fun o => Voorhandeling.bindtVennootschap { handeling := .bijzondereHandeling, opname := o, bekrachtigd := b }
    bindt .niet = false ∧ bindt (.inAkte true) = true ∧ bindt (.inAkte false) = false ∧ bindt (.aangehecht true true true) = true ∧
    bindt (.aangehecht true true false) = false ∧ bindt (.aangehecht true false true) = false ∧ bindt (.aangehecht false true true) = false := by
  cases b <;> decide

/-- **Wie een oprichter een bonus belooft die niet in de akte staat, blijft daar zelf aan vast**, ook als de nv haar "bekrachtigt" (art. 2:93 lid 2 met 2:94 lid 1). Schadevergoeding na een
bekrachtiging (lid 3) is er dan ook niet. Staat de bonus wel in de akte, dan bevrijdt bekrachtigen. -/
theorem art2_93_blijftVerbonden : let v : Voorhandeling := { handeling := .bijzondereHandeling, bekrachtigd := true }
    v.bindtHandelenden = true ∧ ({ v with opname := .inAkte true } : Voorhandeling).bindtHandelenden = false ∧
    ({ v with opname := .aangehecht true true false } : Voorhandeling).bindtHandelenden = true ∧ ({ v with handeling := .anders } : Voorhandeling).bindtHandelenden = false ∧
    ({ v with uitdrukkelijkAnders := true } : Voorhandeling).bindtHandelenden = false ∧ v.schadeDoorHandelenden false (some true) 10 none = false ∧
    ({ v with opname := .inAkte true } : Voorhandeling).schadeDoorHandelenden false (some true) 10 none = true := by decide

/-- **Wie voor de nv handelde en de bestuurders die bekrachtigden, kunnen naast elkaar aansprakelijk zijn** (art. 2:93 lid 3, slot), en elk ook zonder de ander. Zonder
bekrachtiging treft dit lid geen van beiden. -/
theorem art2_93_naastElkaar : let v : Voorhandeling := { bekrachtigd := true }
    v.aansprakelijkNaBekrachtiging false (some true) 10 none true true false = (true, true) ∧
    v.aansprakelijkNaBekrachtiging false (some true) 10 none false true true = (true, false) ∧
    v.aansprakelijkNaBekrachtiging false (some false) 10 none true false true = (false, true) ∧
    v.aansprakelijkNaBekrachtiging true (some true) 10 none true true false = (false, true) ∧
    ({} : Voorhandeling).aansprakelijkNaBekrachtiging false (some true) 10 none true true true = (false, false) := by decide

/-- **Een lege nv laten bekrachtigen helpt niet.** Gaat zij binnen een jaar failliet, dan moet de oprichter bewijzen dat hij het niet kon weten. -/
theorem art2_93_binnenJaar : let o := Datum.nr ⟨2026, 3, 1⟩; let v : Voorhandeling := { bekrachtigd := true }
    v.schadeDoorHandelenden false none o (some (Datum.nr ⟨2027, 3, 1⟩)) = true ∧ v.schadeDoorHandelenden false none o (some (Datum.nr ⟨2027, 3, 2⟩)) = false ∧
    v.schadeDoorHandelenden false (some false) o (some o) = false ∧ v.schadeDoorHandelenden false (some true) o none = true ∧ v.schadeDoorHandelenden true (some true) o none = false ∧
    ({} : Voorhandeling).schadeDoorHandelenden false (some true) o none = false ∧ v.schadeDoorHandelenden false none o none = false ∧
    art2_93_lid4_oprichterAansprakelijk .oprichtingskostenBetalen true true false = true ∧ art2_93_lid4_oprichterAansprakelijk .anders true true false = false ∧
    art2_93_lid4_oprichterAansprakelijk .stortingAanvaarden true false false = false := by decide +kernel

/-! ## Geld storten: de bankverklaring (art. 2:93a) -/

/-- Een verklaring over de storting in geld, gehecht aan de akte. -/
@[artikel "2:93a" 1, artikel "2:93a" 3]
structure Bankverklaring where
  /-- Van een financiële onderneming die in de EU of EER het bedrijf van bank mag uitoefenen. -/
  doorBankInEER : Bool := true
  /-- Afgegeven aan de notaris. -/
  aanNotaris : Bool := true
  /-- Gehecht aan de akte van oprichting. -/
  aanAkteGehecht : Bool := true
  /-- Onder b: de dag waarop alle bedragen tegelijk op een afzonderlijke rekening stonden die na de oprichting alleen voor de nv is. `none`: onder a, het geld staat er direct na de oprichting. -/
  rekeningstandOp : Option Dag := none
  /-- De nv aanvaardt de stortingen in de akte (nodig bij onder b). -/
  aanvaardInAkte : Bool := true
  /-- Lid 2: bij vreemd geld: de verklaring noemt de tegenwaarde op een dag die volgens art. 2:80a lid 3 telt; `none`: geen vreemd geld. -/
  tegenwaardeOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:93a lid 1–3: de verklaring volstaat. `koersdag`: de dag van art. 2:80a lid 3 bij vreemd geld (`VreemdeStorting.koersdag`). -/
@[artikel "2:93a" 1, artikel "2:93a" 2, artikel "2:93a" 3]
def Bankverklaring.voldoet (b : Bankverklaring) (oprichting : Dag) (vreemd : Option VreemdeStorting) : Bool :=
  b.doorBankInEER && b.aanNotaris && b.aanAkteGehecht &&
    b.rekeningstandOp.all (fun d => decide (maandenEerder oprichting 5 ≤ d ∧ d ≤ oprichting) && b.aanvaardInAkte) &&
    vreemd.all fun v => b.tegenwaardeOp == some v.koersdag

vereist WetOpHetFinancieelToezicht art "1:1" voor Bankverklaring.voldoet omdat "art. 2:93a lid 3: wat een financiële onderneming en een bank is"

/-- Art. 2:93a lid 4: wat de oprichters hoofdelijk moeten terugbetalen als vóór de oprichting geld van de rekening is gehaald, tot de nv dat uitdrukkelijk bekrachtigt. -/
@[artikel "2:93a" 4]
def art2_93a_lid4_vergoeden (onttrokken : Nat) (uitdrukkelijkBekrachtigd : Bool) : Nat := if uitdrukkelijkBekrachtigd then 0 else onttrokken

/-- Wat de notaris de bank stuurt (art. 2:93a lid 5). -/
@[artikel "2:93a" 5]
inductive Notarisbericht where
  | berichtVanOprichting | verklaringTerug
  deriving DecidableEq, Repr

/-- Art. 2:93a lid 5: het bericht van de notaris aan de bank. -/
@[artikel "2:93a" 5]
def art2_93a_lid5_bericht (opgericht : Bool) : Notarisbericht := if opgericht then .berichtVanOprichting else .verklaringTerug

/-- Art. 2:93a lid 6: bij een storting in vreemd geld na de oprichting legt de nv binnen twee weken na de storting een verklaring neer bij
het handelsregister "als bedoeld in lid 2" (de tegenwaarde op de juiste dag) "van een in het derde lid bedoelde bank". -/
@[artikel "2:93a" 6]
def art2_93a_lid6_voldaan (b : Bankverklaring) (v : VreemdeStorting) (neergelegd : Option Dag) : Bool :=
  b.doorBankInEER && b.tegenwaardeOp == some v.koersdag && binnenTermijn v.gestortOp (.weken 2) neergelegd

/-- **Een bankafschrift van een half jaar geleden is te oud, en de oprichter mag de verklaring niet zelf meenemen.** Vijf maanden is de grens. Haalt hij het geld er intussen af, dan moet het terug, tenzij de nv het
met zoveel woorden goedvindt. -/
theorem art2_93a_vijfMaanden : let o := Datum.nr ⟨2026, 9, 1⟩; let b : Bankverklaring := { rekeningstandOp := some (Datum.nr ⟨2026, 4, 1⟩) }
    b.voldoet o none = true ∧ ({ b with rekeningstandOp := some (Datum.nr ⟨2026, 3, 31⟩) } : Bankverklaring).voldoet o none = false ∧ ({ b with aanvaardInAkte := false } : Bankverklaring).voldoet o none = false ∧
    ({ b with rekeningstandOp := none, aanvaardInAkte := false } : Bankverklaring).voldoet o none = true ∧ ({ b with aanNotaris := false } : Bankverklaring).voldoet o none = false ∧
    ({ b with doorBankInEER := false } : Bankverklaring).voldoet o none = false ∧ ({ b with rekeningstandOp := some (o + 1) } : Bankverklaring).voldoet o none = false ∧ ({ b with rekeningstandOp := some o } : Bankverklaring).voldoet o none = true ∧
    art2_93a_lid4_vergoeden 500 false = 500 ∧ art2_93a_lid4_vergoeden 500 true = 0 ∧ art2_93a_lid5_bericht false = .verklaringTerug ∧ art2_93a_lid5_bericht true = .berichtVanOprichting ∧
    ({ b with aanAkteGehecht := false } : Bankverklaring).voldoet o none = false := by decide +kernel

/-- **Bij dollars moet de bank de koers van de juiste dag noemen.** Is maanden voor de oprichting gestort, dan is dat de dag van de oprichting en niet die van de storting. -/
theorem art2_93a_dollars : let o := Datum.nr ⟨2026, 6, 1⟩; let v : VreemdeStorting := { gestortOp := Datum.nr ⟨2026, 3, 1⟩, oprichting := some o, uiterlijk := o }
    ({ tegenwaardeOp := some o } : Bankverklaring).voldoet o (some v) = true ∧ ({ tegenwaardeOp := some v.gestortOp } : Bankverklaring).voldoet o (some v) = false ∧ ({} : Bankverklaring).voldoet o (some v) = false := by
  decide +kernel

/-- **Ook wie na de oprichting dollars stort, heeft een bank nodig**: binnen twee weken, en met de koers van de dag van storting. -/
theorem art2_93a_dollarsLater : let d := Datum.nr ⟨2026, 9, 1⟩; let v : VreemdeStorting := { gestortOp := d, oprichting := none, uiterlijk := d }
    let b : Bankverklaring := { tegenwaardeOp := some d }
    art2_93a_lid6_voldaan b v (some (d + 14)) = true ∧ art2_93a_lid6_voldaan b v (some (d + 15)) = false ∧ art2_93a_lid6_voldaan b v none = false ∧
    art2_93a_lid6_voldaan { b with tegenwaardeOp := none } v (some d) = false ∧ art2_93a_lid6_voldaan { b with tegenwaardeOp := some (d + 1) } v (some (d + 1)) = false ∧
    art2_93a_lid6_voldaan { b with doorBankInEER := false } v (some d) = false := by decide +kernel

/-! ## Bijzondere afspraken bij de oprichting (art. 2:94) -/

/-- De rechtshandelingen van art. 2:94 lid 1. -/
@[artikel "2:94" 1]
inductive Oprichtingsafspraak where
  /-- a: een bijzondere verplichting voor de nv bij het nemen van aandelen. -/
  | bijzondereVerplichting
  /-- b: aandelen op andere voorwaarden dan voor het publiek. -/
  | andereVoorwaardenDanPubliek
  /-- c: een voordeel voor een oprichter of een bij de oprichting betrokken derde. -/
  | voordeelOprichter
  /-- d: inbreng anders dan in geld. -/
  | inbrengInNatura
  /-- Lid 3: de emissieafspraak van art. 2:80 lid 2. -/
  | plaatsingDoorBank
  | gewoon
  deriving DecidableEq, Repr

/-- Art. 2:94 lid 1 en 3: de afspraak moet in haar geheel in de akte of in een aangehecht stuk. -/
@[artikel "2:94" 1, artikel "2:94" 3]
def Oprichtingsafspraak.moetInAkte : Oprichtingsafspraak → Bool
  | .plaatsingDoorBank | .gewoon => false
  | _ => true

/-- Art. 2:94 lid 1 en 2: de nv kan rechten en verplichtingen uit de afspraak krijgen. Bij de oprichting als zij volgens lid 1 in de akte of een aangehecht stuk staat; daarna met voorafgaande goedkeuring van de algemene vergadering, of als de statuten het
bestuur uitdrukkelijk bevoegd maken. Lid 2 zegt alleen dat de handeling zonder een van beide niet kan worden "verricht" en noemt geen gevolg. Gekozen lezing: het bestuur is dan onbevoegd, en
alleen de nv kan zich daarop beroepen (art. 2:130 lid 3, `Ondertekenaar.bindtBinnenWet`). Andere lezing: er ontstaan geen rechten of verplichtingen, zoals bij lid 1. -/
@[artikel "2:94" 1, artikel "2:94" 2, artikel "2:94" 3]
def Oprichtingsafspraak.werkt (a : Oprichtingsafspraak) (naOprichting : Bool) (opname : Akteopname) (goedgekeurdVooraf statutenGevenBevoegdheid : Bool) : Bool :=
  !a.moetInAkte || if naOprichting then goedgekeurdVooraf || statutenGevenBevoegdheid else opname.volstaat

/-- **Een geheime afspraak tussen oprichters is niets waard.** Belooft de nv een oprichter een bonus, dan moet dat in de akte staan, of in een aangehecht stuk waarnaar de akte verwijst. De bank die de aandelen plaatst, hoeft dat niet. -/
theorem art2_94_geheim (g s : Bool) : Oprichtingsafspraak.voordeelOprichter.werkt false .niet true true = false ∧ Oprichtingsafspraak.voordeelOprichter.werkt false (.inAkte true) g s = true ∧
    Oprichtingsafspraak.voordeelOprichter.werkt false (.aangehecht true true true) g s = true ∧ Oprichtingsafspraak.voordeelOprichter.werkt false (.aangehecht true true false) g s = false ∧
    Oprichtingsafspraak.voordeelOprichter.werkt false (.aangehecht true false true) g s = false ∧ Oprichtingsafspraak.voordeelOprichter.werkt false (.inAkte false) g s = false ∧
    Oprichtingsafspraak.inbrengInNatura.werkt true (.inAkte true) false false = false ∧ Oprichtingsafspraak.inbrengInNatura.werkt true .niet false true = true ∧ Oprichtingsafspraak.inbrengInNatura.werkt true .niet true false = true ∧
    Oprichtingsafspraak.plaatsingDoorBank.werkt false .niet g s = true ∧ Oprichtingsafspraak.bijzondereVerplichting.moetInAkte = true ∧ Oprichtingsafspraak.andereVoorwaardenDanPubliek.moetInAkte = true ∧
    Oprichtingsafspraak.gewoon.moetInAkte = false := by cases g <;> cases s <;> decide

/-! ## Inbreng in natura beschrijven en waarderen (art. 2:94a en 2:94b) -/

/-- De beschrijving van wat wordt ingebracht of verkregen, met de verklaring van de accountant. -/
@[artikel "2:94a" 1, artikel "2:94a" 2, artikel "2:94b" 1, artikel "2:94b" 2, artikel "2:94c" 2, artikel "2:94c" 3]
structure Inbrengbeschrijving where
  /-- De dag waarop de toestand is beschreven. -/
  peildag : Dag
  /-- De methoden voldoen aan normen "die in het maatschappelijke verkeer als aanvaardbaar worden beschouwd", en de beschrijving noemt ze met de waarde. -/
  methodenAanvaardbaar : Bool := true
  doorAllenOndertekend : Bool := true
  /-- Beschrijving en verklaring zijn aan de akte van oprichting gehecht; na de oprichting niet nodig. -/
  aanAkteGehecht : Bool := true
  /-- De reden van een ontbrekende handtekening is gemeld. -/
  redenGemeld : Bool := false
  /-- Wie de verklaring aflegde, en de waarde die er volgens hem, "bij toepassing van … aanvaardbaar beschouwde waarderingsmethoden", ten minste is. -/
  verklaring : Option (Controleur × Nat) := none
  /-- Het is bekend dat de waarde na de beschrijving aanzienlijk is gedaald. Een daling die niemand kent, vraagt geen tweede verklaring. -/
  dalingBekend : Bool := false
  /-- Er is een tweede verklaring, met deze waarde. -/
  tweedeVerklaring : Option (Controleur × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 2: de accountant verklaart dat de waarde ten minste het vereiste bedrag is; na een bekende aanzienlijke daling is een tweede verklaring nodig. -/
@[artikel "2:94a" 2]
def Inbrengbeschrijving.waardeVerklaard (i : Inbrengbeschrijving) (vereist_ : Nat) : Bool :=
  let genoeg (v : Option (Controleur × Nat)) := v.any fun (c, w) => c.bevoegd && decide (vereist_ ≤ w)
  genoeg i.verklaring && (!i.dalingBekend || genoeg i.tweedeVerklaring)

/-- Art. 2:94a lid 1 en 2 en 2:94b lid 1 en 2: beschrijving en verklaring zijn in orde. De peildag ligt niet eerder dan zes maanden voor `ijkdag`: de oprichting, of daarna de dag waarop de aandelen worden genomen of
de bijstorting ingaat. Bij de oprichting ligt zij ook niet na de oprichting. Dat staat er niet, maar volgt uit lid 1, slot: de beschrijving wordt "aan de akte van oprichting gehecht", en wat aan de akte zit, kan geen latere toestand beschrijven. (Bij de bv, art. 2:204a, hoort zij niet aan de akte en geldt alleen de ondergrens.) Dan tekenen alle oprichters. Later mag een handtekening van een bestuurder met opgave van reden ontbreken. -/
@[artikel "2:94a" 1, artikel "2:94a" 2, artikel "2:94b" 1, artikel "2:94b" 2]
def Inbrengbeschrijving.voldoet (i : Inbrengbeschrijving) (bijOprichting : Bool) (ijkdag : Dag) (stortingsplicht : Nat) : Bool :=
  i.methodenAanvaardbaar && decide (maandenEerder ijkdag 6 ≤ i.peildag) && (!bijOprichting || (decide (i.peildag ≤ ijkdag) && i.aanAkteGehecht)) &&
    (i.doorAllenOndertekend || (!bijOprichting && i.redenGemeld)) && i.waardeVerklaard stortingsplicht

/-- **Een pand van een ton inbrengen voor twee ton aandelen komt niet langs de accountant.** Een taxatie van zeven maanden oud is te oud, en stort de markt in, dan moet de accountant opnieuw kijken. Bij de oprichting moet
elke oprichter tekenen, later volstaat een uitleg. -/
theorem art2_94a_pand : let o := Datum.nr ⟨2026, 9, 1⟩
    let i : Inbrengbeschrijving := { peildag := Datum.nr ⟨2026, 3, 1⟩, verklaring := some (.registeraccountant, 100) }
    i.voldoet true o 100 = true ∧ i.voldoet true o 101 = false ∧ ({ i with peildag := Datum.nr ⟨2026, 2, 28⟩ } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    ({ i with verklaring := some (.ander, 100) } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with verklaring := none } : Inbrengbeschrijving).voldoet true o 0 = false ∧
    ({ i with dalingBekend := true } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with dalingBekend := true, tweedeVerklaring := some (.registeraccountant, 100) } : Inbrengbeschrijving).voldoet true o 100 = true ∧
    ({ i with methodenAanvaardbaar := false } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with doorAllenOndertekend := false, redenGemeld := true } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    ({ i with doorAllenOndertekend := false, redenGemeld := true } : Inbrengbeschrijving).voldoet false o 100 = true ∧ ({ i with doorAllenOndertekend := false } : Inbrengbeschrijving).voldoet false o 100 = false ∧
    ({ i with peildag := o } : Inbrengbeschrijving).voldoet true o 100 = true ∧ ({ i with peildag := o + 1 } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    ({ i with aanAkteGehecht := false } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with aanAkteGehecht := false } : Inbrengbeschrijving).voldoet false o 100 = true := by decide +kernel

/-- **Terugrekenen vanaf het eind van een maand**: zes maanden voor 31 augustus 2026 is 28 februari, en vijf maanden ervoor 31 maart. Een beschrijving
van 28 februari is dus nog op tijd, een van 27 februari niet. -/
theorem art2_94a_maandeinde : let o := Datum.nr ⟨2026, 8, 31⟩
    let i : Inbrengbeschrijving := { peildag := Datum.nr ⟨2026, 2, 28⟩, verklaring := some (.registeraccountant, 100) }
    i.voldoet true o 100 = true ∧ ({ i with peildag := Datum.nr ⟨2026, 2, 27⟩ } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    maandenEerder o 5 = Datum.nr ⟨2026, 3, 31⟩ ∧ maandenEerder (Datum.nr ⟨2026, 1, 15⟩) 1 = Datum.nr ⟨2025, 12, 15⟩ := by decide +kernel

/-- Een inbreng waarvan de waarde al uit een andere bron blijkt (art. 2:94a lid 3). -/
@[artikel "2:94a" 3, artikel "2:94b" 3]
inductive Vrijgesteldeinbreng where
  /-- a: effecten of geldmarktinstrumenten, tegen de gewogen gemiddelde koers van de laatste drie maanden op een gereglementeerde markt. -/
  | effecten (notering : Notering) (gemiddeldeDrieMaanden : Bool)
  /-- b: gewaardeerd door een onafhankelijke deskundige met aanvaardbare methoden, op een dag hooguit zes maanden voor de inbreng. `effecten`: het gaat om effecten of geldmarktinstrumenten als bedoeld onder a. -/
  | deskundige (effecten onafhankelijkEnDeskundig methodenAanvaardbaar : Bool) (gewaardeerdOp : Dag)
  /-- c: de waarde volgt uit de vastgestelde en gecontroleerde jaarrekening over het laatste boekjaar. `effecten`: als bij b. -/
  | jaarrekening (effecten laatsteBoekjaar gecontroleerd : Bool)
  deriving DecidableEq, Repr

/-- Wie alsnog een beschrijving moet opmaken, met een accountantsverklaring (art. 2:94a lid 4 en 2:94b lid 3). -/
@[artikel "2:94a" 4, artikel "2:94b" 3]
inductive Alsnogbeschrijver where
  | oprichters | bestuur
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 4: wie alsnog een beschrijving moet maken. `bekendOp`: de dag waarop bekend werd dat door uitzonderlijke (bij effecten) of
nieuwe bijzondere omstandigheden de waarde op de dag van de inbreng "aanzienlijk zal zijn gewijzigd"; `none`: dat is niet bekend geworden.
Was het voor de oprichting bekend, dan de oprichters; werd het bekend tussen de oprichting en een latere inbreng, dan het bestuur. -/
@[artikel "2:94a" 4]
def art2_94a_lid4_alsnog (bekendOp : Option Dag) (oprichting inbreng : Dag) : Option Alsnogbeschrijver :=
  bekendOp.bind fun d => if d < oprichting then some .oprichters else if d < inbreng then some .bestuur else none

/-- Art. 2:94b lid 3, tweede zin: na de oprichting: is zoiets "voor de inbreng bekend", dan moet het bestuur alsnog een beschrijving maken. -/
@[artikel "2:94b" 3]
def art2_94b_lid3_alsnog (bekendOp : Option Dag) (inbreng : Dag) : Option Alsnogbeschrijver :=
  bekendOp.bind fun d => if d < inbreng then some .bestuur else none

/-- Art. 2:94a lid 4: de vorm van de alsnog gemaakte beschrijving. Die van de oprichters wordt "door alle oprichters … ondertekend" en met de
verklaring "aan de akte van oprichting gehecht"; voor die van het bestuur vraagt lid 4 dat niet. -/
@[artikel "2:94a" 4]
def Alsnogbeschrijver.vormGoed (a : Alsnogbeschrijver) (doorAllenOndertekend aanAkteGehecht : Bool) : Bool :=
  a == .bestuur || (doorAllenOndertekend && aanAkteGehecht)

/-- Art. 2:94a lid 3 en 4: beschrijving en accountantsverklaring zijn niet nodig: de akte zegt het (na de oprichting: het bestuur besloot het, art. 2:94b lid 3), de inbreng valt onder een van de gevallen, en niemand moet alsnog een
beschrijving maken (`art2_94a_lid4_alsnog`, `art2_94b_lid3_alsnog`). De gevallen b en c gelden voor inbreng "niet zijnde effecten of geldmarktinstrumenten als bedoeld in onderdeel a". -/
@[artikel "2:94a" 3, artikel "2:94a" 4, artikel "2:94b" 3]
def Vrijgesteldeinbreng.zonderVerklaring (v : Vrijgesteldeinbreng) (inAkteOfBesluit : Bool) (alsnog : Option Alsnogbeschrijver) (inbreng : Dag) : Bool :=
  inAkteOfBesluit && alsnog.isNone && match v with
    | .effecten n g => n.beurs && g
    | .deskundige e d m op => !e && d && m && decide (maandenEerder inbreng 6 ≤ op ∧ op ≤ inbreng)
    | .jaarrekening e l g => !e && l && g

vereist WetOpHetFinancieelToezicht art "1:1" voor Vrijgesteldeinbreng.zonderVerklaring omdat "art. 2:94a lid 3 onder a: effecten en geldmarktinstrumenten"

/-- **Beursaandelen hoeven niet te worden getaxeerd, tenzij de koers net is ingestort.** Aandelen van een handelsfaciliteit buiten de beurs moeten dat wel. -/
theorem art2_94a_beurskoers : let d := Datum.nr ⟨2026, 9, 1⟩
    let vrij := fun (v : Vrijgesteldeinbreng) => v.zonderVerklaring true none d
    vrij (.effecten .gereglementeerdeMarkt true) = true ∧ (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt true).zonderVerklaring true (some .bestuur) d = false ∧
    (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt true).zonderVerklaring false none d = false ∧ vrij (.effecten .multilateraleHandelsfaciliteit true) = false ∧
    vrij (.effecten .gereglementeerdeMarkt false) = false ∧ vrij (.deskundige false true true (Datum.nr ⟨2026, 3, 1⟩)) = true ∧
    vrij (.deskundige false true true (Datum.nr ⟨2026, 2, 28⟩)) = false ∧ vrij (.deskundige false true true d) = true ∧ vrij (.deskundige false true true (d + 1)) = false ∧
    vrij (.deskundige false false true d) = false ∧ vrij (.deskundige false true false d) = false ∧ vrij (.jaarrekening false true true) = true ∧
    vrij (.jaarrekening false true false) = false ∧ vrij (.jaarrekening false false true) = false := by decide +kernel

/-- **Voor effecten is er maar één weg langs de accountant: de beurskoers.** Een taxatie of een jaarrekening helpt daar niet (art. 2:94a lid 3 onder b en c). -/
theorem art2_94a_effecten (d m l g : Bool) (op inbreng : Dag) (a : Option Alsnogbeschrijver) (akte : Bool) :
    (Vrijgesteldeinbreng.deskundige true d m op).zonderVerklaring akte a inbreng = false ∧
    (Vrijgesteldeinbreng.jaarrekening true l g).zonderVerklaring akte a inbreng = false := by simp [Vrijgesteldeinbreng.zonderVerklaring]

/-- **Stort de markt in voor de oprichting, dan moeten de oprichters alsnog aan het werk; gebeurt het erna, dan het bestuur.** Wat pas na de
inbreng bekend wordt, verandert niets. -/
theorem art2_94a_marktStortIn : art2_94a_lid4_alsnog (some 9) 10 20 = some .oprichters ∧ art2_94a_lid4_alsnog (some 10) 10 20 = some .bestuur ∧
    art2_94a_lid4_alsnog (some 19) 10 20 = some .bestuur ∧ art2_94a_lid4_alsnog (some 20) 10 20 = none ∧ art2_94a_lid4_alsnog none 10 20 = none ∧
    art2_94b_lid3_alsnog (some 19) 20 = some .bestuur ∧ art2_94b_lid3_alsnog (some 20) 20 = none ∧ art2_94b_lid3_alsnog none 20 = none ∧
    Alsnogbeschrijver.oprichters.vormGoed true false = false ∧ Alsnogbeschrijver.oprichters.vormGoed false true = false ∧
    Alsnogbeschrijver.oprichters.vormGoed true true = true ∧ Alsnogbeschrijver.bestuur.vormGoed false false = true := by decide

/-- Wat er bij een inbreng zonder accountant naar het handelsregister gaat. -/
@[artikel "2:94a" 5, artikel "2:94b" 4]
structure Registerverklaring where
  /-- Zij beschrijft de inbreng, met de toegekende waarde en de toegepaste waarderingsmethoden. -/
  metWaardeEnMethoden : Bool := true
  /-- Zij vermeldt of de waarde ten minste het bedrag van de stortingsplicht beloopt. -/
  vermeldtStortingsplicht : Bool := true
  /-- De mededeling dat er geen nieuwe bijzondere omstandigheden zijn. -/
  geenNieuweOmstandigheden : Bool := true
  ondertekendOfReden : Bool := true
  neergelegd : Option Dag
  deriving DecidableEq, Repr

/-- De aankondiging van art. 2:94b lid 4 zegt meer dan de verklaring van art. 2:94a lid 5. -/
@[artikel "2:94b" 4, artikel "2:94c" 4]
structure Inbrengaankondiging extends Registerverklaring where
  /-- "de namen van de inbrengers". -/
  metInbrengers : Bool := true
  /-- "het bedrag van het aldus gestorte deel van het geplaatste kapitaal". -/
  metGestortBedrag : Bool := true
  /-- De datum van het besluit tot uitgifte van art. 2:96 lid 1; bij art. 2:94c lid 4 de datum van de rechtshandeling. -/
  metDatum : Bool := true
  deriving DecidableEq, Repr

/-- De verklaring zegt wat zij moet zeggen en is getekend. -/
@[artikel "2:94a" 5, artikel "2:94b" 4]
def Registerverklaring.inhoudGoed (r : Registerverklaring) : Bool :=
  r.metWaardeEnMethoden && r.vermeldtStortingsplicht && r.geenNieuweOmstandigheden && r.ondertekendOfReden

/-- Art. 2:94a lid 5: bij de oprichting: een verklaring van de oprichters binnen een maand na de inbreng. -/
@[artikel "2:94a" 5]
def art2_94a_lid5_voldaan (r : Registerverklaring) (inbreng : Dag) : Bool := r.inhoudGoed && binnenTermijn inbreng (.maanden 1) r.neergelegd

/-- Art. 2:94b lid 4 en 2:94c lid 4, derde zin: na de oprichting: een aankondiging uiterlijk op de achtste dag voor de inbreng, en binnen een maand erna een verklaring. Die laatste hoeft alleen te vermelden dat er sinds de aankondiging geen
nieuwe bijzondere omstandigheden zijn, en moet zijn getekend. Bij art. 2:94c gaat het om een rechtshandeling met een oprichter; die dag is dan `inbreng`. -/
@[artikel "2:94b" 4, artikel "2:94c" 4]
def art2_94b_lid4_voldaan (aankondiging : Inbrengaankondiging) (achteraf : Registerverklaring) (inbreng : Dag) : Bool :=
  aankondiging.inhoudGoed && aankondiging.metInbrengers && aankondiging.metGestortBedrag && aankondiging.metDatum &&
    aankondiging.neergelegd.any (fun d => decide (d + 8 ≤ inbreng)) &&
    achteraf.geenNieuweOmstandigheden && achteraf.ondertekendOfReden && binnenTermijn inbreng (.maanden 1) achteraf.neergelegd

/-- Art. 2:94b lid 5: aandeelhouders verlangen alsnog een beschrijving met verklaring, bij een inbreng die op een deskundige of jaarrekening steunt: samen vijf procent van het kapitaal van voor de uitgifte, zowel op de dag van het besluit tot
uitgifte als bij het verzoek, en uiterlijk op de dag voor de inbreng. -/
@[artikel "2:94b" 5]
def art2_94b_lid5_alsnog (v : Vrijgesteldeinbreng) (kapitaalBijBesluit kapitaalBijVerzoek geplaatstBijBesluit : Nat) (verzocht inbreng : Dag) : Bool :=
  (match v with | .effecten .. => false | _ => true) && decide (geplaatstBijBesluit ≤ 20 * kapitaalBijBesluit ∧ geplaatstBijBesluit ≤ 20 * kapitaalBijVerzoek ∧ verzocht < inbreng)

/-- **Vijf procent van de aandeelhouders kan de accountant alsnog laten komen**, tot de dag voor de inbreng, en niet bij beursaandelen: daar spreekt de koers. Wie intussen aandelen verkocht en onder de vijf procent zakt, is zijn
stem kwijt. -/
theorem art2_94b_vijfProcent : let d := Datum.nr ⟨2026, 9, 1⟩; let j := Vrijgesteldeinbreng.jaarrekening false true true
    art2_94b_lid5_alsnog j 5 5 100 (d - 1) d = true ∧ art2_94b_lid5_alsnog j 5 5 100 d d = false ∧ art2_94b_lid5_alsnog j 5 4 100 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 4 5 100 (d - 1) d = false ∧
    art2_94b_lid5_alsnog (.effecten .gereglementeerdeMarkt true) 50 50 100 (d - 1) d = false ∧ art2_94b_lid5_alsnog (.deskundige false true true d) 5 5 100 (d - 1) d = true ∧
    art2_94b_lid4_voldaan { neergelegd := some (d - 8) } { neergelegd := some (d + 30) } d = true ∧ art2_94b_lid4_voldaan { neergelegd := some (d - 7) } { neergelegd := some (d + 30) } d = false ∧
    art2_94b_lid4_voldaan { neergelegd := some (d - 8) } { neergelegd := some (d + 31) } d = false ∧ art2_94b_lid4_voldaan { neergelegd := none } { neergelegd := some d } d = false ∧
    art2_94a_lid5_voldaan { neergelegd := some (d + 30) } d = true ∧ art2_94a_lid5_voldaan { neergelegd := some (d + 30), geenNieuweOmstandigheden := false } d = false ∧
    art2_94a_lid5_voldaan { neergelegd := some d, metWaardeEnMethoden := false } d = false ∧ art2_94a_lid5_voldaan { neergelegd := some d, vermeldtStortingsplicht := false } d = false ∧
    art2_94a_lid5_voldaan { neergelegd := some d, ondertekendOfReden := false } d = false := by
  decide +kernel

/-- **De aankondiging moet alles zeggen, de verklaring achteraf alleen dat er niets is veranderd** (art. 2:94b lid 4). Zonder de namen van de
inbrengers, het gestorte bedrag of de datum van het besluit is de aankondiging niet goed. -/
theorem art2_94b_aankondiging : let d := Datum.nr ⟨2026, 9, 1⟩
    let a : Inbrengaankondiging := { neergelegd := some (d - 8) }; let r : Registerverklaring := { neergelegd := some d }
    art2_94b_lid4_voldaan a r d = true ∧ art2_94b_lid4_voldaan a { r with metWaardeEnMethoden := false, vermeldtStortingsplicht := false } d = true ∧
    art2_94b_lid4_voldaan a { r with geenNieuweOmstandigheden := false } d = false ∧ art2_94b_lid4_voldaan a { r with ondertekendOfReden := false } d = false ∧
    art2_94b_lid4_voldaan { a with metInbrengers := false } r d = false ∧ art2_94b_lid4_voldaan { a with metGestortBedrag := false } r d = false ∧
    art2_94b_lid4_voldaan { a with metDatum := false } r d = false ∧ art2_94b_lid4_voldaan { a with metWaardeEnMethoden := false } r d = false := by
  decide +kernel

/-! ## Inbreng binnen een concern (art. 2:94a lid 6–8) -/

/-- Een rechtspersoon die alle uit te geven aandelen neemt, alleen of met andere, tegen inbreng in natura. -/
@[artikel "2:94a" 6]
structure Inbrenger where
  /-- b: titel 9 of Richtlijn 2013/34/EU geldt voor zijn jaarrekening. -/
  jaarrekeningVolgensTitel9 : Bool := true
  /-- Het nominale bedrag van de aandelen die hij neemt. -/
  nominaal : Nat
  /-- c: niet uitkeerbare reserves. -/
  nietUitkeerbareReserves : Nat
  /-- d: het bedrag dat hij toezegt voor schulden van de nv aan derden. -/
  toegezegd : Nat
  /-- e: de balansdag van zijn laatst vastgestelde, gedeponeerde balans met accountantsverklaring. -/
  gedeponeerdeBalans : Option Dag
  /-- f: de reserve die hij afzondert, uit reserves waarvan de aard dat toelaat. -/
  afgezonderd : Nat
  /-- g: opgave van zijn toezegging aan het handelsregister. -/
  toezeggingOpgegeven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 6 onder b–g: deze inbrenger voldoet. -/
@[artikel "2:94a" 6]
def Inbrenger.voldoet (i : Inbrenger) (inbreng : Dag) : Bool :=
  i.jaarrekeningVolgensTitel9 && decide (i.nominaal ≤ i.nietUitkeerbareReserves ∧ i.nominaal ≤ i.toegezegd ∧ i.nominaal ≤ i.afgezonderd) && i.gedeponeerdeBalans.any (fun d => decide (inbreng < Kalender.maandenLater d 18)) &&
    i.toezeggingOpgegeven

/-- Art. 2:94a lid 6 en 2:94b lid 6: beschrijving en accountantsverklaring zijn niet nodig: alle oprichters (later: alle aandeelhouders) besloten ervan af te zien, dat is opgegeven aan het handelsregister, alle aandelen gaan naar deze
inbrengers en elk van hen voldoet. -/
@[artikel "2:94a" 6, artikel "2:94b" 6]
def concernvrijstelling (allenZienAf besluitOpgegeven allenInNatura : Bool) (inbrengers : List Inbrenger) (inbreng : Dag) : Bool :=
  allenZienAf && besluitOpgegeven && allenInNatura && !inbrengers.isEmpty && inbrengers.all (·.voldoet inbreng)

/-- Art. 2:94a lid 6 onder d en lid 7: het tijdvak tot een jaar nadat de jaarrekening over het boekjaar van de inbreng is gedeponeerd. De inbrenger mag zijn aandelen zolang niet verkopen. `none`: nog niet gedeponeerd. -/
@[artikel "2:94a" 6, artikel "2:94a" 7]
def art2_94a_lid7_magVervreemden (gedeponeerd : Option Dag) (op : Dag) : Bool := gedeponeerd.any fun d => decide (Kalender.jarenLater d 1 < op)

/-- Art. 2:94a lid 7: de reserve die hij op deze dag moet aanhouden: het hele bedrag tot twee jaar na dat tijdvak, daarna wat aan opgegeven vorderingen openstaat; betalingen gaan er steeds af. -/
@[artikel "2:94a" 7]
def art2_94a_lid7_reserve (oorspronkelijk betaald openstaand : Nat) (gedeponeerd : Option Dag) (op : Dag) : Nat :=
  let rest := oorspronkelijk - betaald
  if gedeponeerd.any fun d => decide (Kalender.jarenLater d 3 < op) then min rest openstaand else rest

/-- Een vordering van een schuldeiser op de nv waarvoor de inbrengers instaan. -/
@[artikel "2:94a" 6]
structure Concernvordering where
  ontstaan : Dag
  /-- De dag waarop zij schriftelijk bij een van de inbrengers is opgegeven. -/
  opgegeven : Option Dag
  nvKanBetalen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 6 onder d: de inbrenger moet voor de schuld geld ter beschikking stellen: zij ontstond tussen de plaatsing en een jaar na het deponeren, de nv betaalt niet, en zij is binnen twee jaar na het deponeren opgegeven.
`gedeponeerd`: de dag waarop de jaarrekening over het boekjaar van de inbreng is gedeponeerd; `none`: nog niet, en dan lopen beide termijnen nog. -/
@[artikel "2:94a" 6]
def Concernvordering.gedekt (v : Concernvordering) (geplaatst : Dag) (gedeponeerd : Option Dag) : Bool :=
  !v.nvKanBetalen && decide (geplaatst ≤ v.ontstaan) && gedeponeerd.all (fun g => decide (v.ontstaan ≤ Kalender.jarenLater g 1)) &&
    v.opgegeven.any fun o => gedeponeerd.all fun g => decide (o ≤ Kalender.jarenLater g 2)

/-- Wat er onder het bewind over deze vorderingen kan (art. 2:94a lid 8). -/
@[artikel "2:94a" 8]
inductive Concernbewind where
  /-- Een verzoek om bewind bij de kantonrechter van de woonplaats van de nv. -/
  | instellen (doorInbrengerOfSchuldeiser : Bool)
  /-- Een schuldeiser verrekent met een schuld aan een inbrenger. -/
  | verrekenen (t : Tegenvordering)
  /-- De schuldeiser draagt de vordering over of bezwaart haar, vrij van het bewind. -/
  | beschikkenVrijVanLast
  /-- Een derde verhaalt zich op de vordering vrij van het bewind. -/
  | uitwinnenVrijVanLast (schuldDoorBewindvoerderGemaakt : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 8: dit is mogelijk. Over de vorderingen kan "slechts onder de last van het bewind worden beschikt"; de uitzondering voor schulden uit handelingen van de bewindvoerder geldt alleen voor uitwinnen. -/
@[artikel "2:94a" 8]
def Concernbewind.mogelijk : Concernbewind → Bool
  | .instellen b => b
  | .verrekenen _ => false
  | .beschikkenVrijVanLast => false
  | .uitwinnenVrijVanLast b => b

vereist Faillissementswet voor Concernbewind.mogelijk omdat "art. 2:94a lid 8: verificatie van vorderingen en vereffening, van overeenkomstige toepassing"

/-- **Een moeder kan zonder accountant inbrengen, maar staat dan wel in voor de schulden van haar dochter.** Haar balans mag nog geen achttien maanden oud zijn, en één euro te weinig reserve is te weinig. -/
theorem art2_94a_moeder : let d := Datum.nr ⟨2026, 9, 1⟩
    let m : Inbrenger := { nominaal := 100, nietUitkeerbareReserves := 100, toegezegd := 100, gedeponeerdeBalans := some (Datum.nr ⟨2025, 3, 2⟩), afgezonderd := 100 }
    concernvrijstelling true true true [m] d = true ∧ concernvrijstelling true true true [m, { m with toegezegd := 99 }] d = false ∧ concernvrijstelling true true true [{ m with nietUitkeerbareReserves := 99 }] d = false ∧
    concernvrijstelling true true true [{ m with afgezonderd := 99 }] d = false ∧ concernvrijstelling true true true [{ m with gedeponeerdeBalans := some (Datum.nr ⟨2025, 3, 1⟩) }] d = false ∧
    concernvrijstelling true true true [{ m with gedeponeerdeBalans := none }] d = false ∧ concernvrijstelling false true true [m] d = false ∧ concernvrijstelling true false true [m] d = false ∧ concernvrijstelling true true false [m] d = false ∧
    concernvrijstelling true true true [] d = false ∧ concernvrijstelling true true true [{ m with jaarrekeningVolgensTitel9 := false }] d = false ∧ concernvrijstelling true true true [{ m with toezeggingOpgegeven := false }] d = false := by
  decide +kernel

/-- **Drie jaar nadat de jaarrekening is gedeponeerd, komt de reserve vrij, behalve voor wat nog openstaat.** De aandelen kan de moeder al na een jaar verkopen. Een schuldeiser heeft twee jaar om zich te melden. -/
theorem art2_94a_nasleep (t : Tegenvordering) : let p := Datum.nr ⟨2025, 9, 1⟩; let g := Datum.nr ⟨2026, 6, 1⟩
    art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2027, 6, 1⟩) = false ∧ art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2027, 6, 2⟩) = true ∧ art2_94a_lid7_magVervreemden none (Datum.nr ⟨2040, 1, 1⟩) = false ∧
    art2_94a_lid7_reserve 100 30 10 (some g) (Datum.nr ⟨2029, 6, 1⟩) = 70 ∧ art2_94a_lid7_reserve 100 30 10 (some g) (Datum.nr ⟨2029, 6, 2⟩) = 10 ∧ art2_94a_lid7_reserve 100 30 90 (some g) (Datum.nr ⟨2029, 6, 2⟩) = 70 ∧
    art2_94a_lid7_reserve 100 30 10 none (Datum.nr ⟨2040, 1, 1⟩) = 70 ∧ ({ ontstaan := Datum.nr ⟨2027, 6, 1⟩, opgegeven := some (Datum.nr ⟨2028, 6, 1⟩) } : Concernvordering).gedekt p (some g) = true ∧
    ({ ontstaan := Datum.nr ⟨2027, 6, 2⟩, opgegeven := some (Datum.nr ⟨2028, 6, 1⟩) } : Concernvordering).gedekt p (some g) = false ∧ ({ ontstaan := p, opgegeven := some (Datum.nr ⟨2028, 6, 2⟩) } : Concernvordering).gedekt p (some g) = false ∧
    ({ ontstaan := p, opgegeven := some g } : Concernvordering).gedekt p (some g) = true ∧ ({ ontstaan := p - 1, opgegeven := some g } : Concernvordering).gedekt p (some g) = false ∧ ({ ontstaan := p, opgegeven := none } : Concernvordering).gedekt p (some g) = false ∧
    ({ ontstaan := p, opgegeven := some g, nvKanBetalen := true } : Concernvordering).gedekt p (some g) = false ∧ (Concernbewind.verrekenen t).mogelijk = false ∧ Concernbewind.beschikkenVrijVanLast.mogelijk = false ∧
    ({ ontstaan := Datum.nr ⟨2030, 1, 1⟩, opgegeven := some (Datum.nr ⟨2030, 1, 2⟩) } : Concernvordering).gedekt p none = true ∧ ({ ontstaan := p - 1, opgegeven := some g } : Concernvordering).gedekt p none = false ∧
    ({ ontstaan := p, opgegeven := none } : Concernvordering).gedekt p none = false ∧ (Concernbewind.instellen false).mogelijk = false ∧
    (Concernbewind.uitwinnenVrijVanLast true).mogelijk = true ∧ (Concernbewind.uitwinnenVrijVanLast false).mogelijk = false := by
  simp only [Concernbewind.mogelijk]; decide +kernel

/-- Art. 2:94b lid 8: het artikel geldt niet voor deze inbreng: "aandelen of certificaten van aandelen, daarin converteerbare rechten of winstbewijzen van een andere rechtspersoon" (`effectenVanAnder`) waarop de nv een openbaar bod deed, als ten minste een deel ervan in ruime zin is genoteerd. -/
@[artikel "2:94b" 8]
def art2_94b_lid8_openbaarBod (effectenVanAnder bodUitgebracht : Bool) (n : Notering) : Bool := effectenVanAnder && bodUitgebracht && n.ruim

/-- Een deel van een inbreng na de oprichting. -/
@[artikel "2:94b" 8]
structure Inbrengdeel where
  waarde : Nat
  /-- Aandelen, certificaten, daarin converteerbare rechten of winstbewijzen van een andere rechtspersoon. -/
  effectenVanAnder : Bool := false
  bodUitgebracht : Bool := false
  notering : Notering := .geen
  deriving DecidableEq, Repr

/-- Art. 2:94b lid 8: "niet van toepassing voor zover": alleen voor het andere deel van de inbreng zijn beschrijving en verklaring nodig. Uitkomst: de waarde van dat deel. -/
@[artikel "2:94b" 8]
def art2_94b_lid8_onderArtikel (delen : List Inbrengdeel) : Nat :=
  ((delen.filter fun d => !art2_94b_lid8_openbaarBod d.effectenVanAnder d.bodUitgebracht d.notering).map (·.waarde)).sum

/-- Art. 2:94b lid 7: de accountantsverklaring ligt met de namen van de inbrengers en het gestorte bedrag bij het handelsregister, binnen acht dagen nadat de aandelen zijn genomen of de bijstorting opeisbaar werd. -/
@[artikel "2:94b" 7]
def art2_94b_lid7_opTijd (genomenOfOpeisbaar : Dag) (metNamenEnBedrag : Bool) (neergelegd : Option Dag) : Bool := metNamenEnBedrag && binnenTermijn genomenOfOpeisbaar (.dagen 8) neergelegd

/-- **Bij een overname met eigen aandelen hoeft niemand duizenden pakketjes te taxeren.** Ook een doelwit aan een beurs in New York telt; een doelwit zonder notering niet. -/
theorem art2_94b_overname : art2_94b_lid8_openbaarBod true true .vergelijkbaarBuitenEU = true ∧ art2_94b_lid8_openbaarBod true true .geen = false ∧ art2_94b_lid8_openbaarBod true false .gereglementeerdeMarkt = false ∧
    art2_94b_lid8_openbaarBod false true .gereglementeerdeMarkt = false ∧
    art2_94b_lid8_onderArtikel [{ waarde := 100, effectenVanAnder := true, bodUitgebracht := true, notering := .gereglementeerdeMarkt }, { waarde := 30 }] = 30 ∧
    art2_94b_lid7_opTijd 100 true (some 108) = true ∧ art2_94b_lid7_opTijd 100 true (some 115) = false ∧ art2_94b_lid7_opTijd 100 false (some 100) = false := by decide +kernel

/-! ## Kopen van een oprichter (art. 2:94c) -/

/-- Wat voor verkrijging het is, voor art. 2:94c lid 7. -/
@[artikel "2:94c" 7]
inductive Oprichtersverkrijging where
  /-- a: op een openbare veiling of ter beurze. -/
  | veilingOfBeurs
  /-- b: onder de bedongen voorwaarden hoort zij tot de gewone bedrijfsuitoefening van de nv. -/
  | gewoneBedrijfsuitoefening
  /-- c: er is een verklaring als bedoeld in art. 2:94a lid 2 voor afgelegd. -/
  | metInbrengverklaring
  /-- d: ten gevolge van fusie of splitsing. -/
  | fusieOfSplitsing
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:94c lid 7: deze verkrijging blijft buiten beschouwing. -/
@[artikel "2:94c" 7]
def Oprichtersverkrijging.buitenBeschouwing (o : Oprichtersverkrijging) : Bool := o != .anders

/-- Het beroep op een geval van art. 2:94a lid 3 (art. 2:94c lid 4, eerste zin, met 2:94b lid 3). -/
@[artikel "2:94c" 4]
structure Vrijstellingsberoep where
  geval : Vrijgesteldeinbreng
  /-- Het bestuur besloot af te zien van de verklaring. -/
  besluitBestuur : Bool := true
  /-- De dag waarop bekend werd dat de waarde aanzienlijk zal zijn gewijzigd (art. 2:94b lid 3, tweede zin). -/
  wijzigingBekendOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Een aankoop door de nv kort na de oprichting. -/
@[artikel "2:94c" 1, artikel "2:94c" 7]
structure Oprichterstransactie where
  /-- De laatste dag waarop de goederen van een oprichter waren; `none`: dat zijn zij nooit geweest. -/
  laatstVanOprichter : Option Dag := none
  ingeschreven : Dag
  verricht : Dag
  goedgekeurdDoorAV : Bool := false
  /-- De beschrijving van lid 2 met de verklaring van lid 3. -/
  beschrijving : Option Inbrengbeschrijving := none
  /-- Lid 4: de nv zag af van de verklaring. -/
  vrijstelling : Option Vrijstellingsberoep := none
  soort : Oprichtersverkrijging := .anders
  deriving DecidableEq, Repr

/-- Art. 2:94c lid 2: de beschrijving is in orde: de toestand op een dag "die niet voor de oprichting ligt", met aanvaardbare methoden, en getekend of met opgave van reden. Een gebrek hierin
maakt de aankoop niet vernietigbaar: lid 1 noemt alleen de goedkeuring en de verklaring van lid 3. -/
@[artikel "2:94c" 2]
def Inbrengbeschrijving.voldoetNaOprichting (i : Inbrengbeschrijving) (oprichting : Dag) : Bool :=
  i.methodenAanvaardbaar && decide (oprichting ≤ i.peildag) && (i.doorAllenOndertekend || i.redenGemeld)

/-- Art. 2:94c lid 3 en 4: de verklaring van lid 3 is er (de goederen zijn ten minste evenveel waard als de tegenprestatie), of zij is volgens lid 4 niet nodig. -/
@[artikel "2:94c" 3, artikel "2:94c" 4]
def Oprichterstransactie.verklaringOfVrijstelling (t : Oprichterstransactie) (tegenprestatie : Nat) : Bool :=
  t.beschrijving.any (·.waardeVerklaard tegenprestatie) ||
    t.vrijstelling.any fun v => v.geval.zonderVerklaring v.besluitBestuur (art2_94b_lid3_alsnog v.wijzigingBekendOp t.verricht) t.verricht

/-- Art. 2:94c lid 1, 4 en 7: hoe de aankoop ervoor staat. Zonder goedkeuring van de algemene vergadering of zonder verklaring is zij vernietigbaar ten behoeve van de nv, als de goederen "een jaar voor de oprichting of nadien" van een oprichter waren en
zij is verricht "voordat twee jaren zijn verstreken na de inschrijving". Gekozen lezing: op dezelfde datum twee jaar later zijn die jaren verstreken. Andere lezing: die dag telt nog mee. -/
@[artikel "2:94c" 1, artikel "2:94c" 4, artikel "2:94c" 7]
def Oprichterstransactie.geldigheid (t : Oprichterstransactie) (oprichting : Dag) (tegenprestatie : Nat) : Geldigheid :=
  if t.laatstVanOprichter.any (fun d => decide (maandenEerder oprichting 12 ≤ d)) && !t.soort.buitenBeschouwing && decide (t.verricht < Kalender.jarenLater t.ingeschreven 2) &&
    !(t.goedgekeurdDoorAV && t.verklaringOfVrijstelling tegenprestatie) then .vernietigbaar else .geldig

/-- Art. 2:94c lid 6: de verklaring ligt binnen acht dagen na de transactie, of na een latere goedkeuring, bij het handelsregister. -/
@[artikel "2:94c" 6]
def art2_94c_lid6_opTijd (verricht : Dag) (goedgekeurdAchteraf : Option Dag) (neergelegd : Option Dag) : Bool := binnenTermijn (goedgekeurdAchteraf.getD verricht) (.dagen 8) neergelegd

/-- **De regels over inbreng zijn niet te omzeilen door eerst geld te storten en daarna je oude auto aan de nv te verkopen.** Twee jaar lang kan de nv zo'n koop vernietigen als de vergadering of de accountant er niet naar keek. -/
theorem art2_94c_oudeAuto : let o := Datum.nr ⟨2025, 3, 1⟩
    let t : Oprichterstransactie := { laatstVanOprichter := some (o + 300), ingeschreven := o + 5, verricht := o + 300 }
    let goed : Inbrengbeschrijving := { peildag := o, verklaring := some (.registeraccountant, 100) }
    let av : Oprichterstransactie := { t with goedgekeurdDoorAV := true }
    t.geldigheid o 100 = .vernietigbaar ∧ ({ av with beschrijving := some goed } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    ({ av with beschrijving := some goed } : Oprichterstransactie).geldigheid o 101 = .vernietigbaar ∧ ({ t with beschrijving := some goed } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    av.geldigheid o 100 = .vernietigbaar ∧ ({ av with beschrijving := some { goed with verklaring := some (.ander, 100) } } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with verricht := Datum.nr ⟨2027, 3, 6⟩ } : Oprichterstransactie).geldigheid o 100 = .geldig ∧ ({ t with verricht := Datum.nr ⟨2027, 3, 5⟩ } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with laatstVanOprichter := none } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    ({ t with laatstVanOprichter := some (Datum.nr ⟨2024, 3, 1⟩) } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with laatstVanOprichter := some (Datum.nr ⟨2024, 2, 29⟩) } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    art2_94c_lid6_opTijd o (some (o + 60)) (some (o + 65)) = true ∧ art2_94c_lid6_opTijd o none (some (o + 65)) = false := by decide +kernel

/-- **Een vergeten handtekening onder de beschrijving maakt de koop niet vernietigbaar**, een ontbrekende accountantsverklaring wel: art. 2:94c lid 1 noemt alleen
de goedkeuring en "de verklaring, bedoeld in lid 3". -/
theorem art2_94c_handtekening : let o := Datum.nr ⟨2025, 3, 1⟩
    let slordig : Inbrengbeschrijving := { peildag := o, verklaring := some (.registeraccountant, 100), doorAllenOndertekend := false }
    let t : Oprichterstransactie := { laatstVanOprichter := some o, ingeschreven := o, verricht := o + 300, goedgekeurdDoorAV := true, beschrijving := some slordig }
    slordig.voldoetNaOprichting o = false ∧ ({ slordig with redenGemeld := true } : Inbrengbeschrijving).voldoetNaOprichting o = true ∧
    ({ slordig with doorAllenOndertekend := true, peildag := o - 1 } : Inbrengbeschrijving).voldoetNaOprichting o = false ∧
    ({ slordig with doorAllenOndertekend := true, methodenAanvaardbaar := false } : Inbrengbeschrijving).voldoetNaOprichting o = false ∧
    t.geldigheid o 100 = .geldig ∧ ({ t with beschrijving := some { slordig with verklaring := none } } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar := by
  decide +kernel

/-- **Zonder accountant kan het alleen in de gevallen van art. 2:94a lid 3**: met een besluit van het bestuur, een taxatie van hooguit zes maanden oud, en zolang
niet bekend is dat de waarde aanzienlijk wijzigt. Wat op een veiling, in de gewone bedrijfsuitoefening of bij een fusie wordt verkregen, valt buiten het artikel. -/
theorem art2_94c_vrijstelling : let o := Datum.nr ⟨2025, 3, 1⟩; let d := Datum.nr ⟨2026, 3, 1⟩
    let t : Oprichterstransactie := { laatstVanOprichter := some d, ingeschreven := o, verricht := d, goedgekeurdDoorAV := true }
    let met := fun v => ({ t with vrijstelling := some v } : Oprichterstransactie).geldigheid o 100
    met { geval := .deskundige false true true (Datum.nr ⟨2025, 9, 1⟩) } = .geldig ∧ met { geval := .deskundige false true true (Datum.nr ⟨2025, 8, 31⟩) } = .vernietigbaar ∧
    met { geval := .jaarrekening false true true } = .geldig ∧ met { geval := .jaarrekening false true true, besluitBestuur := false } = .vernietigbaar ∧
    met { geval := .jaarrekening false true true, wijzigingBekendOp := some (d - 1) } = .vernietigbaar ∧
    ([Oprichtersverkrijging.veilingOfBeurs, .gewoneBedrijfsuitoefening, .metInbrengverklaring, .fusieOfSplitsing, .anders].map
      fun s => ({ t with soort := s } : Oprichterstransactie).geldigheid o 100) = [.geldig, .geldig, .geldig, .geldig, .vernietigbaar] := by decide +kernel

/-! ## Grenzen -/

/-- **Een dag te laat bij het handelsregister is te laat, en 4,8 procent is geen vijf.** -/
theorem art2_94_dagTeLaat : let d := Datum.nr ⟨2026, 9, 1⟩; let j := Vrijgesteldeinbreng.jaarrekening false true true
    art2_94a_lid5_voldaan { neergelegd := some (d + 31) } d = false ∧ art2_94b_lid7_opTijd d true (some (d + 8)) = true ∧ art2_94b_lid7_opTijd d true (some (d + 9)) = false ∧ art2_94c_lid6_opTijd d none (some (d + 8)) = true ∧ art2_94c_lid6_opTijd d none (some (d + 9)) = false ∧
    art2_94b_lid5_alsnog j 48 50 1000 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 50 48 1000 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 50 50 1000 (d - 1) d = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
