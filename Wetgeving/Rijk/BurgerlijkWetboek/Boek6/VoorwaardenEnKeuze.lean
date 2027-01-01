import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling

/-!
# Burgerlijk Wetboek Boek 6: meer schuldeisers, keuze en voorwaarde

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:15 lid 1 en 2: het vorderingsrecht is gelijk verdeeld, anders verdeeld
krachtens wet, gewoonte of rechtshandeling, of één gezamenlijk recht. -/
@[artikel "6:15" 1, artikel "6:15" 2]
inductive VerdelingVorderingsrecht where
  | gelijkeDelen | ongelijkeDelen | gezamenlijk
  deriving DecidableEq, Repr

/-- Art. 6:15 lid 1 en 2: bij een ondeelbare prestatie of recht in een
gemeenschap hebben de schuldeisers één vorderingsrecht. In andere gevallen bepaalt
een afwijkende regeling de verdeling en geldt bij gebreke daarvan gelijkheid. -/
@[artikel "6:15" 1, artikel "6:15" 2]
def art6_15_verdeling (ondeelbaar rechtInGemeenschap : Bool)
    (afwijkendeRegeling : Option VerdelingVorderingsrecht) : VerdelingVorderingsrecht :=
  if ondeelbaar || rechtInGemeenschap then .gezamenlijk else afwijkendeRegeling.getD .gelijkeDelen

/-- Art. 6:15 lid 3: tegenover een contractuele wederpartij die niet wist noch
behoefde te weten dat het recht gemeenschappelijk werd, kan die gemeenschap niet
worden ingeroepen. -/
@[artikel "6:15" 3]
def art6_15_gemeenschapTegenwerpelijk (rechtInGemeenschap overeenkomstMetDeelgenoten
    kendeOfBehoordeTeKennen : Bool) : Bool :=
  rechtInGemeenschap && (!overeenkomstMetDeelgenoten || kendeOfBehoordeTeKennen)

/-- Art. 6:16: mogen deze schuldeisers samen de handeling tegenover de schuldenaar
verrichten volgens de regels van de gemeenschap (art. 3:170 en 3:171)? Komt de prestatie
hun onderling gezamenlijk toe, dan is er een gemeenschap en gelden die regels
rechtstreeks. Zo niet, dan gelden zij jegens de schuldenaar overeenkomstig als met hem is
overeengekomen dat ieder het geheel kan vorderen en voldoening aan de een hem ook jegens
de anderen bevrijdt. `none`: de gemeenschapsregels gelden niet; dat zegt niet dat de
handeling niet mag. Aan een schuldenaar die de gemeenschap niet kende, kan zij niet worden
tegengeworpen (art. 6:15 lid 3); dat telt hier niet mee. -/
@[artikel "6:16"]
def Deelgenootschap.magJegensSchuldenaar (g : Deelgenootschap)
    (onderlingGezamenlijk bedongenIederKanGeheelVorderen voldoeningAanEenBevrijdt : Bool) (regeling : Beheersregeling)
    (wie : List String) (handeling : Gemeenschapshandeling) : Option Bool :=
  if onderlingGezamenlijk || (bedongenIederKanGeheelVorderen && voldoeningAanEenBevrijdt) then
    some (g.magHandelen regeling wie handeling)
  else none

/-- Een gemeenschappelijk recht is nog niet zonder meer tegenwerpelijk aan de
onkundige contractuele schuldenaar. -/
theorem art6_15_schuldeisers :
    art6_15_verdeling false true none = .gezamenlijk ∧
    art6_15_gemeenschapTegenwerpelijk true true false = false ∧
    art6_15_gemeenschapTegenwerpelijk true true true = true := by decide

/-- Bij het beding dat art. 6:16 beschrijft, kunnen twee van de drie het beheer tegenover
de schuldenaar niet zonder de derde voeren; de verjaring stuiten kan ieder alleen, ook al is er onderling geen gemeenschap.
Is er wel een gemeenschap, dan is het beding niet nodig. Zonder gemeenschap en zonder
het volledige beding gelden de regels niet. -/
theorem art6_16_beding (g : Deelgenootschap) (r : Beheersregeling) (wie : List String) (h : Gemeenschapshandeling) (beding bevrijdt : Bool) :
    g.magJegensSchuldenaar false true true r wie h = some (g.magHandelen r wie h) ∧
    g.magJegensSchuldenaar true beding bevrijdt r wie h = some (g.magHandelen r wie h) ∧
    g.magJegensSchuldenaar false true false r wie h = none ∧ g.magJegensSchuldenaar false false true r wie h = none ∧
    voorbeeldBoedel.magJegensSchuldenaar false true true .geen ["A", "B"] .beheer = some false ∧
    voorbeeldBoedel.magJegensSchuldenaar true false false .geen ["A", "B", "C"] .beheer = some true ∧
    voorbeeldBoedel.magJegensSchuldenaar false true true .geen ["A"] .verjaringStuiten = some true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- Art. 6:17 en 6:19 lid 3: degene die de prestatie mag kiezen. -/
@[artikel "6:17" 1, artikel "6:17" 2, artikel "6:19" 3]
inductive Keuzegerechtigde where
  | schuldenaar | schuldeiser | derde | pandhouderOfBeslaglegger
  deriving DecidableEq, Repr

/-- Art. 6:17: bij minstens twee verschillende prestaties is de verbintenis
alternatief. Zonder afwijking kiest de schuldenaar. -/
@[artikel "6:17" 1, artikel "6:17" 2]
def art6_17_keuzerecht (aantalVerschillendePrestaties : Nat) (afwijking : Option Keuzegerechtigde) : Option Keuzegerechtigde :=
  if 2 ≤ aantalVerschillendePrestaties then some (afwijking.getD .schuldenaar) else none

/-- Art. 6:19 lid 1 en 2: na een vergeefs verstreken gestelde redelijke termijn
gaat het keuzerecht over naar de wederpartij, maar pas als die al nakoming mag
vorderen of zelf mag voldoen. -/
@[artikel "6:19" 1, artikel "6:19" 2]
def Keuzegerechtigde.naTermijn (k : Keuzegerechtigde) (laatsteDag vandaag : Dag)
    (gekozen wederpartijMagVorderen wederpartijMagVoldoen : Bool) : Keuzegerechtigde :=
  if vandaag ≤ laatsteDag || gekozen then k
  else match k with
    | .schuldenaar => if wederpartijMagVorderen then .schuldeiser else k
    | .schuldeiser => if wederpartijMagVoldoen then .schuldenaar else k
    | _ => k

/-- Art. 6:19 lid 3: bij pand of beslag en al aangevangen executie die bij gebrek
aan een keuze stilligt, gaat de keuze na een vergeefse redelijke termijn aan beide
partijen over op de pandhouder of beslaglegger. Of hij haar nodeloos gebruikt, doet voor
de overgang niet ter zake: `art6_19_lid3_plichtNageleefd`. -/
@[artikel "6:19" 3]
def Keuzegerechtigde.bijExecutie (k : Keuzegerechtigde) (pandOfBeslag executieVastgelopen
    termijnBeidePartijenVerstreken : Bool) : Keuzegerechtigde :=
  if pandOfBeslag && executieVastgelopen && termijnBeidePartijenVerstreken then
    .pandhouderOfBeslaglegger
  else k

/-- Art. 6:19 lid 3, slot: komt de pandhouder of beslaglegger zijn plicht na om "niet
nodeloos van deze bevoegdheid gebruik te maken"? Voor de andere kiezers geldt die plicht niet. -/
@[artikel "6:19" 3]
def art6_19_lid3_plichtNageleefd (kiezer : Keuzegerechtigde) (gebruiktBevoegdheid nodeloos : Bool) : Bool :=
  !(kiezer == .pandhouderOfBeslaglegger && gebruiktBevoegdheid && nodeloos)

/-- Art. 6:20: onmogelijkheid ontneemt de keuze niet. De schuldenaar mag een
onmogelijke prestatie uitsluitend kiezen bij een aan de schuldeiser toe te rekenen
oorzaak of diens instemming. -/
@[artikel "6:20" 1, artikel "6:20" 2]
def Keuzegerechtigde.magKiezen (k : Keuzegerechtigde) (mogelijk oorzaakSchuldeiser schuldeiserStemtIn : Bool) : Bool :=
  k != .schuldenaar || mogelijk || oorzaakSchuldeiser || schuldeiserStemtIn

/-- Art. 6:18: de uitgebrachte toegelaten keuze van de bevoegde zet de alternatieve
verbintenis om in één prestatie. Het gekozen alternatief wordt als feit ingevoerd. -/
@[artikel "6:18"]
def art6_18_enkelvoudig {Prestatie : Type} (bevoegd uitgebrachtDoor : Keuzegerechtigde)
    (mogelijkePrestatie oorzaakSchuldeiser instemming : Bool) (uitgebrachteKeuze : Option Prestatie) : Option Prestatie :=
  if bevoegd == uitgebrachtDoor && bevoegd.magKiezen mogelijkePrestatie oorzaakSchuldeiser instemming then
    uitgebrachteKeuze
  else none

/-- De oorspronkelijke schuldenaar kan geen onmogelijke prestatie afdwingen
zonder toerekening of instemming. De schuldeiser kan dat wel na overgang van
het keuzerecht, zodra hij nakoming mag vorderen. -/
theorem art6_17_tot_20_keuze (d : Dag) :
    let k := Keuzegerechtigde.schuldenaar
    art6_17_keuzerecht 2 none = some k ∧
    art6_18_enkelvoudig k k false false false (some 1) = none ∧
    k.naTermijn d (d + 1) false false false = k ∧
    k.naTermijn d (d + 1) false true false = .schuldeiser ∧
    art6_18_enkelvoudig (k.naTermijn d (d + 1) false true false) .schuldeiser false false false (some 1) = some 1 := by
  simp [art6_17_keuzerecht, art6_18_enkelvoudig, Keuzegerechtigde.naTermijn,
    Keuzegerechtigde.magKiezen]

/-- Op de laatste dag van de termijn kan de schuldenaar nog kiezen, en na een keuze op tijd
gaat de bevoegdheid niet over. De schuldenaar krijgt de keuze van de schuldeiser pas als
hij mag voldoen. -/
theorem art6_19_termijn (d : Dag) (mag : Bool) :
    Keuzegerechtigde.schuldenaar.naTermijn d d false true mag = .schuldenaar ∧
    Keuzegerechtigde.schuldenaar.naTermijn d (d + 1) true true mag = .schuldenaar ∧
    Keuzegerechtigde.schuldeiser.naTermijn d (d + 1) false mag true = .schuldenaar ∧
    Keuzegerechtigde.schuldeiser.naTermijn d (d + 1) false mag false = .schuldeiser := by
  simp [Keuzegerechtigde.naTermijn]

/-- De schuldenaar mag een mogelijke prestatie altijd kiezen. Voor een onmogelijke is een
oorzaak aan de kant van de schuldeiser genoeg, en diens instemming ook. -/
theorem art6_20_onmogelijk (oorzaak instemming : Bool) :
    let mag := Keuzegerechtigde.schuldenaar.magKiezen
    mag true oorzaak instemming = true ∧ mag false true false = true ∧ mag false false true = true ∧
    mag false false false = false ∧ Keuzegerechtigde.schuldeiser.magKiezen false oorzaak instemming = true := by
  cases oorzaak <;> cases instemming <;> decide

/-- Ligt de executie stil en laten beide partijen de termijn verlopen, dan kiest de
beslaglegger, en zijn keuze geldt. Kiest hij nodeloos, dan schendt hij zijn plicht, maar
hij blijft bevoegd. Loopt de termijn nog, ligt de executie niet stil of is er geen pand
of beslag, dan blijft de schuldenaar bevoegd. -/
theorem art6_19_lid3_beslaglegger :
    let k := Keuzegerechtigde.schuldenaar
    let na := k.bijExecutie true true true
    na = .pandhouderOfBeslaglegger ∧
    art6_18_enkelvoudig na .pandhouderOfBeslaglegger true false false (some 1) = some 1 ∧
    art6_19_lid3_plichtNageleefd na true true = false ∧ art6_19_lid3_plichtNageleefd na true false = true ∧
    art6_19_lid3_plichtNageleefd na false true = true ∧ art6_19_lid3_plichtNageleefd k true true = true ∧
    k.bijExecutie false true true = k ∧ k.bijExecutie true false true = k ∧ k.bijExecutie true true false = k := by decide

/-- Art. 6:21 en 6:22: afhankelijkheid van een toekomstige onzekere gebeurtenis
is een voorwaarde. De werking volgt uit art. 3:38: bij opschorting begint zij met
vervulling en bij ontbinding eindigt zij dan. -/
@[artikel "6:21", artikel "6:22"]
def art6_22_verbintenisWerkt (voorwaardeBijRechtshandeling : Voorwaarde)
    (toekomstigOnzeker : Bool) (vervuld : Option Dag) (d : Dag) : Bool :=
  !toekomstigOnzeker || voorwaardeBijRechtshandeling.werkt vervuld d

/-- Art. 6:23 lid 1 en 2: als de gebaat zijnde partij vervulling belet of
teweegbrengt, kunnen redelijkheid en billijkheid het gevolg omkeren. Het tijdstip
waarop een belette voorwaarde als vervuld geldt wordt bij dat oordeel meegegeven. -/
@[artikel "6:23" 1, artikel "6:23" 2]
def art6_23_vervulling (feitelijkVervuld beletDoorBelanghebbendeOp : Option Dag)
    (teweeggebrachtDoorBelanghebbende billijkheidVerlangtOmkering : Bool) : Option Dag :=
  if !billijkheidVerlangtOmkering then feitelijkVervuld
  else if teweeggebrachtDoorBelanghebbende then none
  else feitelijkVervuld.or beletDoorBelanghebbendeOp

/-- Art. 6:24 lid 1: na vervulling van een ontbindende voorwaarde moet de
schuldeiser ontvangen prestaties ongedaan maken, behoudens een afwijkende
inhoud of strekking van de rechtshandeling. -/
@[artikel "6:24" 1]
def art6_24_ongedaanmaken (vervuld : Option Dag) (d : Dag) (prestatieOntvangen inhoudOfStrekkingAnders : Bool) : Bool :=
  prestatieOntvangen && !inhoudOfStrekkingAnders && !Voorwaarde.ontbindend.werkt vervuld d

/-- Zonder ontvangen prestatie, bij een afwijkende strekking en zolang de voorwaarde niet
is vervuld, valt er niets ongedaan te maken. -/
theorem art6_24_lid1_vereisten (d : Dag) :
    art6_24_ongedaanmaken (some d) d true false = true ∧ art6_24_ongedaanmaken (some d) d false false = false ∧
    art6_24_ongedaanmaken (some d) d true true = false ∧ art6_24_ongedaanmaken none d true false = false := by
  simp [art6_24_ongedaanmaken, Voorwaarde.werkt]

/-- Art. 6:24 lid 2: na vervulling geeft de ontvanger de afgescheiden natuurlijke
en opeisbare burgerlijke vruchten af. Voor de kosten en schade die na de vervulling
ontstonden gelden art. 3:120–3:124 overeenkomstig, ook de beperking door de rechter.
Opschorten, wegnemen en overdragen staan in `art6_24_lid2_afwikkeling`.
De vruchten uit die tijd komen aan de schuldenaar toe; de ontvanger heeft ze dus niet genoten, en zij gaan niet
van zijn vergoeding af (art. 3:120 lid 2). Kosten tot winning van die vruchten horen in `kostenVruchtenNaInroepen`,
want ook hier moet hij de vruchten afgeven. In de rekening horen alleen kosten die na de vervulling zijn ontstaan, ook bij
winning: wat voor de vervulling is gezaaid, vergoedt dit lid niet, ook al is er daarna geoogst. -/
@[artikel "6:24" 2]
def art6_24_afrekenen (vrucht : Vruchtsoort) (afgescheiden opeisbaar : Bool)
    (vervulling ontstaan : Dag) (rekeningNaVervulling : Bezitsrekening)
    (teGoederTrouw : Bool) (houder : Option Houdersverhouding := none)
    (beperking : Option Vergoedingsbeperking := none) : Bool × Nat :=
  (decide (vervulling < ontstaan) && vrucht.zelfstandig afgescheiden opeisbaar,
    ({ rekeningNaVervulling with vruchtenVoorInroepen := 0 }.vergoedingenVan teGoederTrouw houder beperking).totaal)

/-- Art. 6:24 lid 2 met art. 3:120 lid 3, 3:122 en 3:123: hoe het met de vergoeding en de
teruggave afloopt. De schuldeiser te goeder trouw mag de teruggave opschorten zolang hij de
vergoeding van art. 3:120 niet heeft, mag wat hij aanbracht wegnemen in plaats van de
vergoeding daarvoor, en moet meewerken als de schuldenaar hem het goed op eigen kosten
wil overdragen. Dezelfde afwikkeling als bij ontbinding (art. 6:275), maar alleen over
kosten en schade van na de vervulling, en zonder aftrek van de vruchten. -/
@[artikel "6:24" 2]
def art6_24_lid2_afwikkeling (rekeningNaVervulling : Bezitsrekening) (teGoederTrouw : Bool)
    (veranderingen : List AangebrachteVerandering) (overdrachtAangeboden : Bool) (overdracht : Option Overdracht)
    (houder : Option Houdersverhouding := none) (beperking : Option Vergoedingsbeperking := none) : Ongedaanmakingsafrekening :=
  art6_275_afwikkeling teGoederTrouw
    ({ rekeningNaVervulling with vruchtenVoorInroepen := 0 }.vergoedingenVan teGoederTrouw houder beperking)
    veranderingen overdrachtAangeboden overdracht

/-- Art. 6:25 met art. 6:203: een betaalde prestatie onder opschortende voorwaarde
kan worden teruggevorderd zolang de voorwaarde nog niet in vervulling is gegaan. -/
@[artikel "6:25"]
def art6_25_terugvordering (vervuld : Option Dag) (verricht gevraagd : Dag)
    (prestatie : PrestatieZonderRechtsgrond) : Option PrestatieZonderRechtsgrond :=
  if verricht ≤ gevraagd then art6_203_terugvordering (Voorwaarde.opschortend.werkt vervuld gevraagd) prestatie
  else none

/-- Art. 6:26: de regels voor onvoorwaardelijke verbintenissen werken door
tenzij het voorwaardelijk karakter van de verbintenis zich tegen toepassing verzet. -/
@[artikel "6:26"]
def art6_26_regelToepasselijk (regelGeldt karakterVerzetZich : Bool) : Bool :=
  regelGeldt && !karakterVerzetZich

/-- Een met behulp van de fictie uit art. 6:23 vervulde voorwaarde werkt voor
de toekomst. Voordien kan het betaalde geld worden teruggevraagd, op of na
het tijdstip van vervulling niet meer. -/
theorem art6_23_en_25_betaaldVoorVervulling (d : Dag) :
    let vervuld := art6_23_vervulling none (some (d + 1)) false true
    let geld := PrestatieZonderRechtsgrond.geldsom 300
    art6_22_verbintenisWerkt .opschortend true vervuld d = false ∧
    art6_25_terugvordering vervuld d d geld = art6_203_terugvordering false geld ∧
    art6_25_terugvordering vervuld d d geld = some geld ∧
    art6_25_terugvordering vervuld d (d + 1) geld = none ∧
    art6_24_ongedaanmaken vervuld (d + 1) true false = true ∧
    art6_26_regelToepasselijk true true = false := by
  simp [art6_23_vervulling, art6_22_verbintenisWerkt, art6_25_terugvordering, art6_203_terugvordering,
    art6_24_ongedaanmaken, art6_26_regelToepasselijk, Voorwaarde.werkt]

/-- Art. 6:24 lid 2: een vóór of op de dag van de vervulling afgescheiden vrucht blijft bij de
schuldeiser. Een daarna opeisbaar geworden burgerlijke vrucht gaat naar de
schuldenaar; de vergoeding volgt de bezitsrekening voor de periode erna.
Tegenover 100 aan kosten tellen 60 aan afgegeven vruchten niet mee, andere voordelen wel.
Van 500 aan kosten kan de rechter 200 maken als meer onbillijk zou zijn. -/
theorem art6_24_vruchten (r : Bezitsrekening) (h : Houdersverhouding) (hr : r.vruchtenVoorInroepen = 0) (v : Nat) :
    art6_24_afrekenen .natuurlijk true false 5 4 r true = (false, r.vergoeding true) ∧
    art6_24_afrekenen .natuurlijk true false 5 5 r true = (false, r.vergoeding true) ∧
    art6_24_afrekenen .burgerlijk false true 5 6 r true = (true, r.vergoeding true) ∧
    art6_24_afrekenen .burgerlijk true false 5 6 r true = (false, r.vergoeding true) ∧
    art6_24_afrekenen .natuurlijk true false 5 6 { r with vruchtenVoorInroepen := v } true = (true, r.vergoeding true) ∧
    art6_24_afrekenen .natuurlijk true false 5 6 { kosten := 100, vruchtenVoorInroepen := 60 } true = (true, 100) ∧
    art6_24_afrekenen .natuurlijk true false 5 6 { kosten := 100, vruchtenVoorInroepen := 60, overigeVoordelen := 30 } true = (true, 70) ∧
    art6_24_afrekenen .burgerlijk false true 5 6 r true (some h) = (true, art3_124_vergoedingHouder r true h) ∧
    art6_24_afrekenen .natuurlijk true false 5 6 { kosten := 500 } true none (some ⟨true, 200⟩) = (true, 200) ∧
    art6_24_afrekenen .natuurlijk true false 5 6 { kosten := 500 } true none (some ⟨false, 200⟩) = (true, 500) := by
  have h0 : { r with vruchtenVoorInroepen := 0 } = r := by cases r; simp_all
  simp [h0, hr, art6_24_afrekenen, Vruchtsoort.zelfstandig, Bezitsrekening.vergoedingenVan, Bezitsrekening.vergoeding,
    Bezitsrekening.vergoedingen, Bezittersvergoeding.totaal, art3_124_vergoedingHouder, Vergoedingsbeperking.toegepast]

/-- Wie na de vervulling 100 aan het goed besteedde, houdt het vast tot hij die 100
heeft, ook als het goed intussen 60 aan vruchten gaf. Neemt hij de keuken van 40 mee en
herstelt hij de oude toestand, dan krijgt hij nog 60; zonder herstel mag hij haar niet
meenemen. Te kwader trouw mag hij niet opschorten. Draagt de schuldenaar hem het goed op
eigen kosten over, dan vervalt de vergoeding. Zonder wegnemen of overdracht is de
vergoeding die van `art6_24_afrekenen`. -/
theorem art6_24_lid2_opschortenEnWegnemen (r : Bezitsrekening) (goed : Bool) (h : Option Houdersverhouding) (b : Option Vergoedingsbeperking) :
    let kosten : Bezitsrekening := { kosten := 100, vruchtenVoorInroepen := 60 }
    let keuken (herstelt : Bool) : AangebrachteVerandering := ⟨40, true, herstelt, false⟩
    let o : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }
    art6_24_lid2_afwikkeling kosten true [] false none = ⟨⟨100, 0⟩, true, false⟩ ∧
    art6_24_lid2_afwikkeling kosten true [keuken true] false none = ⟨⟨60, 0⟩, true, false⟩ ∧
    art6_24_lid2_afwikkeling kosten true [keuken false] false none = ⟨⟨100, 0⟩, true, false⟩ ∧
    art6_24_lid2_afwikkeling { kosten := 40 } true [keuken true] false none = ⟨⟨0, 0⟩, false, false⟩ ∧
    art6_24_lid2_afwikkeling (({ kosten := 100 } : Bezitsrekening).metVerrijking 100) false [] false none = ⟨⟨0, 100⟩, false, false⟩ ∧
    art6_24_lid2_afwikkeling kosten true [] true none = ⟨⟨100, 0⟩, true, true⟩ ∧
    art6_24_lid2_afwikkeling kosten true [] true (some o) = ⟨⟨0, 0⟩, false, true⟩ ∧
    (art6_24_lid2_afwikkeling r goed [] false none h b).vergoeding.totaal = (art6_24_afrekenen .natuurlijk true false 5 6 r goed h b).2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [art6_24_lid2_afwikkeling, art6_275_afwikkeling, art3_122_overdracht, art3_123_vergoeding, art6_24_afrekenen]

/-- Art. 6:27: wie een individueel bepaalde zaak moet afleveren, moet daarvoor "tot de
aflevering" zorgen zoals een zorgvuldig schuldenaar in die omstandigheden zou doen.
`onzorgvuldigOp`: de dagen waarop hij dat niet deed. De plicht loopt van `verplichtVanaf`
tot de aflevering. Die maakt een eerdere schending niet ongedaan. Een onzorgvuldigheid op
de dag van aflevering telt als gebeurd voor de aflevering; gebeurde zij erna, dan hoort zij
niet in de lijst. -/
@[artikel "6:27"]
def art6_27_zorgNageleefd (individueelBepaald : Bool) (verplichtVanaf : Dag) (afgeleverdOp : Option Dag)
    (onzorgvuldigOp : List Dag) : Bool :=
  !individueelBepaald || onzorgvuldigOp.all fun d => decide (d < verplichtVanaf) || afgeleverdOp.any (· < d)

/-- Art. 6:28: bij soortzaken die in kwaliteit verschillen, geldt goede
gemiddelde kwaliteit als ondergrens. -/
@[artikel "6:28"]
def art6_28_kwaliteitVoldoet (soortzaak kwaliteitVerschilt tenMinsteGoedGemiddeld : Bool) : Bool :=
  !(soortzaak && kwaliteitVerschilt) || tenMinsteGoedGemiddeld

/-- Art. 6:29: voldoening in gedeelten alleen met toestemming van de schuldeiser. -/
@[artikel "6:29"]
def art6_29_magInDelenVoldoen (inDelen toestemmingSchuldeiser : Bool) : Bool :=
  !inDelen || toestemmingSchuldeiser

/-- Een schilderij dat voor de levering in een lekke schuur stond, is niet met zorg
bewaard, ook niet nadat het is afgeleverd. Wat er voor het ontstaan van de plicht of na de
aflevering gebeurt, valt er niet onder, en voor soortzaken geldt het artikel niet. -/
theorem art6_27_lekkeSchuur :
    art6_27_zorgNageleefd true 10 none [15] = false ∧ art6_27_zorgNageleefd true 10 (some 20) [15] = false ∧
    art6_27_zorgNageleefd true 10 (some 20) [10] = false ∧ art6_27_zorgNageleefd true 10 (some 20) [20] = false ∧
    art6_27_zorgNageleefd true 10 (some 20) [9, 21] = true ∧ art6_27_zorgNageleefd true 10 (some 20) [21, 15] = false ∧
    art6_27_zorgNageleefd true 10 none [] = true ∧ art6_27_zorgNageleefd false 10 none [15] = true := by decide

/-- Zonder toestemming mag niet in delen worden afgeleverd. Voor ondermaatse soortzaken
helpt toestemming tot deelbetaling niet om aan de kwaliteitseis te voldoen. -/
theorem art6_28_en_29_aflevering :
    art6_29_magInDelenVoldoen true false = false ∧ art6_29_magInDelenVoldoen false false = true ∧
    art6_29_magInDelenVoldoen true true = true ∧ art6_28_kwaliteitVoldoet true true false = false ∧
    art6_28_kwaliteitVoldoet true true true = true ∧ art6_28_kwaliteitVoldoet true false false = true ∧
    art6_28_kwaliteitVoldoet false true false = true := by decide

/-- De opschortende voorwaarde werkt voor de verbintenis en het voorwaardelijk
verkregen recht vanaf dezelfde dag, volgens art. 3:84 lid 4 en 6:22. -/
theorem art6_22_en_3_84_voorwaarde (d : Dag) :
    art6_22_verbintenisWerkt .opschortend true (some (d + 1)) d = false ∧
    art3_84_lid4_isRechthebbende (some .opschortend) (some (d + 1)) d = false ∧
    art6_22_verbintenisWerkt .opschortend true (some (d + 1)) (d + 1) = true ∧
    art3_84_lid4_isRechthebbende (some .opschortend) (some (d + 1)) (d + 1) = true := by
  simp [art6_22_verbintenisWerkt, art3_84_lid4_isRechthebbende, Voorwaarde.werkt]

end Wetgeving.BurgerlijkWetboek
