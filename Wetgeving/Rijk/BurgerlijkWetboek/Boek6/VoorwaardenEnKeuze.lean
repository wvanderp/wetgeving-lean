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

/-- Art. 6:16: als ieder het geheel kan vorderen en voldoening aan één schuldeiser
ook tegenover de anderen bevrijdt, gelden de gemeenschapsregels overeenkomstig
jegens de schuldenaar, ook wanneer de prestatie intern niet gezamenlijk toekomt. -/
@[artikel "6:16"]
def Deelgenootschap.magJegensSchuldenaar (g : Deelgenootschap)
    (bedongenIederKanGeheelVorderen voldoeningAanEenBevrijdt : Bool) (regeling : Beheersregeling)
    (wie : List String) (handeling : Gemeenschapshandeling) : Bool :=
  bedongenIederKanGeheelVorderen && voldoeningAanEenBevrijdt && g.magHandelen regeling wie handeling

/-- Een gemeenschappelijk recht is nog niet zonder meer tegenwerpelijk aan de
onkundige contractuele schuldenaar. Bij het beding dat art. 6:16 beschrijft kan een
minderheid de handeling ook tegenover de schuldenaar niet zelfstandig verrichten. -/
theorem art6_15_en_16_schuldeisers :
    art6_15_verdeling false true none = .gezamenlijk ∧
    art6_15_gemeenschapTegenwerpelijk true true false = false ∧
    art6_15_gemeenschapTegenwerpelijk true true true = true ∧
    voorbeeldBoedel.magJegensSchuldenaar true true .geen ["A", "B"] .beheer =
      voorbeeldBoedel.magHandelen .geen ["A", "B"] .beheer ∧
    voorbeeldBoedel.magJegensSchuldenaar true true .geen ["A", "B"] .beheer = false := by decide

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
aan een keuze stilligt, kan de pandhouder of beslaglegger na een vergeefse
redelijke termijn aan beide partijen zelf kiezen, voor zover dat nodig is. -/
@[artikel "6:19" 3]
def Keuzegerechtigde.bijExecutie (k : Keuzegerechtigde) (pandOfBeslag executieVastgelopen
    termijnBeidePartijenVerstreken nietNodeloos : Bool) : Keuzegerechtigde :=
  if pandOfBeslag && executieVastgelopen && termijnBeidePartijenVerstreken && nietNodeloos then
    .pandhouderOfBeslaglegger
  else k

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
    art6_18_enkelvoudig (k.naTermijn d (d + 1) false true false) .schuldeiser false false false (some 1) = some 1 ∧
    k.bijExecutie true true true false = k ∧
    k.bijExecutie true true true true = .pandhouderOfBeslaglegger := by
  simp [art6_17_keuzerecht, art6_18_enkelvoudig, Keuzegerechtigde.naTermijn,
    Keuzegerechtigde.magKiezen, Keuzegerechtigde.bijExecutie]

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

/-- Art. 6:24 lid 2: na vervulling geeft de ontvanger de afgescheiden natuurlijke
en opeisbare burgerlijke vruchten af. Voor de kosten en schade die na de vervulling
ontstonden gelden art. 3:120–3:124 overeenkomstig, ook de beperking door de rechter.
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

/-- Art. 6:27: wie een bepaalde zaak moet afleveren, moet daarop tot aflevering
passen zoals een zorgvuldig schuldenaar in die omstandigheden zou doen. -/
@[artikel "6:27"]
def art6_27_zorgNageleefd (individueelBepaald reedsAfgeleverd zorgvuldigBewaard : Bool) : Bool :=
  !individueelBepaald || reedsAfgeleverd || zorgvuldigBewaard

/-- Art. 6:28: bij soortzaken die in kwaliteit verschillen, geldt goede
gemiddelde kwaliteit als ondergrens. -/
@[artikel "6:28"]
def art6_28_kwaliteitVoldoet (soortzaak kwaliteitVerschilt tenMinsteGoedGemiddeld : Bool) : Bool :=
  !(soortzaak && kwaliteitVerschilt) || tenMinsteGoedGemiddeld

/-- Art. 6:29: voldoening in gedeelten alleen met toestemming van de schuldeiser. -/
@[artikel "6:29"]
def art6_29_magInDelenVoldoen (inDelen toestemmingSchuldeiser : Bool) : Bool :=
  !inDelen || toestemmingSchuldeiser

/-- Een zorgvuldig bewaarde zaak kan nog steeds niet zonder toestemming in delen
worden afgeleverd. Voor ondermaatse soortzaken helpt toestemming tot deelbetaling
niet om aan de kwaliteitseis te voldoen. -/
theorem art6_27_tot_29_aflevering :
    art6_27_zorgNageleefd true false false = false ∧
    art6_27_zorgNageleefd true false true = true ∧
    art6_29_magInDelenVoldoen true false = false ∧
    art6_29_magInDelenVoldoen true true = true ∧ art6_28_kwaliteitVoldoet true true false = false := by decide

/-- De opschortende voorwaarde werkt voor de verbintenis en het voorwaardelijk
verkregen recht vanaf dezelfde dag, volgens art. 3:84 lid 4 en 6:22. -/
theorem art6_22_en_3_84_voorwaarde (d : Dag) :
    art6_22_verbintenisWerkt .opschortend true (some (d + 1)) d = false ∧
    art3_84_lid4_isRechthebbende (some .opschortend) (some (d + 1)) d = false ∧
    art6_22_verbintenisWerkt .opschortend true (some (d + 1)) (d + 1) = true ∧
    art3_84_lid4_isRechthebbende (some .opschortend) (some (d + 1)) (d + 1) = true := by
  simp [art6_22_verbintenisWerkt, art3_84_lid4_isRechthebbende, Voorwaarde.werkt]

end Wetgeving.BurgerlijkWetboek
