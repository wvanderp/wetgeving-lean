import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Mandeligheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 5, titel 6: erfdienstbaarheden (art. 5:70–5:84)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Enkele regels zijn algemeen geschreven omdat erfpacht en opstal dezelfde kennen: de aansprakelijkheid na overdracht (`aansprakelijkNaOverdracht`), het wegnemen van gebouwen (`magWegnemen`) en wat er met een onderrecht gebeurt als het
beperkte recht eindigt (`onderrechtVervalt`).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wat een erfdienstbaarheid is (art. 5:70 en 5:71) -/

/-- Wat het dienende erf wordt opgelegd (art. 5:71). -/
@[artikel "5:71" 1, artikel "5:71" 2]
inductive Erflast where
  /-- Lid 1: iets dulden of niet doen op, boven of onder een van de beide erven. -/
  | duldenOfNietDoen (opEenVanDeErven : Bool)
  /-- Lid 1, tweede zin: gebouwen, werken of beplantingen aanbrengen, als dat in de vestigingsakte staat, nodig is voor de uitoefening en (deels) op het dienende erf komt. -/
  | aanbrengen (inAkte nodigVoorUitoefening deelsOpDienendErf : Bool)
  /-- Lid 2: onderhoud van het dienende erf of van wat daar (deels) op staat of komt. -/
  | onderhoud (vanDienendErfOfWatDaaropStaat : Bool)
  /-- Een andere plicht om iets te doen. -/
  | ietsAndersDoen
  deriving DecidableEq, Repr

/-- Art. 5:71: kan dit de inhoud van een erfdienstbaarheid zijn? Een plicht tot aanbrengen bestaat alleen naast een last van de eerste soort ("bovendien"). -/
@[artikel "5:71" 1, artikel "5:71" 2]
def Erflast.mogelijk (l : Erflast) (naastDuldenOfNietDoen : Bool := false) : Bool := match l with
  | .duldenOfNietDoen op => op
  | .aanbrengen akte nodig dienend => naastDuldenOfNietDoen && akte && nodig && dienend
  | .onderhoud dienend => dienend
  | .ietsAndersDoen => false

/-- Een erfdienstbaarheid (art. 5:70 lid 1). -/
@[artikel "5:70" 1]
structure Erfdienstbaarheid where
  dienend : Object
  heersend : Object
  /-- Het heersende erf is "een andere onroerende zaak" dan het dienende. `Object` zegt niet welk perceel het is, dus dat moet apart worden opgegeven. Wie eigenaar is, maakt hiervoor niet uit. -/
  andereZaak : Bool
  lasten : List Erflast
  deriving DecidableEq, Repr

/-- Art. 5:70 lid 1 met 5:71: twee verschillende onroerende zaken en minstens één last, en elke last is mogelijk. -/
@[artikel "5:70" 1, artikel "5:71" 1]
def Erfdienstbaarheid.mogelijk (e : Erfdienstbaarheid) : Bool :=
  Recht.erfdienstbaarheid.mogelijkOp e.dienend && art3_3_onroerend e.heersend && e.andereZaak && !e.lasten.isEmpty &&
    e.lasten.all (·.mogelijk (e.lasten.any fun l => match l with | .duldenOfNietDoen _ => true | _ => false))

/-- **Overpad kan een erfdienstbaarheid zijn, elke zaterdag het gras van de buren maaien niet.** Zo'n plicht om iets te doen bindt alleen wie haar beloofde. Een pad laten aanleggen kan wel, maar alleen naast het recht van overpad. -/
theorem art5_71_grasmaaien : let e : Erfdienstbaarheid := ⟨voorbeeldPerceel, voorbeeldWoning, true, [.duldenOfNietDoen true]⟩
    e.mogelijk = true ∧ Erfdienstbaarheid.mogelijk { e with lasten := [.duldenOfNietDoen true, .ietsAndersDoen] } = false ∧
    Erfdienstbaarheid.mogelijk { e with lasten := [.duldenOfNietDoen true, .aanbrengen true true true] } = true ∧ Erfdienstbaarheid.mogelijk { e with lasten := [.aanbrengen true true true] } = false ∧
    Erfdienstbaarheid.mogelijk { e with lasten := [.onderhoud true] } = true ∧ Erfdienstbaarheid.mogelijk { e with heersend := voorbeeldKraam } = false := by decide

/-- **Een recht van overpad over uw eigen perceel ten behoeve van datzelfde perceel bestaat niet**: art. 5:70 lid 1 vraagt "een andere onroerende zaak". Tussen twee percelen kan het wel, ook als zij even groot en van dezelfde soort zijn. -/
theorem art5_70_andereZaak (d h : Object) (l : List Erflast) : Erfdienstbaarheid.mogelijk ⟨d, h, false, l⟩ = false ∧ Erfdienstbaarheid.mogelijk ⟨voorbeeldPerceel, voorbeeldPerceel, true, [.duldenOfNietDoen true]⟩ = true := by
  exact ⟨by simp [Erfdienstbaarheid.mogelijk], by decide⟩

/-- Een geldsom die volgens de vestigingsakte wordt betaald: retributie bij erfdienstbaarheid en opstal, canon bij erfpacht (art. 5:70 lid 2, 5:85 lid 2 en 5:101 lid 3). De akte noemt het bedrag en de betaaldagen, regelmatig of niet. -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
structure Grondrente where
  bedrag : Nat
  betaaldagen : List Dag
  deriving DecidableEq, Repr

/-- Wat er tot en met dag `op` opeisbaar is geworden. Staat er niets in de akte, dan is er niets verschuldigd. -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
def grondrenteOpeisbaar (inAkte : Option Grondrente) (op : Dag) : Nat := inAkte.elim 0 fun r => r.bedrag * (r.betaaldagen.filter (· ≤ op)).length

/-- **Zonder beding in de akte is een erfpacht of recht van overpad gratis.** Met een beding telt alleen wat al opeisbaar is. -/
theorem art5_70_gratis (op : Dag) : grondrenteOpeisbaar none op = 0 ∧ grondrenteOpeisbaar (some ⟨500, [10, 20, 30]⟩) 20 = 1000 := ⟨rfl, by decide⟩

/-- De drie geldsommen die de vestigingsakte kan opleggen (art. 5:70 lid 2, 5:85 lid 2 en 5:101 lid 3). -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
inductive Grondrentesoort where
  /-- De retributie bij een erfdienstbaarheid. -/
  | erfdienstbaarheid
  /-- De canon. -/
  | erfpacht
  /-- De retributie bij opstal. -/
  | opstal
  deriving DecidableEq, Repr

/-- Wie een retributie of canon betaalt of ontvangt. -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
inductive Grondrentepartij where
  | eigenaarHeersendErf | eigenaarDienendErf | erfpachter | opstaller
  /-- De eigenaar van de zaak waarop de erfpacht of het opstalrecht rust. -/
  | eigenaar
  deriving DecidableEq, Repr

/-- Art. 5:70 lid 2, 5:85 lid 2 en 5:101 lid 3: wie betaalt aan wie. Steeds betaalt wie het recht heeft. -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
def Grondrentesoort.vanAan : Grondrentesoort → Grondrentepartij × Grondrentepartij
  | .erfdienstbaarheid => (.eigenaarHeersendErf, .eigenaarDienendErf)
  | .erfpacht => (.erfpachter, .eigenaar)
  | .opstal => (.opstaller, .eigenaar)

/-- Wat `van` op dag `op` aan `aan` schuldig is geworden. -/
@[artikel "5:70" 2, artikel "5:85" 2, artikel "5:101" 3]
def Grondrentesoort.schuld (g : Grondrentesoort) (inAkte : Option Grondrente) (op : Dag) (van aan : Grondrentepartij) : Nat := if (van, aan) = g.vanAan then grondrenteOpeisbaar inAkte op else 0

/-- **Wie over het pad mag lopen, betaalt de buurman, niet andersom.** Ook de erfpachter en de opstaller betalen aan de eigenaar. -/
theorem art5_70_wieBetaalt (a : Option Grondrente) (op : Dag) : Grondrentesoort.erfdienstbaarheid.schuld a op .eigenaarHeersendErf .eigenaarDienendErf = grondrenteOpeisbaar a op ∧ Grondrentesoort.erfdienstbaarheid.schuld a op .eigenaarDienendErf .eigenaarHeersendErf = 0 ∧
    Grondrentesoort.erfpacht.schuld a op .erfpachter .eigenaar = grondrenteOpeisbaar a op ∧ Grondrentesoort.opstal.schuld a op .opstaller .eigenaar = grondrenteOpeisbaar a op ∧ Grondrentesoort.erfpacht.schuld a op .eigenaar .erfpachter = 0 ∧ Grondrentesoort.opstal.schuld a op .eigenaar .opstaller = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Ontstaan, inhoud en uitoefening (art. 5:72–5:75) -/

/-- Hoe een erfdienstbaarheid ontstaat (art. 5:72). -/
@[artikel "5:72"]
inductive OntstaanErfdienstbaarheid where
  /-- Vestiging, met de vereisten van een overdracht (art. 3:98). -/
  | vestiging (o : Overdracht)
  /-- Verjaring: de fasen van bezit. -/
  | verjaring (fasen : List Bezitsfase)
  deriving DecidableEq, Repr

/-- Art. 5:72: is er op dag `op` een erfdienstbaarheid? Verjaring kan te goeder trouw (art. 3:99, tien jaar) en anders na twintig jaar (art. 3:105), als er op dat moment nog iemand bezit (`art3_105_verkrijgers`). Een erfpachter, opstaller of vruchtgebruiker kan er ook een vestigen, op zijn recht (art. 5:84 lid 1); waarop het kan, toetst `Recht.vestigbaarOp`. -/
@[artikel "5:72", artikel "5:84" 1]
def OntstaanErfdienstbaarheid.ontstaan (w : OntstaanErfdienstbaarheid) (op : Dag) : Bool := match w with
  | .vestiging o => (match o.goed with | .beperktRecht .erfdienstbaarheid _ => true | _ => false) && { o with handeling := .vestiging }.geldig
  | .verjaring fasen => isVerjaard (art3_99_laatsteDag (.beperktRecht .erfdienstbaarheid voorbeeldGrond) fasen) op ||
      !(art3_105_verkrijgers fasen op).isEmpty

/-- **Een handdruk over de schutting geeft geen recht van overpad, en een akte die niet is ingeschreven ook niet; twintig jaar bezit wel, en tien jaar als men te goeder trouw was.** Het moet dan wel bezit zijn: wie toestemming heeft, houdt voor een ander (art. 3:111). -/
theorem art5_72_handdruk (op : Dag) : let recht := Goed.beperktRecht .erfdienstbaarheid voorbeeldGrond; let begin_ := Datum.nr ⟨2004, 2, 8⟩
    (OntstaanErfdienstbaarheid.vestiging { goed := recht, levering := .bezitsverschaffing }).ontstaan op = false ∧ (OntstaanErfdienstbaarheid.vestiging { goed := recht, levering := .akte }).ontstaan op = false ∧ (OntstaanErfdienstbaarheid.vestiging { goed := recht, handeling := .vestiging, levering := .akteEnInschrijving }).ontstaan op = true ∧
    (OntstaanErfdienstbaarheid.verjaring [{ van := begin_ }]).ontstaan (Datum.nr ⟨2014, 2, 9⟩) = true ∧ (OntstaanErfdienstbaarheid.verjaring [{ van := begin_, teGoederTrouw := false }]).ontstaan (Datum.nr ⟨2024, 2, 8⟩) = false ∧
    (OntstaanErfdienstbaarheid.verjaring [{ van := begin_, teGoederTrouw := false }]).ontstaan (Datum.nr ⟨2024, 2, 9⟩) = true := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Ook een erfpachter, opstaller of vruchtgebruiker kan de buren een recht van overpad geven** (art. 5:84 lid 1). Op een halve eigendom, een fiets of een vordering kan het niet, en een erfpacht is geen erfdienstbaarheid. -/
theorem art5_84_overpadOpErfpacht (op : Dag) : let ontstaat (g : Goed) (l : Levering) : Bool := (OntstaanErfdienstbaarheid.vestiging { goed := g, levering := l }).ontstaan op; let overpad (g : Goed) : Goed := .beperktRecht .erfdienstbaarheid g
    [Recht.erfpacht, .opstal, .vruchtgebruik].all (fun r => ontstaat (overpad (.beperktRecht r voorbeeldGrond)) .akteEnInschrijving) = true ∧ ontstaat (overpad (.aandeel voorbeeldGrond)) .akteEnInschrijving = false ∧
    ontstaat (overpad voorbeeldFiets) .bezitsverschaffing = false ∧ ontstaat (overpad (.vordering .opNaam)) .akteEnMededeling = false ∧ ontstaat (.beperktRecht .erfpacht voorbeeldGrond) .akteEnInschrijving = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie het pad na tien jaar opgeeft, krijgt ook na twintig jaar geen recht van overpad** (art. 3:105 lid 1). Neemt een ander het bezit te kwader trouw over, dan tellen de jaren wel door, maar niet als de eigenaar het pad tussendoor terug had, en ook niet als die ander het pad in 2020 opgeeft.
Neemt dezelfde buurman het pad vier jaar later weer in, dan begint hij opnieuw. -/
theorem art5_72_onderbroken : let op := Datum.nr ⟨2024, 2, 9⟩; let eerste_ : Bezitsfase := { van := Datum.nr ⟨2004, 2, 8⟩, teGoederTrouw := false }; let tweede : Bezitsfase := { van := Datum.nr ⟨2015, 2, 8⟩, teGoederTrouw := false }
    let weg := { eerste_ with onderbrekingen := [{ verlorenOp := Datum.nr ⟨2014, 2, 8⟩, onvrijwillig := false, aanRechthebbende := true }] }
    let weer := { eerste_ with onderbrekingen := [{ verlorenOp := Datum.nr ⟨2014, 2, 8⟩, terugOp := some (Datum.nr ⟨2018, 2, 8⟩), aanRechthebbende := true }] }
    (OntstaanErfdienstbaarheid.verjaring [weg]).ontstaan op = false ∧ (OntstaanErfdienstbaarheid.verjaring [eerste_, tweede]).ontstaan op = true ∧ (OntstaanErfdienstbaarheid.verjaring [weg, tweede]).ontstaan op = false ∧
    (OntstaanErfdienstbaarheid.verjaring [eerste_, { tweede with onderbrekingen := [{ verlorenOp := Datum.nr ⟨2020, 1, 1⟩, aanRechthebbende := true }] }]).ontstaan op = false ∧ (OntstaanErfdienstbaarheid.verjaring [weer]).ontstaan op = false ∧
    (OntstaanErfdienstbaarheid.verjaring [weer]).ontstaan (Datum.nr ⟨2038, 2, 9⟩) = true := by decide +kernel

/-- De bronnen voor de inhoud en wijze van uitoefening (art. 5:73 lid 1). -/
@[artikel "5:73" 1]
structure Uitoefeningsbron where
  akte : Option String := none
  plaatselijkeGewoonte : Option String := none
  /-- Te goeder trouw, geruime tijd en zonder tegenspraak zo uitgeoefend. -/
  bestendigeUitoefening : Option String := none
  /-- Er is twijfel over wat geldt. -/
  twijfel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:73 lid 1: eerst de akte, dan de plaatselijke gewoonte; bij twijfel beslist de bestendige uitoefening. -/
@[artikel "5:73" 1]
def Uitoefeningsbron.wijze (b : Uitoefeningsbron) : Option String := let gewoon := b.akte.or b.plaatselijkeGewoonte
  if b.twijfel then b.bestendigeUitoefening.or gewoon else gewoon

/-- **Is de akte duidelijk, dan helpt jarenlang anders lopen niet.** Pas bij twijfel telt hoe het altijd ging. -/
theorem art5_73_duidelijk (a u g' : String) (g : Option String) : Uitoefeningsbron.wijze ⟨some a, g, some u, false⟩ = some a ∧ Uitoefeningsbron.wijze ⟨some a, g, some u, true⟩ = some u ∧
    Uitoefeningsbron.wijze ⟨none, some g', some u, false⟩ = some g' := ⟨rfl, rfl, rfl⟩

/-- Art. 5:73 lid 2: de eigenaar van het dienende erf mag een ander gedeelte aanwijzen als het heersende erf er niet op achteruitgaat. De noodzakelijke kosten zijn voor hem. Eerst of het mag, dan zijn kosten. -/
@[artikel "5:73" 2]
def art5_73_verplaatsen (verminderingVanGenot : Bool) (noodzakelijkeKosten : Nat) : Bool × Nat := if verminderingVanGenot then (false, 0) else (true, noodzakelijkeKosten)

/-- Art. 5:74: de uitoefening moet op de voor het dienende erf minst bezwarende wijze. `alternatieven`: de last van de andere manieren waarop het ook kan. -/
@[artikel "5:74"]
def art5_74_toegestaan (last : Nat) (alternatieven : List Nat) : Bool := alternatieven.all (last ≤ ·)

/-- **De buurman mag het pad verleggen op zijn kosten, en wie erover loopt moet de minst lastige route nemen**: een zwaardere route mag niet zodra er een lichtere is. Gaat de ander er door het verleggen op achteruit, dan mag het niet en zijn er ook geen kosten. -/
theorem art5_74_lichtere (last ander : Nat) (rest : List Nat) (k : Nat) (h : ander < last) : art5_74_toegestaan last (ander :: rest) = false ∧ art5_73_verplaatsen false k = (true, k) ∧ art5_73_verplaatsen true k = (false, 0) := by
  refine ⟨by simp [art5_74_toegestaan, Nat.not_le.2 h], rfl, rfl⟩

/-- Wat er op het dienende erf gebeurt of moet gebeuren (art. 5:75). -/
@[artikel "5:75" 1, artikel "5:75" 2, artikel "5:75" 3, artikel "5:75" 4]
inductive DienendErfhandeling where
  /-- Lid 1 en 2: verrichten of aanbrengen wat noodzakelijk is, op eigen kosten. -/
  | noodzakelijkWerk (noodzakelijk opEigenKosten : Bool)
  /-- Lid 3: het aangebrachte wegnemen. -/
  | wegnemen (oudeToestandHersteld : Bool)
  /-- Lid 4: de eigenaar van het dienende erf gebruikt wat de ander rechtmatig aanbracht. -/
  | gebruikDoorDienendeEigenaar
  deriving DecidableEq, Repr

/-- Art. 5:75 lid 1–6: mag het? `akte`: wat de vestigingsakte anders bepaalt (lid 5). `mandelig`: is de zaak mandelig, dan gelden "in plaats van de leden 3 en 4" de regels daarvan, en dus ook niet de afwijking van die leden in de akte: ieder mag de zaak gebruiken, tenzij een beheersregeling anders bepaalt
(`beheersregeling`, art. 3:169), en niemand haalt haar alleen weg. -/
@[artikel "5:75" 1, artikel "5:75" 2, artikel "5:75" 3, artikel "5:75" 4, artikel "5:75" 5, artikel "5:75" 6]
def DienendErfhandeling.mag (h : DienendErfhandeling) (akte : Option Bool := none) (mandelig : Bool := false) (beheersregeling : Option Bool := none) : Bool := match h with
  | .noodzakelijkWerk nodig eigenKosten => akte.getD (nodig && eigenKosten)
  | .wegnemen hersteld => !mandelig && akte.getD hersteld
  | .gebruikDoorDienendeEigenaar => if mandelig then art3_169_magGebruiken beheersregeling true else akte.getD false

/-- Art. 5:75 lid 3, 5 en 6: moet de eigenaar van het heersende erf het aangebrachte onderhouden, voor zover het belang van het dienende erf dat vraagt? Bij mandeligheid geldt art. 5:65 in plaats van deze plicht. -/
@[artikel "5:75" 3, artikel "5:75" 5, artikel "5:75" 6]
def art5_75_onderhoudsplicht (nodigVoorDienendErf : Bool) (akte : Option Bool) (mandelig : Bool := false) : Bool := !mandelig && akte.getD nodigVoorDienendErf

/-- Art. 5:75 lid 3 en 6 met 5:65 en 5:69: wat hij van de onderhoudskosten draagt. `mandelig`: de gemeenschap als de zaak mandelig is; dan dragen de mede-eigenaars samen de kosten, ieder naar zijn aandeel, tenzij hun beheersregeling `r` anders bepaalt (`volgensRegeling`: wat zij hem laat betalen). -/
@[artikel "5:75" 3, artikel "5:75" 6, artikel "5:69"]
def art5_75_onderhoudskosten (kosten : Nat) (nodigVoorDienendErf : Bool) (akte : Option Bool) (mandelig : Option Deelgenootschap) (heersend : Deelgenoot) (r : Beheersregeling := .geen) (volgensRegeling : Option Nat := none) : Nat := match mandelig with
  | none => if art5_75_onderhoudsplicht nodigVoorDienendErf akte then kosten else 0
  | some g => art5_65_bijdrage g kosten heersend r volgensRegeling

/-- **De brug die de buurman over uw sloot legde, mag u niet gebruiken**, al ligt hij op uw grond, tenzij de akte het zegt of de brug mandelig is. Hij onderhoudt hem wel. -/
theorem art5_75_brug : DienendErfhandeling.gebruikDoorDienendeEigenaar.mag = false ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag (some true) = true ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag none true = true ∧ (DienendErfhandeling.wegnemen true).mag = true ∧
    (DienendErfhandeling.wegnemen true).mag none true = false ∧ (DienendErfhandeling.wegnemen false).mag = false ∧ art5_75_onderhoudsplicht true none = true ∧ art5_75_onderhoudsplicht true (some false) = false ∧ art5_75_onderhoudsplicht false none = false := by decide

/-- **Wat de buurman nodig heeft om zijn recht uit te oefenen, mag hij op uw erf doen, maar op zijn eigen kosten** (lid 1 en 2). De akte kan het anders regelen (lid 5), en dat blijft zo als er een mandelige zaak in het spel is: lid 6 vervangt alleen lid 3 en 4. -/
theorem art5_75_werk (a n k m : Bool) : (DienendErfhandeling.noodzakelijkWerk true true).mag = true ∧ (DienendErfhandeling.noodzakelijkWerk true false).mag = false ∧ (DienendErfhandeling.noodzakelijkWerk false true).mag = false ∧ (DienendErfhandeling.noodzakelijkWerk n k).mag (some a) m = a := ⟨rfl, rfl, rfl, rfl⟩

/-- **Is de brug van beiden samen, dan helpt de akte van de erfdienstbaarheid niet**: niemand haalt hem alleen weg, ieder mag eroverheen tenzij de beheersregeling anders zegt, en het onderhoud van 1.000 euro kost ieder de helft in plaats van de buurman alles (art. 5:75 lid 6 met 5:65). -/
theorem art5_75_lid6_mandelig (a : Option Bool) (h n : Bool) : let samen := voorbeeldPad.gemeenschap
    (DienendErfhandeling.wegnemen h).mag a true = false ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag a true = true ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag a true (some false) = false ∧ art5_75_onderhoudsplicht n a true = false ∧
    art5_75_onderhoudskosten 100000 n a (some samen) { naam := "A" } = 50000 ∧ art5_75_onderhoudskosten 100000 true none none { naam := "A" } = 100000 ∧ art5_75_onderhoudskosten 100000 false none none { naam := "A" } = 0 := ⟨rfl, rfl, rfl, rfl, by simp only [art5_75_onderhoudskosten]; decide, rfl, rfl⟩

/-- **Spreken de buren in een beheersregeling af dat A de gezamenlijke brug helemaal onderhoudt, dan betaalt hij de hele 1.000 euro en B niets** (art. 5:75 lid 6 met 5:69). Zonder beheersregeling telt zo'n afspraak niet en betaalt ieder de helft; is de brug niet mandelig, dan blijft het bij de plicht van art. 5:75 lid 3. -/
theorem art5_75_lid6_regeling (i : Regelingsinhoud) (a : Option Bool) (n : Bool) : let kosten (wie : String) (r : Beheersregeling) (volgens : Option Nat) := art5_75_onderhoudskosten 100000 n a (some voorbeeldPad.gemeenschap) { naam := wie } r volgens
    kosten "A" (.overeenkomst i) (some 100000) = 100000 ∧ kosten "B" (.overeenkomst i) (some 0) = 0 ∧ kosten "A" (.overeenkomst i) none = 50000 ∧ kosten "A" .geen (some 100000) = 50000 ∧ art5_75_onderhoudskosten 100000 true none none { naam := "A" } (.overeenkomst i) (some 0) = 100000 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Verdeling van een erf en geldschulden (art. 5:76 en 5:77) -/

/-- Een deel van een verdeeld erf (art. 5:76). -/
@[artikel "5:76" 1, artikel "5:76" 2]
structure Erfdeel where
  naam : String
  /-- Heersend erf: het recht kan tot voordeel van dit deel strekken. Dienend erf: naar akte en aard is uitoefening op dit deel mogelijk. -/
  raaktErfdienstbaarheid : Bool
  deriving DecidableEq, Repr

/-- Art. 5:76: op of voor welke delen de erfdienstbaarheid blijft bestaan. De regel is voor beide erven gelijk; de akte kan afwijken. -/
@[artikel "5:76" 1, artikel "5:76" 2, artikel "5:76" 3]
def art5_76_blijftVoor (delen : List Erfdeel) (akteAnders : Option (List String)) : List String := akteAnders.getD ((delen.filter (·.raaktErfdienstbaarheid)).map (·.naam))

/-- **Verkoopt de buurman het achterste stuk van zijn land, waar het pad niet loopt, dan is dat stuk vrij.** -/
theorem art5_76_achterland : art5_76_blijftVoor [⟨"voor", true⟩, ⟨"achter", false⟩] none = ["voor"] ∧ art5_76_blijftVoor [⟨"voor", true⟩, ⟨"achter", false⟩] (some ["voor", "achter"]) = ["voor", "achter"] := by decide

/-- Een van de mensen aan wie samen een erf of een erfpacht toebehoort, als deelgenoot of als gerechtigde tot een gedeelte (art. 5:77 lid 1 en 5:92 lid 1). -/
@[artikel "5:77" 1, artikel "5:92" 1]
structure Medegerechtigde where
  naam : String
  verkregen : Dag
  /-- De laatste dag van zijn recht; `none`: het loopt nog. -/
  geeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Een geldschuld uit de erfdienstbaarheid, of een termijn van de canon (art. 5:77 lid 1 en 5:92 lid 1). -/
@[artikel "5:77" 1, artikel "5:92" 1]
structure Medeschuld where
  bedrag : Nat
  opeisbaar : Dag
  /-- Wat over hun rechten is verdeeld: ieders deel. -/
  verdeeld : List (String × Nat) := []
  deriving DecidableEq, Repr

/-- Het deel van de schuld dat niet is verdeeld. -/
def Medeschuld.onverdeeld (s : Medeschuld) : Nat := s.bedrag - (s.verdeeld.map (·.2)).sum

/-- Art. 5:77 lid 1 en 5:92 lid 1: voor welk bedrag de ander deze gerechtigde kan aanspreken. Alleen voor wat "tijdens hun recht opeisbaar" wordt, op de eerste en de laatste dag ook; hoofdelijk "voor zover deze niet over hun rechten" is verdeeld, en verder voor zijn eigen deel. `akteAnders`: wat de akte in plaats daarvan
bepaalt (lid 3). -/
@[artikel "5:77" 1, artikel "5:77" 3, artikel "5:92" 1, artikel "5:92" 3]
def Medegerechtigde.verbondenVoor (g : Medegerechtigde) (s : Medeschuld) (akteAnders : Option Nat := none) : Nat := akteAnders.getD <|
  if g.verkregen ≤ s.opeisbaar ∧ g.geeindigd.all (s.opeisbaar ≤ ·) then ((s.verdeeld.filter (·.1 == g.naam)).map (·.2)).sum + (VerdelingAansprakelijkheid.hoofdelijk.teVorderen s.onverdeeld 1).1 else 0

/-- **Twee erfpachters van één stuk grond kunnen allebei voor de hele canon worden aangesproken**, tenzij die is gesplitst. Gewoon zou ieder de helft schuldig zijn (art. 6:6). -/
theorem art5_92_heleCanon (canon : Nat) (d : Dag) : let a : Medegerechtigde := { naam := "A", verkregen := d }; let b := { a with naam := "B" }
    a.verbondenVoor { bedrag := canon, opeisbaar := d } = canon ∧ b.verbondenVoor { bedrag := canon, opeisbaar := d } = canon ∧ a.verbondenVoor { bedrag := 2 * canon, opeisbaar := d, verdeeld := [("A", canon), ("B", canon)] } = canon ∧
    a.verbondenVoor { bedrag := canon, opeisbaar := d } (some 0) = 0 ∧ (art6_6_verdeling false none none false).teVorderen canon 2 = (canon, 2) := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> simp [Medegerechtigde.verbondenVoor, Medeschuld.onverdeeld, VerdelingAansprakelijkheid.teVorderen] <;> omega

/-- **Is van een canon van 1.000 euro 600 verdeeld, ieder 300, dan staat elk van beiden in voor 700**: zijn eigen 300 en de 400 die niet is verdeeld ("voor zover"). Is alles verdeeld, 700 voor A en 300 voor B, dan staat ieder alleen in voor zijn eigen deel. -/
theorem art5_92_deelsVerdeeld : let s : Medeschuld := { bedrag := 100000, opeisbaar := 10, verdeeld := [("A", 30000), ("B", 30000)] }
    s.onverdeeld = 40000 ∧ Medegerechtigde.verbondenVoor { naam := "A", verkregen := 0 } s = 70000 ∧ Medegerechtigde.verbondenVoor { naam := "B", verkregen := 0 } s = 70000 ∧
    Medegerechtigde.verbondenVoor { naam := "A", verkregen := 0 } { s with verdeeld := [("A", 70000), ("B", 30000)] } = 70000 ∧ Medegerechtigde.verbondenVoor { naam := "B", verkregen := 0 } { s with verdeeld := [("A", 70000), ("B", 30000)] } = 30000 := by decide

/-- Art. 5:77 lid 2 en 5:92 lid 2: is de verkrijger naast zijn voorganger aansprakelijk voor een schuld die op `opeisbaar` opeisbaar werd? Alleen over de laatste `jaren` voor de overgang. Van het lid mag de akte afwijken, maar niet ten nadele van de verkrijger (lid 3): `akteJaren` telt dus
alleen als het minder is. -/
@[artikel "5:77" 2, artikel "5:77" 3, artikel "5:92" 2, artikel "5:92" 3]
def aansprakelijkNaOverdracht (jaren : Nat) (akteJaren : Option Nat) (opeisbaar overgang : Dag) : Bool :=
  decide (opeisbaar ≤ overgang) && decide (overgang ≤ jarenLater opeisbaar (akteJaren.elim jaren (min jaren)))

/-- **Wie erfpacht koopt, kan vijf jaar oude canon van de verkoper moeten betalen; bij een erfdienstbaarheid is het twee jaar.** Een akte met tien jaar helpt de eigenaar niet, een akte zonder overgang van schuld helpt de koper wel. -/
theorem art5_92_oudeCanon : let schuld := Datum.nr ⟨2022, 6, 1⟩; let koop := Datum.nr ⟨2026, 6, 1⟩
    aansprakelijkNaOverdracht 5 none schuld koop = true ∧ aansprakelijkNaOverdracht 2 none schuld koop = false ∧ aansprakelijkNaOverdracht 2 (some 10) schuld koop = false ∧ aansprakelijkNaOverdracht 5 (some 0) schuld koop = false := by decide +kernel

/-- **Canon van precies vijf jaar voor de koop telt nog mee, een dag ouder niet** (art. 5:92 lid 2); bij een erfdienstbaarheid is dat twee jaar (art. 5:77 lid 2). Wat op de dag van de overdracht zelf opeisbaar wordt, telt ook mee, wat een dag later opeisbaar wordt niet: dat is geen schuld van voor de overgang. -/
theorem art5_92_grensdagen : let koop := Datum.nr ⟨2026, 6, 1⟩; let canon := aansprakelijkNaOverdracht 5 none; let last := aansprakelijkNaOverdracht 2 none
    canon (Datum.nr ⟨2021, 6, 1⟩) koop = true ∧ canon (Datum.nr ⟨2021, 5, 31⟩) koop = false ∧ last (Datum.nr ⟨2024, 6, 1⟩) koop = true ∧ last (Datum.nr ⟨2024, 5, 31⟩) koop = false ∧
    canon koop koop = true ∧ canon (koop + 1) koop = false := by decide +kernel

/-- **Wie in 2026 mede-erfpachter wordt, is de canon van 2015 niet schuldig**: hoofdelijk verbonden is men alleen voor wat tijdens het eigen recht opeisbaar wordt (lid 1), en de aansprakelijkheid na een overdracht gaat maar vijf jaar terug (lid 2). Voor de canon van 2027 staat hij wel in, tenzij zijn recht dan al is geëindigd. -/
theorem art5_92_tijdensRecht : let dag (j : Nat) := Datum.nr ⟨j, 1, 1⟩; let b : Medegerechtigde := { naam := "B", verkregen := dag 2026 }; let canon (j : Nat) : Medeschuld := { bedrag := 100000, opeisbaar := dag j }
    b.verbondenVoor (canon 2015) = 0 ∧ aansprakelijkNaOverdracht 5 none (dag 2015) b.verkregen = false ∧ aansprakelijkNaOverdracht 5 none (dag 2024) b.verkregen = true ∧ b.verbondenVoor (canon 2026) = 100000 ∧ b.verbondenVoor (canon 2027) = 100000 ∧
    Medegerechtigde.verbondenVoor { b with geeindigd := some (dag 2027 - 1) } (canon 2027) = 0 ∧ Medegerechtigde.verbondenVoor { b with geeindigd := some (dag 2027) } (canon 2027) = 100000 := by decide +kernel

/-! ## Wijzigen, opheffen, afstand en vermenging (art. 5:78–5:83) -/

/-- Waarop een vordering tot wijziging of opheffing steunt (art. 5:78–5:80). -/
@[artikel "5:78", artikel "5:79", artikel "5:80"]
inductive Wijzigingsgrond where
  /-- Art. 5:78 onder a: onvoorziene omstandigheden; `nietTeVergen`: ongewijzigde instandhouding is van de eigenaar van het dienende erf niet te vergen. -/
  | onvoorzienDienend (nietTeVergen : Bool)
  /-- Art. 5:78 onder b: strijd met het algemeen belang, twintig jaar na het ontstaan. -/
  | algemeenBelang (ontstaan : Dag) (inStrijd : Bool)
  /-- Art. 5:79: uitoefening onmogelijk of geen redelijk belang meer. -/
  | geenBelang (onmogelijk geenRedelijkBelang terugkeerAannemelijk : Bool)
  /-- Art. 5:80: onvoorziene omstandigheden maken de uitoefening onmogelijk of verminderen het belang aanzienlijk; `herstelt`: de wijziging herstelt de mogelijkheid van uitoefening of het oorspronkelijke belang; `teVergen`: zij is van de eigenaar van het dienende erf te vergen. -/
  | onvoorzienHeersend (onmogelijkOfAanzienlijkMinder herstelt teVergen : Bool)
  deriving DecidableEq, Repr

@[artikel "5:78", artikel "5:79", artikel "5:80"]
inductive Erfeigenaar where
  | dienend | heersend
  deriving DecidableEq, Repr

/-- Art. 5:78–5:80: wie de vordering kan instellen. -/
@[artikel "5:78", artikel "5:79", artikel "5:80"]
def Wijzigingsgrond.eiser : Wijzigingsgrond → Erfeigenaar
  | .onvoorzienHeersend .. => .heersend
  | _ => .dienend

/-- Art. 5:78–5:80: is aan de maatstaf voldaan? -/
@[artikel "5:78", artikel "5:79", artikel "5:80"]
def Wijzigingsgrond.aanwezig (w : Wijzigingsgrond) (op : Dag) : Bool := match w with
  | .onvoorzienDienend b => b
  | .algemeenBelang ontstaan strijd => strijd && decide (jarenLater ontstaan 20 ≤ op)
  | .geenBelang onmogelijk geen terug => (onmogelijk || geen) && !terug
  | .onvoorzienHeersend minder herstelt teVergen => minder && herstelt && teVergen

/-- Wat de rechter kan doen: bij art. 5:78 wijzigen of opheffen, bij art. 5:79 alleen opheffen, bij art. 5:80 alleen wijzigen. Eerst wijzigen, dan opheffen. -/
@[artikel "5:78", artikel "5:79", artikel "5:80"]
def Wijzigingsgrond.wijzigenEnOpheffen : Wijzigingsgrond → Bool × Bool
  | .onvoorzienDienend _ | .algemeenBelang .. => (true, true)
  | .geenBelang .. => (false, true)
  | .onvoorzienHeersend .. => (true, false)

/-- Iemand met een beperkt recht op een van de erven (art. 5:81 lid 2). -/
@[artikel "5:81" 2]
structure BeperktGerechtigdeOpErf where
  inGedingGeroepen : Bool
  /-- De rechter hield bij zijn oordeel over de maatstaf rekening met de belangen van deze gerechtigde. -/
  belangenMeegewogen : Bool
  deriving DecidableEq, Repr

/-- Art. 5:81 lid 2, tweede zin: bij welke maatstaven de rechter ook de belangen van een beperkt gerechtigde meeweegt: "de artikelen 78 onder a., 79 en 80", dus niet bij het algemeen belang van art. 5:78 onder b. -/
@[artikel "5:81" 2]
def Wijzigingsgrond.weegtBeperktGerechtigdeMee : Wijzigingsgrond → Bool
  | .algemeenBelang .. => false
  | _ => true

/-- Art. 5:78–5:81: is de vordering toewijsbaar? Elke beperkt gerechtigde op een van de erven moet in het geding zijn geroepen, en met zijn belangen moet rekening zijn gehouden waar lid 2 dat vraagt. -/
@[artikel "5:81" 2]
def Wijzigingsgrond.toewijsbaar (w : Wijzigingsgrond) (eiser : Erfeigenaar) (op : Dag) (beperktGerechtigden : List BeperktGerechtigdeOpErf := []) : Bool :=
  w.eiser == eiser && w.aanwezig op && beperktGerechtigden.all fun b => b.inGedingGeroepen && (!w.weegtBeperktGerechtigdeMee || b.belangenMeegewogen)

/-- Wat de rechter beslist op een vordering tot wijziging of opheffing van een erfdienstbaarheid of erfpacht (art. 5:78–5:81 en 5:97). -/
@[artikel "5:81" 1, artikel "5:97" 2]
inductive Wijzigingsbeslissing where
  | afgewezen
  /-- `opheffing`: opheffen in plaats van wijzigen; `voorwaarden`: de voorwaarden die de rechter stelt, elk met of eraan is voldaan. -/
  | toegewezen (opheffing : Bool) (voorwaarden : List (String × Bool) := [])
  deriving DecidableEq, Repr

/-- Art. 5:78–5:81 en 5:97: kan de rechter zo beslissen? Hij "kan" toewijzen, dus afwijzen mag altijd, en hij kiest zelf de voorwaarden. `wijzigenEnOpheffen`: wat de wet hem hier toestaat. -/
@[artikel "5:81" 1, artikel "5:97" 1, artikel "5:97" 2]
def Wijzigingsbeslissing.mogelijk (u : Wijzigingsbeslissing) (toewijsbaar : Bool) (wijzigenEnOpheffen : Bool × Bool) : Bool := match u with
  | .afgewezen => true
  | .toegewezen opheffing _ => toewijsbaar && if opheffing then wijzigenEnOpheffen.2 else wijzigenEnOpheffen.1

/-- Art. 5:81 lid 1 en 5:97 lid 2: is het recht door de uitspraak gewijzigd of opgeheven? Leeskeuze: zolang aan een voorwaarde niet is voldaan, verandert er niets; andere lezing: de rechter kan ook een voorwaarde stellen die pas achteraf iets ongedaan maakt. -/
@[artikel "5:81" 1, artikel "5:97" 2]
def Wijzigingsbeslissing.werkt : Wijzigingsbeslissing → Bool
  | .afgewezen => false
  | .toegewezen _ voorwaarden => voorwaarden.all (·.2)

/-- **Een pad dat niemand meer gebruikt, verdwijnt niet vanzelf.** De eigenaar van het dienende erf moet naar de rechter, en die mag het opheffen maar niet wijzigen. De hypotheekhouder van het heersende erf vergeten op te roepen kost hem
de zaak. -/
theorem art5_79_ongebruikt (op : Dag) : let w := Wijzigingsgrond.geenBelang false true false
    w.toewijsbaar .dienend op = true ∧ w.toewijsbaar .heersend op = false ∧ w.toewijsbaar .dienend op [⟨false, true⟩] = false ∧ w.wijzigenEnOpheffen = (false, true) ∧
    (Wijzigingsgrond.geenBelang false true true).toewijsbaar .dienend op = false ∧ (Wijzigingsgrond.geenBelang true false false).toewijsbaar .dienend op = true ∧ (Wijzigingsgrond.geenBelang false false false).toewijsbaar .dienend op = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De rechter moet de belangen van de hypotheekhouder meewegen, behalve als het om het algemeen belang gaat** (art. 5:81 lid 2). Oproepen moet altijd, en ieder van hen: één vergeten gerechtigde houdt de vordering tegen. -/
theorem art5_81_belangen (op : Dag) (b : Bool) : let w := Wijzigingsgrond.geenBelang false true false; let algemeen := Wijzigingsgrond.algemeenBelang 0 true
    w.toewijsbaar .dienend op [⟨true, true⟩] = true ∧ w.toewijsbaar .dienend op [⟨true, false⟩] = false ∧ (Wijzigingsgrond.onvoorzienDienend true).toewijsbaar .dienend op [⟨true, false⟩] = false ∧ (Wijzigingsgrond.onvoorzienHeersend true true true).toewijsbaar .heersend op [⟨true, false⟩] = false ∧
    algemeen.toewijsbaar .dienend (jarenLater 0 20) [⟨true, b⟩] = true ∧ algemeen.toewijsbaar .dienend (jarenLater 0 20) [⟨false, b⟩] = false ∧ w.toewijsbaar .dienend op [⟨true, true⟩, ⟨false, true⟩] = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩ <;> cases b <;> decide +kernel

/-- **De rechter kan het ongebruikte pad opheffen op voorwaarde dat de buurman een vergoeding krijgt; zolang die niet is betaald, blijft het pad** (art. 5:81 lid 1). Hij hoeft niet toe te wijzen, en alleen wijzigen kan hij hier niet (art. 5:79). -/
theorem art5_81_voorwaarde (vs : List (String × Bool)) (t : Bool) : let kan := (Wijzigingsgrond.geenBelang false true false).wijzigenEnOpheffen
    (Wijzigingsbeslissing.toegewezen true vs).mogelijk true kan = true ∧ (Wijzigingsbeslissing.toegewezen false vs).mogelijk true kan = false ∧ (Wijzigingsbeslissing.toegewezen t vs).mogelijk false kan = false ∧ Wijzigingsbeslissing.afgewezen.mogelijk t kan = true ∧
    (Wijzigingsbeslissing.toegewezen true [("vergoeding betaald", false)]).werkt = false ∧ (Wijzigingsbeslissing.toegewezen true [("vergoeding betaald", true)]).werkt = true ∧ (Wijzigingsbeslissing.toegewezen true [("a", true), ("b", false)]).werkt = false ∧ (Wijzigingsbeslissing.toegewezen t).werkt = true ∧ Wijzigingsbeslissing.afgewezen.werkt = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Is een erfdienstbaarheid niet meer te vergen of in strijd met het algemeen belang, dan kan de rechter kiezen: wijzigen of opheffen** (art. 5:78: "wijzigen of opheffen"). Vraagt de eigenaar van het heersende erf om herstel (art. 5:80), dan kan hij alleen wijzigen. -/
theorem art5_78_rechterKiest (n s m h t : Bool) (d : Dag) (vs : List (String × Bool)) : let kan (w : Wijzigingsgrond) (opheffing : Bool) := (Wijzigingsbeslissing.toegewezen opheffing vs).mogelijk true w.wijzigenEnOpheffen
    (∀ opheffing, kan (.onvoorzienDienend n) opheffing = true ∧ kan (.algemeenBelang d s) opheffing = true) ∧ kan (.onvoorzienHeersend m h t) false = true ∧ kan (.onvoorzienHeersend m h t) true = false :=
  ⟨fun o => by cases o <;> exact ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Kan het pad door een nieuwe weg niet meer worden gebruikt, dan kan de rechter het verleggen, maar alleen naar een plek waar het weer bruikbaar is** (art. 5:80: "zodanig wijzigen dat … wordt hersteld") en als dat van de buurman te vergen is. -/
theorem art5_80_herstelt (op : Dag) (b : Bool) : (Wijzigingsgrond.onvoorzienHeersend true true true).toewijsbaar .heersend op = true ∧ (Wijzigingsgrond.onvoorzienHeersend true false b).toewijsbaar .heersend op = false ∧ (Wijzigingsgrond.onvoorzienHeersend true b false).toewijsbaar .heersend op = false ∧
    (Wijzigingsgrond.onvoorzienHeersend false b b).toewijsbaar .heersend op = false ∧ (Wijzigingsgrond.onvoorzienHeersend b b b).toewijsbaar .dienend op = false := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Voor het algemeen belang moet men twintig jaar wachten, voor onvoorziene omstandigheden geen dag.** -/
theorem art5_78_twintigJaar : let o := Datum.nr ⟨2006, 5, 1⟩
    (Wijzigingsgrond.algemeenBelang o true).toewijsbaar .dienend (Datum.nr ⟨2026, 4, 30⟩) = false ∧ (Wijzigingsgrond.algemeenBelang o true).toewijsbaar .dienend (Datum.nr ⟨2026, 5, 1⟩) = true ∧
    (Wijzigingsgrond.onvoorzienDienend true).toewijsbaar .dienend o = true ∧ (Wijzigingsgrond.onvoorzienHeersend true true true).wijzigenEnOpheffen = (true, false) := by decide +kernel

/-- Art. 5:82 en 5:84 lid 2, slot: moet de eigenaar van het dienende erf meewerken als de ander wegens de lasten op eigen kosten afstand doet? `uitgeslotenTot`: de akte bepaalt anders tot en met deze dag; dat kan hoogstens "voor de eerste
twintig jaren", dus niet meer op de dag waarop er twintig jaren zijn verlopen (gerekend zoals bij art. 5:78 onder b), en ook niet meer als het beperkte recht van de bedinger is geëindigd (`bedingerWeg`). -/
@[artikel "5:82" 1, artikel "5:82" 2, artikel "5:84" 2]
def art5_82_moetMeewerken (wegensLasten opEigenKosten : Bool) (gevestigd : Dag) (uitgeslotenTot : Option Dag) (bedingerWeg : Bool) (op : Dag) : Bool :=
  wegensLasten && opEigenKosten && (bedingerWeg || uitgeslotenTot.all fun t => decide (t < op) || decide (jarenLater gevestigd 20 ≤ op))

/-- **Niemand zit langer dan twintig jaar vast aan een duur recht van overpad**, wat de akte ook zegt. Tot dan houdt het beding stand, tenzij wie het maakte er met zijn beperkte recht tussenuit viel (art. 5:84 lid 2). -/
theorem art5_82_twintigJaar (g t op : Dag) : (jarenLater g 20 ≤ op → art5_82_moetMeewerken true true g (some t) false op = true) ∧ (op < jarenLater g 20 → op ≤ t → art5_82_moetMeewerken true true g (some t) false op = false) ∧
    (t < op → art5_82_moetMeewerken true true g (some t) false op = true) ∧ art5_82_moetMeewerken true true g (some t) true op = true ∧ art5_82_moetMeewerken true true g none false op = true ∧ art5_82_moetMeewerken false true g none false op = false ∧ art5_82_moetMeewerken true false g none false op = false := by
  refine ⟨fun h => ?_, fun h ht => ?_, fun h => ?_, ?_, rfl, rfl, rfl⟩ <;> simp [art5_82_moetMeewerken, *] <;> omega

/-- **Op dezelfde dag dat men wegens het algemeen belang naar de rechter kan, mag men ook van zijn erfdienstbaarheid af**: "de eerste twintig jaren" van art. 5:82 zijn voorbij zodra er "ten minste twintig jaren" van art. 5:78 onder b zijn verlopen. Gevestigd op 1 mei 2006: beide vanaf 1 mei 2026. -/
theorem art5_82_en_78 (g op : Dag) : (Wijzigingsgrond.algemeenBelang g true).aanwezig op = art5_82_moetMeewerken true true g (some op) false op ∧
    (let g := Datum.nr ⟨2006, 5, 1⟩; let t := Datum.nr ⟨2040, 1, 1⟩; art5_82_moetMeewerken true true g (some t) false (Datum.nr ⟨2026, 4, 30⟩) = false ∧ art5_82_moetMeewerken true true g (some t) false (Datum.nr ⟨2026, 5, 1⟩) = true) := by
  refine ⟨by simp [Wijzigingsgrond.aanwezig, art5_82_moetMeewerken], by decide +kernel⟩

/-- Art. 5:83: krijgen beide erven één eigenaar, dan vervalt de erfdienstbaarheid door vermenging. Heeft een derde dan een erf in huur, pacht of ander persoonlijk gebruik, dan pas bij het einde daarvan. `gebruikVanDerden`: van elk gebruiksrecht dat op dat tijdstip bestaat de laatste dag; `none`: het einde staat nog niet vast,
zoals bij huur voor onbepaalde tijd. Uitkomst `none`: de erfdienstbaarheid blijft voorlopig bestaan. Hebben meer derden een erf in gebruik, dan telt het gebruik dat het laatst eindigt. -/
@[artikel "5:83"]
def art5_83_tenietOp (eenEigenaarOp : Dag) (gebruikVanDerden : List (Option Dag)) : Option Dag := gebruikVanDerden.foldl (fun tot einde => match tot, einde with
  | some t, some e => some (max t e)
  | _, _ => none) (some eenEigenaarOp)

/-- **De huurder houdt zijn achterom, ook als de huisbaas het buurpand koopt.** Zonder huurder is het recht op dezelfde dag weg; vermenging werkt overigens nooit tegen wie zelf een recht op de erfdienstbaarheid had (art. 3:81 lid 3). -/
theorem art5_83_achterom (d h : Dag) (hd : d < h) : art5_83_tenietOp d [some h] = some h ∧ art5_83_tenietOp d [] = some d ∧ Tenietgaan.vermenging.werktTegenover .rechtOpBeperktRecht = false := by
  refine ⟨congrArg some (Nat.max_eq_right (Nat.le_of_lt hd)), rfl, rfl⟩

/-- **Huurt iemand voor onbepaalde tijd, dan blijft de erfdienstbaarheid tot die huur echt eindigt**, ook naast een huur die al een einddatum heeft. Zijn er twee huurders met een einddatum, dan telt de laatste. -/
theorem art5_83_onbepaaldeTijd (d a b : Dag) : art5_83_tenietOp d [none] = none ∧ art5_83_tenietOp d [some a, none] = none ∧ art5_83_tenietOp d [none, some a] = none ∧ art5_83_tenietOp d [some a, some b] = some (max (max d a) b) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Erfdienstbaarheid van een beperkt gerechtigde (art. 5:84) -/

/-- Art. 5:84 lid 1 en 4: wie naast de eigenaar een erfdienstbaarheid kan bedingen en verlenen, en voor deze titel als eigenaar van het erf geldt. -/
@[artikel "5:84" 1, artikel "5:84" 4]
def Recht.geldtAlsErfeigenaar : Recht → Bool
  | .eigendom | .erfpacht | .opstal | .vruchtgebruik => true
  | _ => false

/-- Art. 5:84 lid 3 en 5:93 lid 2: vervalt een erfdienstbaarheid of ondererfpacht die een beperkt gerechtigde vestigde als zijn eigen recht eindigt? Voor andere rechten, zoals een hypotheek op de erfpacht, helpt instemming niet (`instemmingEigenaarHelpt`). Ja, als dat eigen recht echt is geëindigd (`Tenietgaan.voltooid`), behalve bij vermenging of afstand, of als de eigenaar bij ingeschreven akte met de vestiging instemde. -/
@[artikel "5:84" 3, artikel "5:93" 2]
def onderrechtVervalt (einde : Tenietgaan) (eigenaarStemdeInBijIngeschrevenAkte : Bool) : Bool := einde.voltooid && match einde with
  | .vermenging | .afstand .. => false
  | _ => !eigenaarStemdeInBijIngeschrevenAkte

/-- Art. 5:84 lid 2: een erfdienstbaarheid ten behoeve van de zaak blijft juist bestaan als het beperkte recht eindigt, tenzij de vestigingsakte anders bepaalt. -/
@[artikel "5:84" 2]
def art5_84_voordeelVervalt (volgensVestigingsakte : Bool) : Bool := volgensVestigingsakte

/-- **Wat de erfpachter voor de grond regelt blijft, wat hij ten laste ervan weggeeft verdwijnt met hem.** Geeft hij zijn recht zelf op, dan raakt hij de buren daarmee niet kwijt. Een huurder kan geen van beide. -/
theorem art5_84_erfpachter : art5_84_voordeelVervalt false = false ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde false = true ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde true = false ∧
    onderrechtVervalt (.afstand voorbeeldAfstand) false = false ∧ Recht.erfpacht.geldtAlsErfeigenaar = true ∧ Recht.huur.geldtAlsErfeigenaar = false := by decide

/-- **Afstand mag niemand schaden die er een recht op had**: in art. 5:84 lid 3 precies zoals in art. 3:81 lid 3. Bij opzegging en tijdsverloop verliest de derde in beide regels, tenzij de eigenaar met zijn recht instemde (`i`). Is het beperkte recht niet echt geëindigd, dan verliest in geen van beide regels iemand iets. -/
theorem art5_84_als3_81 (t : Tenietgaan) (i : Bool) : onderrechtVervalt t i = t.werktTegenover (if i then .onderrechtMetInstemming else .rechtOpBeperktRecht) := by
  cases i <;> cases t <;> simp [onderrechtVervalt, Tenietgaan.werktTegenover]

/-- **Zegt een erfpachter op die dat volgens de akte niet mag, dan verandert er ook voor de buren niets**: art. 5:84 lid 3 wacht op "het einde van het beperkte recht". Was hij wel bevoegd, dan vervalt hun recht van overpad. -/
theorem art5_84_onbevoegdOpgezegd (i : Bool) : onderrechtVervalt (.opzegging .beperktGerechtigde []) i = false ∧ onderrechtVervalt (.opzegging .beperktGerechtigde [.beperktGerechtigde]) false = true := by cases i <;> decide

/-- **Een recht van overpad dat de erfpachter tot 2060 gaf op erfpacht tot 2050, loopt tot 2060 als de eigenaar instemde, en anders tot 2050.** De einddag van art. 3:81 volgt dus art. 5:84 lid 3. Instemming helpt bij een erfdienstbaarheid van iedereen die voor titel 6 als eigenaar geldt (lid 4) en zelf een beperkt recht heeft. -/
theorem art5_84_einddag (van : Recht) (e : Dag) (n : Option Dag) (i : Bool) (h : van.geldtAlsErfeigenaar = true) (hb : art3_8_beperkt van = true) :
    art3_81_laatsteDag (some e) n (if i then some (van, .erfdienstbaarheid) else none) = (if onderrechtVervalt .tijdOfOntbindendeVoorwaarde i then eerste (some e) n else n) ∧
    (∀ r, instemmingEigenaarHelpt r .erfdienstbaarheid = (r.geldtAlsErfeigenaar && art3_8_beperkt r)) := by
  refine ⟨?_, fun r => by cases r <;> rfl⟩
  cases i <;> cases van <;> simp_all [art3_81_laatsteDag, onderrechtVervalt, Tenietgaan.voltooid, instemmingEigenaarHelpt, Recht.geldtAlsErfeigenaar, art3_8_beperkt]

end Wetgeving.BurgerlijkWetboek
