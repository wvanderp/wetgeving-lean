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
  lasten : List Erflast
  deriving DecidableEq, Repr

/-- Art. 5:70 lid 1 met 5:71: twee onroerende zaken en minstens één last, die elk mogelijk zijn. -/
@[artikel "5:70" 1, artikel "5:71" 1]
def Erfdienstbaarheid.mogelijk (e : Erfdienstbaarheid) : Bool :=
  Recht.erfdienstbaarheid.mogelijkOp e.dienend && art3_3_onroerend e.heersend && !e.lasten.isEmpty &&
    e.lasten.all (·.mogelijk (e.lasten.any fun l => match l with | .duldenOfNietDoen _ => true | _ => false))

/-- **Overpad kan een erfdienstbaarheid zijn, elke zaterdag het gras van de buren maaien niet.** Zo'n plicht om iets te doen bindt alleen wie haar beloofde. Een pad laten aanleggen kan wel, maar alleen naast het recht van overpad. -/
theorem art5_71_grasmaaien : let e : Erfdienstbaarheid := ⟨voorbeeldPerceel, voorbeeldWoning, [.duldenOfNietDoen true]⟩
    e.mogelijk = true ∧ Erfdienstbaarheid.mogelijk { e with lasten := [.duldenOfNietDoen true, .ietsAndersDoen] } = false ∧
    Erfdienstbaarheid.mogelijk { e with lasten := [.duldenOfNietDoen true, .aanbrengen true true true] } = true ∧ Erfdienstbaarheid.mogelijk { e with lasten := [.aanbrengen true true true] } = false ∧
    Erfdienstbaarheid.mogelijk { e with lasten := [.onderhoud true] } = true ∧ Erfdienstbaarheid.mogelijk { e with heersend := voorbeeldKraam } = false := by decide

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

/-- **Een handdruk over de schutting geeft geen recht van overpad, twintig jaar bezit ervan wel, en tien jaar als men te goeder trouw was.** Het moet dan wel bezit zijn: wie toestemming heeft, houdt voor een ander (art. 3:111). -/
theorem art5_72_handdruk (op : Dag) : let recht := Goed.beperktRecht .erfdienstbaarheid voorbeeldGrond; let begin_ := Datum.nr ⟨2004, 2, 8⟩
    (OntstaanErfdienstbaarheid.vestiging { goed := recht, levering := .akte }).ontstaan op = false ∧ (OntstaanErfdienstbaarheid.vestiging { goed := recht, handeling := .vestiging, levering := .akteEnInschrijving }).ontstaan op = true ∧
    (OntstaanErfdienstbaarheid.verjaring [{ van := begin_ }]).ontstaan (Datum.nr ⟨2014, 2, 9⟩) = true ∧ (OntstaanErfdienstbaarheid.verjaring [{ van := begin_, teGoederTrouw := false }]).ontstaan (Datum.nr ⟨2024, 2, 8⟩) = false ∧
    (OntstaanErfdienstbaarheid.verjaring [{ van := begin_, teGoederTrouw := false }]).ontstaan (Datum.nr ⟨2024, 2, 9⟩) = true := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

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

/-- **De buurman mag het pad verleggen op zijn kosten, en wie erover loopt moet de minst lastige route nemen**: een zwaardere route mag niet zodra er een lichtere is. -/
theorem art5_74_lichtere (last ander : Nat) (rest : List Nat) (k : Nat) (h : ander < last) : art5_74_toegestaan last (ander :: rest) = false ∧ art5_73_verplaatsen false k = (true, k) ∧ (art5_73_verplaatsen true k).1 = false := by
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

/-- Art. 5:75 lid 1–6: mag het? `akte`: wat de vestigingsakte anders bepaalt (lid 5). `mandelig`: is de zaak mandelig, dan gelden in plaats van lid 3 en 4 de regels daarvan: ieder mag de zaak gebruiken en niemand haalt haar alleen weg. -/
@[artikel "5:75" 1, artikel "5:75" 2, artikel "5:75" 3, artikel "5:75" 4, artikel "5:75" 5, artikel "5:75" 6]
def DienendErfhandeling.mag (h : DienendErfhandeling) (akte : Option Bool := none) (mandelig : Bool := false) : Bool := akte.getD <| match h with
  | .noodzakelijkWerk nodig eigenKosten => nodig && eigenKosten
  | .wegnemen hersteld => hersteld && !mandelig
  | .gebruikDoorDienendeEigenaar => mandelig

/-- Art. 5:75 lid 3: het aangebrachte moet worden onderhouden voor zover het belang van het dienende erf dat vraagt. -/
@[artikel "5:75" 3, artikel "5:75" 5]
def art5_75_onderhoudsplicht (nodigVoorDienendErf : Bool) (akte : Option Bool) : Bool := akte.getD nodigVoorDienendErf

/-- **De brug die de buurman over uw sloot legde, mag u niet gebruiken**, al ligt hij op uw grond, tenzij de akte het zegt of de brug mandelig is. Hij onderhoudt hem wel. -/
theorem art5_75_brug : DienendErfhandeling.gebruikDoorDienendeEigenaar.mag = false ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag (some true) = true ∧ DienendErfhandeling.gebruikDoorDienendeEigenaar.mag none true = true ∧
    (DienendErfhandeling.wegnemen true).mag none true = false ∧ (DienendErfhandeling.wegnemen false).mag = false ∧ art5_75_onderhoudsplicht true none = true ∧ art5_75_onderhoudsplicht true (some false) = false := by decide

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

/-- Art. 5:77 lid 1 en 5:92 lid 1: hoe meer gerechtigden tegenover de ander verbonden zijn: hoofdelijk, voor zover de schuld niet over hun rechten is verdeeld (`deel`). De akte kan afwijken (lid 3). -/
@[artikel "5:77" 1, artikel "5:77" 3, artikel "5:92" 1, artikel "5:92" 3]
def verbondenheidGerechtigden (deel : Option Nat) (akteAnders : Option VerdelingAansprakelijkheid) : VerdelingAansprakelijkheid := akteAnders.getD (deel.elim .hoofdelijk .ongelijk)

/-- **Twee erfpachters van één stuk grond kunnen allebei voor de hele canon worden aangesproken**, tenzij die is gesplitst. Gewoon zou ieder de helft schuldig zijn (art. 6:6). -/
theorem art5_92_heleCanon (canon : Nat) : (verbondenheidGerechtigden none none).teVorderen canon 2 = (canon, 1) ∧ (verbondenheidGerechtigden (some (canon / 2)) none).teVorderen canon 2 = (canon / 2, 1) ∧
    (art6_6_verdeling false none none false).teVorderen canon 2 = (canon, 2) := ⟨rfl, rfl, rfl⟩

/-- Art. 5:77 lid 2 en 5:92 lid 2: is de verkrijger naast zijn voorganger aansprakelijk voor een schuld die op `opeisbaar` opeisbaar werd? Alleen over de laatste `jaren` voor de overgang. Van het lid mag de akte afwijken, maar niet ten nadele van de verkrijger (lid 3): `akteJaren` telt dus
alleen als het minder is. -/
@[artikel "5:77" 2, artikel "5:77" 3, artikel "5:92" 2, artikel "5:92" 3]
def aansprakelijkNaOverdracht (jaren : Nat) (akteJaren : Option Nat) (opeisbaar overgang : Dag) : Bool :=
  decide (opeisbaar ≤ overgang) && decide (overgang ≤ jarenLater opeisbaar (akteJaren.elim jaren (min jaren)))

/-- **Wie erfpacht koopt, kan vijf jaar oude canon van de verkoper moeten betalen; bij een erfdienstbaarheid is het twee jaar.** Een akte met tien jaar helpt de eigenaar niet, een akte zonder overgang van schuld helpt de koper wel. -/
theorem art5_92_oudeCanon : let schuld := Datum.nr ⟨2022, 6, 1⟩; let koop := Datum.nr ⟨2026, 6, 1⟩
    aansprakelijkNaOverdracht 5 none schuld koop = true ∧ aansprakelijkNaOverdracht 2 none schuld koop = false ∧ aansprakelijkNaOverdracht 2 (some 10) schuld koop = false ∧ aansprakelijkNaOverdracht 5 (some 0) schuld koop = false := by decide +kernel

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
  /-- Art. 5:80: onvoorziene omstandigheden maken de uitoefening onmogelijk of verminderen het belang aanzienlijk; `teVergen`: de wijziging is van de eigenaar van het dienende erf te vergen. -/
  | onvoorzienHeersend (onmogelijkOfAanzienlijkMinder teVergen : Bool)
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
  | .onvoorzienHeersend minder teVergen => minder && teVergen

/-- Wat de rechter kan doen: bij art. 5:78 wijzigen of opheffen, bij art. 5:79 alleen opheffen, bij art. 5:80 alleen wijzigen. Eerst wijzigen, dan opheffen. -/
@[artikel "5:78", artikel "5:79", artikel "5:80"]
def Wijzigingsgrond.wijzigenEnOpheffen : Wijzigingsgrond → Bool × Bool
  | .onvoorzienDienend _ | .algemeenBelang .. => (true, true)
  | .geenBelang .. => (false, true)
  | .onvoorzienHeersend .. => (true, false)

/-- Art. 5:81: toewijsbaar, eventueel onder voorwaarden. Rust op een van de erven een beperkt recht, dan moet de gerechtigde in het geding zijn geroepen (`beperktGerechtigdeGeroepen`; `none`: er is er geen). Met zijn belangen wordt rekening gehouden bij de maatstaven, behalve bij die van art. 5:78 onder b. -/
@[artikel "5:81" 1, artikel "5:81" 2]
def Wijzigingsgrond.toewijsbaar (w : Wijzigingsgrond) (eiser : Erfeigenaar) (op : Dag) (beperktGerechtigdeGeroepen : Option Bool := none) : Bool :=
  w.eiser == eiser && w.aanwezig op && beperktGerechtigdeGeroepen.getD true

/-- **Een pad dat niemand meer gebruikt, verdwijnt niet vanzelf.** De eigenaar van het dienende erf moet naar de rechter, en die mag het opheffen maar niet wijzigen. De hypotheekhouder van het heersende erf vergeten op te roepen kost hem
de zaak. -/
theorem art5_79_ongebruikt (op : Dag) : let w := Wijzigingsgrond.geenBelang false true false
    w.toewijsbaar .dienend op = true ∧ w.toewijsbaar .heersend op = false ∧ w.toewijsbaar .dienend op (some false) = false ∧ w.wijzigenEnOpheffen = (false, true) ∧
    (Wijzigingsgrond.geenBelang false true true).toewijsbaar .dienend op = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Voor het algemeen belang moet men twintig jaar wachten, voor onvoorziene omstandigheden geen dag.** -/
theorem art5_78_twintigJaar : let o := Datum.nr ⟨2006, 5, 1⟩
    (Wijzigingsgrond.algemeenBelang o true).toewijsbaar .dienend (Datum.nr ⟨2026, 4, 30⟩) = false ∧ (Wijzigingsgrond.algemeenBelang o true).toewijsbaar .dienend (Datum.nr ⟨2026, 5, 1⟩) = true ∧
    (Wijzigingsgrond.onvoorzienDienend true).toewijsbaar .dienend o = true ∧ (Wijzigingsgrond.onvoorzienHeersend true true).wijzigenEnOpheffen.2 = false := by decide +kernel

/-- Art. 5:82 en 5:84 lid 2, slot: moet de eigenaar van het dienende erf meewerken als de ander wegens de lasten op eigen kosten afstand doet? `uitgeslotenTot`: de akte bepaalt anders tot en met deze dag; dat kan hoogstens voor de eerste
twintig jaar, en niet meer als het beperkte recht van de bedinger is geëindigd (`bedingerWeg`). -/
@[artikel "5:82" 1, artikel "5:82" 2, artikel "5:84" 2]
def art5_82_moetMeewerken (wegensLasten opEigenKosten : Bool) (gevestigd : Dag) (uitgeslotenTot : Option Dag) (bedingerWeg : Bool) (op : Dag) : Bool :=
  wegensLasten && opEigenKosten && (bedingerWeg || uitgeslotenTot.all fun t => decide (min t (jarenLater gevestigd 20) < op))

/-- **Niemand zit langer dan twintig jaar vast aan een duur recht van overpad**, wat de akte ook zegt. Tot dan houdt het beding stand, tenzij wie het maakte er met zijn beperkte recht tussenuit viel (art. 5:84 lid 2). -/
theorem art5_82_twintigJaar (g t op : Dag) (h : jarenLater g 20 < op) : art5_82_moetMeewerken true true g (some t) false op = true ∧
    art5_82_moetMeewerken true true g (some t) false (min t (jarenLater g 20)) = false ∧ art5_82_moetMeewerken true true g (some t) true g = true := by
  refine ⟨?_, by simp [art5_82_moetMeewerken], by simp [art5_82_moetMeewerken]⟩
  simp only [art5_82_moetMeewerken, Bool.true_and, Bool.false_or, Option.all_some, decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h

/-- Art. 5:83: krijgen beide erven één eigenaar, dan vervalt de erfdienstbaarheid door vermenging. Heeft een derde dan een erf in huur, pacht of ander persoonlijk gebruik, dan pas bij het einde daarvan. `gebruikTot`: de laatste dag. -/
@[artikel "5:83"]
def art5_83_tenietOp (eenEigenaarOp : Dag) (gebruikTot : Option Dag) : Dag := gebruikTot.elim eenEigenaarOp (max eenEigenaarOp)

/-- **De huurder houdt zijn achterom, ook als de huisbaas het buurpand koopt.** Zonder huurder is het recht op dezelfde dag weg; vermenging werkt overigens nooit tegen wie zelf een recht op de erfdienstbaarheid had (art. 3:81 lid 3). -/
theorem art5_83_achterom (d h : Dag) (hd : d < h) : art5_83_tenietOp d (some h) = h ∧ art5_83_tenietOp d none = d ∧ Tenietgaan.vermenging.werktTegenover .rechtOpBeperktRecht = false := by
  refine ⟨Nat.max_eq_right (Nat.le_of_lt hd), rfl, rfl⟩

/-! ## Erfdienstbaarheid van een beperkt gerechtigde (art. 5:84) -/

/-- Art. 5:84 lid 1 en 4: wie naast de eigenaar een erfdienstbaarheid kan bedingen en verlenen, en voor deze titel als eigenaar van het erf geldt. -/
@[artikel "5:84" 1, artikel "5:84" 4]
def Recht.geldtAlsErfeigenaar : Recht → Bool
  | .eigendom | .erfpacht | .opstal | .vruchtgebruik => true
  | _ => false

/-- Art. 5:84 lid 3 en 5:93 lid 2: vervalt een erfdienstbaarheid of ondererfpacht die een beperkt gerechtigde vestigde als zijn eigen recht eindigt? Voor andere rechten, zoals een hypotheek op de erfpacht, helpt instemming niet (`instemmingEigenaarHelpt`). Ja, behalve bij vermenging of afstand, of als de eigenaar bij ingeschreven akte met de vestiging instemde. -/
@[artikel "5:84" 3, artikel "5:93" 2]
def onderrechtVervalt (einde : Tenietgaan) (eigenaarStemdeInBijIngeschrevenAkte : Bool) : Bool := match einde with
  | .vermenging | .afstand .. => false
  | _ => !eigenaarStemdeInBijIngeschrevenAkte

/-- Art. 5:84 lid 2: een erfdienstbaarheid ten behoeve van de zaak blijft juist bestaan als het beperkte recht eindigt, tenzij de vestigingsakte anders bepaalt. -/
@[artikel "5:84" 2]
def art5_84_voordeelVervalt (volgensVestigingsakte : Bool) : Bool := volgensVestigingsakte

/-- **Wat de erfpachter voor de grond regelt blijft, wat hij ten laste ervan weggeeft verdwijnt met hem.** Geeft hij zijn recht zelf op, dan raakt hij de buren daarmee niet kwijt. Een huurder kan geen van beide. -/
theorem art5_84_erfpachter : art5_84_voordeelVervalt false = false ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde false = true ∧ onderrechtVervalt .tijdOfOntbindendeVoorwaarde true = false ∧
    onderrechtVervalt (.afstand voorbeeldAfstand) false = false ∧ Recht.erfpacht.geldtAlsErfeigenaar = true ∧ Recht.huur.geldtAlsErfeigenaar = false := by decide

/-- **Afstand mag niemand schaden die er een recht op had**: in art. 5:84 lid 3 precies zoals in art. 3:81 lid 3. Bij opzegging en tijdsverloop verliest de derde in beide regels, tenzij de eigenaar met zijn recht instemde (`i`). Het beperkte recht moet wel echt zijn geëindigd (`h`). -/
theorem art5_84_als3_81 (t : Tenietgaan) (i : Bool) (h : t.voltooid = true) : onderrechtVervalt t i = t.werktTegenover (if i then .onderrechtMetInstemming else .rechtOpBeperktRecht) := by
  cases i <;> cases t <;> simp_all [onderrechtVervalt, Tenietgaan.werktTegenover]

/-- **Een recht van overpad dat de erfpachter tot 2060 gaf op erfpacht tot 2050, loopt tot 2060 als de eigenaar instemde, en anders tot 2050.** De einddag van art. 3:81 volgt dus art. 5:84 lid 3. Instemming helpt bij een erfdienstbaarheid van iedereen die voor titel 6 als eigenaar geldt (lid 4) en zelf een beperkt recht heeft. -/
theorem art5_84_einddag (van : Recht) (e : Dag) (n : Option Dag) (i : Bool) (h : van.geldtAlsErfeigenaar = true) (hb : art3_8_beperkt van = true) :
    art3_81_laatsteDag (some e) n (if i then some (van, .erfdienstbaarheid) else none) = (if onderrechtVervalt .tijdOfOntbindendeVoorwaarde i then eerste (some e) n else n) ∧
    (∀ r, instemmingEigenaarHelpt r .erfdienstbaarheid = (r.geldtAlsErfeigenaar && art3_8_beperkt r)) := by
  refine ⟨?_, fun r => by cases r <;> rfl⟩
  cases i <;> cases van <;> simp_all [art3_81_laatsteDag, onderrechtVervalt, instemmingEigenaarHelpt, Recht.geldtAlsErfeigenaar, art3_8_beperkt]

end Wetgeving.BurgerlijkWetboek
