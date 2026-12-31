import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Asielvergunning

/-!
# Burgerlijk Wetboek Boek 10, titel 1: algemene bepalingen (art. 10:1 t/m 10:17)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Deze titel levert de begrippen die de rest van Boek 10 nodig heeft: de openbare orde (10:6), de voorrangsregels (10:1, 10:7 en 10:8), de rechtskeuze
(10:10) en de nationaliteit (10:11, 10:15 en 10:16). Het recht van een staat is hier de naam van die staat (`Staat`); art. 10:5 zegt dat het
internationaal privaatrecht van die staat daarbij buiten beschouwing blijft.

Waar de wet een oordeel vraagt ("kennelijk", "zeer geringe mate", "onaanvaardbare schending", "voldoende duidelijk"), is dat invoer (ADR 0003).
Een besluit van een ander recht dat niet in Lean staat, is ook invoer en heet dan zo.

Verdragen en verordeningen: art. 10:11 lid 2 verwijst naar art. 13 van Rome I. Die verordening staat in Lean als map zonder regels (`Europa/VerordeningRomeI`); de koppel is daarom `vereist`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een staat, bij naam. Het recht van een staat is het recht dat daar geldt, zonder zijn internationaal privaatrecht (art. 10:5). -/
abbrev Staat := String

/-- Nederland. Het Nederlands recht is het recht van deze staat. -/
def nederland : Staat := "Nederland"

/-- Een rechtsstelsel binnen een staat, bij een staat met meer stelsels voor verschillende categorieën personen of gebieden (art. 10:15). -/
abbrev Stelsel := String

/-! ## Voorrang, ambtshalve toepassing en het procesrecht (art. 10:1 t/m 10:4) -/

/-- Art. 10:1: de regels van dit Boek en van andere wetten van internationaal privaatrecht laten de werking van voor Nederland bindende internationale
en communautaire regelingen onverlet. `bindend`: wat zo'n regeling over dit punt bepaalt (het toepasselijke recht, een vormvereiste, een erkenning), `none`
als geen bindende regeling het regelt. -/
@[artikel "10:1"]
def art10_1_voorrang {α : Type} (bindend : Option α) (regelVanDitBoek : α) : α := bindend.getD regelVanDitBoek

/-- **Een bindende regeling die het punt regelt, gaat voor de regel van dit Boek. Zonder zo'n regeling geldt die regel.** -/
theorem art10_1_voorrang_stelling {α : Type} (b r : α) :
    art10_1_voorrang (some b) r = b ∧ art10_1_voorrang none r = r := by
  simp [art10_1_voorrang]

/-- Art. 10:2: de regels van internationaal privaatrecht en het door hen aangewezen recht worden ambtshalve toegepast. `_verzoek`: wat een partij
vraagt; dat verandert de aanwijzing niet. Een geldige rechtskeuze is geen verzoek: die werkt via de regel die haar toelaat (art. 10:10). -/
@[artikel "10:2"]
def art10_2_ambtshalve (ipr : Staat) (_verzoek : Option Staat) : Staat := ipr

/-- **Wat partijen de rechter vragen, verandert niet welk recht geldt.** -/
theorem art10_2_verzoekVerandertNiets (ipr : Staat) (v w : Option Staat) :
    art10_2_ambtshalve ipr v = art10_2_ambtshalve ipr w := rfl

/-- Art. 10:3: op de wijze van procederen ten overstaan van de Nederlandse rechter is het Nederlandse recht van toepassing. `_materieel`: het recht
dat op de zaak zelf geldt; het doet er voor het procesrecht niet toe. Voor een andere rechter zegt deze regel niets (`none`). -/
@[artikel "10:3"]
def art10_3_procesrecht (_materieel : Staat) (rechter : Staat) : Option Staat :=
  if rechter = nederland then some nederland else none

/-- **Voor de Nederlandse rechter is het procesrecht altijd Nederlands, wat het materiële recht ook is.** -/
theorem art10_3_ongeacht (m m' : Staat) :
    art10_3_procesrecht m nederland = art10_3_procesrecht m' nederland ∧
      art10_3_procesrecht m nederland = some nederland := by
  simp [art10_3_procesrecht]

/-- Art. 10:4: indien de vraag welke rechtsgevolgen aan een feit toekomen bij wijze van voorvraag in verband met een andere, aan vreemd recht onderworpen
vraag moet worden beantwoord, wordt de voorvraag beschouwd als een zelfstandige vraag. `hoofdvraag`: het recht van de andere vraag. Is dat Nederlands, dan is
die vraag niet aan vreemd recht onderworpen, en zegt het artikel niets over een eigen aanknoping van de voorvraag (`none`). Anders krijgt de voorvraag het
recht dat haar eigen collisieregel (`eigen`) aanwijst; welke regel dat is, staat niet in dit artikel. -/
@[artikel "10:4"]
def art10_4_voorvraag (hoofdvraag : Staat) (eigen : Staat) : Option Staat :=
  if hoofdvraag = nederland then none else some eigen

/-- **Is de andere vraag aan vreemd recht onderworpen, dan krijgt de voorvraag haar eigen aanknoping, los van die vraag.** -/
theorem art10_4_zelfstandig (h e : Staat) (hv : h ≠ nederland) : art10_4_voorvraag h e = some e := by
  simp [art10_4_voorvraag, hv]

/-- **Is de andere vraag Nederlands, dan zegt art. 10:4 geen eigen aanknoping voor de voorvraag.** -/
theorem art10_4_nederlands (e : Staat) : art10_4_voorvraag nederland e = none := by
  simp [art10_4_voorvraag]

/-! ## Renvoi en de openbare orde (art. 10:5 en 10:6) -/

/-- Art. 10:5: onder de toepassing van het recht van een staat wordt verstaan de toepassing van de rechtsregels die in die staat gelden, met uitzondering
van het internationaal privaatrecht. `_terug`: het recht waarnaar het IPR van die staat terugverwijst, `none` als het niet terugverwijst. Die terugverwijzing
wordt niet gevolgd. -/
@[artikel "10:5"]
def art10_5_toepassing (aangewezen : Staat) (_terug : Option Staat) : Staat := aangewezen

/-- **Een terugverwijzing wordt niet gevolgd, ook niet een terugverwijzing naar Nederland.** Het recht van de aangewezen staat blijft gelden. -/
theorem art10_5_geenRenvoi (s : Staat) (t : Option Staat) : art10_5_toepassing s t = s := rfl

/-- Art. 10:6: vreemd recht wordt niet toegepast, voor zover de toepassing ervan kennelijk onverenigbaar is met de openbare orde. `kennelijkOnverenigbaar`
is het oordeel van de rechter (invoer), per bepaling: "voor zover" laat de rest van het vreemde recht staan. Nederlands recht valt hier niet onder. Wat in de
plaats komt, zegt de wet niet: dat is `none`. -/
@[artikel "10:6"]
def art10_6_openbareOrde (recht : Staat) (kennelijkOnverenigbaar : Bool) : Option Staat :=
  if recht != nederland && kennelijkOnverenigbaar then none else some recht

/-- **Alleen vreemd recht valt weg, en alleen bij het oordeel "kennelijk onverenigbaar". Nederlands recht blijft altijd gelden.** -/
theorem art10_6_alleenKennelijk (r : Staat) (k : Bool) :
    art10_6_openbareOrde r k = none ↔ r ≠ nederland ∧ k = true := by
  cases k <;> simp [art10_6_openbareOrde]

/-! ## Bijzonder dwingend recht (art. 10:7) -/

/-- Art. 10:7 lid 1: een bepaling van bijzonder dwingend recht is een bepaling aan de inachtneming waarvan een staat zo veel belang hecht voor de
handhaving van zijn openbare belangen ("zoals" zijn politieke, sociale of economische organisatie), dat zij moet worden toegepast op elk geval dat onder haar
werkingssfeer valt, ongeacht welk recht overigens van toepassing is. -/
@[artikel "10:7" 1]
structure BijzonderDwingend where
  /-- De staat waarvan de bepaling is. -/
  staat : Staat
  /-- Invoer (ADR 0003): de staat hecht zo veel belang aan de bepaling voor de handhaving van zijn openbare belangen. -/
  zoVeelBelang : Bool
  /-- Het geval valt onder de werkingssfeer van de bepaling. -/
  inWerkingssfeer : Bool
  deriving DecidableEq, Repr

/-- Art. 10:7 lid 1: de bepaling moet op dit geval worden toegepast. -/
@[artikel "10:7" 1]
def BijzonderDwingend.geldt (b : BijzonderDwingend) : Bool := b.zoVeelBelang && b.inWerkingssfeer

/-- Art. 10:7 lid 2: is Nederlands bijzonder dwingend recht toepasselijk, dan blijft het recht waarnaar de verwijzingsregel verwijst achterwege, "voor
zover". `regeltDitPunt`: de Nederlandse bepaling regelt het punt waar het om gaat; voor de andere punten blijft het verwezen recht gelden. -/
@[artikel "10:7" 2]
def art10_7_lid2_verwezenAchterwege (b : BijzonderDwingend) (regeltDitPunt : Bool) : Bool :=
  b.staat == nederland && b.geldt && regeltDitPunt

/-- Art. 10:7 lid 3, tweede zin: waarmee de rechter rekening houdt als hij beslist of een vreemde bepaling gevolg krijgt, en wat hij beslist. -/
@[artikel "10:7" 3]
structure Afweging where
  /-- Hij hield rekening met de aard en strekking van de bepaling. -/
  aardEnStrekking : Bool
  /-- Hij hield rekening met de gevolgen van toepassen en van niet toepassen. -/
  gevolgenVanBeide : Bool
  /-- Zijn beslissing: de bepaling krijgt gevolg. "Kan": hij is er niet toe verplicht. -/
  gevolgToekennen : Bool
  deriving DecidableEq, Repr

/-- Art. 10:7 lid 3: bij de toepassing van het verwezen recht kan gevolg worden toegekend aan bijzonder dwingend recht van een vreemde staat waarmee het
geval nauw is verbonden (`nauwVerbonden`, invoer), na de afweging van de tweede zin. -/
@[artikel "10:7" 3]
def art10_7_lid3_vreemdGevolg (b : BijzonderDwingend) (nauwVerbonden : Bool) (a : Afweging) : Bool :=
  b.staat != nederland && b.geldt && nauwVerbonden && a.aardEnStrekking && a.gevolgenVanBeide && a.gevolgToekennen

/-- **Alleen Nederlands bijzonder dwingend recht sluit het verwezen recht volgens lid 2 uit, en alleen op de punten die het regelt.** Een vreemde bepaling kan
hooguit via lid 3 gevolg krijgen. -/
theorem art10_7_nlVerdringt (b : BijzonderDwingend) (punt : Bool) :
    art10_7_lid2_verwezenAchterwege b punt = true ↔ (b.staat = nederland ∧ b.geldt = true) ∧ punt = true := by
  simp [art10_7_lid2_verwezenAchterwege]

/-- **Een vreemde bepaling krijgt alleen gevolg bij een nauwe band en na een afweging van aard, strekking en beide soorten gevolgen.** -/
theorem art10_7_lid3_nauwEnOordeel : let b : BijzonderDwingend := ⟨"België", true, true⟩
    art10_7_lid3_vreemdGevolg b true ⟨true, true, true⟩ = true ∧ art10_7_lid3_vreemdGevolg b false ⟨true, true, true⟩ = false ∧
    art10_7_lid3_vreemdGevolg b true ⟨false, true, true⟩ = false ∧ art10_7_lid3_vreemdGevolg b true ⟨true, false, true⟩ = false ∧
    art10_7_lid3_vreemdGevolg b true ⟨true, true, false⟩ = false ∧
    art10_7_lid3_vreemdGevolg { b with inWerkingssfeer := false } true ⟨true, true, true⟩ = false := by decide

/-- **Een bepaling geldt alleen als zij zo veel belang heeft en het geval in haar werkingssfeer valt: beide.** -/
theorem art10_7_lid1_beideNodig (b : BijzonderDwingend) :
    b.geldt = true ↔ b.zoVeelBelang = true ∧ b.inWerkingssfeer = true := by
  simp [BijzonderDwingend.geldt]

/-- **Een Nederlandse bepaling krijgt via lid 3 geen gevolg; dat is lid 2.** -/
theorem art10_7_lid3_nietNederlands (b : BijzonderDwingend) (n : Bool) (a : Afweging) (h : b.staat = nederland) :
    art10_7_lid3_vreemdGevolg b n a = false := by
  simp [art10_7_lid3_vreemdGevolg, h]

/-! ## Rechtskeuze (art. 10:10) -/

/-- Een rechtskeuze van partijen. Of zij is toegelaten, zegt de regel die de keuze toelaat, bijvoorbeeld art. 3 van Rome I voor overeenkomsten. -/
structure Rechtskeuze where
  /-- Invoer: de regel die de keuze toelaat, laat haar toe. -/
  toegelaten : Bool
  /-- De partijen hebben het uitdrukkelijk gekozen. -/
  uitdrukkelijk : Bool
  /-- De keuze blijkt anderszins voldoende duidelijk. Dat "voldoende" is een oordeel (invoer). -/
  anderszinsDuidelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 10:10: voor zover een rechtskeuze is toegelaten, dient zij uitdrukkelijk te zijn gedaan of anderszins voldoende duidelijk te blijken. -/
@[artikel "10:10"]
def Rechtskeuze.vormGoed (k : Rechtskeuze) : Bool := k.uitdrukkelijk || k.anderszinsDuidelijk

/-- Een geldige rechtskeuze: toegelaten, en in goede vorm volgens art. 10:10. -/
def Rechtskeuze.geldig (k : Rechtskeuze) : Bool := k.toegelaten && k.vormGoed

/-- **Een toegelaten keuze die niet uitdrukkelijk is en ook niet duidelijk blijkt, is niet geldig.** -/
theorem art10_10_vormEis (k : Rechtskeuze) (h1 : k.uitdrukkelijk = false) (h2 : k.anderszinsDuidelijk = false) :
    k.geldig = false := by
  simp [Rechtskeuze.geldig, Rechtskeuze.vormGoed, h1, h2]

/-- **Een keuze die niet is toegelaten, is nooit geldig, hoe uitdrukkelijk ook.** -/
theorem art10_10_toelating (k : Rechtskeuze) (h : k.toegelaten = false) : k.geldig = false := by
  simp [Rechtskeuze.geldig, h]

/-- **Uitdrukkelijk is genoeg: een keuze die alleen uitdrukkelijk is, is in goede vorm.** -/
theorem art10_10_uitdrukkelijkVolstaat (k : Rechtskeuze) (h : k.uitdrukkelijk = true) : k.vormGoed = true := by
  simp [Rechtskeuze.vormGoed, h]

/-- **Anderszins voldoende duidelijk is ook genoeg, zonder uitdrukkelijke keuze.** -/
theorem art10_10_duidelijkVolstaat (k : Rechtskeuze) (h : k.anderszinsDuidelijk = true) : k.vormGoed = true := by
  simp [Rechtskeuze.vormGoed, h]

/-! ## Ontsnappingsclausule (art. 10:8) -/

/-- Art. 10:8 lid 1, eerste zin: het recht dat is aangewezen door een wettelijke regel "die berust op een veronderstelde nauwe band met dat recht"
(`berustOpBand`), blijft bij uitzondering buiten toepassing als, gelet op alle omstandigheden, kennelijk die band slechts in zeer geringe mate bestaat en met
een ander recht een veel nauwere band bestaat. Die twee oordelen zijn invoer. -/
@[artikel "10:8" 1]
def art10_8_lid1_ontsnapt (berustOpBand zeerGeringeBand veelNauwereAnder : Bool) : Bool :=
  berustOpBand && zeerGeringeBand && veelNauwereAnder

/-- Art. 10:8 lid 2: lid 1 is niet van toepassing in geval van een geldige rechtskeuze van partijen. -/
@[artikel "10:8" 2]
def art10_8_lid2_ontsnapt (k : Rechtskeuze) (ontsnapt : Bool) : Bool :=
  ontsnapt && !k.geldig

/-- Art. 10:8 lid 1, tweede zin, en lid 2: het recht dat dan geldt: "dat andere recht" als het aangewezen recht buiten toepassing blijft, anders het
aangewezen recht. -/
@[artikel "10:8" 1, artikel "10:8" 2]
def art10_8_uitkomst (aangewezen ander : Staat) (k : Rechtskeuze) (berustOpBand zeerGeringeBand veelNauwereAnder : Bool) : Staat :=
  if art10_8_lid2_ontsnapt k (art10_8_lid1_ontsnapt berustOpBand zeerGeringeBand veelNauwereAnder) then ander else aangewezen

/-- **Een geldige rechtskeuze houdt stand, ook als de band met het gekozen recht zeer gering is.** -/
theorem art10_8_geldigeKeuzeBlijft (aangewezen ander : Staat) (k : Rechtskeuze) (b z v : Bool) (hk : k.geldig = true) :
    art10_8_uitkomst aangewezen ander k b z v = aangewezen := by
  simp [art10_8_uitkomst, art10_8_lid2_ontsnapt, hk]

/-- **Zonder geldige rechtskeuze geldt het andere recht, als de regel op een nauwe band berust en beide oordelen er liggen.** -/
theorem art10_8_zonderKeuzeOntsnapt (aangewezen ander : Staat) (k : Rechtskeuze) (hk : k.geldig = false) :
    art10_8_uitkomst aangewezen ander k true true true = ander := by
  simp [art10_8_uitkomst, art10_8_lid2_ontsnapt, art10_8_lid1_ontsnapt, hk]

/-- **Alle drie de voorwaarden zijn nodig: ook een regel die niet op een nauwe band berust, houdt stand.** -/
theorem art10_8_lid1_alleNodig (b z v : Bool) : art10_8_lid1_ontsnapt b z v = true ↔ (b = true ∧ z = true) ∧ v = true := by
  simp [art10_8_lid1_ontsnapt]

/-! ## Gerechtvaardigd vertrouwen (art. 10:9) -/

/-- Art. 10:9: heeft een feit rechtsgevolgen naar het recht dat toepasselijk is volgens het internationaal privaatrecht van een betrokken vreemde staat, dan
kunnen in Nederland dezelfde gevolgen worden toegekend, ook in afwijking van het recht dat het Nederlandse internationaal privaatrecht aanwijst, voor zover
niet-toekenning een onaanvaardbare schending zou zijn van het bij partijen levende gerechtvaardigde vertrouwen of van de rechtszekerheid.
`betrokken`: die vreemde staat is bij het geval betrokken. `gevolgViaVreemdIPR`: het recht dat het IPR van die staat aanwijst, geeft het gevolg. De twee
schendingen zijn oordelen (invoer). Uitkomst: de rechter kan het gevolg toekennen. -/
@[artikel "10:9"]
def art10_9_kanToekennen (betrokken gevolgViaVreemdIPR schendtVertrouwen schendtRechtszekerheid : Bool) : Bool :=
  betrokken && gevolgViaVreemdIPR && (schendtVertrouwen || schendtRechtszekerheid)

/-- **Eén van beide schendingen is genoeg, maar zonder schending, zonder gevolg volgens het vreemde IPR of zonder betrokken staat helpt dit artikel niet.** Het
gevolg kan dan nog wel uit het gewone Nederlandse IPR volgen. -/
theorem art10_9_grenzen : art10_9_kanToekennen true true true false = true ∧ art10_9_kanToekennen true true false true = true ∧
    art10_9_kanToekennen true true false false = false ∧ art10_9_kanToekennen true false true true = false ∧
    art10_9_kanToekennen false true true true = false := by decide

/-! ## Nationaliteit, nationaal recht en staatlozen (art. 10:11, 10:15 en 10:16) -/

/-- De nationaliteiten van een persoon, en waar hij gewoon verblijft. `nauwstVerbonden`: invoer, van zijn nationaliteiten de staat waarmee hij alle
omstandigheden in aanmerking genomen het nauwst is verbonden. Die is alleen nodig bij meer dan één nationaliteit; `none` betekent dat het niet is gevonden. Een staat waarvan hij de
nationaliteit niet heeft, telt niet. -/
structure Nationaliteiten where
  staten : List Staat
  verblijfplaats : Option Staat := none
  nauwstVerbonden : Option Staat := none
  deriving DecidableEq, Repr

/-- De staat van zijn nationaliteit waarmee hij het nauwst is verbonden (art. 10:11 lid 1, derde zin): alleen een van zijn eigen staten. -/
@[artikel "10:11" 1]
def Nationaliteiten.nauwsteEigen (p : Nationaliteiten) : Option Staat := p.nauwstVerbonden.filter (p.staten.contains ·)

/-- Art. 10:11 lid 1: of een natuurlijke persoon minderjarig is en in hoeverre hij bekwaam is, wordt bepaald door zijn nationale recht. Heeft hij meer
nationaliteiten en verblijft hij gewoon in één van die staten, dan geldt het recht van die staat. Verblijft hij in geen van die staten, dan het recht van
de staat van zijn nationaliteit waarmee hij het nauwst is verbonden. -/
@[artikel "10:11" 1]
def Nationaliteiten.nationaalRecht (p : Nationaliteiten) : Option Staat :=
  match p.staten with
  | [] => none
  | [s] => some s
  | _ :: _ :: _ =>
    match p.verblijfplaats with
    | some v => if v ∈ p.staten then some v else p.nauwsteEigen
    | none => p.nauwsteEigen

/-- **Met een gewone verblijfplaats in één van zijn staten, telt de nauwste band niet.** Het nationale recht is dan het recht van die verblijfsstaat, wat de
invoer over de nauwste band ook zegt. -/
theorem art10_11_lid1_verblijfWint (p : Nationaliteiten) (v : Staat) (x : Option Staat)
    (hv : p.verblijfplaats = some v) (hin : v ∈ p.staten) :
    ({ p with nauwstVerbonden := x }).nationaalRecht = some v := by
  rcases p with ⟨staten, verblijf, nauwst⟩
  subst hv
  rcases staten with _ | ⟨s, _ | ⟨t, rest⟩⟩
  · simp at hin
  · simp at hin
    subst hin
    simp [Nationaliteiten.nationaalRecht]
  · simp [Nationaliteiten.nationaalRecht, hin]

/-- **Zonder verblijf in een eigen staat telt de nauwste band, maar alleen met een staat waarvan hij de nationaliteit heeft.** -/
theorem art10_11_lid1_nauwsteEigen :
    Nationaliteiten.nationaalRecht { staten := ["A", "B"], verblijfplaats := some "C", nauwstVerbonden := some "B" } = some "B" ∧
    Nationaliteiten.nationaalRecht { staten := ["A", "B"], verblijfplaats := some "C", nauwstVerbonden := some "C" } = none ∧
    Nationaliteiten.nationaalRecht { staten := ["A", "B"], nauwstVerbonden := some "A" } = some "A" ∧
    Nationaliteiten.nationaalRecht { staten := ["A"], verblijfplaats := some "C", nauwstVerbonden := some "C" } = some "A" := by decide

/-- Art. 10:11 lid 2: voor een meerzijdige rechtshandeling buiten Rome I is art. 13 van die verordening van overeenkomstige toepassing op het beroep van een
natuurlijke persoon "die partij is bij die rechtshandeling" op zijn handelingsonbekwaamheid of handelingsonbevoegdheid. `meerzijdig`, `binnenRomeI`,
`natuurlijkPersoon` en `partij`: invoer, de feiten die de
reikwijdte van lid 2 bepalen. `toegelaten`: invoer, `true` als het beroep volgens art. 13 Rome I is toegelaten. De voorwaarden staan in art. 13 van die
verordening zelf, niet hier; deze regel rekent er niet mee (zie het `vereist` hieronder). Buiten de reikwijdte zegt lid 2 niets (`none`). -/
@[artikel "10:11" 2]
def art10_11_lid2_beroep (meerzijdig binnenRomeI natuurlijkPersoon partij toegelaten : Bool) : Option Bool :=
  if meerzijdig && !binnenRomeI && natuurlijkPersoon && partij then some toegelaten else none

vereist VerordeningRomeI art "13" voor art10_11_lid2_beroep omdat "art. 10:11 lid 2 verwijst naar art. 13 van Rome I voor het beroep op handelingsonbekwaamheid buiten die verordening"

/-- **Lid 2 geldt alleen voor een meerzijdige handeling buiten Rome I, en voor een natuurlijke persoon die er partij bij is. Dan beslist art. 13 Rome I, zowel
voor als tegen hem.** -/
theorem art10_11_lid2_reikwijdte (t : Bool) : art10_11_lid2_beroep true false true true t = some t ∧ art10_11_lid2_beroep false false true true t = none ∧
    art10_11_lid2_beroep true true true true t = none ∧ art10_11_lid2_beroep true false false true t = none ∧
    art10_11_lid2_beroep true false true false t = none := by cases t <;> decide

/-- Hoe iemand aan het recht van de staat is gekomen (art. 10:15). -/
inductive Persoonsaanknoping where
  /-- Zijn nationale recht is van toepassing (lid 1). -/
  | nationaliteit
  /-- Het recht van zijn gewone verblijfplaats is van toepassing (lid 2). -/
  | gewoneVerblijfplaats
  deriving DecidableEq, Repr

/-- Waarvoor de rechtsstelsels van een staat met meer stelsels verschillen (art. 10:15). -/
inductive Stelselverschil where
  /-- Voor "verschillende categorieën personen". -/
  | personen
  /-- "in verschillende gebiedsdelen". -/
  | gebiedsdelen
  deriving DecidableEq, Repr

/-- Art. 10:15 lid 1 en 2: bij het nationale recht gaat het om beide verschillen, bij het recht van de gewone verblijfplaats noemt lid 2 alleen verschillende
categorieën personen. -/
@[artikel "10:15" 1, artikel "10:15" 2]
def art10_15_geldt : Persoonsaanknoping → Stelselverschil → Bool
  | .nationaliteit, _ => true
  | .gewoneVerblijfplaats, v => v == .personen

/-- Art. 10:15: heeft de staat twee of meer rechtsstelsels, dan bepalen de regels van díe staat welk stelsel geldt. `verschillen`: waarin zij verschillen, een van beide of
allebei; leeg: er is maar één stelsel. `regels`: het stelsel dat de regels van die staat aanwijzen. Ontbreken zij of leiden zij niet tot een stelsel, dan geldt het stelsel waarmee
de persoon het nauwst is verbonden (lid 3, `nauwst`). `none`: het artikel zegt niets. -/
@[artikel "10:15" 1, artikel "10:15" 2, artikel "10:15" 3]
def art10_15_stelsel (aanknoping : Persoonsaanknoping) (verschillen : List Stelselverschil) (regels : Option Stelsel) (nauwst : Stelsel) : Option Stelsel :=
  if verschillen.any (art10_15_geldt aanknoping) then some (regels.getD nauwst) else none

/-- **De regels van de staat zelf gaan voor op de nauwste band; die telt pas als zij geen stelsel aanwijzen.** -/
theorem art10_15_regelsGaanVoor (r n : Stelsel) (v : Stelselverschil) : art10_15_stelsel .nationaliteit [v] (some r) n = some r ∧
    art10_15_stelsel .nationaliteit [v] none n = some n := by
  simp [art10_15_stelsel, art10_15_geldt]

/-- **Bij de gewone verblijfplaats geldt het artikel niet voor stelsels per gebied: de verblijfplaats wijst het gebied zelf al aan.** Bij één stelsel speelt het
nooit een rol. -/
theorem art10_15_lid2_alleenPersonen (a : Persoonsaanknoping) (r : Option Stelsel) (n : Stelsel) :
    art10_15_stelsel .gewoneVerblijfplaats [.gebiedsdelen] r n = none ∧
    art10_15_stelsel .gewoneVerblijfplaats [.personen] r n = some (r.getD n) ∧
    art10_15_stelsel .gewoneVerblijfplaats [.gebiedsdelen, .personen] r n = some (r.getD n) ∧ art10_15_stelsel a [] r n = none := by
  simp [art10_15_stelsel, art10_15_geldt]

/-- Art. 10:16 lid 1: iemand is staatloos, of zijn nationaliteit kan niet worden vastgesteld (`nietVastgesteld`, invoer). -/
@[artikel "10:16" 1]
def art10_16_geldt (p : Nationaliteiten) (nietVastgesteld : Bool) : Bool := p.staten.isEmpty || nietVastgesteld

/-- Art. 10:16 lid 1: is iemand staatloos, of kan zijn nationaliteit niet worden vastgesteld (`nietVastgesteld`, invoer), dan geldt als zijn nationale recht
het recht van de staat waar hij zijn gewone verblijfplaats heeft. -/
@[artikel "10:16" 1]
def art10_16_nationaalRecht (p : Nationaliteiten) (nietVastgesteld : Bool) : Option Staat :=
  if art10_16_geldt p nietVastgesteld then p.verblijfplaats else p.nationaalRecht

/-- **Een staatloze wordt aangeknoopt aan de verblijfplaats.** -/
theorem art10_16_staatloosVerblijf (p : Nationaliteiten) (n : Bool) (h : p.staten = []) :
    art10_16_nationaalRecht p n = p.verblijfplaats := by
  simp [art10_16_nationaalRecht, art10_16_geldt, h]

/-- **Ook als zijn nationaliteit niet kan worden vastgesteld, telt de gewone verblijfplaats, wat er ook over zijn nationaliteiten wordt beweerd.** -/
theorem art10_16_nietVastgesteld (p : Nationaliteiten) : art10_16_nationaalRecht p true = p.verblijfplaats := by
  simp [art10_16_nationaalRecht, art10_16_geldt]

/-- **Heeft iemand een vastgestelde nationaliteit, dan geldt art. 10:11 en niet art. 10:16.** -/
theorem art10_16_nationaliteitBlijftGelden (p : Nationaliteiten) (h : p.staten ≠ []) :
    art10_16_nationaalRecht p false = p.nationaalRecht := by
  simp [art10_16_nationaalRecht, art10_16_geldt, h]

/-! ## Eerder verkregen rechten (art. 10:16 lid 2 en 10:17 lid 2) -/

/-- Een recht waarop iemand zich beroept. -/
structure PersoonlijkRecht where
  /-- Hij heeft het "vroeger" verkregen: voordat de aanknoping van lid 1 voor hem gold. -/
  vroegerVerkregen : Bool
  /-- Het vloeit voort uit de persoonlijke staat, bijvoorbeeld uit het huwelijk. -/
  uitPersoonlijkeStaat : Bool
  deriving DecidableEq, Repr

/-- Art. 10:16 lid 2 en art. 10:17 lid 2: de rechten die "deze persoon" of "deze vreemdeling" vroeger heeft verkregen én die uit de persoonlijke staat
voortvloeien, worden geëerbiedigd. `valtOnderLid1`: hij is de persoon van lid 1 (`art10_16_geldt` of `art10_17_groep`). Over andere rechten zegt dit lid niets. -/
@[artikel "10:16" 2, artikel "10:17" 2]
def PersoonlijkRecht.eerbiedigd (valtOnderLid1 : Bool) (r : PersoonlijkRecht) : Bool :=
  valtOnderLid1 && r.vroegerVerkregen && r.uitPersoonlijkeStaat

/-- **Alleen een vroeger verkregen recht uit de persoonlijke staat wordt geëerbiedigd, en alleen voor wie onder lid 1 valt.** -/
theorem persoonlijkRecht_grenzen : PersoonlijkRecht.eerbiedigd true ⟨true, true⟩ = true ∧ PersoonlijkRecht.eerbiedigd true ⟨false, true⟩ = false ∧
    PersoonlijkRecht.eerbiedigd true ⟨true, false⟩ = false ∧ PersoonlijkRecht.eerbiedigd false ⟨true, true⟩ = false := by decide

/-! ## Vorm van een rechtshandeling (art. 10:12) -/

/-- Iemand die een rechtshandeling verricht, zelf of door een vertegenwoordiger. Alles op het tijdstip van de handeling. -/
structure Vormpartij where
  /-- De staat waar hij zich bevindt. -/
  bevindtZich : Staat
  /-- De staat van zijn gewone verblijfplaats. -/
  gewoon : Staat
  /-- Zijn vertegenwoordiger: waar die zich bevindt, en waar die zijn gewone verblijfplaats heeft. -/
  vertegenwoordiger : Option (Staat × Staat) := none
  deriving DecidableEq, Repr

/-- Art. 10:12 lid 3: handelt een vertegenwoordiger, dan telt voor lid 1 en 2 niet de staat van de vertegenwoordigde, maar "de staat waar de
vertegenwoordiger zich ten tijde van het verrichten van de rechtshandeling bevindt, of waar deze op dat tijdstip zijn gewone verblijfplaats heeft". Uitkomst: de
staten die voor hem tellen; `verblijf`: ook de gewone verblijfplaats van wie zelf handelt telt mee (lid 2). -/
@[artikel "10:12" 2, artikel "10:12" 3]
def Vormpartij.staten (h : Vormpartij) (verblijf : Bool) : List Staat :=
  match h.vertegenwoordiger with
  | some (ter, gewoon) => [ter, gewoon]
  | none => if verblijf then [h.bevindtZich, h.gewoon] else [h.bevindtZich]

/-- Waar degene die feitelijk handelt zich bevindt: de vertegenwoordiger (lid 3), of anders hijzelf. -/
@[artikel "10:12" 3]
def Vormpartij.plaats (h : Vormpartij) : Staat := (h.vertegenwoordiger.map (·.1)).getD h.bevindtZich

/-- De feiten waarmee de vorm van een rechtshandeling wordt getoetst. `voldoetAan r`: de handeling voldoet aan de vormvereisten van het recht van staat `r`.
Dat is invoer: het recht van die staat staat niet in Lean. -/
structure Vormfeiten where
  voldoetAan : Staat → Bool
  /-- Het recht dat op de rechtshandeling zelf van toepassing is. -/
  rechtshandeling : Staat
  /-- De staat waar de handeling is verricht. -/
  verricht : Staat
  /-- Wie haar verrichten: één persoon bij een eenzijdige handeling, anders de partijen. -/
  handelenden : List Vormpartij

/-- Art. 10:12 lid 1, met lid 3: een rechtshandeling is in vorm geldig als zij voldoet aan het recht dat op de handeling zelf van toepassing is, of aan het
recht van de staat waar zij is verricht. Handelt een vertegenwoordiger, dan zijn dat de staten van lid 3. -/
@[artikel "10:12" 1, artikel "10:12" 3]
def art10_12_lid1 (f : Vormfeiten) : Bool :=
  let vertegenwoordigers := f.handelenden.filter (·.vertegenwoordiger.isSome)
  f.voldoetAan f.rechtshandeling ||
    (if vertegenwoordigers.isEmpty then f.voldoetAan f.verricht else vertegenwoordigers.any fun h => (h.staten false).any f.voldoetAan)

/-- Of de handeling is verricht tussen personen die zich in verschillende staten bevinden. Bij een vertegenwoordiger telt waar die is. -/
@[artikel "10:12" 2, artikel "10:12" 3]
def Vormfeiten.verschillendeStaten (f : Vormfeiten) : Bool :=
  f.handelenden.any fun a => f.handelenden.any fun b => a.plaats != b.plaats

/-- Art. 10:12 lid 2, met lid 3: een rechtshandeling tussen personen in verschillende staten is in vorm geldig als zij voldoet aan het recht dat op de handeling
zelf van toepassing is, of aan het recht van een van die staten, of aan dat van de staat waar een van hen zijn gewone verblijfplaats heeft. Zijn zij in dezelfde
staat, dan geeft lid 2 niets (`false`) en geldt alleen lid 1. -/
@[artikel "10:12" 2, artikel "10:12" 3]
def art10_12_lid2 (f : Vormfeiten) : Bool :=
  f.verschillendeStaten && (f.voldoetAan f.rechtshandeling || f.handelenden.any fun h => (h.staten true).any f.voldoetAan)

/-- Art. 10:12: in vorm geldig volgens lid 1 of lid 2. Lid 2 komt naast lid 1; het zegt niet dat lid 1 dan niet geldt. -/
@[artikel "10:12" 1, artikel "10:12" 2]
def art10_12_vormGeldig (f : Vormfeiten) : Bool := art10_12_lid1 f || art10_12_lid2 f

/-- **Zijn de partijen in verschillende staten, dan is ook hun verblijfsstaat of de staat van de ander genoeg; zijn zij in dezelfde staat, dan niet.** De handeling
is hier in A verricht, en A en het recht van de handeling zelf worden niet gehaald. -/
theorem art10_12_lid2_verruimt :
    let vorm := fun (r : Staat) (hs : List Vormpartij) =>
      art10_12_vormGeldig { voldoetAan := (· == r), rechtshandeling := "Z", verricht := "A", handelenden := hs }
    vorm "B" [⟨"A", "C", none⟩, ⟨"B", "D", none⟩] = true ∧ vorm "D" [⟨"A", "C", none⟩, ⟨"B", "D", none⟩] = true ∧
    vorm "D" [⟨"A", "C", none⟩, ⟨"A", "D", none⟩] = false ∧ vorm "E" [⟨"A", "C", none⟩, ⟨"B", "D", none⟩] = false ∧
    vorm "A" [⟨"A", "C", none⟩, ⟨"A", "D", none⟩] = true ∧ vorm "Z" [⟨"A", "C", none⟩] = true ∧ vorm "C" [⟨"A", "C", none⟩] = false := by decide

/-- **Bij een vertegenwoordiger tellen zijn verblijfplaats en de plaats waar hij is, niet die van de vertegenwoordigde.** Dat geldt voor lid 1 en voor lid 2: is
de vertegenwoordiger in dezelfde staat als de ander, dan is er geen handeling tussen verschillende staten. -/
theorem art10_12_lid3_vertegenwoordiger :
    let vorm := fun (r : Staat) (hs : List Vormpartij) =>
      art10_12_vormGeldig { voldoetAan := (· == r), rechtshandeling := "Z", verricht := "A", handelenden := hs }
    vorm "V" [⟨"B", "C", some ("A", "V")⟩] = true ∧ vorm "V" [⟨"B", "C", some ("A", "V")⟩, ⟨"B", "C", some ("A", "W")⟩] = true ∧
    vorm "A" [⟨"B", "C", some ("A", "V")⟩] = true ∧ vorm "B" [⟨"B", "C", some ("A", "V")⟩] = false ∧
    vorm "C" [⟨"B", "C", some ("A", "V")⟩] = false ∧ vorm "D" [⟨"B", "C", some ("A", "V")⟩, ⟨"A", "D", none⟩] = false ∧
    vorm "D" [⟨"B", "C", some ("E", "V")⟩, ⟨"A", "D", none⟩] = true ∧ vorm "V" [⟨"B", "C", some ("E", "V")⟩, ⟨"A", "D", none⟩] = true ∧
    vorm "B" [⟨"B", "C", some ("E", "V")⟩, ⟨"A", "D", none⟩] = false := by decide

/-! ## Bewijs, vermoedens en verjaring (art. 10:13 en 10:14) -/

/-- Art. 10:13: het recht dat een rechtsverhouding of rechtsfeit beheerst, is tevens van toepassing voor zover het ten aanzien van die rechtsverhouding of dat
rechtsfeit wettelijke vermoedens vestigt of regels over de verdeling van de bewijslast bevat. `beheerst`: dat recht. `vermoedOfBewijslast`: invoer, `true` als
dat recht daar zo'n vermoeden of bewijslastregel bevat (het recht staat niet in Lean). Voor het overige zegt het artikel niets (`none`). -/
@[artikel "10:13"]
def art10_13_bewijs (beheerst : Staat) (vermoedOfBewijslast : Bool) : Option Staat :=
  if vermoedOfBewijslast then some beheerst else none

/-- **Zonder vermoeden en zonder bewijslastregel geeft art. 10:13 het recht van de rechtsverhouding niet.** -/
theorem art10_13_zonderVermoeden (m : Staat) : art10_13_bewijs m false = none := by
  simp [art10_13_bewijs]

/-- **Vreemd materieel recht: voor vermoedens en bewijslast volgt het bewijs dat recht (art. 10:13), het procesrecht blijft Nederlands (art. 10:3). Die twee
kunnen dus verschillen.** -/
theorem art10_13_naastArt10_3 (m : Staat) (hm : m ≠ nederland) :
    art10_13_bewijs m true = some m ∧ art10_3_procesrecht m nederland = some nederland ∧
      art10_13_bewijs m true ≠ art10_3_procesrecht m nederland := by
  refine ⟨by simp [art10_13_bewijs], by simp [art10_3_procesrecht], ?_⟩
  simp [art10_13_bewijs, art10_3_procesrecht, hm]

/-- Art. 10:14: of een recht of rechtsvordering is verjaard of vervallen, wordt bepaald door het recht dat van toepassing is op de rechtsverhouding waaruit dat
recht of die rechtsvordering is ontstaan. -/
@[artikel "10:14"]
def art10_14_verjaring (rechtsverhouding : Staat) : Staat := rechtsverhouding

/-- **Voor de vermoedens en de bewijslast van art. 10:13 geldt dezelfde aanknoping als voor de verjaring van art. 10:14: de rechtsverhouding zelf.** -/
theorem art10_14_zelfdeAanknoping (s : Staat) : art10_13_bewijs s true = some (art10_14_verjaring s) := by
  simp [art10_13_bewijs, art10_14_verjaring]

/-! ## Vreemdelingen met een verblijfsstatus (art. 10:17) -/

/-- De vergunningen waaraan art. 10:17 lid 1 vasthaakt, in de Vreemdelingenwet 2000: de verblijfsvergunning asiel (art. 28), de asielvergunning voor onbepaalde
tijd van art. 33 (oud, vervallen; zie `Verwijzingen.lean`), en de EU-vergunning met een aantekening van art. 45c op het document. De wet noemt geen lid: ook de
aantekening dat een andere lidstaat de bescherming gaf (lid 2) of overnam (lid 3) telt. -/
@[artikel "10:17" 1]
def art10_17_beschermd (g : Wetgeving.Vreemdelingenwet2000.Vergunning) : Bool :=
  match g.soort with
  | .asiel | .asielOnbepaald | .euLangdurigIngezetene true => true
  | _ => false

/-- **Een asielvergunning van art. 28 telt mee.** -/
theorem art10_17_beschermd_asiel (g : Wetgeving.Vreemdelingenwet2000.Vergunning) (h : g.soort = .asiel) :
    art10_17_beschermd g = true := by
  simp [art10_17_beschermd, h]

/-- **Een reguliere verblijfsvergunning telt niet mee, voor bepaalde of onbepaalde tijd.** -/
theorem art10_17_beschermd_regulier (g : Wetgeving.Vreemdelingenwet2000.Vergunning)
    (h : g.soort = .regulierOnbepaald ∨ ∃ b, g.soort = .regulierBepaald b) : art10_17_beschermd g = false := by
  rcases h with h | ⟨b, h⟩ <;> simp [art10_17_beschermd, h]

/-- **De EU-vergunning telt mee met de aantekening van art. 45c op het document, en zonder die aantekening niet.** -/
theorem art10_17_beschermd_euAantekening (g : Wetgeving.Vreemdelingenwet2000.Vergunning) :
    (g.soort = .euLangdurigIngezetene true → art10_17_beschermd g = true) ∧
      (g.soort = .euLangdurigIngezetene false → art10_17_beschermd g = false) := by
  constructor
  · intro h
    simp [art10_17_beschermd, h]
  · intro h
    simp [art10_17_beschermd, h]

/-- Art. 10:17 lid 1: de groep: een vreemdeling (art. 1 Vw 2000) aan wie een vergunning van art. 28 of 33 Vw 2000 is verleend, aan wie een document met de
aantekening van art. 45c is afgegeven, of die in het buitenland een overeenkomstige verblijfsstatus heeft verkregen (`buitenland`, invoer). Lezing: de status, ook die in het buitenland, moet
gelden op `op`, de dag waarvoor de persoonlijke staat wordt beoordeeld. Andere lezing: "is verleend" telt ook na intrekking. -/
@[artikel "10:17" 1]
def art10_17_groep (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (buitenland : Bool) (op : Dag) : Bool :=
  Wetgeving.Vreemdelingenwet2000.art1_vreemdeling v.status &&
    (buitenland || v.vergunningen.any fun g => art10_17_beschermd g && g.bestaanbaar && g.geldtOp op)

/-- Art. 10:17 lid 1: de persoonlijke staat van wie tot die groep hoort, wordt beheerst door het recht van zijn woonplaats, of, als hij die niet heeft, van zijn
verblijfplaats. `woonplaats` en `verblijfplaats` zijn de staten waar hij woont en verblijft (invoer). `none`: hij hoort niet tot de groep, en zijn nationale recht
(art. 10:11 en 10:16) geldt; of er is geen van beide plaatsen bekend. -/
@[artikel "10:17" 1]
def art10_17_lid1 (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (buitenland : Bool) (op : Dag)
    (woonplaats verblijfplaats : Option Staat) : Option Staat :=
  if art10_17_groep v buitenland op then woonplaats <|> verblijfplaats else none

/-- **Voor de groep gaat de woonplaats voor de verblijfplaats, en die telt pas zonder woonplaats; buiten de groep geeft lid 1 niets.** -/
theorem art10_17_volgorde (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (b : Bool) (op : Dag) (w vp : Option Staat) (s : Staat) :
    (art10_17_groep v b op = true → art10_17_lid1 v b op (some s) vp = some s ∧ art10_17_lid1 v b op none vp = vp) ∧
    (art10_17_groep v b op = false → art10_17_lid1 v b op w vp = none) := by
  constructor <;> intro h <;> simp [art10_17_lid1, h]

/-- **Eerder verkregen rechten worden geëerbiedigd bij een staatloze (10:16) en bij een vluchteling met een asielvergunning (10:17), niet bij wie onder geen van beide
valt.** -/
theorem art10_16_17_lid2 (op : Dag) : let r : PersoonlijkRecht := ⟨true, true⟩
    PersoonlijkRecht.eerbiedigd (art10_16_geldt { staten := [] } false) r = true ∧
    PersoonlijkRecht.eerbiedigd (art10_16_geldt { staten := ["Spanje"] } false) r = false ∧
    PersoonlijkRecht.eerbiedigd (art10_16_geldt { staten := ["Spanje"] } true) r = true ∧
    PersoonlijkRecht.eerbiedigd (art10_17_groep { status := .andere } true op) r = true ∧
    PersoonlijkRecht.eerbiedigd (art10_17_groep { status := .andere } false op) r = false := by
  simp [PersoonlijkRecht.eerbiedigd, art10_16_geldt, art10_17_groep, Wetgeving.Vreemdelingenwet2000.art1_vreemdeling]

/-- **Een Nederlander valt er nooit onder, ook niet met een oude asielvergunning of een buitenlandse status.** -/
theorem art10_17_nederlander (gs : List Wetgeving.Vreemdelingenwet2000.Vergunning) (b : Bool) (op : Dag) :
    art10_17_groep { status := .nederlander, vergunningen := gs } b op = false := by
  simp [art10_17_groep, Wetgeving.Vreemdelingenwet2000.art1_vreemdeling]

/-- **De asielvergunning telt vanaf de dag dat zij geldt en niet meer na intrekking. Een vergunning van art. 33 van na 12 juni 2026 bestaat niet. Een
buitenlandse status is ook genoeg.** -/
theorem art10_17_moment : let d := Datum.nr ⟨2026, 9, 1⟩
    let groep := fun gs b op => art10_17_groep { status := .andere, vergunningen := gs } b op
    groep [Wetgeving.Vreemdelingenwet2000.asielvergunning d] false (Wetgeving.Vreemdelingenwet2000.asielvergunning d).vanaf = true ∧
    groep [Wetgeving.Vreemdelingenwet2000.asielvergunning d] false ((Wetgeving.Vreemdelingenwet2000.asielvergunning d).vanaf - 1) = false ∧
    groep [{ soort := .asiel, vanaf := d, tot := some (d + 10) }] false (d + 9) = true ∧
    groep [{ soort := .asiel, vanaf := d, tot := some (d + 10) }] false (d + 10) = false ∧
    groep [{ soort := .asielOnbepaald, vanaf := d }] false d = false ∧
    groep [{ soort := .asielOnbepaald, vanaf := Datum.nr ⟨2020, 1, 1⟩ }] false d = true ∧
    groep [{ soort := .euLangdurigIngezetene true, vanaf := d }] false d = true ∧ groep [] true d = true ∧ groep [] false d = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
