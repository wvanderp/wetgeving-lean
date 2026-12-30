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
en communautaire regelingen onverlet. `aanwijzing`: het recht dat zo'n regeling in dit geval aanwijst, `none` als geen bindende regeling het geval regelt. -/
@[artikel "10:1"]
def art10_1_voorrang (aanwijzing : Option Staat) (regelVanDitBoek : Staat) : Staat :=
  aanwijzing.getD regelVanDitBoek

/-- **Een bindende regeling die het geval regelt, gaat voor de regel van dit Boek. Zonder zo'n regeling geldt die regel.** -/
theorem art10_1_voorrang_stelling (a r : Staat) :
    art10_1_voorrang (some a) r = a ∧ art10_1_voorrang none r = r := by
  simp [art10_1_voorrang]

/-- Art. 10:2: de regels van internationaal privaatrecht en het door hen aangewezen recht worden ambtshalve toegepast. `_verzoek`: wat een partij
vraagt, verandert de aanwijzing niet; het is geen invoer van deze regel. -/
@[artikel "10:2"]
def art10_2_ambtshalve (ipr : Staat) (_verzoek : Option Staat) : Staat := ipr

/-- **Wat partijen vragen, verandert niet welk recht geldt. Alleen het internationaal privaatrecht wijst het aan.** -/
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
recht dat haar eigen collisieregel (`eigen`) aanwijst. Welk recht de voorvraag dan volgt, staat niet in het artikel. -/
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
is het oordeel van de rechter (invoer). Wat dan wel geldt, zegt de wet niet: dat is `none`. -/
@[artikel "10:6"]
def art10_6_openbareOrde (vreemd : Staat) (kennelijkOnverenigbaar : Bool) : Option Staat :=
  if kennelijkOnverenigbaar then none else some vreemd

/-- **Vreemd recht valt alleen weg bij het oordeel "kennelijk onverenigbaar". Zonder dat oordeel blijft het gelden.** -/
theorem art10_6_alleenKennelijk (v : Staat) (k : Bool) :
    art10_6_openbareOrde v k = none ↔ k = true := by
  cases k <;> simp [art10_6_openbareOrde]

/-! ## Bijzonder dwingend recht (art. 10:7) -/

/-- Art. 10:7 lid 1: een bepaling van bijzonder dwingend recht is een bepaling aan de inachtneming waarvan een staat zo veel belang hecht voor de
handhaving van zijn openbare belangen (zijn politieke, sociale of economische organisatie), dat zij moet worden toegepast op elk geval dat onder haar
werkingssfeer valt, ongeacht welk recht overigens van toepassing is. -/
@[artikel "10:7" 1]
structure BijzonderDwingend where
  /-- De staat waarvan de bepaling is. -/
  staat : Staat
  /-- Invoer (ADR 0003): de staat hecht zo veel belang aan de bepaling. -/
  zoVeelBelang : Bool
  /-- Het geval valt onder de werkingssfeer van de bepaling. -/
  inWerkingssfeer : Bool
  deriving DecidableEq, Repr

/-- Art. 10:7 lid 1: de bepaling moet op dit geval worden toegepast. -/
@[artikel "10:7" 1]
def BijzonderDwingend.geldt (b : BijzonderDwingend) : Bool := b.zoVeelBelang && b.inWerkingssfeer

/-- Art. 10:7 lid 2: is Nederlands bijzonder dwingend recht toepasselijk, dan blijft de toepassing van het recht waarnaar de verwijzingsregel verwijst
achterwege, voor zover dat bijzonder dwingend recht het regelt. `true`: het verwezen recht blijft achterwege. -/
@[artikel "10:7" 2]
def art10_7_lid2_verwezenAchterwege (b : BijzonderDwingend) : Bool :=
  b.staat == nederland && b.geldt

/-- Art. 10:7 lid 3: bij de toepassing van het recht waarnaar een verwijzingsregel verwijst, kan gevolg worden toegekend aan bepalingen van bijzonder
dwingend recht van een vreemde staat waarmee het geval nauw is verbonden. `nauwVerbonden` is invoer; `afweging` is het oordeel over aard, strekking en
gevolgen. -/
@[artikel "10:7" 3]
def art10_7_lid3_vreemdGevolg (b : BijzonderDwingend) (nauwVerbonden afweging : Bool) : Bool :=
  b.staat != nederland && b.geldt && nauwVerbonden && afweging

/-- **Alleen Nederlands bijzonder dwingend recht dat geldt, verdringt het verwezen recht. Een vreemde bepaling doet dat nooit.** -/
theorem art10_7_nlVerdringt (b : BijzonderDwingend) :
    art10_7_lid2_verwezenAchterwege b = true ↔ b.staat = nederland ∧ b.geldt = true := by
  simp [art10_7_lid2_verwezenAchterwege]

/-- **Zonder nauwe band, of zonder oordeel over aard en gevolgen, krijgt een vreemde bepaling geen gevolg.** -/
theorem art10_7_lid3_nauwEnOordeel (b : BijzonderDwingend) :
    art10_7_lid3_vreemdGevolg b false true = false ∧ art10_7_lid3_vreemdGevolg b true false = false := by
  simp [art10_7_lid3_vreemdGevolg]

/-- **Een bepaling geldt alleen als zij zo veel belang heeft en het geval in haar werkingssfeer valt: beide.** -/
theorem art10_7_lid1_beideNodig (b : BijzonderDwingend) :
    b.geldt = true ↔ b.zoVeelBelang = true ∧ b.inWerkingssfeer = true := by
  simp [BijzonderDwingend.geldt]

/-- **Een Nederlandse bepaling krijgt via lid 3 geen gevolg; dat is lid 2.** -/
theorem art10_7_lid3_nietNederlands (b : BijzonderDwingend) (h : b.staat = nederland) :
    art10_7_lid3_vreemdGevolg b true true = false := by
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

/-- Art. 10:8 lid 1: het recht dat is aangewezen door een wettelijke regel die op een veronderstelde nauwe band berust, blijft bij uitzondering buiten
toepassing, als die band kennelijk slechts in zeer geringe mate bestaat en een ander recht een veel nauwere band heeft. Beide oordelen zijn invoer. -/
@[artikel "10:8" 1]
def art10_8_lid1_ontsnapt (zeerGeringeBand veelNauwereAnder : Bool) : Bool :=
  zeerGeringeBand && veelNauwereAnder

/-- Art. 10:8 lid 2: lid 1 is niet van toepassing in geval van een geldige rechtskeuze van partijen. -/
@[artikel "10:8" 2]
def art10_8_lid2_ontsnapt (k : Rechtskeuze) (ontsnapt : Bool) : Bool :=
  ontsnapt && !k.geldig

/-- Het recht dat na art. 10:8 geldt: het andere recht als het aangewezen recht ontsnapt, anders het aangewezen recht. -/
def art10_8_uitkomst (aangewezen ander : Staat) (k : Rechtskeuze) (zeerGeringeBand veelNauwereAnder : Bool) : Staat :=
  if art10_8_lid2_ontsnapt k (art10_8_lid1_ontsnapt zeerGeringeBand veelNauwereAnder) then ander else aangewezen

/-- **Een geldige rechtskeuze ontsnapt niet, ook niet als de band van het aangewezen recht zeer gering is.** -/
theorem art10_8_geldigeKeuzeBlijft (aangewezen ander : Staat) (k : Rechtskeuze) (z v : Bool) (hk : k.geldig = true) :
    art10_8_uitkomst aangewezen ander k z v = aangewezen := by
  simp [art10_8_uitkomst, art10_8_lid2_ontsnapt, hk]

/-- **Zonder geldige rechtskeuze ontsnapt het aangewezen recht wel, als beide oordelen er liggen.** -/
theorem art10_8_zonderKeuzeOntsnapt (aangewezen ander : Staat) (k : Rechtskeuze) (hk : k.geldig = false) :
    art10_8_uitkomst aangewezen ander k true true = ander := by
  simp [art10_8_uitkomst, art10_8_lid2_ontsnapt, art10_8_lid1_ontsnapt, hk]

/-- **Het aangewezen recht ontsnapt alleen als de band zeer gering is én een ander recht veel nauwer.** -/
theorem art10_8_lid1_beideNodig (z v : Bool) : art10_8_lid1_ontsnapt z v = true ↔ z = true ∧ v = true := by
  simp [art10_8_lid1_ontsnapt]

/-! ## Gerechtvaardigd vertrouwen (art. 10:9) -/

/-- Art. 10:9: aan een feit dat in het buitenland rechtsgevolgen heeft naar het internationaal privaatrecht van die staat, kunnen in Nederland ook dezelfde
rechtsgevolgen worden toegekend, ook in afwijking van het Nederlandse IPR, voor zover de niet-toekenning een onaanvaardbare schending zou zijn van het
gerechtvaardigd vertrouwen of van de rechtszekerheid. `volgensVreemdIPR`: het recht dat het vreemde IPR aanwijst, geeft dat gevolg; dat is een besluit dat
in Lean niet staat, dus invoer. `onaanvaardbareSchending`: het oordeel. -/
@[artikel "10:9"]
def art10_9_gevolg (volgensVreemdIPR onaanvaardbareSchending : Bool) : Bool :=
  volgensVreemdIPR && onaanvaardbareSchending

/-- **Zonder onaanvaardbare schending krijgt het gevolg niet, ook niet als het vreemde recht het geeft.** -/
theorem art10_9_zonderSchending (v : Bool) : art10_9_gevolg v false = false := by
  simp [art10_9_gevolg]

/-- **Een schending zonder vreemd gevolg is niet genoeg: er moet ook iets zijn om toe te kennen.** -/
theorem art10_9_zonderVreemdGevolg (s : Bool) : art10_9_gevolg false s = false := by
  simp [art10_9_gevolg]

/-! ## Nationaliteit, nationaal recht en staatlozen (art. 10:11, 10:15 en 10:16) -/

/-- De nationaliteiten van een persoon, en waar hij gewoon verblijft. `nauwstVerbonden`: invoer, van zijn nationaliteiten de staat waarmee hij alle
omstandigheden in aanmerking genomen het nauwst is verbonden. Die is alleen nodig bij meer dan één nationaliteit; `none` betekent dat het niet is gevonden. -/
structure Nationaliteiten where
  staten : List Staat
  verblijfplaats : Option Staat := none
  nauwstVerbonden : Option Staat := none
  deriving DecidableEq, Repr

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
    | some v => if v ∈ p.staten then some v else p.nauwstVerbonden
    | none => p.nauwstVerbonden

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

/-- Art. 10:11 lid 2: voor een meerzijdige rechtshandeling buiten Rome I is art. 13 van die verordening van overeenkomstige toepassing op het beroep van een
natuurlijke persoon op zijn handelingsonbekwaamheid of handelingsonbevoegdheid. `meerzijdigBuitenRomeI` en `natuurlijkPersoon`: invoer, de feiten die de
reikwijdte van lid 2 bepalen. `toegelaten`: invoer, `true` als het beroep volgens art. 13 Rome I is toegelaten. De voorwaarden staan in art. 13 van die
verordening zelf, niet hier; deze regel rekent er niet mee (zie het `vereist` hieronder). Buiten de reikwijdte zegt lid 2 niets (`none`). -/
@[artikel "10:11" 2]
def art10_11_lid2_beroep (meerzijdigBuitenRomeI natuurlijkPersoon toegelaten : Bool) : Option Bool :=
  if meerzijdigBuitenRomeI && natuurlijkPersoon then some toegelaten else none

vereist VerordeningRomeI art "13" voor art10_11_lid2_beroep omdat "art. 10:11 lid 2 verwijst naar art. 13 van Rome I voor het beroep op handelingsonbekwaamheid buiten die verordening"

/-- **Is de handeling niet meerzijdig of valt zij binnen Rome I, dan zegt lid 2 niets over het beroep.** -/
theorem art10_11_lid2_buitenMeerzijdig (natuurlijk toegelaten : Bool) : art10_11_lid2_beroep false natuurlijk toegelaten = none := by
  simp [art10_11_lid2_beroep]

/-- **Gaat het om een partij die geen natuurlijke persoon is, dan zegt lid 2 niets over het beroep.** -/
theorem art10_11_lid2_nietNatuurlijk (buiten toegelaten : Bool) : art10_11_lid2_beroep buiten false toegelaten = none := by
  simp [art10_11_lid2_beroep]

/-- **Binnen de reikwijdte volgt het beroep de uitkomst van art. 13 Rome I, en niets anders.** -/
theorem art10_11_lid2_volgtRomeI (toegelaten : Bool) : art10_11_lid2_beroep true true toegelaten = some toegelaten := by
  simp [art10_11_lid2_beroep]

/-- Art. 10:15 lid 1 en 2: heeft de staat wier recht geldt (het nationale recht, of het recht van de gewone verblijfplaats) meer rechtsstelsels voor
verschillende categorieën personen of gebieden, dan bepalen de regels van díe staat welk stelsel geldt. `meerdere` is invoer over het bestaan van die
stelsels; `regels` is het stelsel dat die regels aanwijzen. Wijzen zij niets aan, dan geldt het stelsel waarmee de persoon het nauwst is verbonden
(lid 3, `nauwst`). Bij één stelsel is er niets te kiezen (`none`). -/
@[artikel "10:15" 1, artikel "10:15" 2, artikel "10:15" 3]
def art10_15_stelsel (meerdere : Bool) (regels : Option Stelsel) (nauwst : Stelsel) : Option Stelsel :=
  if meerdere then some (regels.getD nauwst) else none

/-- **Wijzen de regels van de staat een stelsel aan, dan gaat dat voor op de nauwste band.** -/
theorem art10_15_regelsGaanVoor (r n : Stelsel) : art10_15_stelsel true (some r) n = some r := by
  simp [art10_15_stelsel]

/-- **Wijzen de regels niets aan, dan geldt het stelsel waarmee de persoon het nauwst is verbonden.** -/
theorem art10_15_vangnet (n : Stelsel) : art10_15_stelsel true none n = some n := by
  simp [art10_15_stelsel]

/-- **Heeft de staat maar één stelsel, dan speelt art. 10:15 geen rol.** -/
theorem art10_15_eenStelsel (r : Option Stelsel) (n : Stelsel) : art10_15_stelsel false r n = none := by
  simp [art10_15_stelsel]

/-- Art. 10:16 lid 1: is iemand staatloos, of kan zijn nationaliteit niet worden vastgesteld (`nietVastgesteld`, invoer), dan geldt als zijn nationale recht
het recht van de staat waar hij zijn gewone verblijfplaats heeft. -/
@[artikel "10:16" 1]
def art10_16_nationaalRecht (p : Nationaliteiten) (nietVastgesteld : Bool) : Option Staat :=
  if p.staten.isEmpty || nietVastgesteld then p.verblijfplaats else p.nationaalRecht

/-- **Een staatloze wordt aangeknoopt aan de verblijfplaats.** -/
theorem art10_16_staatloosVerblijf (p : Nationaliteiten) (n : Bool) (h : p.staten = []) :
    art10_16_nationaalRecht p n = p.verblijfplaats := by
  simp [art10_16_nationaalRecht, h]

/-- **Heeft iemand een vastgestelde nationaliteit, dan geldt art. 10:11 en niet art. 10:16.** -/
theorem art10_16_nationaliteitBlijftGelden (p : Nationaliteiten) (h : p.staten ≠ []) :
    art10_16_nationaalRecht p false = p.nationaalRecht := by
  simp [art10_16_nationaalRecht, h]

/-! ## Eerder verkregen rechten (art. 10:16 lid 2 en 10:17 lid 2) -/

/-- Een recht dat uit de persoonlijke staat voortvloeit. `verkregen`: de persoon heeft het verkregen voordat hij onder de huidige aanknoping viel.
`nieuwRecht`: het recht dat nu geldt, kent het toe. -/
structure PersoonlijkRecht where
  verkregen : Bool
  nieuwRecht : Bool
  deriving DecidableEq, Repr

/-- Art. 10:16 lid 2 en art. 10:17 lid 2: de rechten welke iemand vroeger heeft verkregen en welke uit de persoonlijke staat voortvloeien, in het bijzonder
de rechten voortvloeiende uit het huwelijk, worden geëerbiedigd. -/
@[artikel "10:16" 2, artikel "10:17" 2]
def PersoonlijkRecht.eerbiedigd (r : PersoonlijkRecht) : Bool := r.verkregen || r.nieuwRecht

/-- **Een eerder verkregen recht blijft, ook als het recht dat nu geldt het niet kent.** -/
theorem persoonlijkRecht_blijft (r : PersoonlijkRecht) (h : r.verkregen = true) (n : r.nieuwRecht = false) :
    r.eerbiedigd = true := by
  simp [PersoonlijkRecht.eerbiedigd, h, n]

/-! ## Vorm van een rechtshandeling (art. 10:12) -/

/-- De feiten waarmee de vorm van een rechtshandeling wordt getoetst. `voldoetAan r`: de handeling voldoet aan de vormvereisten van het recht van staat `r`.
Dat is invoer: het recht van die staat staat niet in Lean. -/
structure Vormfeiten where
  voldoetAan : Staat → Bool
  /-- Het recht dat op de rechtshandeling zelf van toepassing is. -/
  rechtshandeling : Staat
  /-- De staten waar de handeling is verricht; bij een vertegenwoordiger ook de staat van zijn gewone verblijfplaats (lid 3). -/
  verricht : List Staat
  /-- De staten waar de personen zich bevinden, bij een handeling tussen personen in verschillende staten (lid 2). -/
  partijStaten : List Staat
  /-- De staten waar een van de personen gewoon verblijft (lid 2). -/
  verblijfStaten : List Staat

/-- Art. 10:12 lid 1: een rechtshandeling is wat de vorm betreft geldig, indien zij voldoet aan de vormvereisten van het recht dat op de rechtshandeling zelf
van toepassing is, of van het recht van de staat waar zij is verricht. -/
@[artikel "10:12" 1]
def art10_12_lid1 (f : Vormfeiten) : Bool :=
  f.voldoetAan f.rechtshandeling || f.verricht.any f.voldoetAan

/-- Bevinden de personen zich in verschillende staten? Dat volgt uit de staten waar zij zich bevinden (`partijStaten`): twee daarvan verschillen. Dat is een
feit uit de lijst, geen invoer. -/
def Vormfeiten.verschillendeStaten (f : Vormfeiten) : Bool :=
  f.partijStaten.any fun a => f.partijStaten.any fun b => a != b

/-- Art. 10:12 lid 2: een rechtshandeling tussen personen die zich in verschillende staten bevinden, is wat de vorm betreft geldig, indien zij voldoet aan het
recht dat op de rechtshandeling zelf van toepassing is, of aan het recht van een van die staten, of aan het recht van de staat waar een van die personen
zijn gewone verblijfplaats heeft. Bevinden de personen zich in dezelfde staat, dan geeft lid 2 geen geldigheid (`false`); lid 1 blijft dan gelden. -/
@[artikel "10:12" 2]
def art10_12_lid2 (f : Vormfeiten) : Bool :=
  f.verschillendeStaten && (f.voldoetAan f.rechtshandeling || f.partijStaten.any f.voldoetAan || f.verblijfStaten.any f.voldoetAan)

/-- Art. 10:12 lid 3: is de rechtshandeling verricht door een vertegenwoordiger, dan is de staat als bedoeld in lid 1 en 2 de staat waar hij zich ten tijde van
het verrichten bevindt, of waar hij op dat tijdstip zijn gewone verblijfplaats heeft. -/
@[artikel "10:12" 3]
def art10_12_lid3_staten (ter gewoon : Staat) : List Staat := [ter, gewoon]

/-- **Lid 2 maakt een handeling geldig die lid 1 niet geldig maakt: aan het recht van een partijstaat voldaan, en niet aan dat van de staat van verricht.** -/
theorem art10_12_lid2_verruimt (f : Vormfeiten) (hverschil : f.verschillendeStaten = true) (hr : f.voldoetAan f.rechtshandeling = false)
    (hv : f.verricht.any f.voldoetAan = false) (hp : f.partijStaten.any f.voldoetAan = true) :
    art10_12_lid1 f = false ∧ art10_12_lid2 f = true := by
  simp [art10_12_lid1, art10_12_lid2, hverschil, hr, hv, hp]

/-- **Voldoet de handeling aan het recht van een van de staten van gewoon verblijf, en niet aan dat van de rechtshandeling of van een partijstaat, dan is zij
toch geldig volgens lid 2, mits de personen in verschillende staten zijn.** -/
theorem art10_12_lid2_verblijfTelt (f : Vormfeiten) (x : Staat) (hverschil : f.verschillendeStaten = true) (hx : x ∈ f.verblijfStaten)
    (hv : f.voldoetAan x = true) (hr : f.voldoetAan f.rechtshandeling = false) (hp : f.partijStaten.any f.voldoetAan = false) :
    art10_12_lid2 f = true := by
  have hany : f.verblijfStaten.any f.voldoetAan = true := List.any_eq_true.mpr ⟨x, hx, hv⟩
  simp [art10_12_lid2, hverschil, hr, hp, hany]

/-- **Bevinden de personen zich in dezelfde staat, dan geeft lid 2 geen geldigheid, ook niet als de handeling aan het recht van die staat voldoet.** -/
theorem art10_12_lid2_zelfdeStaat (f : Vormfeiten) (s : Staat) (hs : ∀ x ∈ f.partijStaten, x = s) : art10_12_lid2 f = false := by
  have hfalse : f.verschillendeStaten = false := by
    unfold Vormfeiten.verschillendeStaten
    apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨a, ha, h1⟩ := List.any_eq_true.mp htrue
    obtain ⟨b, hb, h2⟩ := List.any_eq_true.mp h1
    have ha' := hs a ha
    have hb' := hs b hb
    subst ha' hb'
    simp at h2
  simp [art10_12_lid2, hfalse]

/-- **Voor een vertegenwoordiger telt ook de staat van zijn gewone verblijfplaats.** Voldoet de handeling daaraan, dan is zij in vorm geldig, ook als hij
op dat moment elders was. -/
theorem art10_12_lid3_gewoonTelt (f : Vormfeiten) (ter gewoon : Staat)
    (hv : f.verricht = art10_12_lid3_staten ter gewoon) (h : f.voldoetAan gewoon = true) :
    art10_12_lid1 f = true := by
  simp [art10_12_lid1, hv, art10_12_lid3_staten, h]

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
tijd van art. 33 (oud, vervallen; zie `Verwijzingen.lean`), en de EU-vergunning met de aantekening van art. 45c lid 1 op het document. -/
def art10_17_beschermd (g : Wetgeving.Vreemdelingenwet2000.Vergunning) : Bool :=
  match g.soort with
  | .asiel | .asielOnbepaald | .euLangdurigIngezetene true => true
  | _ => false

/-- **Een asielvergunning van art. 28 telt mee.** -/
theorem art10_17_beschermd_asiel (g : Wetgeving.Vreemdelingenwet2000.Vergunning) (h : g.soort = .asiel) :
    art10_17_beschermd g = true := by
  simp [art10_17_beschermd, h]

/-- **Een gewone verblijfsvergunning telt niet mee.** -/
theorem art10_17_beschermd_regulier (g : Wetgeving.Vreemdelingenwet2000.Vergunning) (h : g.soort = .regulierOnbepaald) :
    art10_17_beschermd g = false := by
  simp [art10_17_beschermd, h]

/-- **De EU-vergunning telt mee met de aantekening van art. 45c op het document, en zonder die aantekening niet.** -/
theorem art10_17_beschermd_euAantekening (g : Wetgeving.Vreemdelingenwet2000.Vergunning) :
    (g.soort = .euLangdurigIngezetene true → art10_17_beschermd g = true) ∧
      (g.soort = .euLangdurigIngezetene false → art10_17_beschermd g = false) := by
  constructor
  · intro h
    simp [art10_17_beschermd, h]
  · intro h
    simp [art10_17_beschermd, h]

/-- Art. 10:17 lid 1: de persoonlijke staat van een vreemdeling aan wie een verblijfsvergunning als bedoeld in art. 28 of art. 33 van de Vreemdelingenwet 2000
is verleend, van wie een verblijfsdocument is afgegeven met de aantekening van art. 45c, en van wie een overeenkomstige verblijfsstatus in het buitenland
heeft, wordt beheerst door het recht van zijn woonplaats, of, als hij die niet heeft, van zijn verblijfplaats. `buitenland` is die overeenkomstige status
(invoer). `woonplaats` en `verblijfplaats` zijn de staten waar hij woont en verblijft (invoer); de woonplaats van art. 1:10 BW telt hier niet als staat. -/
@[artikel "10:17" 1]
def art10_17_lid1 (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (buitenland : Bool)
    (woonplaats verblijfplaats : Option Staat) : Option Staat :=
  if buitenland || v.vergunningen.any art10_17_beschermd then woonplaats <|> verblijfplaats else none

/-- **Zonder een beschermde vergunning en zonder buitenlandse status valt iemand buiten lid 1: dan geldt er geen staat uit deze regel.** -/
theorem art10_17_buitenGroep (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (w vp : Staat)
    (hg : v.vergunningen.any art10_17_beschermd = false) :
    art10_17_lid1 v false (some w) vp = none := by
  simp [art10_17_lid1, hg]

/-- **Met een beschermde vergunning gaat de woonplaats voor de verblijfplaats.** -/
theorem art10_17_woonplaatsGaatVoor (v : Wetgeving.Vreemdelingenwet2000.Verblijf) (w vp : Staat)
    (hg : v.vergunningen.any art10_17_beschermd = true) :
    art10_17_lid1 v false (some w) vp = some w := by
  simp [art10_17_lid1, hg]

/-- **Wie de asielvergunning van art. 28 heeft, valt onder het recht van zijn woonplaats.** Vergunning en verblijfsstatus komen uit de Vreemdelingenwet
(`Asielvergunning.lean`). -/
theorem art10_17_asielvergunning (d : Dag) (w vp : Staat) :
    art10_17_lid1 { status := .andere, vergunningen := [Wetgeving.Vreemdelingenwet2000.asielvergunning d] } false (some w) vp = some w := by
  simp [art10_17_lid1, art10_17_beschermd, Wetgeving.Vreemdelingenwet2000.asielvergunning]

end Wetgeving.BurgerlijkWetboek
