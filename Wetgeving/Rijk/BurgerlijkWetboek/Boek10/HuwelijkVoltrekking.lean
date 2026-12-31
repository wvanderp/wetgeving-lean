import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Naam

/-!
# Burgerlijk Wetboek Boek 10, titel 3, afdeling 1: voltrekking en erkenning van het huwelijk (art. 10:27 t/m 10:34)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Afdeling 1 geeft uitvoering aan het Verdrag inzake de voltrekking en de erkenning van de geldigheid van huwelijken van 14 maart 1978
(`HuwelijksVerdrag1978`, BWBV0002012). Art. 10:29 is vervallen en heeft geen regel. Art. 10:34a hoort bij afdeling 2.

Wat Boek 1 al heeft, rekent mee: de vereisten van art. 1:30 t/m 1:42 (`Huwelijksvoornemen.magTrouwen`, in art. 10:28), en de
terugverwijzing van art. 10:19 (in art. 10:31 lid 3). Art. 10:6 (openbare orde) geldt onverminderd in art. 10:34 lid 2.

Wat een ander oordeelt of wat in een vreemd recht staat, is invoer (ADR 0003 en 0005): de kennelijke onverenigbaarheid met de
openbare orde, of een huwelijk naar het recht van een andere staat rechtsgeldig is, en of een vermoeden is weerlegd.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het toepassingsgebied (art. 10:27) -/

/-- Welke vraag over een huwelijk aan de orde is, voor art. 10:27. -/
inductive Huwelijkskwestie where
  /-- De voltrekking in Nederland. `keuzeVanRecht`: in verband met de nationaliteit of de woonplaats van de aanstaande echtgenoten moet
  een keuze worden gedaan welk recht de vereisten beheerst. Die voorwaarde is invoer; de tekst geeft er geen formule voor. -/
  | voltrekkingInNederland (keuzeVanRecht : Bool)
  /-- De erkenning in Nederland van een buiten Nederland voltrokken huwelijk. -/
  | erkenningInNederland
  /-- De bevoegdheid van de ambtenaar van de burgerlijke stand. -/
  | bevoegdheidAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 10:27: de afdeling is van toepassing op de voltrekking in Nederland, als een keuze van recht moet worden gedaan, en op de
erkenning in Nederland van buiten Nederland voltrokken huwelijken. Zij is niet van toepassing op de bevoegdheid van de ambtenaar van de
burgerlijke stand. -/
@[artikel "10:27"]
def art10_27_vanToepassing : Huwelijkskwestie → Bool
  | .voltrekkingInNederland keuze => keuze
  | .erkenningInNederland => true
  | .bevoegdheidAmbtenaar => false

vereist HuwelijksVerdrag1978 art "1" voor art10_27_vanToepassing omdat "art. 10:27 geeft uitvoering aan het Verdrag; art. 1 zegt welke vereisten voor de voltrekking onder het hoofdstuk vallen, art. 3 de keuze tussen de rechten"

vereist HuwelijksVerdrag1978 art "7" voor art10_27_vanToepassing omdat "art. 10:27 noemt de erkenning in Nederland van in het buitenland voltrokken huwelijken; dat is art. 7 van het Verdrag"

/-- **Een erkenning valt altijd onder de afdeling, ook zonder keuze van recht.** -/
theorem art10_27_erkenningAltijd : art10_27_vanToepassing .erkenningInNederland = true := rfl

/-- **Een voltrekking in Nederland zonder keuze van recht valt buiten de afdeling.** -/
theorem art10_27_zonderKeuze : art10_27_vanToepassing (.voltrekkingInNederland false) = false := rfl

/-- **De bevoegdheid van de ambtenaar valt altijd buiten de afdeling.** -/
theorem art10_27_bevoegdheidBuiten : art10_27_vanToepassing .bevoegdheidAmbtenaar = false := rfl

/-! ## Voltrekking in Nederland: de vereisten (art. 10:28) en de vorm (art. 10:30) -/

/-- Art. 10:28: het huwelijk wordt voltrokken indien ieder der aanstaande echtgenoten voldoet aan de vereisten tot het aangaan van een
huwelijk van het Nederlandse recht. Die vereisten staan in Boek 1 (art. 1:30 t/m 1:42): `Huwelijksvoornemen.magTrouwen` is dat er geen
beletsel is. Lezing: "indien" geeft een voorwaarde die volstaat; de tekst zegt niet dat alleen het Nederlandse recht een huwelijk kan
voltrekken. -/
@[artikel "10:28"]
def art10_28_voltrekbaar (h : Huwelijksvoornemen) : Bool := h.magTrouwen

vereist HuwelijksVerdrag1978 art "3" voor art10_28_voltrekbaar omdat "art. 3 onder 1 van het Verdrag laat het interne recht van de staat van voltrekking gelden voor de materiële vereisten, als een van de partijen daar de nationaliteit heeft of gewoon verblijf houdt; dat is hier het Nederlandse recht"

/-- **Heeft het huwelijksvoornemen een beletsel uit Boek 1, dan kan het huwelijk niet op grond van art. 10:28 worden voltrokken.** -/
theorem art10_28_beletselTelt (h : Huwelijksvoornemen) (b : Huwelijksbeletsel) (hb : b ∈ h.beletselen) :
    art10_28_voltrekbaar h = false := by
  have hne : h.beletselen ≠ [] := by
    intro hn
    rw [hn] at hb
    simp at hb
  simp [art10_28_voltrekbaar, Huwelijksvoornemen.magTrouwen, hne]

/-- Wie het huwelijk ten overstaan van zich voltrekt, voor art. 10:30. -/
inductive Voltrekker where
  /-- De ambtenaar van de burgerlijke stand. -/
  | ambtenaarBurgerlijkeStand
  /-- Een buitenlandse diplomatieke of consulaire ambtenaar. -/
  | diplomatiekOfConsulair
  deriving DecidableEq, Repr

/-- Art. 10:30: in Nederland kan een huwelijk slechts worden voltrokken ten overstaan van de ambtenaar van de burgerlijke stand, met
inachtneming van het Nederlandse recht. Een buitenlandse diplomatieke of consulaire ambtenaar mag meewerken volgens het recht van de staat
die hij vertegenwoordigt, zolang geen der partijen uitsluitend of mede de Nederlandse nationaliteit bezit. Dit gaat over de voltrekking in
Nederland. `eenPartijNlNationaliteit` en `nlRechtInAcht` zijn feiten. -/
@[artikel "10:30"]
def art10_30_toegelaten (v : Voltrekker) (eenPartijNlNationaliteit nlRechtInAcht : Bool) : Bool :=
  match v with
  | .ambtenaarBurgerlijkeStand => nlRechtInAcht
  | .diplomatiekOfConsulair => !eenPartijNlNationaliteit

vereist HuwelijksVerdrag1978 art "2" voor art10_30_toegelaten omdat "art. 2 van het Verdrag: de vorm van de voltrekking volgt het recht van de staat van voltrekking, hier het Nederlandse recht; de uitzondering voor diplomaten en consuls is Nederlands recht"

/-- **Een diplomaat mag in Nederland niet voltrekken als een partij de Nederlandse nationaliteit heeft.** -/
theorem art10_30_diplomaatMetNlNationaliteit (nlRecht : Bool) :
    art10_30_toegelaten .diplomatiekOfConsulair true nlRecht = false := rfl

/-- **De ambtenaar van de burgerlijke stand moet het Nederlandse recht in acht nemen.** -/
theorem art10_30_ambtenaarZonderNlRecht (eenNl : Bool) :
    art10_30_toegelaten .ambtenaarBurgerlijkeStand eenNl false = false := rfl

/-- **Een diplomaat mag in Nederland voltrekken als geen partij de Nederlandse nationaliteit heeft.** -/
theorem art10_30_diplomaatZonderNlNationaliteit (nlRecht : Bool) :
    art10_30_toegelaten .diplomatiekOfConsulair false nlRecht = true := rfl

/-! ## Erkenning van een buiten Nederland voltrokken huwelijk (art. 10:31 t/m 10:33) -/

/-- Art. 10:31 lid 3: onder het recht van een staat worden mede de regels van het internationaal privaatrecht van die staat begrepen. Het
recht dat geldt, is het recht van de staat waarnaar die regels terugverwijzen, en anders van de staat zelf. Dezelfde terugverwijzing als
art. 10:19 lid 1 (`art10_19_renvoi`). -/
@[artikel "10:31" 3]
def art10_31_lid3_recht (voltrekkingsstaat : Staat) (terug : Staat → Option Staat) : Staat :=
  art10_19_renvoi voltrekkingsstaat terug

/-- Art. 10:31 lid 1: een buiten Nederland gesloten huwelijk dat volgens het recht van de staat van voltrekking rechtsgeldig is, of nadien
rechtsgeldig is geworden, wordt als zodanig erkend. `rechtsgeldigNaRecht s` is het oordeel of het huwelijk naar het recht van staat `s`
rechtsgeldig is; dat is invoer, want dat recht staat niet in Lean. `nadienRechtsgeldig` is een feit. -/
@[artikel "10:31" 1]
def art10_31_lid1 (rechtsgeldigNaRecht : Staat → Bool) (terug : Staat → Option Staat) (voltrekkingsstaat : Staat)
    (nadienRechtsgeldig : Bool) : Bool :=
  rechtsgeldigNaRecht (art10_31_lid3_recht voltrekkingsstaat terug) || nadienRechtsgeldig

vereist HuwelijksVerdrag1978 art "9" voor art10_31_lid1 omdat "art. 9 eerste zin van het Verdrag: een huwelijk dat rechtsgeldig is volgens het recht van de staat van voltrekking, of dat later rechtsgeldig wordt, wordt in iedere verdragsluitende staat als zodanig beschouwd"

/-- Art. 10:31 lid 2: een huwelijk dat ten overstaan van een diplomatieke of consulaire ambtenaar is voltrokken en voldoet aan het recht van de
staat die hij vertegenwoordigt, wordt als rechtsgeldig erkend, tenzij die voltrekking in de staat waar zij plaatsvond niet was toegestaan.
`toegestaan` is een feit over die staat. -/
@[artikel "10:31" 2]
def art10_31_lid2 (diplomatiek voldoetAanVertegenwoordigdeStaat toegestaan : Bool) : Bool :=
  diplomatiek && voldoetAanVertegenwoordigdeStaat && toegestaan

vereist HuwelijksVerdrag1978 art "9" voor art10_31_lid2 omdat "art. 9 tweede zin van het Verdrag: een huwelijk voltrokken ten overstaan van een diplomatiek of consulair ambtenaar volgens diens recht wordt eveneens als rechtsgeldig beschouwd, mits de voltrekking in de staat van voltrekking niet verboden is"

/-- Art. 10:31 lid 4: een huwelijk wordt vermoed rechtsgeldig te zijn als een huwelijksverklaring is afgegeven door een bevoegde autoriteit.
`weerlegd` is een feit: het vermoeden valt weg als de ongeldigheid is aangetoond. Lezing: een vermoeden is weerlegbaar, ook al staat dat
in lid 4 niet uitdrukkelijk. -/
@[artikel "10:31" 4]
def art10_31_lid4 (verklaring weerlegd : Bool) : Bool := verklaring && !weerlegd

vereist HuwelijksVerdrag1978 art "10" voor art10_31_lid4 omdat "art. 10 van het Verdrag: het vermoeden geldt tot het tegendeel is bewezen; die woorden staan niet in lid 4 van de BW-tekst"

/-- **Een terugverwijzing van het IPR van de voltrekkingsstaat telt mee: is het huwelijk rechtsgeldig naar het recht waarnaar wordt
teruggewezen, dan wordt het erkend.** -/
theorem art10_31_renvoiTelt (rg : Staat → Bool) (terug : Staat → Option Staat) (s t : Staat) (h : terug s = some t) (ht : rg t = true) :
    art10_31_lid1 rg terug s false = true := by
  simp [art10_31_lid1, art10_31_lid3_recht, art10_19_renvoi, h, ht]

/-- **Een huwelijk dat later rechtsgeldig wordt, wordt erkend, ook als het bij de voltrekking ongeldig was.** -/
theorem art10_31_lid1_nadien (rg : Staat → Bool) (terug : Staat → Option Staat) (s : Staat) :
    art10_31_lid1 rg terug s true = true := by
  simp [art10_31_lid1]

/-- **Een diplomatiek huwelijk dat niet was toegestaan in de staat van voltrekking, wordt niet erkend.** -/
theorem art10_31_lid2_nietToegestaan : art10_31_lid2 true true false = false := rfl

/-- **Een vermoeden dat is weerlegd, geldt niet meer.** -/
theorem art10_31_lid4_weerlegd : art10_31_lid4 true true = false := rfl

/-- **Zonder huwelijksverklaring is er geen vermoeden.** -/
theorem art10_31_lid4_zonderVerklaring (w : Bool) : art10_31_lid4 false w = false := by
  simp [art10_31_lid4]

/-- Feiten bij de sluiting en de erkenning die art. 10:32 raken. Elke grond heeft een uitzondering; die staat in het veld dat zij
opheft of er tegenin gaat. -/
structure Erkenningsfeiten where
  /-- Art. 10:32 onder a: een der echtgenoten was op het tijdstip van het huwelijk reeds gehuwd. -/
  reedsGehuwd : Bool := false
  /-- Art. 10:32 onder a: een der echtgenoten had op dat tijdstip een geregistreerd partnerschap met een persoon die de Nederlandse
  nationaliteit bezat, of zelf de Nederlandse nationaliteit bezat, of in Nederland zijn gewone verblijfplaats had. -/
  partnerschapMetNlBand : Bool := false
  /-- Uitzondering onder a: het eerder gesloten huwelijk of partnerschap is ontbonden of nietig verklaard. -/
  eerdereBandOpgeheven : Bool := false
  /-- Art. 10:32 onder b: een der echtgenoten was aan de ander in de rechte lijn verwant, of diens broer of zuster, door bloed of adoptie. -/
  rechteLijnOfBroerZus : Bool := false
  /-- Uitzondering onder b: de familierechtelijke betrekking is later verbroken, wegens het ontbreken van biologische verwantschap of de
  herroeping van de adoptie. -/
  familiebandVerbroken : Bool := false
  /-- Art. 10:32 onder c: een der echtgenoten had op het tijdstip van het huwelijk de leeftijd van achttien jaar niet bereikt. -/
  jongerDan18 : Bool := false
  /-- Uitzondering onder c: op het moment dat erkenning wordt gevraagd, hebben de echtgenoten beiden de leeftijd van achttien jaar bereikt. -/
  beidenMeerderjarigBijErkenning : Bool := false
  /-- Art. 10:32 onder d: een der echtgenoten was geestelijk niet in staat zijn toestemming te geven. -/
  geestelijkNietBekwaam : Bool := false
  /-- Uitzondering onder d (eerste deel): die echtgenoot is op het moment van de erkenning daartoe wel in staat. -/
  nuBekwaam : Bool := false
  /-- Uitzondering onder d en e: de echtgenoot stemt uitdrukkelijk met de erkenning in. -/
  uitdrukkelijkInstemming : Bool := false
  /-- Art. 10:32 onder e: een der echtgenoten heeft zijn toestemming tot het huwelijk niet vrijelijk gegeven. -/
  nietVrijToestemming : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:32 onder a: een eerder huwelijk, of een partnerschap met een Nederlandse band, tenzij het eerdere huwelijk of partnerschap is opgeheven.
Lezing: de Nederlandse band hoort bij het partnerschap, niet bij het eerdere huwelijk. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderA (f : Erkenningsfeiten) : Bool :=
  (f.reedsGehuwd || f.partnerschapMetNlBand) && !f.eerdereBandOpgeheven

/-- Art. 10:32 onder b: een verwantschap in de rechte lijn of tussen broer en zus, tenzij de betrekking later is verbroken. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderB (f : Erkenningsfeiten) : Bool :=
  f.rechteLijnOfBroerZus && !f.familiebandVerbroken

/-- Art. 10:32 onder c: de leeftijd van achttien jaar niet bereikt, tenzij beiden die leeftijd hebben op het moment van erkenning. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderC (f : Erkenningsfeiten) : Bool :=
  f.jongerDan18 && !f.beidenMeerderjarigBijErkenning

/-- Art. 10:32 onder d: geestelijk niet in staat om toestemming te geven, tenzij die echtgenoot nu daartoe wel in staat is en uitdrukkelijk
met de erkenning instemt. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderD (f : Erkenningsfeiten) : Bool :=
  f.geestelijkNietBekwaam && !(f.nuBekwaam && f.uitdrukkelijkInstemming)

/-- Art. 10:32 onder e: niet vrijelijk toestemming gegeven, tenzij die echtgenoot uitdrukkelijk met de erkenning instemt. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderE (f : Erkenningsfeiten) : Bool :=
  f.nietVrijToestemming && !f.uitdrukkelijkInstemming

/-- Art. 10:32, ongeacht art. 10:31: de erkenning wordt onthouden als zij kennelijk onverenigbaar is met de openbare orde, en in ieder geval als
een der gronden a tot en met e zich voordoet. `openbareOrdeKennelijk` is het oordeel van de rechter; dat is invoer. -/
@[artikel "10:32"]
def art10_32_onthouden (openbareOrdeKennelijk : Bool) (f : Erkenningsfeiten) : Bool :=
  openbareOrdeKennelijk || f.onderA || f.onderB || f.onderC || f.onderD || f.onderE

vereist HuwelijksVerdrag1978 art "14" voor art10_32_onthouden omdat "art. 14 van het Verdrag: de erkenning kan worden geweigerd als zij kennelijk onverenigbaar is met de openbare orde"

vereist HuwelijksVerdrag1978 art "11" voor art10_32_onthouden omdat "art. 11 onder 1 t/m 5 noemt de enige gronden voor weigering: reeds gehuwd, verwant, minderjarig zonder ontheffing, geestelijk niet bekwaam, niet vrijelijk toestemmend. Het partnerschap met een Nederlandse band in onder a staat daar niet in; zie BEVINDINGEN.md"

/-- **Een kennelijke onverenigbaarheid met de openbare orde is genoeg, ook zonder een van de gronden.** -/
theorem art10_32_openbareOrde (f : Erkenningsfeiten) : art10_32_onthouden true f = true := by
  simp [art10_32_onthouden]

/-- **De gronden gelden ook zonder kennelijke onverenigbaarheid: "in ieder geval".** -/
theorem art10_32_inIedereGeval : art10_32_onthouden false { reedsGehuwd := true } = true := by
  decide

/-- **Een partnerschap met een Nederlandse band geeft op zichzelf al grond tot weigering.** Dit gaat verder dan art. 11 van het Verdrag,
dat alleen het reeds gehuwd zijn noemt; zie BEVINDINGEN.md. -/
theorem art10_32_partnerschapNlBand : art10_32_onthouden false { partnerschapMetNlBand := true } = true := by
  decide

/-- **Een eerder huwelijk dat is ontbonden of nietig verklaard, stopt de weigering op grond van onder a.** -/
theorem art10_32_onderAOpgeheven :
    art10_32_onthouden false { reedsGehuwd := true, eerdereBandOpgeheven := true } = false := by
  decide

/-- **Zijn beiden achttien jaar of ouder op het moment dat erkenning wordt gevraagd, dan valt de leeftijdsgrond onder c weg.** -/
theorem art10_32_minderjarigBeiden :
    art10_32_onthouden false { jongerDan18 := true, beidenMeerderjarigBijErkenning := true } = false := by
  decide

/-- **Een echtgenoot die uitdrukkelijk instemt met de erkenning, maakt de grond onder e ongedaan.** -/
theorem art10_32_instemmingE :
    art10_32_onthouden false { nietVrijToestemming := true, uitdrukkelijkInstemming := true } = false := by
  decide

/-! ## Hoofdvraag of voorvraag (art. 10:33) -/

/-- Of de erkenning de hoofdvraag is of een voorvraag, voor art. 10:33. -/
inductive Vraagwijze where
  /-- De erkenning is zelf de vraag. -/
  | hoofdvraag
  /-- De erkenning is een voorvraag bij een andere vraag. -/
  | voorvraag
  deriving DecidableEq, Repr

/-- Art. 10:33: de artikelen 10:31 en 10:32 gelden ongeacht of de erkenning als hoofdvraag of als voorvraag wordt beslist. Het geheel is:
erkend volgens 10:31 en niet onthouden volgens 10:32. Art. 12, tweede zin, van het Verdrag laat een uitzondering toe voor een andere vraag
die onder het recht van een niet-verdragsluitende staat valt; die uitzondering staat niet in de BW-tekst en is hier ook niet opgenomen. -/
@[artikel "10:33"]
def art10_33_erkend (_v : Vraagwijze) (erkendNaArt31 onthoudenNaArt32 : Bool) : Bool :=
  erkendNaArt31 && !onthoudenNaArt32

vereist HuwelijksVerdrag1978 art "12" voor art10_33_erkend omdat "art. 12 eerste zin van het Verdrag: de regels gelden ook als de erkenning een voorvraag is; de uitzondering in de tweede zin staat niet in art. 10:33"

/-- **De uitkomst van 10:33 is dezelfde, of de erkenning hoofdvraag of voorvraag is.** -/
theorem art10_33_ongeachtVraag (v w : Vraagwijze) (a b : Bool) : art10_33_erkend v a b = art10_33_erkend w a b := rfl

/-! ## Overgangsrecht (art. 10:34) -/

/-- Art. 10:34 lid 1: de afdeling is niet van toepassing op de erkenning van huwelijken die voor 1 januari 1990 zijn voltrokken. -/
@[artikel "10:34" 1]
def art10_34_lid1_vanToepassing (voltrokken : Datum) : Bool :=
  decide (Datum.nr ⟨1990, 1, 1⟩ ≤ voltrokken.nr)

vereist HuwelijksVerdrag1978 art "15" voor art10_34_lid1_vanToepassing omdat "art. 15 van het Verdrag: een staat kan voorbehouden het hoofdstuk niet toe te passen op huwelijken die voor de inwerkingtreding voor die staat zijn voltrokken (1 mei 1991 voor Nederland in Europa); de datum van 1 januari 1990 is een keuze van de BW; of het voorbehoud is gemaakt, is niet nagegaan"

/-- Art. 10:34 lid 2, periode: na 1 januari 1990 en voor 15 januari 1999. -/
@[artikel "10:34" 2]
def art10_34_lid2_periode (voltrokken : Datum) : Bool :=
  decide (Datum.nr ⟨1990, 1, 1⟩ ≤ voltrokken.nr) && decide (voltrokken.nr < Datum.nr ⟨1999, 1, 15⟩)

/-- Art. 10:34 lid 2: een huwelijk dat in de periode van lid 2 ten overstaan van een buitenlandse diplomatieke of consulaire ambtenaar is
voltrokken overeenkomstig het recht van de vertegenwoordigde staat, wordt als geldig aangemerkt als een partij uitsluitend of mede de
Nederlandse nationaliteit heeft en de andere de nationaliteit van die staat, onverminderd art. 10:6. Dat laatste: de vertegenwoordigde staat
wordt niet toegepast als de openbare orde zich ertegen verzet (`art10_6_openbareOrde`). Alle feiten zijn invoer. -/
@[artikel "10:34" 2]
def art10_34_lid2_geldig (voltrokken : Datum) (diplomatiekNaarRecht eenPartijNl anderPartijNatie : Bool)
    (vertegenwoordigdeStaat : Staat) (kennelijkOnverenigbaar : Bool) : Bool :=
  art10_34_lid2_periode voltrokken && diplomatiekNaarRecht && eenPartijNl && anderPartijNatie &&
    (art10_6_openbareOrde vertegenwoordigdeStaat kennelijkOnverenigbaar).isSome

vereist HuwelijksVerdrag1978 art "9" voor art10_34_lid2_geldig omdat "art. 9 tweede zin van het Verdrag: een huwelijk ten overstaan van een diplomatiek of consulair ambtenaar, volgens diens recht, wordt als rechtsgeldig beschouwd, mits de voltrekking in de staat van voltrekking niet verboden is; de voorwaarde van lid 2 over de nationaliteiten en de periode is Nederlands recht"

/-- Art. 10:34 lid 3: art. 10:30 is van toepassing op huwelijken die na 15 januari 1999 ten overstaan van buitenlandse diplomatieke en
consulaire ambtenaren zijn voltrokken. Dit is de periode na die datum. -/
@[artikel "10:34" 3]
def art10_34_lid3_periode (voltrokken : Datum) : Bool :=
  decide (Datum.nr ⟨1999, 1, 15⟩ < voltrokken.nr)

/-- **Lid 2 en lid 3 sluiten elkaar uit: de periode van lid 2 is voor 15 januari 1999 en die van lid 3 erna.** -/
theorem art10_34_lid2_lid3_nietTegelijk (d : Datum) (h : art10_34_lid2_periode d = true) :
    art10_34_lid3_periode d = false := by
  unfold art10_34_lid2_periode at h
  unfold art10_34_lid3_periode
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact decide_eq_false (fun hh => Nat.lt_asymm h.2 hh)

/-- **Bevinding: 15 januari 1999 zelf valt onder geen van lid 2 en lid 3.** Lid 2 loopt tot 15 januari 1999 (voor), lid 3 begint na die dag.
De tekst laat de dag zelf open; zie BEVINDINGEN.md. Dit bewijs laat de gaten zien, het repareert ze niet. -/
theorem art10_34_gat15Januari1999 :
    art10_34_lid2_periode ⟨1999, 1, 15⟩ = false ∧ art10_34_lid3_periode ⟨1999, 1, 15⟩ = false := by
  decide +kernel

/-- **Het overgangsrecht van lid 1 en de periode van lid 2 overlappen niet: wat voor 1 januari 1990 is voltrokken, valt buiten lid 2.** -/
theorem art10_34_lid1_lid2 (d : Datum) (h : art10_34_lid1_vanToepassing d = false) :
    art10_34_lid2_periode d = false := by
  have h1 : ¬ (Datum.nr ⟨1990, 1, 1⟩ ≤ d.nr) := by
    intro hh
    simp [art10_34_lid1_vanToepassing, hh] at h
  simp [art10_34_lid2_periode, h1]

/-! ## Elke voorwaarde telt -/

/-- **Een verbroken familiebetrekking stopt de grond onder b.** -/
theorem art10_32_onderBVerbroken :
    art10_32_onthouden false { rechteLijnOfBroerZus := true, familiebandVerbroken := true } = false := by
  decide

/-- **Een echtgenoot die nu bekwaam is en uitdrukkelijk instemt, valt buiten de grond onder d.** -/
theorem art10_32_onderDOpgeheven :
    art10_32_onthouden false { geestelijkNietBekwaam := true, nuBekwaam := true, uitdrukkelijkInstemming := true } = false := by
  decide

/-- **Bekwaam zijn zonder instemming volstaat niet om onder d uit te komen.** -/
theorem art10_32_onderDZonderInstemming :
    art10_32_onthouden false { geestelijkNietBekwaam := true, nuBekwaam := true } = true := by
  decide

/-- **Elke grond van art. 10:32 op zichzelf is genoeg om de erkenning te onthouden (b).** -/
theorem art10_32_alleenB : art10_32_onthouden false { rechteLijnOfBroerZus := true } = true := by
  decide

/-- **Elke grond van art. 10:32 op zichzelf is genoeg om de erkenning te onthouden (c).** -/
theorem art10_32_alleenC : art10_32_onthouden false { jongerDan18 := true } = true := by
  decide

/-- **Elke grond van art. 10:32 op zichzelf is genoeg om de erkenning te onthouden (d).** -/
theorem art10_32_alleenD : art10_32_onthouden false { geestelijkNietBekwaam := true } = true := by
  decide

/-- **Elke grond van art. 10:32 op zichzelf is genoeg om de erkenning te onthouden (e).** -/
theorem art10_32_alleenE : art10_32_onthouden false { nietVrijToestemming := true } = true := by
  decide

/-- **Een erkenning die niet rechtsgeldig is volgens 10:31, wordt niet erkend, ook als zij niet wordt onthouden.** -/
theorem art10_33_nietRechtsgeldig (v : Vraagwijze) : art10_33_erkend v false false = false := rfl

/-- **Een erkenning die wordt onthouden volgens 10:32, wordt niet erkend, ook als zij rechtsgeldig is.** -/
theorem art10_33_onthoudenWint (v : Vraagwijze) : art10_33_erkend v true true = false := rfl

/-- **Elke voorwaarde van lid 2 van art. 10:34 telt, en de openbare orde van art. 10:6 gaat voor.** -/
theorem art10_34_lid2_voorwaarden :
    art10_34_lid2_geldig ⟨1985, 6, 1⟩ true true true "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ false true true "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ true false true "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ true true false "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ true true true "Frankrijk" true = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ true true true "Frankrijk" false = true := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
