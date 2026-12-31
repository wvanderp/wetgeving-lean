import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Naam

/-!
# Burgerlijk Wetboek Boek 10, titel 3, afdeling 1: voltrekking en erkenning van het huwelijk (art. 10:27 t/m 10:34)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Afdeling 1 geeft uitvoering aan het Verdrag inzake de voltrekking en de erkenning van de geldigheid van huwelijken van 14 maart 1978
(`HuwelijksVerdrag1978`, BWBV0002012). Art. 10:29 is vervallen en heeft geen regel. Art. 10:34a hoort bij afdeling 2.

Wat Boek 1 al heeft, rekent mee: de vereisten van art. 1:30 t/m 1:42 (`Huwelijksvoornemen.magTrouwen`, in art. 10:28). Art. 10:6 (openbare orde) geldt
onverminderd in art. 10:34 lid 2. Het Verdrag gaat volgens art. 10:1 voor op deze afdeling; het heeft in Lean nog geen regels, dus staat het hier als `vereist`.

Gekozen lezingen, met de andere erbij:
- Art. 10:31 lid 3: "mede begrepen de regels van internationaal privaatrecht" betekent dat telt wat de andere staat zelf, met zijn IPR, van het huwelijk vindt. Dat
  oordeel is invoer (`Geldigheidsoordeel.metIPR`); het eigen materiële recht van die staat alleen beslist niet. Andere lezing:
  beide volstaan; dan zou een huwelijk dat die staat zelf ongeldig vindt, hier toch gelden.
- Art. 10:31 lid 4 zegt "een huwelijk", niet "een buiten Nederland gesloten huwelijk". Wij lezen dat laatste, want de afdeling gaat verder alleen over de erkenning daarvan
  (art. 10:27). Andere lezing: het vermoeden geldt ook voor een huwelijk dat in Nederland is gesloten.
- Art. 10:32 onder a: de band met Nederland ("met een persoon die de Nederlandse nationaliteit bezat of zelf ...") hoort bij het geregistreerd partnerschap. Een
  eerder huwelijk is dus altijd een grond. Andere lezing: de band is ook bij het eerdere huwelijk nodig. De zin laat beide toe; zie BEVINDINGEN.md.
- Art. 10:34 lid 2: de nationaliteit is die op de dag van de voltrekking. De tekst ("bezit") noemt geen moment.
- Art. 10:34 lid 2 noemt ook geen plaats. Het lid staat op zichzelf: is het vervuld, dan geldt het huwelijk, ook als art. 10:31 lid 2 het niet erkent. Andere lezing: het gaat
  alleen om huwelijken die in Nederland bij een consul zijn gesloten, net als lid 3 met art. 10:30.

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
beletsel is. Of een van beiden een andere nationaliteit heeft, doet er niet toe:
een ander recht komt voor de vereisten niet in beeld. -/
@[artikel "10:28"]
def art10_28_voltrekbaar (h : Huwelijksvoornemen) : Bool := h.magTrouwen

vereist HuwelijksVerdrag1978 art "3" voor art10_28_voltrekbaar omdat "art. 3 onder 1 van het Verdrag laat het interne recht van de staat van voltrekking gelden voor de materiële vereisten, als een van de partijen daar de nationaliteit heeft of gewoon verblijf houdt, en anders, onder 2, het recht dat de verwijzingsregels van die staat aanwijzen; art. 10:28 wijst in beide gevallen het Nederlandse recht aan"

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
  /-- Ieder ander, zoals een geestelijke. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 10:30: in Nederland kan een huwelijk slechts worden voltrokken ten overstaan van de ambtenaar van de burgerlijke stand, met
inachtneming van het Nederlandse recht. Ieder ander kan het niet, behalve dat een buitenlandse diplomatieke of consulaire ambtenaar mag meewerken in overeenstemming met de
voorschriften van het recht van de staat die hij vertegenwoordigt, zolang geen der partijen uitsluitend of mede de Nederlandse nationaliteit
bezit. Dit gaat over de voltrekking in Nederland. `eenPartijNlNationaliteit`, `nlRechtInAcht` en `volgensRechtVertegenwoordigdeStaat` zijn
feiten. -/
@[artikel "10:30"]
def art10_30_toegelaten (v : Voltrekker) (eenPartijNlNationaliteit nlRechtInAcht volgensRechtVertegenwoordigdeStaat : Bool) : Bool :=
  match v with
  | .ambtenaarBurgerlijkeStand => nlRechtInAcht
  | .diplomatiekOfConsulair => !eenPartijNlNationaliteit && volgensRechtVertegenwoordigdeStaat
  | .ander => false

/-- **Wie geen ambtenaar van de burgerlijke stand, diplomaat of consul is, kan in Nederland geen huwelijk voltrekken, naar welk recht ook.** -/
theorem art10_30_ander (a b c : Bool) : art10_30_toegelaten .ander a b c = false := rfl

vereist HuwelijksVerdrag1978 art "2" voor art10_30_toegelaten omdat "art. 2 van het Verdrag: de vorm van de voltrekking volgt het recht van de staat van voltrekking, hier het Nederlandse recht; de uitzondering voor diplomaten en consuls is Nederlands recht"

/-- **Een diplomaat mag in Nederland niet voltrekken als een partij de Nederlandse nationaliteit heeft, ook niet volgens het recht van zijn staat.** -/
theorem art10_30_diplomaatMetNlNationaliteit (nlRecht volgens : Bool) :
    art10_30_toegelaten .diplomatiekOfConsulair true nlRecht volgens = false := rfl

/-- **De ambtenaar van de burgerlijke stand moet het Nederlandse recht in acht nemen.** -/
theorem art10_30_ambtenaarZonderNlRecht (eenNl volgens : Bool) :
    art10_30_toegelaten .ambtenaarBurgerlijkeStand eenNl false volgens = false := rfl

/-- **Een diplomaat mag in Nederland voltrekken als geen partij de Nederlandse nationaliteit heeft en hij volgens de voorschriften van het
recht van de vertegenwoordigde staat voltrekt.** -/
theorem art10_30_diplomaatZonderNlNationaliteit (nlRecht : Bool) :
    art10_30_toegelaten .diplomatiekOfConsulair false nlRecht true = true := rfl

/-- **Een diplomaat die niet volgens de voorschriften van het recht van de vertegenwoordigde staat voltrekt, mag dat in Nederland niet, ook
als geen partij de Nederlandse nationaliteit heeft.** -/
theorem art10_30_diplomaatZonderVoorschriften (nlRecht : Bool) :
    art10_30_toegelaten .diplomatiekOfConsulair false nlRecht false = false := rfl

/-! ## Erkenning van een buiten Nederland voltrokken huwelijk (art. 10:31 t/m 10:33) -/

/-- Wat het recht van een andere staat van een huwelijk vindt. Dat recht staat niet in Lean: het zijn oordelen (invoer). -/
structure Geldigheidsoordeel where
  /-- Rechtsgeldig naar het eigen materiële recht van die staat, zonder zijn IPR. -/
  materieel : Bool := false
  /-- Rechtsgeldig volgens die staat met zijn IPR erbij: naar het recht, of de rechten, die hij zelf op dit huwelijk toepast. -/
  metIPR : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:31 lid 3: voor lid 1 en 2 zijn onder recht "mede begrepen de regels van internationaal privaatrecht". Het oordeel met het IPR beslist dus, ook als het
materiële recht van die staat alleen iets anders zou zeggen. Dat is anders dan bij art. 10:5. -/
@[artikel "10:31" 3]
def art10_31_lid3_geldig (o : Geldigheidsoordeel) : Bool := o.metIPR

/-- Een huwelijk waarvan de erkenning wordt gevraagd (art. 10:31). -/
structure BuitenlandsHuwelijk where
  /-- De staat waar het is voltrokken. -/
  voltrekkingsstaat : Staat
  voltrokken : Datum
  /-- Het oordeel van die staat over de geldigheid bij de voltrekking. -/
  daar : Geldigheidsoordeel := {}
  /-- Het oordeel van die staat over een geldigheid die later is ontstaan. -/
  daarNadien : Geldigheidsoordeel := {}
  /-- Het is voltrokken ten overstaan van een diplomatieke of consulaire ambtenaar: het oordeel van de staat die hij vertegenwoordigt. -/
  diplomatiek : Option Geldigheidsoordeel := none
  /-- De voltrekking door die ambtenaar was toegestaan in de staat waar zij plaatsvond. -/
  diplomatiekToegestaan : Bool := true
  /-- Een bevoegde autoriteit gaf een huwelijksverklaring af. -/
  huwelijksverklaring : Bool := false
  /-- Bewezen is dat het huwelijk niet rechtsgeldig is. -/
  ongeldigheidBewezen : Bool := false
  deriving DecidableEq, Repr

/-- Het huwelijk is buiten Nederland gesloten (art. 10:31 en 10:32). -/
@[artikel "10:31" 1, artikel "10:31" 2, artikel "10:32"]
def BuitenlandsHuwelijk.buitenNederland (h : BuitenlandsHuwelijk) : Bool := h.voltrekkingsstaat != nederland

/-- Art. 10:31 lid 1: een buiten Nederland gesloten huwelijk dat ingevolge het recht van de staat waar de voltrekking plaatsvond rechtsgeldig is "of nadien
rechtsgeldig is geworden", wordt als zodanig erkend. Ook het latere oordeel is dat van die staat, met zijn IPR. -/
@[artikel "10:31" 1]
def art10_31_lid1 (h : BuitenlandsHuwelijk) : Bool :=
  h.buitenNederland && (art10_31_lid3_geldig h.daar || art10_31_lid3_geldig h.daarNadien)

vereist HuwelijksVerdrag1978 art "9" voor art10_31_lid1 omdat "art. 9 eerste zin van het Verdrag: een huwelijk dat rechtsgeldig is volgens het recht van de staat van voltrekking, of dat later rechtsgeldig wordt, wordt in iedere verdragsluitende staat als zodanig beschouwd"

/-- Art. 10:31 lid 2: een buiten Nederland ten overstaan van een diplomatieke of consulaire ambtenaar voltrokken huwelijk dat voldoet aan het recht van de staat die
hij vertegenwoordigt, wordt als rechtsgeldig erkend, "tenzij die voltrekking in de staat waar zij plaatsvond niet was toegestaan". -/
@[artikel "10:31" 2]
def art10_31_lid2 (h : BuitenlandsHuwelijk) : Bool :=
  h.buitenNederland && h.diplomatiek.any art10_31_lid3_geldig && h.diplomatiekToegestaan

vereist HuwelijksVerdrag1978 art "9" voor art10_31_lid2 omdat "art. 9 tweede zin van het Verdrag: een huwelijk voltrokken ten overstaan van een diplomatiek of consulair ambtenaar volgens diens recht wordt eveneens als rechtsgeldig beschouwd, mits de voltrekking in de staat van voltrekking niet verboden is"

/-- Art. 10:31 lid 4: een huwelijk wordt vermoed rechtsgeldig te zijn als een bevoegde autoriteit een huwelijksverklaring heeft afgegeven. Tegenbewijs is mogelijk:
een vermoeden wijkt daarvoor, ook zonder dat de tekst dat zegt. -/
@[artikel "10:31" 4]
def art10_31_lid4 (h : BuitenlandsHuwelijk) : Bool := h.huwelijksverklaring && !h.ongeldigheidBewezen

vereist HuwelijksVerdrag1978 art "10" voor art10_31_lid4 omdat "art. 10 van het Verdrag: het vermoeden geldt tot het tegendeel is bewezen"

/-- Art. 10:31: het huwelijk geldt als rechtsgeldig. Lid 1 en lid 2 staan naast elkaar; het vermoeden van lid 4 helpt wie de geldigheid niet kan aantonen. -/
@[artikel "10:31" 1, artikel "10:31" 2, artikel "10:31" 4]
def art10_31_rechtsgeldig (h : BuitenlandsHuwelijk) : Bool :=
  art10_31_lid1 h || art10_31_lid2 h || (h.buitenNederland && art10_31_lid4 h)

/-- **Het IPR van de andere staat beslist: aanvaardt die staat het huwelijk naar een ander recht, dan wordt het erkend, en wijst hij het af, dan niet, ook al voldoet
het aan zijn eigen materiële recht.** Dat geldt voor lid 1 en lid 2. -/
theorem art10_31_lid3_grenzen : let h : BuitenlandsHuwelijk := { voltrekkingsstaat := "Marokko", voltrokken := ⟨2010, 5, 1⟩ }
    art10_31_lid1 { h with daar := { metIPR := true } } = true ∧ art10_31_lid1 { h with daar := { materieel := true } } = false ∧
    art10_31_lid2 { h with diplomatiek := some { metIPR := true } } = true ∧ art10_31_lid2 { h with diplomatiek := some { materieel := true } } = false := by
  decide

/-- **Alleen een buiten Nederland gesloten huwelijk valt onder lid 1, 2 en 4. Later geldig worden naar het recht van die staat is genoeg; bij een diplomaat moet de
voltrekking daar zijn toegestaan.** -/
theorem art10_31_grenzen : let h : BuitenlandsHuwelijk := { voltrekkingsstaat := "Marokko", voltrokken := ⟨2010, 5, 1⟩ }
    let ja : Geldigheidsoordeel := { metIPR := true }
    art10_31_rechtsgeldig h = false ∧ art10_31_rechtsgeldig { h with daar := ja } = true ∧
    art10_31_lid1 { h with daar := ja, voltrekkingsstaat := nederland } = false ∧ art10_31_rechtsgeldig { h with daarNadien := ja } = true ∧
    art10_31_rechtsgeldig { h with daarNadien := { materieel := true } } = false ∧ art10_31_rechtsgeldig { h with diplomatiek := some ja } = true ∧
    art10_31_rechtsgeldig { h with diplomatiek := some ja, diplomatiekToegestaan := false } = false ∧
    art10_31_rechtsgeldig { h with diplomatiek := some ja, voltrekkingsstaat := nederland } = false ∧
    art10_31_rechtsgeldig { h with huwelijksverklaring := true } = true ∧
    art10_31_rechtsgeldig { h with huwelijksverklaring := true, ongeldigheidBewezen := true } = false ∧
    art10_31_rechtsgeldig { h with huwelijksverklaring := true, voltrekkingsstaat := nederland } = false := by decide

/-- Een eerder huwelijk of geregistreerd partnerschap van een echtgenoot, op het tijdstip van de sluiting (art. 10:32 onder a). -/
structure EerdereBand where
  /-- Een geregistreerd partnerschap; anders een huwelijk. -/
  partnerschap : Bool := false
  /-- De eerdere partner bezat de Nederlandse nationaliteit. -/
  partnerNederlander : Bool := false
  /-- De echtgenoot zelf bezat de Nederlandse nationaliteit. -/
  zelfNederlander : Bool := false
  /-- De echtgenoot zelf had zijn gewone verblijfplaats in Nederland. -/
  zelfVerblijfInNederland : Bool := false
  /-- Deze eerdere band is ontbonden of nietig verklaard. -/
  ontbondenOfNietig : Bool := false
  deriving DecidableEq, Repr

/-- Waarom een familierechtelijke betrekking tussen de echtgenoten later is verbroken (art. 10:32 onder b). -/
inductive Verbreking where
  /-- Biologische verwantschap ontbreekt. -/
  | geenBiologischeVerwantschap
  /-- De adoptie is herroepen. -/
  | adoptieHerroepen
  /-- Een andere reden. -/
  | andereReden
  deriving DecidableEq, Repr

/-- Een echtgenoot, met de feiten van art. 10:32. -/
structure Echtgenoot where
  geboren : Datum := ⟨1980, 1, 1⟩
  /-- Zijn banden van voor de sluiting, met wat daarvan is geworden. -/
  eerdere : List EerdereBand := []
  /-- Onder d: hij was bij de sluiting geestelijk niet in staat zijn toestemming te geven. -/
  nietInStaat : Bool := false
  /-- Onder d: op het moment dat de erkenning wordt gevraagd, is hij daartoe wel in staat. -/
  nuWelInStaat : Bool := false
  /-- Onder e: hij had zijn toestemming niet vrijelijk gegeven. -/
  nietVrij : Bool := false
  /-- Onder d en e: hij stemt uitdrukkelijk met de erkenning in. -/
  stemtUitdrukkelijkIn : Bool := false
  deriving DecidableEq, Repr

/-- De feiten waarmee art. 10:32 wordt getoetst. -/
structure Erkenningsfeiten where
  een : Echtgenoot := {}
  ander : Echtgenoot := {}
  /-- Onder b: hoe zij bij de sluiting aan elkaar verwant waren, door bloedverwantschap of adoptie (art. 1:3). -/
  verwant : Option Verwantschap := none
  /-- Onder b: die betrekking is later verbroken, en waarom. -/
  verbroken : Option Verbreking := none
  /-- De dag waarop het huwelijk is gesloten (`art10_33_erkend` neemt die uit het huwelijk zelf). -/
  gesloten : Datum := ⟨2010, 5, 1⟩
  /-- De dag waarop erkenning wordt gevraagd. -/
  gevraagd : Datum := ⟨2026, 9, 1⟩
  deriving DecidableEq, Repr

/-- "Een der echtgenoten": een van beiden. -/
def Erkenningsfeiten.een_der (f : Erkenningsfeiten) (p : Echtgenoot → Bool) : Bool := p f.een || p f.ander

/-- Art. 10:32 onder a: deze eerdere band staat aan erkenning in de weg: een huwelijk, of een geregistreerd partnerschap met een band met Nederland (lezing, zie de
kop), tenzij die band is ontbonden of nietig verklaard. -/
@[artikel "10:32"]
def EerdereBand.belet (b : EerdereBand) : Bool :=
  (!b.partnerschap || b.partnerNederlander || b.zelfNederlander || b.zelfVerblijfInNederland) && !b.ontbondenOfNietig

/-- Art. 10:32 onder a: een der echtgenoten was reeds gehuwd of had zo'n partnerschap. Elke eerdere band telt apart. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderA (f : Erkenningsfeiten) : Bool := f.een_der fun e => e.eerdere.any (·.belet)

/-- Art. 10:32 onder b: verwant in rechte lijn of als broer of zuster, "tenzij deze familierechtelijke betrekking later is verbroken vanwege het ontbreken van
biologische verwantschap of herroeping van de adoptie". Een andere reden helpt niet. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderB (f : Erkenningsfeiten) : Bool :=
  f.verwant.any (fun v => v.rechteLijn || v.broerOfZus) && !f.verbroken.any (· != .andereReden)

/-- Art. 10:32 onder c: een der echtgenoten was bij de sluiting nog geen achttien, "tenzij de echtgenoten op het moment dat erkenning van het huwelijk gevraagd wordt
beiden de leeftijd van achttien jaar hebben bereikt". -/
@[artikel "10:32"]
def Erkenningsfeiten.onderC (f : Erkenningsfeiten) : Bool :=
  (f.een_der fun e => !e.geboren.leeftijdBereikt f.gesloten 18) &&
    !(f.een.geboren.leeftijdBereikt f.gevraagd 18 && f.ander.geboren.leeftijdBereikt f.gevraagd 18)

/-- Art. 10:32 onder d: een der echtgenoten was geestelijk niet in staat zijn toestemming te geven, tenzij "deze" nu wel in staat is én uitdrukkelijk met de
erkenning instemt. De instemming van de ander telt niet. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderD (f : Erkenningsfeiten) : Bool :=
  f.een_der fun e => e.nietInStaat && !(e.nuWelInStaat && e.stemtUitdrukkelijkIn)

/-- Art. 10:32 onder e: een der echtgenoten had zijn toestemming niet vrijelijk gegeven, tenzij "deze" uitdrukkelijk met de erkenning instemt. -/
@[artikel "10:32"]
def Erkenningsfeiten.onderE (f : Erkenningsfeiten) : Bool := f.een_der fun e => e.nietVrij && !e.stemtUitdrukkelijkIn

/-- Art. 10:32: "ongeacht artikel 31" wordt erkenning onthouden als zij kennelijk onverenigbaar is met de openbare orde (`openbareOrdeKennelijk`, het oordeel van de
rechter), "en in ieder geval" bij een van de gronden a tot en met e. -/
@[artikel "10:32"]
def art10_32_onthouden (openbareOrdeKennelijk : Bool) (f : Erkenningsfeiten) : Bool :=
  openbareOrdeKennelijk || f.onderA || f.onderB || f.onderC || f.onderD || f.onderE

vereist HuwelijksVerdrag1978 art "14" voor art10_32_onthouden omdat "art. 14 van het Verdrag: de erkenning kan worden geweigerd als zij kennelijk onverenigbaar is met de openbare orde"

vereist HuwelijksVerdrag1978 art "11" voor art10_32_onthouden omdat "art. 11 onder 1 t/m 5 noemt de gronden voor weigering: reeds gehuwd, verwant, te jong zonder ontheffing, geestelijk niet in staat, niet vrijelijk toegestemd. Het geregistreerd partnerschap van onder a staat daar niet in"

/-- **Een kennelijke onverenigbaarheid met de openbare orde is genoeg, ook zonder een van de gronden; zonder feiten die onder een grond vallen en zonder
die onverenigbaarheid wordt niets onthouden.** -/
theorem art10_32_openbareOrde (f : Erkenningsfeiten) : art10_32_onthouden true f = true ∧ art10_32_onthouden false {} = false := by
  constructor
  · simp [art10_32_onthouden]
  · decide

/-- **Onder a: een eerder huwelijk telt altijd, een partnerschap alleen met een van de drie banden met Nederland. Een ontbonden band neemt een andere, die nog
bestaat, niet weg.** -/
theorem art10_32_onderA_grenzen : let o := fun bs => art10_32_onthouden false { ander := { eerdere := bs } }
    o [{}] = true ∧ o [{ ontbondenOfNietig := true }] = false ∧ o [{ partnerschap := true }] = false ∧
    o [{ partnerschap := true, partnerNederlander := true }] = true ∧ o [{ partnerschap := true, zelfNederlander := true }] = true ∧
    o [{ partnerschap := true, zelfVerblijfInNederland := true }] = true ∧
    o [{ partnerschap := true, zelfNederlander := true, ontbondenOfNietig := true }] = false ∧
    o [{ ontbondenOfNietig := true }, { partnerschap := true, zelfNederlander := true }] = true ∧
    art10_32_onthouden false { een := { eerdere := [{ ontbondenOfNietig := true }] }, ander := { eerdere := [{}] } } = true := by decide

/-- **Onder b gaat het om de rechte lijn en om broer of zuster, niet om oom en nicht of neef en nicht. Een latere verbreking helpt alleen om de twee redenen die de wet
noemt.** -/
theorem art10_32_onderB_grenzen : art10_32_onthouden false { verwant := some ⟨1, 1⟩ } = true ∧
    art10_32_onthouden false { verwant := some ⟨2, 0⟩ } = true ∧ art10_32_onthouden false { verwant := some ⟨2, 1⟩ } = false ∧
    art10_32_onthouden false { verwant := some ⟨2, 2⟩ } = false ∧
    art10_32_onthouden false { verwant := some ⟨1, 1⟩, verbroken := some .geenBiologischeVerwantschap } = false ∧
    art10_32_onthouden false { verwant := some ⟨1, 1⟩, verbroken := some .adoptieHerroepen } = false ∧
    art10_32_onthouden false { verwant := some ⟨1, 1⟩, verbroken := some .andereReden } = true := by decide

/-- **Onder c telt de leeftijd bij de sluiting, en daarna die van beiden op de dag dat erkenning wordt gevraagd.** -/
theorem art10_32_onderC_grenzen : let f : Erkenningsfeiten := { een := { geboren := ⟨2000, 6, 1⟩ }, gesloten := ⟨2017, 1, 1⟩, gevraagd := ⟨2018, 6, 1⟩ }
    art10_32_onthouden false f = false ∧ art10_32_onthouden false { f with gevraagd := ⟨2018, 5, 31⟩ } = true ∧
    art10_32_onthouden false { f with ander := { geboren := ⟨2001, 1, 1⟩ } } = true ∧
    art10_32_onthouden false { f with een := {}, ander := { geboren := ⟨2000, 6, 1⟩ } } = false ∧
    art10_32_onthouden false { f with een := {}, ander := { geboren := ⟨2000, 6, 2⟩ } } = true ∧
    art10_32_onthouden false { f with gesloten := ⟨2018, 6, 1⟩, gevraagd := ⟨2018, 6, 1⟩ } = false ∧
    art10_32_onthouden false { f with gesloten := ⟨2018, 5, 31⟩, gevraagd := ⟨2018, 5, 31⟩ } = true := by decide +kernel

/-- **Onder d en e moet de echtgenoot om wie het gaat zelf instemmen; de instemming van de ander helpt niet.** Onder d moet hij daartoe nu ook in staat zijn. -/
theorem art10_32_onderDE_grenzen : let o := fun a b => art10_32_onthouden false { een := a, ander := b }
    o { nietInStaat := true } {} = true ∧ o { nietInStaat := true, nuWelInStaat := true } {} = true ∧
    o { nietInStaat := true, stemtUitdrukkelijkIn := true } {} = true ∧
    o { nietInStaat := true, nuWelInStaat := true, stemtUitdrukkelijkIn := true } {} = false ∧
    o { nietInStaat := true, nuWelInStaat := true } { stemtUitdrukkelijkIn := true } = true ∧ o { nietVrij := true } {} = true ∧
    o { nietVrij := true, stemtUitdrukkelijkIn := true } {} = false ∧ o { nietVrij := true } { stemtUitdrukkelijkIn := true } = true ∧
    o { nietVrij := true, stemtUitdrukkelijkIn := true } { nietVrij := true } = true := by decide

/-! ## Hoofdvraag of voorvraag (art. 10:33) -/

/-- Art. 10:34 lid 1: de afdeling is niet van toepassing op de erkenning van huwelijken die voor 1 januari 1990 zijn voltrokken. -/
@[artikel "10:34" 1]
def art10_34_lid1_vanToepassing (voltrokken : Datum) : Bool :=
  decide (Datum.nr ⟨1990, 1, 1⟩ ≤ voltrokken.nr)

/-- Of de erkenning de hoofdvraag is of een voorvraag, voor art. 10:33. -/
inductive Vraagwijze where
  /-- De erkenning is zelf de vraag. -/
  | hoofdvraag
  /-- De erkenning is een voorvraag bij een andere vraag. -/
  | voorvraag
  deriving DecidableEq, Repr

/-- Art. 10:33 met art. 10:31 en 10:32: het huwelijk wordt in Nederland erkend: rechtsgeldig volgens art. 10:31, en erkenning wordt niet onthouden volgens art.
10:32, dat voorgaat ("ongeacht artikel 31"). Of de erkenning de hoofdvraag is of een voorvraag, maakt niet uit (`_v`). Op een huwelijk van voor 1 januari 1990 is
de afdeling niet van toepassing (art. 10:34 lid 1, `art10_34_lid1_vanToepassing`): `none`. Art. 12, tweede zin, van het Verdrag laat een uitzondering toe voor een
voorvraag bij een vraag onder het recht van een niet-verdragsluitende staat; de wet maakt daar geen gebruik van. -/
@[artikel "10:33", artikel "10:31" 1, artikel "10:32", artikel "10:34" 1]
def art10_33_erkend (_v : Vraagwijze) (h : BuitenlandsHuwelijk) (openbareOrdeKennelijk : Bool) (f : Erkenningsfeiten) : Option Bool :=
  if art10_34_lid1_vanToepassing h.voltrokken then some (art10_31_rechtsgeldig h && !art10_32_onthouden openbareOrdeKennelijk { f with gesloten := h.voltrokken }) else none

vereist HuwelijksVerdrag1978 art "12" voor art10_33_erkend omdat "art. 12 eerste zin van het Verdrag: de regels gelden ook als de erkenning een voorvraag is; de uitzondering in de tweede zin staat niet in art. 10:33"

/-- **Hoofdvraag of voorvraag: de uitkomst is dezelfde.** -/
theorem art10_33_ongeachtVraag (v w : Vraagwijze) (h : BuitenlandsHuwelijk) (o : Bool) (f : Erkenningsfeiten) :
    art10_33_erkend v h o f = art10_33_erkend w h o f := rfl

/-- **Art. 10:32 gaat voor: ook een huwelijk dat volgens art. 10:31 rechtsgeldig is, wordt niet erkend als er een grond is. Zonder grond wordt alleen een rechtsgeldig
huwelijk erkend, en over een huwelijk van voor 1990 zegt de afdeling niets.** -/
theorem art10_33_grenzen : let h : BuitenlandsHuwelijk := { voltrekkingsstaat := "Marokko", voltrokken := ⟨2010, 5, 1⟩, daar := { metIPR := true } }
    art10_33_erkend .voorvraag h false {} = some true ∧ art10_33_erkend .voorvraag h true {} = some false ∧
    art10_33_erkend .hoofdvraag h false { een := { eerdere := [{}] } } = some false ∧ art10_33_erkend .hoofdvraag { h with daar := {} } false {} = some false ∧
    art10_33_erkend .hoofdvraag { h with voltrokken := ⟨1989, 12, 31⟩ } false {} = none := by decide +kernel

/-! ## Overgangsrecht (art. 10:34) -/

vereist HuwelijksVerdrag1978 art "15" voor art10_34_lid1_vanToepassing omdat "art. 15 van het Verdrag: een staat kan voorbehouden het hoofdstuk niet toe te passen op huwelijken die voor de inwerkingtreding voor die staat zijn voltrokken (1 mei 1991 voor Nederland in Europa); de datum van 1 januari 1990 is een keuze van de BW; of het voorbehoud is gemaakt, is niet nagegaan"

/-- Art. 10:34 lid 2, periode: na 1 januari 1990 en voor 15 januari 1999. De dag zelf, 1 januari 1990, valt er niet onder; de periode
begint de dag erna. -/
@[artikel "10:34" 2]
def art10_34_lid2_periode (voltrokken : Datum) : Bool :=
  decide (Datum.nr ⟨1990, 1, 1⟩ < voltrokken.nr) && decide (voltrokken.nr < Datum.nr ⟨1999, 1, 15⟩)

/-- De nationaliteiten van één partij bij een huwelijk, voor art. 10:34 lid 2, op de dag van de voltrekking (lezing, zie de kop). -/
structure Partijnationaliteit where
  /-- De Nederlandse nationaliteit, uitsluitend of mede. -/
  nederlandseNationaliteit : Bool := false
  /-- De nationaliteit van de staat die de diplomatieke of consulaire ambtenaar vertegenwoordigt, uitsluitend of mede. -/
  nationaliteitVertegenwoordigdeStaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:34 lid 2: een huwelijk dat in de periode van lid 2 ten overstaan van een buitenlandse diplomatieke of consulaire ambtenaar is
voltrokken overeenkomstig het recht van de vertegenwoordigde staat, wordt als geldig aangemerkt als de ene partij uitsluitend of mede de
Nederlandse nationaliteit heeft en de andere partij uitsluitend of mede de nationaliteit van die staat, onverminderd art. 10:6. Dat laatste:
het recht van de vertegenwoordigde staat wordt niet toegepast als de openbare orde zich ertegen verzet (`art10_6_openbareOrde`). Alle feiten zijn invoer.
De ambtenaar is van een buitenlandse staat, dus
`vertegenwoordigdeStaat` is niet Nederland. `partijA` en `partijB` zijn de twee partijen, elk met haar eigen feiten. De voorwaarde wordt per partij gecontroleerd: één partij moet de
Nederlandse nationaliteit hebben en de andere die van de staat. Welke partij welke rol heeft, maakt niet uit. Heeft één partij beide en de
andere geen van beide, dan is de voorwaarde niet vervuld (`art10_34_lid2_beideBijEen`). -/
@[artikel "10:34" 2]
def art10_34_lid2_geldig (voltrokken : Datum) (voltrekker : Voltrekker) (naarRechtVanDieStaat : Bool) (partijA partijB : Partijnationaliteit)
    (vertegenwoordigdeStaat : Staat) (kennelijkOnverenigbaar : Bool) : Bool :=
  art10_34_lid2_periode voltrokken && vertegenwoordigdeStaat != nederland && voltrekker == .diplomatiekOfConsulair && naarRechtVanDieStaat &&
    ((partijA.nederlandseNationaliteit && partijB.nationaliteitVertegenwoordigdeStaat) ||
      (partijB.nederlandseNationaliteit && partijA.nationaliteitVertegenwoordigdeStaat)) &&
    (art10_6_openbareOrde vertegenwoordigdeStaat kennelijkOnverenigbaar).isSome

vereist HuwelijksVerdrag1978 art "9" voor art10_34_lid2_geldig omdat "art. 9 tweede zin van het Verdrag: een huwelijk ten overstaan van een diplomatiek of consulair ambtenaar, volgens diens recht, wordt als rechtsgeldig beschouwd, mits de voltrekking in de staat van voltrekking niet verboden is; de voorwaarde van lid 2 over de nationaliteiten en de periode is Nederlands recht"

/-- Art. 10:34 lid 3: art. 10:30 is van toepassing op huwelijken die na 15 januari 1999 ten overstaan van buitenlandse diplomatieke en
consulaire ambtenaren zijn voltrokken. Dit is de periode na die datum, en alleen voor de voltrekker die een buitenlandse diplomatieke of
consulaire ambtenaar is. Voor ieder ander verandert lid 3 niets. -/
@[artikel "10:34" 3]
def art10_34_lid3_periode (voltrokken : Datum) (voltrekker : Voltrekker) : Bool :=
  decide (Datum.nr ⟨1999, 1, 15⟩ < voltrokken.nr) && decide (voltrekker = .diplomatiekOfConsulair)

/-- Art. 10:34 lid 3 met art. 10:30: na 15 januari 1999 kan een buitenlandse diplomatieke of consulaire ambtenaar in Nederland alleen aan een huwelijk meewerken
onder de voorwaarden van art. 10:30. `none`: lid 3 zegt over dit huwelijk niets. -/
@[artikel "10:34" 3, artikel "10:30"]
def art10_34_lid3_toegelaten (voltrokken : Datum) (voltrekker : Voltrekker) (eenPartijNlNationaliteit volgensRechtVertegenwoordigdeStaat : Bool) : Option Bool :=
  if art10_34_lid3_periode voltrokken voltrekker then
    some (art10_30_toegelaten voltrekker eenPartijNlNationaliteit false volgensRechtVertegenwoordigdeStaat)
  else none

/-- **Hetzelfde huwelijk van een Nederlander en een Fransman bij de Franse consul is geldig in 1998 en niet toegelaten in 2000.** Lid 2 vraagt juist een Nederlandse
partij, art. 10:30 sluit haar uit. -/
theorem art10_34_lid2_naastLid3 :
    art10_34_lid2_geldig ⟨1998, 6, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true } { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = true ∧
    art10_34_lid3_toegelaten ⟨1998, 6, 1⟩ .diplomatiekOfConsulair true true = none ∧
    art10_34_lid3_toegelaten ⟨2000, 6, 1⟩ .diplomatiekOfConsulair true true = some false ∧
    art10_34_lid3_toegelaten ⟨2000, 6, 1⟩ .diplomatiekOfConsulair false true = some true ∧
    art10_34_lid3_toegelaten ⟨2000, 6, 1⟩ .diplomatiekOfConsulair false false = some false := by decide +kernel

/-- **Lid 2 en lid 3 sluiten elkaar uit: de periode van lid 2 is voor 15 januari 1999 en die van lid 3 erna.** -/
theorem art10_34_lid2_lid3_nietTegelijk (d : Datum) (v : Voltrekker) (h : art10_34_lid2_periode d = true) :
    art10_34_lid3_periode d v = false := by
  unfold art10_34_lid2_periode at h
  unfold art10_34_lid3_periode
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : ¬ (Datum.nr ⟨1999, 1, 15⟩ < d.nr) := fun hh => Nat.lt_asymm h.2 hh
  simp [hn]

/-- **Na 15 januari 1999 geldt art. 10:30 voor een buitenlandse diplomatieke of consulaire ambtenaar.** -/
theorem art10_34_lid3_diplomaat : art10_34_lid3_periode ⟨2000, 1, 1⟩ .diplomatiekOfConsulair = true := by
  decide +kernel

/-- **Na 15 januari 1999 geldt lid 3 niet voor de ambtenaar van de burgerlijke stand: hij valt al onder art. 10:30.** -/
theorem art10_34_lid3_ambtenaarBuiten : art10_34_lid3_periode ⟨2000, 1, 1⟩ .ambtenaarBurgerlijkeStand = false := by
  decide +kernel

/-- **Bevinding: 15 januari 1999 zelf valt onder geen van lid 2 en lid 3.** Lid 2 loopt tot 15 januari 1999 (voor), lid 3 begint na die dag.
De tekst laat de dag zelf open; zie BEVINDINGEN.md. Dit bewijs laat de gaten zien, het repareert ze niet. -/
theorem art10_34_gat15Januari1999 :
    art10_34_lid2_periode ⟨1999, 1, 15⟩ = false ∧ art10_34_lid3_periode ⟨1999, 1, 15⟩ .diplomatiekOfConsulair = false := by
  decide +kernel

/-- **Het overgangsrecht van lid 1 en de periode van lid 2 overlappen niet: wat voor 1 januari 1990 is voltrokken, valt buiten lid 2.** -/
theorem art10_34_lid1_lid2 (d : Datum) (h : art10_34_lid1_vanToepassing d = false) :
    art10_34_lid2_periode d = false := by
  have h1 : ¬ (Datum.nr ⟨1990, 1, 1⟩ < d.nr) := by
    intro hh
    simp [art10_34_lid1_vanToepassing, Nat.le_of_lt hh] at h
  simp [art10_34_lid2_periode, h1]

/-- **De dag zelf, 1 januari 1990, valt niet onder lid 2: de periode begint de dag erna.** Op die dag geldt de afdeling al wel, want lid 1
sluit alleen huwelijken van daarvoor uit; het gunstige lid 2 geldt er niet. -/
theorem art10_34_lid2_dagZelfNiet : art10_34_lid2_periode ⟨1990, 1, 1⟩ = false ∧ art10_34_lid1_vanToepassing ⟨1990, 1, 1⟩ = true ∧
    art10_34_lid1_vanToepassing ⟨1989, 12, 31⟩ = false := by
  decide +kernel

/-- **De dag erna, 2 januari 1990, valt wel onder lid 2.** -/
theorem art10_34_lid2_dagErna : art10_34_lid2_periode ⟨1990, 1, 2⟩ = true := by
  decide +kernel

/-! ## Elke voorwaarde telt -/

/-- **Elke voorwaarde van lid 2 van art. 10:34 telt, en de openbare orde van art. 10:6 gaat voor.** -/
theorem art10_34_lid2_voorwaarden :
    art10_34_lid2_geldig ⟨1985, 6, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true }
      { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair false { nederlandseNationaliteit := true }
      { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true {} { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true } {} "Frankrijk" false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true }
      { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" true = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true }
      { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = true ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true { nationaliteitVertegenwoordigdeStaat := true }
      { nederlandseNationaliteit := true } "Frankrijk" false = true ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true { nederlandseNationaliteit := true } { nationaliteitVertegenwoordigdeStaat := true } nederland false = false ∧
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .ander true { nederlandseNationaliteit := true } { nationaliteitVertegenwoordigdeStaat := true } "Frankrijk" false = false := by
  decide +kernel

/-- **Heeft één partij beide nationaliteiten en de andere geen van beide, dan geldt lid 2 niet.** Losse feiten over de partijen samen lieten
dit geval door: de Nederlandse nationaliteit en die van de vertegenwoordigde staat zaten dan bij dezelfde partij. -/
theorem art10_34_lid2_beideBijEen :
    art10_34_lid2_geldig ⟨1992, 1, 1⟩ .diplomatiekOfConsulair true
      { nederlandseNationaliteit := true, nationaliteitVertegenwoordigdeStaat := true } {} "Frankrijk" false = false := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
