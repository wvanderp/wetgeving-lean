import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 16, 19 en 20: wat curatele, bewind en mentorschap delen

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De drie maatregelen voor meerderjarigen hebben bijna gelijke regels over gronden, verzoekers, benoeming, begin, ontslag en einde. Ze staan hier naast elkaar, zodat de verschillen te bewijzen zijn; waar de tekst verschilt, heeft de regel een geval per maatregel. Wat eigen is aan elke maatregel staat in
`Curatele.lean`, `Beschermingsbewind.lean` en `Mentorschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De maatregelen ter bescherming van meerderjarigen. -/
inductive Beschermingsmaatregel where
  /-- Titel 16: persoon en vermogen. -/
  | curatele
  /-- Titel 19: (een deel van) het vermogen. -/
  | bewind
  /-- Titel 20: verzorging, verpleging, behandeling en begeleiding. -/
  | mentorschap
  deriving DecidableEq, Repr

/-! ## Gronden (art. 1:378, 1:431 en 1:450) -/

/-- Waarom iemand zijn belangen niet behoorlijk kan waarnemen. -/
@[artikel "1:378" 1, artikel "1:431" 1, artikel "1:450" 1]
inductive Beschermingsgrond where
  | toestand
  | drankOfDrugs
  | verkwistingOfSchulden
  deriving DecidableEq, Repr

/-- De gronden per maatregel. -/
@[artikel "1:378" 1, artikel "1:431" 1, artikel "1:450" 1]
def Beschermingsmaatregel.grond : Beschermingsmaatregel → Beschermingsgrond → Bool
  | .curatele, g => g == .toestand || g == .drankOfDrugs
  | .bewind, g => g == .toestand || g == .verkwistingOfSchulden
  | .mentorschap, g => g == .toestand

/-- **Alleen de lichamelijke of geestelijke toestand opent alle drie de deuren.** Schulden leiden alleen tot bewind, verslaving op zichzelf alleen tot curatele: voor een verslaafde die niet meer dan een bewind of mentor nodig heeft, moet de rechter
die verslaving als geestelijke toestand of als oorzaak van schulden kunnen zien. -/
theorem beschermingsgronden :
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .toestand) = [true, true, true] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .drankOfDrugs) = [true, false, false] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .verkwistingOfSchulden) = [false, true, false] := by decide

/-- Voor wanneer de maatregel wordt gevraagd. -/
@[artikel "1:378" 2, artikel "1:431" 2, artikel "1:431" 3, artikel "1:450" 2, artikel "1:450" 3]
inductive Beschermingsmoment where
  | nu
  /-- Voor een minderjarige, met werking vanaf zijn meerderjarigheid. -/
  | bijMeerderjarigheid
  /-- Omdat de toestand binnen afzienbare tijd wordt verwacht. -/
  | verwacht
  deriving DecidableEq, Repr

/-- Art. 1:378 lid 2, 1:431 lid 2 en 3 en 1:450 lid 2 en 3: voor wie en wanneer de maatregel op deze grond kan. Vooruit regelen vraagt dat de toestand "te verwachten is": bij de meerderjarigheid van een minderjarige voor alle drie, en "binnen afzienbare tijd" bij een
meerderjarige alleen voor bewind en mentorschap. De overige voorwaarden staan bij elke maatregel. -/
@[artikel "1:378" 2, artikel "1:431" 2, artikel "1:431" 3, artikel "1:450" 2, artikel "1:450" 3]
def Beschermingsmaatregel.kanVoor (m : Beschermingsmaatregel) (g : Beschermingsgrond) (w : Beschermingsmoment) (meerderjarig teVerwachten : Bool) : Bool := m.grond g && match w with
  | .nu => meerderjarig
  | .bijMeerderjarigheid => !meerderjarig && teVerwachten
  | .verwacht => m != .curatele && meerderjarig && teVerwachten

/-- **Voor een beginnende dementie kan alvast een bewind of mentorschap komen, geen curatele**, en ook dat alleen als de achteruitgang te verwachten is. -/
theorem maatregel_vooruit (m : Beschermingsmaatregel) (g : Beschermingsgrond) (w : Beschermingsmoment) (j : Bool) :
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.kanVoor .toestand .verwacht true true) = [false, true, true] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.kanVoor .toestand .bijMeerderjarigheid false true) = [true, true, true] ∧
      (w ≠ .nu → m.kanVoor g w j false = false) ∧ m.kanVoor g .nu false true = false := by
  refine ⟨by decide, by decide, ?_, by simp [Beschermingsmaatregel.kanVoor]⟩
  cases w <;> simp [Beschermingsmaatregel.kanVoor]

/-- Een grond van art. 1:378 lid 1 als grond voor een maatregel. -/
@[artikel "1:378" 1]
def Art1_378_Grond.alsBeschermingsgrond : Art1_378_Grond → Beschermingsgrond
  | .toestand => .toestand
  | .drankOfDrugs => .drankOfDrugs

/-- **De regels van art. 1:378 en de vergelijking hier zeggen hetzelfde**: kan de curatele volgens lid 1 of 2, dan is er een grond waarop zij op dat moment kan. -/
theorem art1_378_kanVoor (f : Curatelefeiten) : (art1_378_lid1_kan f = true → ∃ g ∈ f.gronden, Beschermingsmaatregel.curatele.kanVoor g.alsBeschermingsgrond .nu f.meerderjarig false = true) ∧
    (art1_378_lid2_kan f = true → ∃ g ∈ f.gronden, Beschermingsmaatregel.curatele.kanVoor g.alsBeschermingsgrond .bijMeerderjarigheid f.meerderjarig f.verwachtBijMeerderjarigheid = true) := by
  obtain ⟨j, gs, a, b, c, l, v⟩ := f
  cases gs with
  | nil => simp [art1_378_lid1_kan, art1_378_lid2_kan, Curatelefeiten.toestandVanLid1]
  | cons g gs =>
    constructor
    · intro h
      refine ⟨g, by simp, ?_⟩
      cases g <;> simp_all [art1_378_lid1_kan, Beschermingsmaatregel.kanVoor, Beschermingsmaatregel.grond, Art1_378_Grond.alsBeschermingsgrond]
    · intro h
      refine ⟨g, by simp, ?_⟩
      cases g <;> simp_all [art1_378_lid2_kan, Beschermingsmaatregel.kanVoor, Beschermingsmaatregel.grond, Art1_378_Grond.alsBeschermingsgrond]

/-! ## Bij welke rechter -/

/-- Art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de verzoeken die de rechter ook voor de maatregel bevoegd maken. -/
@[artikel "1:378" 3, artikel "1:431" 4, artikel "1:450" 4]
inductive Zorgzaak where
  /-- Wet zorg en dwang. -/
  | rechterlijkeMachtiging
  /-- Wet verplichte ggz. -/
  | zorgmachtiging
  /-- Wet verplichte ggz. -/
  | voortzettingCrisismaatregel
  deriving DecidableEq, Repr

/-- De voorziening die er al is of was gevraagd als bewind of mentorschap in beeld komt. -/
@[artikel "1:432" 3, artikel "1:432" 4, artikel "1:432" 5, artikel "1:451" 3, artikel "1:451" 4]
inductive Voorzaak where
  | curatele
  /-- Art. 1:91: het bestuur over goederen is aan de andere echtgenoot opgedragen. -/
  | bestuursopdracht
  deriving DecidableEq, Repr

/-- Welke rechter over het verzoek oordeelt. -/
@[artikel "1:378" 3, artikel "1:431" 4, artikel "1:432" 4, artikel "1:450" 4, artikel "1:451" 4]
inductive Beschermingsrechter where
  /-- De kantonrechter bij wie het verzoek zonder lopende voorziening thuishoort. -/
  | kantonrechter
  /-- De rechter die over de opheffing van de curatele of bestuursopdracht kan beslissen. Bij een curatele is dat ook een kantonrechter (art. 1:389 lid 2), namelijk die van de curatele; bij een bestuursopdracht de rechtbank (art. 1:91). -/
  | rechterVanOpheffing (over : Voorzaak)
  /-- De rechter bij wie een zorgzaak aanhangig is. -/
  | zorgrechter (aanhangig : Option Zorgzaak)
  deriving DecidableEq, Repr

/-- De lopende voorziening waarvan de rechter ook over deze maatregel gaat. -/
@[artikel "1:432" 4, artikel "1:432" 5, artikel "1:451" 4]
def Beschermingsmaatregel.voorgaand (m : Beschermingsmaatregel) (lopend : Option Voorzaak) : Option Voorzaak := match m with
  | .curatele => none
  | .bewind => lopend
  | .mentorschap => lopend.filter (· == .curatele)

/-- Art. 1:432 lid 4 en 5 en 1:451 lid 4: loopt er een curatele, dan gaat een verzoek om bewind of mentorschap naar de rechter die haar kan opheffen; voor bewind ook bij een bestuursopdracht. Art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de rechter bij wie een zorgzaak
aanhangig is, is "tevens" bevoegd. -/
@[artikel "1:378" 3, artikel "1:431" 4, artikel "1:432" 4, artikel "1:432" 5, artikel "1:450" 4, artikel "1:451" 4]
def Beschermingsmaatregel.bevoegd (m : Beschermingsmaatregel) (lopend : Option Voorzaak) : Beschermingsrechter → Bool
  | .zorgrechter a => a.isSome
  | .kantonrechter => m.voorgaand lopend == none
  | .rechterVanOpheffing v => m.voorgaand lopend == some v

/-- **De rechter die over een zorgmachtiging beslist, kan meteen een mentor geven**, ook aan wie onder curatele staat. Zonder zorgzaak kan dan alleen de (kanton)rechter die de curatele kan opheffen dat; een bestuursopdracht doet er alleen voor het bewind toe. -/
theorem maatregel_rechter (m : Beschermingsmaatregel) (l : Option Voorzaak) (z : Zorgzaak) : m.bevoegd l (.zorgrechter (some z)) = true ∧ m.bevoegd l (.zorgrechter none) = false ∧
    Beschermingsmaatregel.mentorschap.bevoegd (some .curatele) .kantonrechter = false ∧ Beschermingsmaatregel.mentorschap.bevoegd (some .curatele) (.rechterVanOpheffing .curatele) = true ∧
    Beschermingsmaatregel.mentorschap.bevoegd (some .bestuursopdracht) .kantonrechter = true ∧ Beschermingsmaatregel.bewind.bevoegd (some .bestuursopdracht) .kantonrechter = false := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

vereist WetZorgEnDwang voor Zorgzaak omdat "art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de rechterlijke machtiging"
vereist WetVerplichteGeestelijkeGezondheidszorg voor Zorgzaak omdat "art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de zorgmachtiging"

/-! ## Wie de maatregel kan vragen (art. 1:379, 1:432 en 1:451) -/

/-- Wie een maatregel vraagt. -/
@[artikel "1:379" 1, artikel "1:379" 2, artikel "1:432" 1, artikel "1:432" 2, artikel "1:451" 1, artikel "1:451" 2]
inductive Beschermingsverzoeker where
  | betrokkene
  /-- Echtgenoot, geregistreerde partner of andere levensgezel. -/
  | partner
  | bloedverwant (v : Verwantschap)
  | aanverwant (v : Verwantschap)
  /-- Wie met een ouder het gezag heeft (art. 1:253sa en 1:253t), of de voogd. -/
  | gezagsdragerOfVoogd
  | curator
  | bewindvoerder
  | mentor
  | openbaarMinisterie
  /-- De instelling die de betrokkene verzorgt of begeleidt. -/
  | instelling
  /-- Het college van burgemeester en wethouders van zijn woonplaats. -/
  | college
  deriving DecidableEq, Repr

/-- Bloedverwanten in de rechte lijn onbeperkt, in de zijlijn tot en met de vierde graad. -/
def verwantMagVerzoeken (v : Verwantschap) : Bool := v.rechteLijn || (v.zijlijn && v.totEnMet 4)

/-- Wie wat kan vragen. `moment = verwacht`: alleen de betrokkene zelf. `grond`: het college alleen bij verkwisting of schulden. -/
@[artikel "1:379" 1, artikel "1:379" 2, artikel "1:432" 1, artikel "1:432" 2, artikel "1:451" 1, artikel "1:451" 2]
def Beschermingsmaatregel.magVerzoeken (m : Beschermingsmaatregel) (door : Beschermingsverzoeker) (moment : Beschermingsmoment := .nu) (grond : Beschermingsgrond := .toestand) : Bool :=
  if moment == .verwacht then m != .curatele && door == .betrokkene else match door with
    | .betrokkene | .partner | .gezagsdragerOfVoogd | .openbaarMinisterie | .instelling => true
    | .bloedverwant v => verwantMagVerzoeken v
    | .aanverwant _ => false
    | .curator => m != .curatele
    | .bewindvoerder => m != .bewind
    | .mentor => m != .mentorschap
    | .college => m == .bewind && grond == .verkwistingOfSchulden

/-- **Een neef kan curatele vragen, een achterneef in de vijfde graad en een schoonzoon niet**; in de rechte lijn is er geen grens. De drie artikelen noemen alleen bloedverwanten; aanverwanten moeten via het openbaar ministerie of de instelling. -/
theorem beschermingsverzoek_familie (m : Beschermingsmaatregel) : m.magVerzoeken (.bloedverwant ⟨2, 2⟩) = true ∧ m.magVerzoeken (.bloedverwant ⟨3, 2⟩) = false ∧ m.magVerzoeken (.bloedverwant ⟨0, 5⟩) = true ∧ (∀ v, m.magVerzoeken (.aanverwant v) = false) := by cases m <;> simp [Beschermingsmaatregel.magVerzoeken] <;> decide

/-- **Wie zijn toekomst zelf wil regelen, kan dat alleen zelf**: voor een verwachte achteruitgang kan niemand anders vragen, ook het openbaar ministerie niet. Bij het bewind staat dat alleen in lid 1 ("uitsluitend"); art. 1:432 lid 2 ("voorts") herhaalt de uitzondering niet, art. 1:451 lid 2 wel. -/
theorem beschermingsverzoek_verwacht (m : Beschermingsmaatregel) (d : Beschermingsverzoeker) (h : m.magVerzoeken d .verwacht = true) : d = .betrokkene := by
  cases m <;> simp_all [Beschermingsmaatregel.magVerzoeken]

/-- **Bewind en mentorschap kan iemand vooraf voor zichzelf vragen, curatele niet.** -/
theorem beschermingsverzoek_vooraf : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.magVerzoeken .betrokkene .verwacht) = [false, true, true] := by decide

/-- Art. 1:379 lid 2, 1:432 lid 2 en 1:451 lid 2: een instelling (en het college) moet uitleggen waarom de personen van lid 1 niets deden; het openbaar ministerie niet. -/
@[artikel "1:379" 2, artikel "1:432" 2, artikel "1:451" 2]
def Beschermingsverzoeker.uitlegNodig (d : Beschermingsverzoeker) : Bool := d == .instelling || d == .college

/-- Over wie die uitleg gaat: ieder die volgens lid 1 zelf kan verzoeken, "bloedverwanten in de zijlijn in de derde en vierde graad daaronder niet begrepen". -/
@[artikel "1:379" 2, artikel "1:432" 2, artikel "1:451" 2]
def Beschermingsmaatregel.uitlegOver (m : Beschermingsmaatregel) (verzoeker over : Beschermingsverzoeker) : Bool := verzoeker.uitlegNodig && match over with
  | .openbaarMinisterie | .instelling | .college => false
  | .bloedverwant v => m.magVerzoeken over && !(v.zijlijn && decide (3 ≤ v.graad))
  | _ => m.magVerzoeken over

/-- **Het verpleeghuis moet uitleggen waarom de broer of de partner niets deed, niet waarom de neef, de oom of het openbaar ministerie niets deed**, al kan die neef het wel zelf vragen. -/
theorem uitleg_neef (m : Beschermingsmaatregel) : m.uitlegOver .instelling (.bloedverwant ⟨1, 1⟩) = true ∧ m.uitlegOver .instelling (.bloedverwant ⟨2, 2⟩) = false ∧ m.magVerzoeken (.bloedverwant ⟨2, 2⟩) = true ∧
    m.uitlegOver .openbaarMinisterie (.bloedverwant ⟨1, 1⟩) = false ∧ m.uitlegOver .instelling (.bloedverwant ⟨0, 4⟩) = true ∧ m.uitlegOver .instelling (.bloedverwant ⟨1, 2⟩) = false ∧ m.uitlegOver .instelling .openbaarMinisterie = false ∧ m.uitlegOver .instelling .partner = true := by cases m <;> decide

/-- Wat de rechter over de curatele of bestuursopdracht beslist. -/
@[artikel "1:432" 3, artikel "1:432" 4, artikel "1:432" 5, artikel "1:451" 3, artikel "1:451" 4]
inductive Voorzaakbeslissing where
  | verleend
  /-- Het verzoek om curatele of om een bestuursopdracht is afgewezen. -/
  | afgewezen
  | opgeheven
  | opheffingGeweigerd
  deriving DecidableEq, Repr

/-- Wanneer de rechter ambtshalve een andere maatregel kan instellen: "bij afwijzing onderscheidenlijk bij inwilliging" van het verzoek om curatele of om opheffing daarvan. Voor bewind geldt dat ook bij een bestuursopdracht (art. 1:432 lid 5), voor mentorschap niet; curatele kan nooit
ambtshalve. -/
@[artikel "1:432" 3, artikel "1:432" 4, artikel "1:432" 5, artikel "1:451" 3, artikel "1:451" 4]
def Beschermingsmaatregel.ambtshalve (m : Beschermingsmaatregel) (over : Voorzaak) (b : Voorzaakbeslissing) : Bool := (b == .afgewezen || b == .opgeheven) && match m with
  | .curatele => false
  | .bewind => true
  | .mentorschap => over == .curatele

/-- **Verleent de rechter de bestuursopdracht, dan kan hij er niet uit zichzelf een bewind bij geven**; wijst hij haar af, dan wel. Een mentorschap volgt nooit uit een zaak over een bestuursopdracht. -/
theorem ambtshalve_bestuursopdracht (m : Beschermingsmaatregel) (v : Voorzaak) (b : Voorzaakbeslissing) : m.ambtshalve v .verleend = false ∧ m.ambtshalve v .opheffingGeweigerd = false ∧
    Beschermingsmaatregel.bewind.ambtshalve .bestuursopdracht .afgewezen = true ∧ Beschermingsmaatregel.mentorschap.ambtshalve .curatele .opgeheven = true ∧
    Beschermingsmaatregel.mentorschap.ambtshalve .bestuursopdracht b = false ∧ Beschermingsmaatregel.curatele.ambtshalve v b = false := by
  cases m <;> cases v <;> cases b <;> decide

/-- Van wie een beslissing over een lopende maatregel uitgaat. -/
@[artikel "1:385" 1, artikel "1:389" 2, artikel "1:389" 3, artikel "1:448" 2, artikel "1:449" 2, artikel "1:449" 3, artikel "1:461" 2, artikel "1:462" 2, artikel "1:462" 3]
inductive Initiatief where
  | ambtshalve
  /-- De curator, bewindvoerder of mentor zelf. -/
  | beschermer
  /-- De ander, als er twee zijn benoemd. -/
  | medebeschermer
  /-- Iemand die de maatregel zou kunnen vragen (art. 1:379, 1:432 lid 1 en 2 en 1:451 lid 1 en 2). -/
  | verzoeker (d : Beschermingsverzoeker)
  deriving DecidableEq, Repr

/-- Kan het van hem uitgaan? `g`: de grond van de maatregel, die telt voor het college. Een vertegenwoordiger kan over zijn eigen maatregel meepraten, al kon hij haar niet vragen. -/
@[artikel "1:389" 2, artikel "1:449" 2, artikel "1:462" 2, artikel "1:453a" 2]
def Initiatief.mag (i : Initiatief) (m : Beschermingsmaatregel) (g : Beschermingsgrond) : Bool := match i with
  | .ambtshalve | .beschermer | .medebeschermer => true
  | .verzoeker d => m.magVerzoeken d .nu g

/-! ## Benoeming (art. 1:383, 1:435 en 1:452) -/

/-- Hoeveel van een aantal stemmen of zetels de instelling en haar leiding, "alleen of samen", in handen hebben. -/
@[artikel "1:383" 5, artikel "1:435" 6, artikel "1:452" 6]
structure Zeggenschap where
  inHanden : Nat := 0
  totaal : Nat := 0
  deriving DecidableEq, Repr

/-- "Meer dan de helft." -/
@[artikel "1:383" 5, artikel "1:435" 6, artikel "1:452" 6]
def Zeggenschap.meerDanHelft (z : Zeggenschap) : Bool := decide (z.totaal < 2 * z.inHanden)

/-- Wat iemand te maken heeft met de instelling die de betrokkene verzorgt of begeleidt (art. 1:383 lid 5 onder e en f, 1:435 lid 6 onder h en i, 1:452 lid 6 onder d en e). -/
@[artikel "1:383" 5, artikel "1:435" 6, artikel "1:452" 6]
structure Instellingsband where
  /-- Hij hoort bij de leiding of het personeel. -/
  leidingOfPersoneel : Bool := false
  /-- 1°: de stemmen in de algemene vergadering van deze rechtspersoon. -/
  stemmen : Zeggenschap := {}
  /-- 1°: de bestuurders die de instelling kan benoemen of ontslaan. -/
  bestuurders : Zeggenschap := {}
  /-- 1°: hetzelfde voor de commissarissen. -/
  commissarissen : Zeggenschap := {}
  /-- 2°: het nummer van de groep van art. 2:24b waarin hij zit. -/
  groepPersoon : Option Nat := none
  groepInstelling : Option Nat := none
  /-- 3°: zijn bestuurder hoort ook bij de leiding of het personeel van de instelling. -/
  gedeeldeBestuurder : Bool := false
  deriving DecidableEq, Repr

/-- Hoort hij bij de instelling of is hij er op een van de drie manieren mee verbonden? -/
@[artikel "1:383" 5, artikel "1:435" 6, artikel "1:452" 6]
def Instellingsband.verbonden (i : Instellingsband) : Bool :=
  i.leidingOfPersoneel || i.stemmen.meerDanHelft || i.bestuurders.meerDanHelft || i.commissarissen.meerDanHelft || art2_24b_groepsmaatschappijen i.groepPersoon i.groepInstelling || i.gedeeldeBestuurder

/-- Waarover een AMvB kwaliteitseisen stelt (lid 7). -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
inductive Kwaliteitseis where
  | bedrijfsvoering
  | scholing
  /-- "De werving, de scholing en begeleiding van en het toezicht op" wie voor hem werkt. -/
  | personeel
  deriving DecidableEq, Repr

/-- Wie als curator of bewindvoerder geen accountantsverklaring overlegt (art. 1:383 lid 9 en 1:435 lid 9). -/
@[artikel "1:383" 9, artikel "1:435" 9]
inductive VrijgesteldBeroep where
  | bank
  | notaris
  | gerechtsdeurwaarder
  | accountant
  deriving DecidableEq, Repr

/-- Hoe iemand die voor meer mensen optreedt zijn werk heeft ingericht. -/
@[artikel "1:383" 7, artikel "1:383" 9, artikel "1:435" 7, artikel "1:435" 9, artikel "1:452" 7]
structure Beschermerskantoor where
  /-- Aan welke eisen van de AMvB (niet in Lean) hij voldoet. -/
  voldoetAan : List Kwaliteitseis := []
  /-- Hij laat zijn taken ook door anderen uitoefenen. -/
  heeftPersoneel : Bool := false
  /-- Art. 1:386 lid 3 en 1:436 lid 4: hij heeft de rekeningen geopend die hij moest openen en gebruikt ze zoals het hoort. -/
  eigenRekeningen : Bool := false
  /-- Hij voert de administratie van art. 3:15i. -/
  administratie : Bool := false
  beroep : Option VrijgesteldBeroep := none
  /-- De eisen waarvan een AMvB zijn beroep vrijstelt (lid 9, tweede zin). -/
  vrijgesteldBijAMvB : List Kwaliteitseis := []
  deriving DecidableEq, Repr

/-- Iemand die curator, bewindvoerder of mentor wil worden. -/
@[artikel "1:383" 5, artikel "1:383" 6, artikel "1:383" 7, artikel "1:435" 6, artikel "1:435" 7, artikel "1:452" 6, artikel "1:452" 7]
structure Beschermer where
  bereid : Bool := true
  /-- Het oordeel van de rechter over zijn geschiktheid. -/
  geschikt : Bool := true
  /-- Een rechtspersoon, en of die volledige rechtsbevoegdheid heeft; `none`: een natuurlijk persoon. -/
  rechtspersoonMetVolledigeRechtsbevoegdheid : Option Bool := none
  /-- Partner, ouder, kind, broer of zus (art. 1:383 lid 3). -/
  naaste : Bool := false
  handelingsonbekwaam : Bool := false
  onderMentorschap : Bool := false
  /-- Bewindvoerder van de betrokkene in diens schuldsanering (art. 287 lid 3 Faillissementswet). -/
  schuldsaneringsbewindvoerder : Bool := false
  /-- "Een direct betrokken of behandelend hulpverlener". -/
  hulpverlener : Bool := false
  instelling : Instellingsband := {}
  /-- Een of meer van zijn eigen goederen staan onder een bewind van titel 19; een testamentair bewind telt niet. -/
  goederenOnderBewind : Bool := false
  failliet : Bool := false
  inSchuldsanering : Bool := false
  /-- Voor hoeveel mensen hij al curator, bewindvoerder of mentor is, deze meegeteld. -/
  aantalPersonen : Nat := 1
  /-- Hoe hij werkt, voor de eisen van lid 7. -/
  kantoor : Beschermerskantoor := {}
  deriving DecidableEq, Repr

/-- Eigen financiële problemen. -/
@[artikel "1:383" 6, artikel "1:435" 6]
def Beschermer.financieelOnbekwaam (b : Beschermer) : Bool := b.goederenOnderBewind || b.failliet || b.inSchuldsanering

/-- De uitsluitingen. Voor het bewind sluiten eigen financiële problemen altijd uit; voor de curatele niet bij een naaste als de medecurator het vermogen beheert; voor het mentorschap noemt art. 1:452 lid 6 ze niet. -/
@[artikel "1:383" 5, artikel "1:383" 6, artikel "1:435" 6, artikel "1:452" 6]
def Beschermingsmaatregel.uitgesloten (m : Beschermingsmaatregel) (b : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool :=
  b.handelingsonbekwaam || b.onderMentorschap || b.hulpverlener || b.instelling.verbonden || match m with
    | .curatele => b.schuldsaneringsbewindvoerder || (b.financieelOnbekwaam && !(b.naaste && medecuratorVoertBewind))
    | .bewind => b.schuldsaneringsbewindvoerder || b.financieelOnbekwaam
    | .mentorschap => false

/-- Art. 1:383 lid 7, 1:435 lid 7 en 1:452 lid 7: wie voor drie of meer mensen optreedt en geen naaste is, moet aan de kwaliteitseisen en verplichtingen voldoen. "Ten behoeve van drie of meer personen ... is" is gelezen met de nieuwe benoeming meegeteld; strikt gelezen telt alleen
wie al is benoemd, en geldt de eis pas bij de vierde. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
def Beschermer.kwaliteitseisen (b : Beschermer) : Bool := !b.naaste && decide (3 ≤ b.aantalPersonen)

/-- De verplichtingen die lid 7 naast de kwaliteitseisen noemt. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
inductive Kantoorplicht where
  /-- Art. 1:386 lid 3 en 1:436 lid 4: een eigen bankrekening voor de betrokkene. -/
  | eigenRekening
  /-- Art. 3:15i: een administratie. -/
  | administratie
  deriving DecidableEq, Repr

/-- De curator en bewindvoerder hebben ze allebei, de mentor alleen de administratie. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
def Beschermingsmaatregel.kantoorplichten : Beschermingsmaatregel → List Kantoorplicht
  | .curatele | .bewind => [.eigenRekening, .administratie]
  | .mentorschap => [.administratie]

/-- Lid 7: is dit kantoor in orde? De eis over personeel geldt "voor zover van toepassing". Art. 1:383 lid 9 en 1:435 lid 9, tweede zin: een AMvB kan de genoemde beroepen van eisen vrijstellen, niet van de verplichtingen; voor mentoren ontbreekt dat. -/
@[artikel "1:383" 7, artikel "1:383" 9, artikel "1:435" 7, artikel "1:435" 9, artikel "1:452" 7]
def Beschermingsmaatregel.kantoorVoldoet (m : Beschermingsmaatregel) (k : Beschermerskantoor) : Bool :=
  ([Kwaliteitseis.bedrijfsvoering, .scholing] ++ if k.heeftPersoneel then [Kwaliteitseis.personeel] else []).all (fun (e : Kwaliteitseis) => k.voldoetAan.contains e || (m != .mentorschap && k.beroep.isSome && k.vrijgesteldBijAMvB.contains e)) &&
    m.kantoorplichten.all fun p => match p with
      | .eigenRekening => k.eigenRekeningen
      | .administratie => k.administratie

/-- De eisen "om curator [bewindvoerder, mentor] te kunnen worden": niet uitgesloten, een rechtspersoon met volledige rechtsbevoegdheid, en bij drie of meer mensen een kantoor dat in orde is. -/
@[artikel "1:383" 4, artikel "1:383" 5, artikel "1:383" 6, artikel "1:383" 7, artikel "1:435" 5, artikel "1:435" 6, artikel "1:435" 7, artikel "1:452" 5, artikel "1:452" 6, artikel "1:452" 7]
def Beschermingsmaatregel.voldoetAanEisen (m : Beschermingsmaatregel) (b : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool :=
  !m.uitgesloten b medecuratorVoertBewind && b.rechtspersoonMetVolledigeRechtsbevoegdheid.getD true && (!b.kwaliteitseisen || m.kantoorVoldoet b.kantoor)

/-- Art. 1:383 lid 1, 1:435 lid 1 en 1:452 lid 1: de rechter kijkt ook of hij bereid en geschikt is. -/
@[artikel "1:383" 1, artikel "1:435" 1, artikel "1:452" 1]
def Beschermingsmaatregel.benoembaar (m : Beschermingsmaatregel) (b : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool := b.bereid && b.geschikt && m.voldoetAanEisen b medecuratorVoertBewind

/-- **Een failliete zoon kan mentor zijn, nooit bewindvoerder, en curator alleen naast iemand die het geld beheert.** -/
theorem benoeming_faillieteZoon :
    let z : Beschermer := { naaste := true, failliet := true }
    Beschermingsmaatregel.mentorschap.benoembaar z = true ∧ Beschermingsmaatregel.bewind.benoembaar z true = false ∧
      Beschermingsmaatregel.curatele.benoembaar z = false ∧ Beschermingsmaatregel.curatele.benoembaar z true = true := by decide

/-- **De behandelend arts en het personeel van de zorginstelling kunnen nooit worden benoemd**, ook niet als zij familie zijn. -/
theorem benoeming_hulpverlener (m : Beschermingsmaatregel) (b : Beschermer) (c : Bool) (h : b.hulpverlener = true ∨ b.instelling.leidingOfPersoneel = true) : m.benoembaar b c = false := by
  rcases h with h | h <;> simp [Beschermingsmaatregel.benoembaar, Beschermingsmaatregel.voldoetAanEisen, Beschermingsmaatregel.uitgesloten, Instellingsband.verbonden, h]

/-- **Benoemt de instelling precies de helft van het bestuur van een stichting, dan kan die stichting nog curator worden; bij één bestuurder meer niet.** Zitten zij in dezelfde groep (art. 2:24b) of delen zij een bestuurder, dan ook niet. -/
theorem benoeming_helftBestuur (m : Beschermingsmaatregel) :
    let s (i : Instellingsband) : Beschermer := { rechtspersoonMetVolledigeRechtsbevoegdheid := some true, instelling := i }
    m.benoembaar (s { bestuurders := ⟨2, 4⟩ }) = true ∧ m.benoembaar (s { bestuurders := ⟨3, 4⟩ }) = false ∧ m.benoembaar (s { stemmen := ⟨50, 100⟩, commissarissen := ⟨1, 2⟩ }) = true ∧
      m.benoembaar (s { stemmen := ⟨51, 100⟩ }) = false ∧ m.benoembaar (s { commissarissen := ⟨2, 3⟩ }) = false ∧
      m.benoembaar (s { groepPersoon := some 7, groepInstelling := some 7 }) = false ∧ m.benoembaar (s { groepPersoon := some 7, groepInstelling := some 8 }) = true ∧
      m.benoembaar (s { gedeeldeBestuurder := true }) = false := by cases m <;> decide

/-- **Wie niet wil, wordt niet benoemd, en een informele vereniging ook niet**: die mist volledige rechtsbevoegdheid. -/
theorem benoeming_bereid (m : Beschermingsmaatregel) (b : Beschermer) (c : Bool) : m.benoembaar { b with bereid := false } c = false ∧ m.benoembaar { b with geschikt := false } c = false ∧
    m.benoembaar { b with rechtspersoonMetVolledigeRechtsbevoegdheid := some false } c = false := by
  simp [Beschermingsmaatregel.benoembaar, Beschermingsmaatregel.voldoetAanEisen]

/-- **Een kantoor zonder eigen rekening per klant kan mentor zijn, maar geen curator of bewindvoerder.** Wie personeel heeft, moet ook daarvoor aan de eisen voldoen. -/
theorem benoeming_kantoor :
    let k : Beschermerskantoor := { voldoetAan := [.bedrijfsvoering, .scholing], administratie := true }
    let b (k : Beschermerskantoor) : Beschermer := { aantalPersonen := 50, kantoor := k }
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.benoembaar (b k)) = [false, false, true] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.benoembaar (b { k with eigenRekeningen := true })) = [true, true, true] ∧
      Beschermingsmaatregel.mentorschap.benoembaar (b { k with heeftPersoneel := true }) = false ∧
      Beschermingsmaatregel.mentorschap.benoembaar (b { k with administratie := false }) = false := by decide

/-- **Een AMvB kan een notaris van de scholingseis vrijstellen als hij curator wordt, niet als hij mentor wordt.** -/
theorem benoeming_notaris : let b : Beschermer := { aantalPersonen := 3, kantoor := { voldoetAan := [.bedrijfsvoering], beroep := some .notaris, vrijgesteldBijAMvB := [.scholing], eigenRekeningen := true, administratie := true } }
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.benoembaar b) = [true, true, false] ∧
      Beschermingsmaatregel.curatele.benoembaar { b with kantoor := { b.kantoor with beroep := none } } = false := by decide

/-- Art. 1:383 lid 7, 1:435 lid 7 en 1:452 lid 7: wie onder lid 7 valt, voert de administratie van art. 3:15i, ook als hij een rechtspersoon is; art. 2:10 geldt daar dan naast. `.geen`: lid 7 legt hem niets op. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
def Beschermer.administratieplicht (b : Beschermer) : Administratieplichtige := if b.kwaliteitseisen then .bedrijfOfBeroep else .geen

/-- **Een kantoor met drie cliënten bewaart zijn administratie zeven jaar, een dochter die alleen voor haar vader zorgt hoeft dat niet.** -/
theorem beschermer_bewaart (b : Beschermer) : (b.kwaliteitseisen = true → art2_10_bewaarjaren b.administratieplicht = some 7) ∧ (b.naaste = true ∨ b.aantalPersonen < 3 → art2_10_bewaarjaren b.administratieplicht = none) := by
  constructor
  · intro h; simp [Beschermer.administratieplicht, h, art2_10_bewaarjaren]
  · rintro (h | h)
    · simp [Beschermer.administratieplicht, Beschermer.kwaliteitseisen, h, art2_10_bewaarjaren]
    · simp [Beschermer.administratieplicht, Beschermer.kwaliteitseisen, Nat.not_le.2 h, art2_10_bewaarjaren]

/-- Wie voorrang heeft bij de benoeming. -/
@[artikel "1:383" 2, artikel "1:383" 3, artikel "1:435" 3, artikel "1:435" 4, artikel "1:452" 3, artikel "1:452" 4]
inductive Benoemingsvoorkeur where
  | doorBetrokkeneGewenst
  | partner
  | ouderKindBroerOfZus
  | ander
  deriving DecidableEq, Repr

/-- Wie voor de benoeming in beeld zijn. -/
@[artikel "1:383" 2, artikel "1:383" 3, artikel "1:435" 3, artikel "1:435" 4, artikel "1:452" 3, artikel "1:452" 4]
structure Benoemingskandidaten where
  /-- Voor wie de betrokkene een "uitdrukkelijke voorkeur" heeft. -/
  gewenst : Option Beschermer := none
  /-- "Gegronde redenen" verzetten zich tegen die benoeming. -/
  redenenTegenWens : Bool := false
  /-- Zijn echtgenoot, geregistreerde partner of andere levensgezel. -/
  partner : Option Beschermer := none
  /-- Zijn ouders, kinderen, broers en zussen. -/
  naasteFamilie : List Beschermer := []
  deriving DecidableEq, Repr

/-- De volgorde: de uitdrukkelijke wens van de betrokkene, tenzij gegronde redenen zich verzetten; dan de partner; dan naaste familie. Wie niet kan worden benoemd, telt niet mee, en dan is de volgende aan de beurt; andere lezing: heeft hij een partner die niet kan, dan krijgt de
familie geen voorkeur. -/
@[artikel "1:383" 2, artikel "1:383" 3, artikel "1:435" 3, artikel "1:435" 4, artikel "1:452" 3, artikel "1:452" 4]
def Beschermingsmaatregel.benoemingsvolgorde (m : Beschermingsmaatregel) (k : Benoemingskandidaten) (medecuratorVoertBewind : Bool := false) : Benoemingsvoorkeur :=
  let kan (b : Beschermer) := m.benoembaar b medecuratorVoertBewind
  if k.gewenst.any kan && !k.redenenTegenWens then .doorBetrokkeneGewenst else if k.partner.any kan then .partner else if k.naasteFamilie.any kan then .ouderKindBroerOfZus else .ander

/-- **Wil iemand zijn eigen huisarts als mentor, dan wordt het zijn partner; is die failliet, dan voor een bewind zijn dochter.** Is er geen wens, geen partner of geen familie, dan telt die stap niet; van twee kinderen hoeft er maar een te kunnen. -/
theorem benoemingsvolgorde_huisarts : let k : Benoemingskandidaten := { gewenst := some { hulpverlener := true }, partner := some { naaste := true, failliet := true }, naasteFamilie := [{ naaste := true }] }
    Beschermingsmaatregel.mentorschap.benoemingsvolgorde k = .partner ∧ Beschermingsmaatregel.bewind.benoemingsvolgorde k = .ouderKindBroerOfZus ∧
      Beschermingsmaatregel.bewind.benoemingsvolgorde { k with gewenst := some {} } = .doorBetrokkeneGewenst ∧
      Beschermingsmaatregel.bewind.benoemingsvolgorde { k with gewenst := some {}, redenenTegenWens := true } = .ouderKindBroerOfZus ∧
      Beschermingsmaatregel.mentorschap.benoemingsvolgorde { k with gewenst := none } = .partner ∧ Beschermingsmaatregel.mentorschap.benoemingsvolgorde { k with gewenst := none, partner := none } = .ouderKindBroerOfZus ∧
      Beschermingsmaatregel.mentorschap.benoemingsvolgorde {} = .ander ∧ Beschermingsmaatregel.bewind.benoemingsvolgorde { naasteFamilie := [{ naaste := true, failliet := true }, { naaste := true }] } = .ouderKindBroerOfZus := by decide

/-- Art. 1:383 lid 3, 1:435 lid 4 en 1:452 lid 4, derde zin: krijgt de betrokkene na de benoeming een echtgenoot, partner of levensgezel, dan kan "ieder van hen" vragen dat die in de plaats komt. De nieuwe partner moet benoembaar zijn (bij curatele ook met
eigen geldproblemen, als de medecurator het vermogen beheert, lid 6); art. 1:383 lid 3 zegt nog eens dat hij niet zelf onder curatele mag staan. -/
@[artikel "1:383" 3, artikel "1:435" 4, artikel "1:452" 4]
def Beschermingsmaatregel.partnerInDePlaats (m : Beschermingsmaatregel) (verzoeker : Beschermingsverzoeker) (partnerSindsBenoeming : Bool) (partner : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool :=
  partnerSindsBenoeming && (verzoeker == .betrokkene || verzoeker == .partner) && m.benoembaar partner medecuratorVoertBewind

/-- **Ook de betrokkene zelf kan na zijn huwelijk vragen om zijn man of vrouw als curator**; zijn zoon kan dat niet. -/
theorem partnerInDePlaats_wie (m : Beschermingsmaatregel) (v : Verwantschap) : m.partnerInDePlaats .betrokkene true { naaste := true } = true ∧ m.partnerInDePlaats .partner true { naaste := true } = true ∧
    m.partnerInDePlaats (.bloedverwant v) true { naaste := true } = false ∧ m.partnerInDePlaats .betrokkene true { naaste := true, handelingsonbekwaam := true } = false ∧
    m.partnerInDePlaats .betrokkene false { naaste := true } = false := by
  refine ⟨?_, ?_, by simp [Beschermingsmaatregel.partnerInDePlaats], ?_, by simp [Beschermingsmaatregel.partnerInDePlaats]⟩ <;> cases m <;> decide

/-- **Een failliete echtgenoot kan een van twee curatoren opvolgen als de ander het vermogen beheert**, anders niet, en bij een bewind nooit. -/
theorem partnerInDePlaats_failliet : let p : Beschermer := { naaste := true, failliet := true }
    Beschermingsmaatregel.curatele.partnerInDePlaats .partner true p true = true ∧ Beschermingsmaatregel.curatele.partnerInDePlaats .partner true p = false ∧
      Beschermingsmaatregel.bewind.partnerInDePlaats .partner true p true = false := by decide

/-- Art. 1:435 lid 2 en 1:452 lid 2: "zo nodig" een tijdelijke bewindvoerder of mentor. Bij curatele noemt de wet die niet; daar is er de provisionele bewindvoerder (art. 1:380). -/
@[artikel "1:435" 2, artikel "1:452" 2]
def Beschermingsmaatregel.tijdelijkeBenoeming (m : Beschermingsmaatregel) (nodig : Bool) : Bool := m != .curatele && nodig


/-- De stukken die een beroepsmatige vertegenwoordiger overlegt. -/
@[artikel "1:383" 8, artikel "1:383" 9, artikel "1:435" 8, artikel "1:435" 9, artikel "1:452" 8]
inductive Kwaliteitsstuk where
  /-- Onder a: eigen verklaring dat hij voldoet. -/
  | eigenVerklaring
  /-- Onder b: verslag van een accountant (bij een mentor ook van een deskundige). -/
  | verslag
  /-- Onder c: verklaring van een accountant bij de balans of jaarrekening. -/
  | accountantsverklaring
  deriving DecidableEq, Repr

/-- Hoeveel maanden een eerder overgelegd stuk volstaat: twaalf, maar voor de accountantsverklaring van een mentor 24. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
def Beschermingsmaatregel.stukGeldigMaanden (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) : Nat := if m == .mentorschap && s == .accountantsverklaring then 24 else 12

/-- Welke stukken "de persoon, bedoeld in het zevende lid" overlegt; een ander niets. Art. 1:383 lid 9 en 1:435 lid 9: banken, notarissen, gerechtsdeurwaarders en accountants geen accountantsverklaring; voor mentoren ontbreekt die vrijstelling. -/
@[artikel "1:383" 8, artikel "1:383" 9, artikel "1:435" 8, artikel "1:435" 9, artikel "1:452" 8]
def Beschermingsmaatregel.vereisteStukken (m : Beschermingsmaatregel) (b : Beschermer) : List Kwaliteitsstuk :=
  if !b.kwaliteitseisen then [] else [.eigenVerklaring, .verslag] ++ if m != .mentorschap && b.kantoor.beroep.isSome then [] else [.accountantsverklaring]

/-- Welke stukken samen al moeten zijn overgelegd om van dit stuk te zijn vrijgesteld: bij curatele en bewind "de verklaringen en het verslag"; bij mentorschap de eigen verklaring en het verslag samen, en de accountantsverklaring apart. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
def Beschermingsmaatregel.samenOvergelegd (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) : List Kwaliteitsstuk :=
  if m != .mentorschap then [.eigenVerklaring, .verslag, .accountantsverklaring] else if s == .accountantsverklaring then [.accountantsverklaring] else [.eigenVerklaring, .verslag]

/-- Moet hij dit stuk bij deze benoeming overleggen? Niet als hij aantoont dat de rechter het in de twaalf (of 24) "maanden voorafgaande aan zijn benoeming" al kreeg. `eerder`: wat hij overlegde, en wanneer. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
def Beschermingsmaatregel.stukNodig (m : Beschermingsmaatregel) (b : Beschermer) (s : Kwaliteitsstuk) (benoeming : Dag) (eerder : List (Kwaliteitsstuk × Dag) := []) : Bool :=
  (m.vereisteStukken b).contains s && !((m.samenOvergelegd s).filter (m.vereisteStukken b).contains).all fun x =>
    eerder.any fun (y, d) => y == x && decide (d < benoeming) && decide (benoeming ≤ Kalender.maandenLater d (m.stukGeldigMaanden x))

/-- **Een zoon die alleen zijn moeder helpt, legt nooit iets over**, hoe vaak hij ook wordt benoemd. -/
theorem stukNodig_zoon (m : Beschermingsmaatregel) (b : Beschermer) (s : Kwaliteitsstuk) (d : Dag) (e : List (Kwaliteitsstuk × Dag)) (h : b.naaste = true ∨ b.aantalPersonen < 3) : m.stukNodig b s d e = false := by
  have k : b.kwaliteitseisen = false := by rcases h with h | h <;> simp [Beschermer.kwaliteitseisen, h]
  simp [Beschermingsmaatregel.stukNodig, Beschermingsmaatregel.vereisteStukken, k]

/-- **Een kantoor dat vijf maanden geleden alles overlegde, is vrijgesteld; miste er toen één stuk, dan voor curatele van niets, maar voor een mentorschap alleen dat stuk.** Stukken van de dag van de benoeming zelf gingen er niet aan vooraf. Een jaar en een dag later telt alleen de accountantsverklaring van een mentor nog. Art. 1:452 lid 8 noemt de
stukken daarbij "bedoeld in het zevende lid"; zij staan in lid 8 zelf. -/
@[verkeerdeVerwijzing in "1:452" lid 8, staat "1:452" lid 7, bedoeld "1:452" lid 8]
theorem stukNodig_eerder : let b : Beschermer := { aantalPersonen := 20 }
    let n (j mnd dg : Nat) : Dag := Datum.nr ⟨j, mnd, dg⟩
    let alle : List (Kwaliteitsstuk × Dag) := [.eigenVerklaring, .verslag, .accountantsverklaring].map (·, n 2025 3 1)
    let nodig (m : Beschermingsmaatregel) (op : Dag) (e : List (Kwaliteitsstuk × Dag)) := [Kwaliteitsstuk.eigenVerklaring, .verslag, .accountantsverklaring].map fun s => m.stukNodig b s op e
    nodig .curatele (n 2025 8 1) alle = [false, false, false] ∧ nodig .curatele (n 2025 8 1) (alle.take 2) = [true, true, true] ∧ nodig .mentorschap (n 2025 8 1) (alle.take 2) = [false, false, true] ∧
      nodig .bewind (n 2026 3 1) alle = [false, false, false] ∧ nodig .bewind (n 2026 3 2) alle = [true, true, true] ∧ nodig .mentorschap (n 2026 3 2) alle = [true, true, false] ∧ nodig .curatele (n 2025 3 1) alle = [true, true, true] := by decide +kernel

/-- **Een notaris hoeft als curator of bewindvoerder geen accountantsverklaring over te leggen, als mentor wel.** -/
theorem stukNodig_notaris (d : Dag) : let b : Beschermer := { aantalPersonen := 3, kantoor := { beroep := some .notaris } }
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.stukNodig b .accountantsverklaring d) = [false, false, true] := by
  simp only [List.map]; rfl

/-! ## Twee vertegenwoordigers (art. 1:383 lid 10, 1:437, 1:447 lid 2 en 1:452 lid 9) -/

/-- Hoeveel er kunnen worden benoemd: een, of twee "tenzij gegronde redenen zich tegen zodanige benoeming verzetten". -/
@[artikel "1:383" 10, artikel "1:437" 1, artikel "1:452" 9]
def aantalBeschermersMogelijk (aantal : Nat) (gegrondeRedenenTegenTwee : Bool) : Bool := aantal == 1 || (aantal == 2 && !gegrondeRedenenTegenTwee)

/-- Wat de rechter over de samenwerking van twee vertegenwoordigers bepaalde. -/
@[artikel "1:383" 10, artikel "1:437" 2, artikel "1:452" 9]
inductive BeschermersSamen where
  | nietsBepaald
  /-- Een taakverdeling; `taakVanDeze`: de handeling hoort bij de taak van wie nu handelt. -/
  | taakverdeling (taakVanDeze : Bool)
  /-- Iets anders, zoals dat zij alleen samen mogen handelen. -/
  | anders (magAlleen : Bool)
  deriving DecidableEq, Repr

/-- Kan een van twee alleen handelen? Ja, behalve buiten zijn deel van een taakverdeling. Bij bewind kan de rechter ook "anders" bepalen; bij curatele en mentorschap noemt de wet alleen de taakverdeling. -/
@[artikel "1:383" 10, artikel "1:437" 2, artikel "1:452" 9]
def Beschermingsmaatregel.mederBevoegd (m : Beschermingsmaatregel) : BeschermersSamen → Bool
  | .nietsBepaald => true
  | .taakverdeling vanDeze => vanDeze
  | .anders magAlleen => m != .bewind || magAlleen

/-- De verzoeker die bij deze maatregel de vertegenwoordiger is. -/
def Beschermingsmaatregel.vertegenwoordiger : Beschermingsmaatregel → Beschermingsverzoeker
  | .curatele => .curator
  | .bewind => .bewindvoerder
  | .mentorschap => .mentor

/-- Wie bij onenigheid tussen de twee de kantonrechter kan laten beslissen: een van hen, of de instelling die de betrokkene verzorgt of begeleidt. -/
@[artikel "1:383" 10, artikel "1:437" 3, artikel "1:452" 9]
def Beschermingsmaatregel.magGeschilVoorleggen (m : Beschermingsmaatregel) (d : Beschermingsverzoeker) : Bool := d == m.vertegenwoordiger || d == .instelling

/-- **Twee curatoren kunnen elk alleen tekenen, en de betrokkene kan hun ruzie niet voorleggen**; drie kan nooit. Alleen bij bewind kan de rechter bepalen dat zij alles samen doen. -/
theorem tweeBeschermers (m : Beschermingsmaatregel) (n : Nat) (r : Bool) : m.mederBevoegd .nietsBepaald = true ∧ m.mederBevoegd (.taakverdeling false) = false ∧ (m.mederBevoegd (.anders false) = false ↔ m = .bewind) ∧
    m.magGeschilVoorleggen .betrokkene = false ∧ m.magGeschilVoorleggen .instelling = true ∧ aantalBeschermersMogelijk 2 true = false ∧ aantalBeschermersMogelijk 2 false = true ∧ aantalBeschermersMogelijk (n + 3) r = false := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, by simp [aantalBeschermersMogelijk]⟩ <;> cases m <;> decide

/-- Art. 1:380 lid 5, 1:386 lid 1, 1:447 lid 1 en 1:460 lid 2: de vertegenwoordiger heeft recht op beloning "overeenkomstig de regels" van een ministeriële regeling (niet in Lean); wat hij meer vraagt, is niet verschuldigd. In hele euro's. -/
@[artikel "1:380" 5, artikel "1:386" 1, artikel "1:447" 1, artikel "1:460" 2]
def beschermersbeloning (gevraagd volgensRegeling : Nat) : Nat := min gevraagd volgensRegeling

/-- Hoe het loon over meer vertegenwoordigers wordt verdeeld. De kantonrechter kan de verdeling vaststellen als hij een geschil beslist; voor het bewind geeft art. 1:447 lid 2 anders de maatstaf: "in evenredigheid met de betekenis" van ieders werk. `none`: de wet zegt het niet. Naar
beneden afgerond. -/
@[artikel "1:383" 10, artikel "1:437" 3, artikel "1:447" 2, artikel "1:452" 9]
def Beschermingsmaatregel.loonverdeling (m : Beschermingsmaatregel) (loon : Nat) (werk : List Nat) (kantonrechter : Option (List Nat) := none) : Option (List Nat) :=
  kantonrechter <|> if m == .bewind then some (evenredig loon werk) else none

/-- **Doet een bewindvoerder drie keer zoveel als de ander, dan krijgt hij drie keer zoveel**, tenzij de kantonrechter anders verdeelt; samen krijgen zij nooit meer dan het loon. Voor twee curatoren of mentoren zegt de wet niets. -/
theorem loonverdeling_evenredig (l : Nat) (w : List Nat) : Beschermingsmaatregel.bewind.loonverdeling 1000 [3, 1] = some [750, 250] ∧ Beschermingsmaatregel.bewind.loonverdeling 1000 [3, 1] (some [500, 500]) = some [500, 500] ∧
    (∀ v, Beschermingsmaatregel.bewind.loonverdeling l w = some v → v.sum ≤ l) ∧ Beschermingsmaatregel.curatele.loonverdeling l w = none ∧ Beschermingsmaatregel.mentorschap.loonverdeling l w = none := by
  refine ⟨by decide, by decide, fun v h => ?_, rfl, rfl⟩
  have : evenredig l w = v := by simpa [Beschermingsmaatregel.loonverdeling] using h
  exact this ▸ evenredig_nietMeer l w

vereist Faillissementswet art "287" lid 3 voor Beschermer omdat "art. 1:383 lid 5 c en 1:435 lid 6 f: de bewindvoerder in de schuldsanering"
vereist WetOpHetFinancieelToezicht art "1:1" voor VrijgesteldBeroep omdat "art. 1:383 lid 9 en 1:435 lid 9: de bank"

/-! ## Begin, ontslag en einde -/

/-- Een beschikking die een maatregel instelt of iemand benoemt. -/
@[artikel "1:381" 1, artikel "1:383" 11, artikel "1:434" 2, artikel "1:435" 10, artikel "1:451" 5, artikel "1:452" 10]
structure Beschermingsbeschikking where
  maatregel : Beschermingsmaatregel
  uitgesproken : Dag
  /-- De dag waarop zij "is verstrekt of verzonden". -/
  verzonden : Dag
  /-- Een later tijdstip van ingang dat zij noemt. -/
  later : Option Dag := none
  /-- De betrokkene was bij de uitspraak nog minderjarig; de dag waarop hij meerderjarig wordt. -/
  meerderjarigOp : Option Dag := none
  deriving DecidableEq, Repr

/-- De dag na verzending, of later als de beschikking dat zegt. -/
def Beschermingsbeschikking.naVerzending (b : Beschermingsbeschikking) : Dag := max (b.verzonden + 1) (b.later.getD 0)

/-- Vanaf wanneer de maatregel zelf werkt. Curatele: vanaf de uitspraak of de meerderjarigheid (art. 1:381 lid 1). Bewind en mentorschap (art. 1:434 lid 2 en 1:451 lid 5): de dag na verzending of een later genoemd tijdstip, maar bij een minderjarige "op het tijdstip waarop" hij
meerderjarig wordt. Die zin noemt geen later tijdstip; zij is letterlijk gelezen. Art. 1:434 lid 2 geldt ook als een goed later onder bewind komt of eruit wordt ontslagen (art. 1:433 lid 2). -/
@[artikel "1:381" 1, artikel "1:434" 2, artikel "1:451" 5]
def Beschermingsbeschikking.werktVanaf (b : Beschermingsbeschikking) : Dag := match b.maatregel with
  | .curatele => art1_381_lid1_werktVanaf { uitgesproken := b.uitgesproken, meerderjarigOp := b.meerderjarigOp }
  | .bewind | .mentorschap => b.meerderjarigOp.getD b.naVerzending

/-- Vanaf wanneer de benoemde zijn taak heeft. Curator (art. 1:383 lid 11): de dag na verzending, zonder dat de beschikking een later tijdstip kan noemen; is hij voor de meerderjarigheid benoemd, dan als de curatele begint. Bewindvoerder en mentor (art. 1:435 lid 10 en 1:452 lid 10):
de dag na verzending of een later genoemd tijdstip; over een minderjarige zeggen die leden niets. Gekozen lezing: ook dan begint de taak de dag na verzending, al werkt de maatregel pas later. Andere lezing: de taak begint dan met de maatregel. -/
@[artikel "1:383" 11, artikel "1:435" 10, artikel "1:452" 10]
def Beschermingsbeschikking.taakVanaf (b : Beschermingsbeschikking) : Dag := match b.maatregel with
  | .curatele => if b.meerderjarigOp.any (b.uitgesproken < ·) then b.werktVanaf else b.verzonden + 1
  | .bewind | .mentorschap => b.naVerzending

/-- **Wie onder curatele komt, is minstens een dag onbekwaam zonder dat zijn curator al iets mag**: de curatele werkt vanaf de uitspraak, de taak van de curator pas de dag na verzending. -/
theorem art1_383_gat (b : Beschermingsbeschikking) (c : b.maatregel = .curatele) (h : b.meerderjarigOp = none) (hv : b.uitgesproken ≤ b.verzonden) : b.werktVanaf < b.taakVanaf := by
  simpa [Beschermingsbeschikking.werktVanaf, Beschermingsbeschikking.taakVanaf, c, h, art1_381_lid1_werktVanaf] using Nat.lt_succ_of_le hv

/-- **Noemt de beschikking dag 30, dan begint de bewindvoerder of mentor op dag 30, maar de curator de dag na verzending.** -/
theorem taakVanaf_later : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (fun m => ({ maatregel := m, uitgesproken := 10, verzonden := 10, later := some 30 } : Beschermingsbeschikking).taakVanaf) = [11, 30, 30] := by decide

/-- **Wordt een bewind of mentorschap ruim voor de achttiende verjaardag uitgesproken, dan is er al een bewindvoerder of mentor voordat de maatregel werkt.** Komt de beschikking pas na die verjaardag, dan is het andersom. De curator begint met de curatele, maar is die op of na de verjaardag uitgesproken, dan de dag na verzending. -/
theorem werktVanaf_achttien : let b (m : Beschermingsmaatregel) (u v : Dag) : Beschermingsbeschikking := { maatregel := m, uitgesproken := u, verzonden := v, meerderjarigOp := some 100 }
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (fun m => ((b m 98 101).werktVanaf, (b m 98 101).taakVanaf)) = [(100, 100), (100, 102), (100, 102)] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (fun m => ((b m 10 11).werktVanaf, (b m 10 11).taakVanaf)) = [(100, 100), (100, 12), (100, 12)] ∧
      ((b .curatele 100 101).werktVanaf, (b .curatele 100 101).taakVanaf) = (100, 102) := by decide

/-- Waardoor een curator, bewindvoerder of mentor ophoudt. -/
@[artikel "1:385" 1, artikel "1:448" 1, artikel "1:461" 1]
inductive Taakeinde where
  | eindeMaatregel
  /-- Hij was voor bepaalde tijd benoemd. -/
  | tijdVerstreken
  | overlijden
  | onderCuratele
  | faillissement
  | schuldsanering
  | bewindOverEigenGoederen
  | mentorschapVoorHemzelf
  | ontslag
  deriving DecidableEq, Repr

/-- Art. 1:448 lid 1 en 1:461 lid 1: faillissement, schuldsanering en eigen bewind beëindigen de taak van een bewindvoerder, niet die van een mentor; een mentorschap voor hemzelf alleen die van een mentor. Voor de curator noemt art. 1:385 geen van deze gronden: hij verliest zijn taak door
ontslag. Dat zij door zijn dood eindigt, staat er ook niet, maar volgt uit de nazorg van zijn erfgenamen (art. 1:385 lid 1 onder d met 1:448 lid 3). Gekozen lezing: bij zijn faillissement, schuldsanering of curatele, die art. 1:448 lid 3 in dezelfde zin noemt, moet de kantonrechter hem
eerst ontslaan, want anders dan een dode kan hij worden ontslagen; de nazorg rust dan op hemzelf. Andere lezing: ook daardoor eindigt zijn taak, en de nazorg rust op zijn eigen curator of bewindvoerder. -/
@[artikel "1:385" 1, artikel "1:448" 1, artikel "1:461" 1]
def Beschermingsmaatregel.taakEindigtDoor (m : Beschermingsmaatregel) (e : Taakeinde) : Bool := match e with
  | .eindeMaatregel | .ontslag | .overlijden => true
  | .tijdVerstreken | .onderCuratele => m != .curatele
  | .faillissement | .schuldsanering | .bewindOverEigenGoederen => m == .bewind
  | .mentorschapVoorHemzelf => m == .mentorschap

/-- **Een tijdelijke mentor of bewindvoerder kan, een tijdelijke curator niet.** Daarom noemt de wet het verstrijken van zijn tijd ook alleen bij die twee als einde van de taak. -/
theorem tijdelijkeBenoeming_wie (m : Beschermingsmaatregel) : m.tijdelijkeBenoeming true = m.taakEindigtDoor .tijdVerstreken ∧ m.tijdelijkeBenoeming false = false ∧ Beschermingsmaatregel.curatele.tijdelijkeBenoeming true = false ∧
    Beschermingsmaatregel.mentorschap.tijdelijkeBenoeming true = true := by cases m <;> decide

/-- Art. 1:385 lid 1 onder d, 1:448 lid 2 en 1:461 lid 2: kan de kantonrechter hem ontslaan? Op eigen verzoek altijd; anders alleen om gewichtige redenen of omdat hij niet meer voldoet aan de eisen om benoemd te kunnen worden, op verzoek van de ander als er twee zijn of van wie de
maatregel kan vragen, of ambtshalve. -/
@[artikel "1:385" 1, artikel "1:448" 2, artikel "1:461" 2]
def Beschermingsmaatregel.ontslaan (m : Beschermingsmaatregel) (g : Beschermingsgrond) (door : Initiatief) (b : Beschermer) (gewichtigeRedenen : Bool) (medecuratorVoertBewind : Bool := false) : Bool :=
  door == .beschermer || (door.mag m g && (gewichtigeRedenen || !m.voldoetAanEisen b medecuratorVoertBewind))

/-- **Komt een bewindvoerder zelf onder mentorschap, dan blijft hij formeel bewindvoerder**, al had hij zo nooit benoemd mogen worden (art. 1:435 lid 6 onder b); de kantonrechter moet hem ontslaan en kan dat ambtshalve. -/
theorem art1_448_mentorschap (g : Beschermingsgrond) : let b : Beschermer := { onderMentorschap := true }
    Beschermingsmaatregel.bewind.taakEindigtDoor .mentorschapVoorHemzelf = false ∧ Beschermingsmaatregel.bewind.benoembaar b = false ∧ Beschermingsmaatregel.bewind.ontslaan g .ambtshalve b false = true := by cases g <;> decide

/-- **Een schoonzoon kan het ontslag van een curator niet vragen, een neef wel**, en ook die alleen met een goede reden. -/
theorem ontslaan_schoonzoon (m : Beschermingsmaatregel) (g : Beschermingsgrond) (v : Verwantschap) (b : Beschermer) (r : Bool) : m.ontslaan g (.verzoeker (.aanverwant v)) b r = false ∧ m.ontslaan g (.verzoeker (.bloedverwant ⟨2, 2⟩)) b true = true ∧
    m.ontslaan g .medebeschermer {} false = false ∧ m.ontslaan g .beschermer b false = true := by
  refine ⟨by simp [Beschermingsmaatregel.ontslaan, Initiatief.mag, Beschermingsmaatregel.magVerzoeken], ?_, by cases m <;> cases g <;> decide, by simp [Beschermingsmaatregel.ontslaan]⟩
  have : (Initiatief.verzoeker (.bloedverwant ⟨2, 2⟩)).mag m g = true := by cases m <;> cases g <;> decide
  simp [Beschermingsmaatregel.ontslaan, this]

/-- Vanaf wanneer het ontslag werkt. Bewindvoerder en mentor: de dag die de kantonrechter bepaalt (art. 1:448 lid 1 onder e en 1:461 lid 1 onder e). Curator: zoals bij een voogd (art. 1:385 lid 1 met 1:281 lid 1 onder a en lid 2), bij gewijsde, of daags na verzending als de beschikking
uitvoerbaar bij voorraad is. -/
@[artikel "1:385" 1, artikel "1:448" 1, artikel "1:461" 1]
def Beschermingsmaatregel.ontslagVanaf (m : Beschermingsmaatregel) (bepaaldeDag gewijsde : Dag) (voorraadVerzonden : Option Dag := none) : Dag :=
  if m == .curatele then gezagsingang gewijsde voorraadVerzonden else bepaaldeDag

/-- **Bij een bewindvoerder kiest de kantonrechter de laatste dag, bij een curator de wet.** -/
theorem ontslagVanaf_verschil : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.ontslagVanaf 50 100) = [100, 50, 50] ∧ Beschermingsmaatregel.curatele.ontslagVanaf 50 100 (some 20) = 21 := by decide

/-- Art. 1:448 lid 2 en 1:461 lid 2 (voor de curator via art. 1:385 lid 1 onder d): een schorsing of andere voorlopige voorziening "hangende het onderzoek" naar het ontslag. -/
@[artikel "1:385" 1, artikel "1:448" 2, artikel "1:461" 2]
structure Schorsing where
  beschikking : Dag
  /-- Hij is vooraf gehoord. -/
  voorafGehoord : Bool
  /-- De dag waarop hij na de beschikking "in de gelegenheid is gesteld om te worden gehoord". -/
  gelegenheidOp : Option Dag := none
  /-- De dag waarop het onderzoek is afgesloten. -/
  onderzoekKlaar : Option Dag := none
  deriving DecidableEq, Repr

/-- Geldt de voorziening op deze dag? Is hij niet vooraf gehoord, dan vervalt zij na twee weken, tenzij hij binnen die termijn de gelegenheid kreeg. -/
@[artikel "1:385" 1, artikel "1:448" 2, artikel "1:461" 2]
def Schorsing.geldt (s : Schorsing) (op : Dag) : Bool :=
  decide (s.beschikking ≤ op) && s.onderzoekKlaar.all (op < ·) &&
    (s.voorafGehoord || (AlgemeneTermijnenwet.einddag s.beschikking (.weken 2)).any fun e => decide (op ≤ e) || s.gelegenheidOp.any fun g => decide (g ≤ e))

/-- **Wie zonder hoor is geschorst, is na twee weken weer in functie, tenzij hij intussen zijn verhaal kon doen.** Voor de beschikking is er nog geen schorsing. -/
theorem schorsing_tweeWeken (s : Schorsing) (op : Dag) : (op < s.beschikking → s.geldt op = false) ∧
    (let n (d : Nat) : Dag := Datum.nr ⟨2024, 2, d⟩
     let z : Schorsing := { beschikking := n 5, voorafGehoord := false }
     [z.geldt (n 19), z.geldt (n 20), { z with gelegenheidOp := some (n 19) }.geldt (n 20), { z with gelegenheidOp := some (n 20) }.geldt (n 21), { z with voorafGehoord := true }.geldt (n 28),
        { z with voorafGehoord := true, onderzoekKlaar := some (n 26) }.geldt (n 28), { z with voorafGehoord := true, onderzoekKlaar := some (n 26) }.geldt (n 26), { z with voorafGehoord := true, onderzoekKlaar := some (n 26) }.geldt (n 25)] = [true, false, true, false, true, false, false, true]) := by
  refine ⟨fun h => by simp [Schorsing.geldt, Nat.not_le.2 h], by decide +kernel⟩

/-- Art. 1:448 lid 3 en 1:461 lid 3: wie stopt, doet nog wat niet "zonder nadeel" kan wachten, tot een opvolger de goederen heeft aanvaard (bewind) of over de zorg bevoegd is (mentorschap). -/
@[artikel "1:448" 3, artikel "1:461" 3]
def nazorgplicht (kanWachtenZonderNadeel opvolgerBegonnen : Bool) : Bool := !kanWachtenZonderNadeel && !opvolgerBegonnen

/-- Op wie de nazorg rust. -/
@[artikel "1:448" 3, artikel "1:461" 3]
inductive Nazorgdrager where
  | gewezenBeschermer
  | erfgenamen
  /-- De bewindvoerder in zijn schuldsanering. -/
  | saneringsbewindvoerder
  /-- De curator in zijn faillissement of zijn curatele. -/
  | curator
  /-- De bewindvoerder over zijn eigen goederen. -/
  | bewindvoerder
  /-- De mentor die hij zelf kreeg. -/
  | mentor
  deriving DecidableEq, Repr

/-- Art. 1:448 lid 3 (voor de curator via art. 1:385 lid 1 onder d) en 1:461 lid 3: wie de nazorg op zich neemt. Kan de gewezen vertegenwoordiger het niet meer, dan zijn erfgenamen of zijn eigen vertegenwoordiger, "indien zij van het bewind kennisdragen". Bij de mentor noemt de wet alleen
zijn curator en mentor, niet zijn erfgenamen. `none`: op niemand, of zijn taak eindigt hierdoor niet. Gekozen lezing: ook de bewindvoerder over zijn eigen goederen (lid 1 onder d) moet ervan weten, omdat "dit" voor hem geldt; andere lezing: die eis staat alleen in de zin over onderdeel c. -/
@[artikel "1:385" 1, artikel "1:448" 3, artikel "1:461" 3]
def Beschermingsmaatregel.nazorgDoor (m : Beschermingsmaatregel) (e : Taakeinde) (kennis : Bool) : Option Nazorgdrager :=
  let alsKennis (n : Nazorgdrager) := if kennis then some n else none
  if !m.taakEindigtDoor e then none else match e with
    | .overlijden => if m == .mentorschap then none else alsKennis .erfgenamen
    | .schuldsanering => alsKennis .saneringsbewindvoerder
    | .faillissement | .onderCuratele => alsKennis .curator
    | .bewindOverEigenGoederen => alsKennis .bewindvoerder
    | .mentorschapVoorHemzelf => alsKennis .mentor
    | .eindeMaatregel | .tijdVerstreken | .ontslag => some .gewezenBeschermer

/-- Wie moet nu nog iets doen? -/
@[artikel "1:385" 1, artikel "1:448" 3, artikel "1:461" 3]
def Beschermingsmaatregel.nazorg (m : Beschermingsmaatregel) (e : Taakeinde) (kennis kanWachtenZonderNadeel opvolgerBegonnen : Bool) : Option Nazorgdrager :=
  if nazorgplicht kanWachtenZonderNadeel opvolgerBegonnen then m.nazorgDoor e kennis else none

/-- **Overlijdt een curator of bewindvoerder, dan zorgen zijn erfgenamen dat dringende dingen doorgaan, als zij van zijn taak wisten; bij een mentor hoeft dat niet.** Komt een bewindvoerder in de schuldsanering, dan rust het op diens bewindvoerder. -/
theorem nazorg_overlijden (m : Beschermingsmaatregel) (e : Taakeinde) (k : Bool) : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.nazorg .overlijden true false false) = [some .erfgenamen, some .erfgenamen, none] ∧
    m.nazorgDoor .overlijden false = none ∧ m.nazorg e k true false = none ∧ m.nazorg e k false true = none ∧ m.nazorg .ontslag k false false = some .gewezenBeschermer ∧
    Beschermingsmaatregel.bewind.nazorgDoor .schuldsanering true = some .saneringsbewindvoerder ∧ Beschermingsmaatregel.bewind.nazorgDoor .bewindOverEigenGoederen true = some .bewindvoerder ∧
    Beschermingsmaatregel.bewind.nazorgDoor .bewindOverEigenGoederen false = none ∧ Beschermingsmaatregel.curatele.nazorgDoor .faillissement k = none ∧ Beschermingsmaatregel.curatele.nazorgDoor .ontslag k = some .gewezenBeschermer ∧
    Beschermingsmaatregel.mentorschap.nazorgDoor .mentorschapVoorHemzelf true = some .mentor ∧ Beschermingsmaatregel.mentorschap.nazorgDoor .onderCuratele true = some .curator := by
  refine ⟨by decide, by cases m <;> rfl, rfl, rfl, by cases m <;> rfl, by decide, by decide, by decide, rfl, rfl, by decide, by decide⟩

/-- Een maatregel die is ingesteld. -/
@[artikel "1:389" 1, artikel "1:449" 1, artikel "1:462" 1]
structure LopendeMaatregel where
  soort : Beschermingsmaatregel
  /-- Zie `Beschermingsbeschikking.werktVanaf`. -/
  vanaf : Dag
  /-- De dag waarop de bepaalde tijdsduur is verstreken. -/
  tot : Option Dag := none
  /-- De dag waarop een opheffing werkt (`opheffingVanaf`). -/
  opgeheven : Option Dag := none
  overleden : Option Dag := none
  /-- Een andere maatregel die ervoor in de plaats kwam, en wanneer. Eindigt een curatele zo, dan moet die uitspraak in kracht van gewijsde zijn (art. 1:389 lid 1 onder c). -/
  vervangenDoor : Option (Beschermingsmaatregel × Dag) := none
  /-- Art. 1:384, 1:448 lid 4 en 1:461 lid 4: de dag van de uitspraak in hoger beroep of cassatie die de maatregel vernietigt en het verzoek alsnog afwijst. -/
  vernietigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:389 lid 1 c, 1:449 lid 1 en 1:462 lid 1: curatele eindigt als er bewind of mentorschap voor in de plaats komt; bewind en mentorschap eindigen door curatele. Bewind en mentorschap kunnen samen bestaan. -/
@[artikel "1:389" 1, artikel "1:449" 1, artikel "1:462" 1]
def Beschermingsmaatregel.verdringt (nieuw oud : Beschermingsmaatregel) : Bool := (nieuw == .curatele) != (oud == .curatele)

/-- Loopt de maatregel op deze dag? Een vernietiging telt vanaf de dag van die uitspraak, zoals bij `art1_381_onderCuratele`; de taak van de vertegenwoordiger eindigt daags daarna (`art1_384_taakTot`). -/
@[artikel "1:384", artikel "1:389" 1, artikel "1:389" 2, artikel "1:448" 4, artikel "1:449" 1, artikel "1:449" 2, artikel "1:461" 4, artikel "1:462" 1, artikel "1:462" 2]
def LopendeMaatregel.looptOp (l : LopendeMaatregel) (op : Dag) : Bool :=
  decide (l.vanaf ≤ op) && l.tot.all (fun t => decide (op < t)) && l.opgeheven.all (fun t => decide (op < t)) && l.overleden.all (fun t => decide (op < t)) && l.vernietigd.all (fun t => decide (op < t)) &&
    l.vervangenDoor.all fun (m, t) => !m.verdringt l.soort || decide (op < t)

/-- **Curatele staat altijd alleen, bewind en mentorschap gaan samen.** -/
theorem maatregelen_samen (a b : Beschermingsmaatregel) : a.verdringt b = false ↔ (a = .curatele ∧ b = .curatele) ∨ (a ≠ .curatele ∧ b ≠ .curatele) := by cases a <;> cases b <;> decide

/-- Een `Curatele` als maatregel. -/
@[artikel "1:381" 1, artikel "1:389" 1]
def Curatele.alsMaatregel (c : Curatele) : LopendeMaatregel := { soort := .curatele, vanaf := art1_381_lid1_werktVanaf c, tot := c.tijdsduurTot, opgeheven := c.vervangenOfOpgeheven, vervangenDoor := none, vernietigd := c.vernietigd }

/-- **Wie onder een lopende curatele staat, staat onder curatele voor het gezag en de vergunning**: `looptOp` en `art1_381_onderCuratele` geven altijd hetzelfde antwoord, ook na een vernietiging in hoger beroep. -/
theorem curatele_looptOp (c : Curatele) (op : Dag) : c.alsMaatregel.looptOp op = art1_381_onderCuratele c op := by
  simp [Curatele.alsMaatregel, LopendeMaatregel.looptOp, art1_381_onderCuratele]
  rfl

/-- **Vernietigt het hof een curatele, bewind of mentorschap, dan loopt de maatregel vanaf die dag niet meer**; de dag ervoor nog wel. -/
theorem maatregel_vernietigd (l : LopendeMaatregel) (e op : Dag) (h : l.vernietigd = some e) (g : e ≤ op) (m : Beschermingsmaatregel) : l.looptOp op = false ∧
    ({ soort := m, vanaf := 1, vernietigd := some 100 } : LopendeMaatregel).looptOp 99 = true ∧ ({ uitgesproken := 1, vernietigd := some 100 } : Curatele).alsMaatregel.looptOp 200 = false := by
  refine ⟨by simp [LopendeMaatregel.looptOp, h, Nat.not_lt.2 g], by cases m <;> decide, by decide⟩

/-- **Komt er een curatele, dan houdt het bewind die dag op; komt er een mentorschap bij, dan loopt het door.** Ook de dood van de betrokkene beëindigt elke maatregel op die dag. -/
theorem maatregel_vervangen (m : Beschermingsmaatregel) : let l (door : Beschermingsmaatregel) : LopendeMaatregel := { soort := .bewind, vanaf := 1, vervangenDoor := some (door, 100) }; let dood : LopendeMaatregel := { soort := m, vanaf := 1, overleden := some 100 }
    (l .curatele).looptOp 99 = true ∧ (l .curatele).looptOp 100 = false ∧ (l .mentorschap).looptOp 100 = true ∧ dood.looptOp 99 = true ∧ dood.looptOp 100 = false := by cases m <;> decide

/-- Art. 1:389 lid 2, 1:449 lid 2 en 1:462 lid 2: kan de kantonrechter opheffen? Als de maatregel niet meer nodig is of niet zinvol is gebleken, op verzoek van de vertegenwoordiger of van wie de maatregel kan vragen, of ambtshalve. -/
@[artikel "1:389" 2, artikel "1:449" 2, artikel "1:462" 2]
def Beschermingsmaatregel.opheffen (m : Beschermingsmaatregel) (g : Beschermingsgrond) (door : Initiatief) (nogNodig zinvol : Bool) : Bool := door.mag m g && (!nogNodig || !zinvol)

/-- Tweede zin: de opheffing werkt zodra de beschikking in kracht van gewijsde is, of vanaf een eerder tijdstip dat zij aanwijst. -/
@[artikel "1:389" 2, artikel "1:449" 2, artikel "1:462" 2]
def opheffingVanaf (gewijsde : Dag) (eerder : Option Dag := none) : Dag := min gewijsde (eerder.getD gewijsde)

/-- **Een curator kan niet om curatele vragen, maar wel om het einde ervan.** Een schoonzoon kan geen van beide. Tot de opheffing werkt, loopt de maatregel door. -/
theorem opheffen_wie (m : Beschermingsmaatregel) (g : Beschermingsgrond) (v : Verwantschap) (n z : Bool) (l : LopendeMaatregel) (d op : Dag) (h : opheffingVanaf d ≤ op) :
    m.magVerzoeken m.vertegenwoordiger .nu g = false ∧ m.opheffen g .beschermer false true = true ∧ m.opheffen g (.verzoeker (.aanverwant v)) n z = false ∧ m.opheffen g .ambtshalve true true = false ∧
      { l with opgeheven := some (opheffingVanaf d) }.looptOp op = false ∧ opheffingVanaf 100 = 100 ∧ opheffingVanaf 100 (some 80) = 80 ∧ opheffingVanaf 100 (some 120) = 100 := by
  refine ⟨by cases m <;> cases g <;> decide, rfl, by simp [Beschermingsmaatregel.opheffen, Initiatief.mag, Beschermingsmaatregel.magVerzoeken], rfl, ?_, by decide, by decide, by decide⟩
  simp [LopendeMaatregel.looptOp, Nat.not_lt.2 h]

/-- Een verzoek om verlenging. -/
@[artikel "1:389" 3, artikel "1:449" 3, artikel "1:462" 3]
structure Verlengingsverzoek where
  maatregel : LopendeMaatregel
  /-- De grond van de maatregel; die telt voor het college. -/
  grond : Beschermingsgrond := .toestand
  door : Initiatief
  ingediend : Dag
  deriving DecidableEq, Repr

/-- Art. 1:389 lid 3, 1:449 lid 3 en 1:462 lid 3: kan dit verzoek? Alleen bij een maatregel "die voor een bepaalde tijdsduur is ingesteld" en die op de dag van het verzoek niet is geëindigd, want wat voorbij is valt niet te verlengen; van de vertegenwoordiger of van wie de maatregel
kan vragen. Ambtshalve verlengen kan niet. -/
@[artikel "1:389" 3, artikel "1:449" 3, artikel "1:462" 3]
def Verlengingsverzoek.kan (v : Verlengingsverzoek) : Bool :=
  v.maatregel.tot.isSome && v.maatregel.looptOp (max v.maatregel.vanaf v.ingediend) && v.door != .ambtshalve && v.door.mag v.maatregel.soort v.grond

/-- Tweede zin: de kantonrechter beslist "binnen twee maanden na het indienen". -/
@[artikel "1:389" 3, artikel "1:449" 3, artikel "1:462" 3]
def Verlengingsverzoek.beslissenVoor (v : Verlengingsverzoek) : Option Dag := if v.kan then AlgemeneTermijnenwet.einddag v.ingediend (.maanden 2) else none

/-- Vierde zin: tegen de afwijzing staat geen hogere voorziening open, tegen een toewijzing wel; wordt die in hoger beroep vernietigd, dan geldt art. 1:384 (`art1_384_taakTot`). -/
@[artikel "1:389" 3, artikel "1:449" 3, artikel "1:462" 3]
def verlengingHogereVoorziening (toegewezen : Bool) : Bool := toegewezen

/-- **Een schoonzoon kan geen verlenging vragen, en een maatregel voor onbepaalde tijd valt niet te verlengen.** De bewindvoerder kan het wel, en de gemeente alleen bij schulden. -/
theorem verlengen_wie (l : LopendeMaatregel) (m : Beschermingsmaatregel) (g : Beschermingsgrond) (i : Initiatief) (v : Verwantschap) (d : Dag) :
    ({ maatregel := { l with tot := none }, grond := g, door := i, ingediend := d } : Verlengingsverzoek).kan = false ∧ ({ maatregel := l, grond := g, door := .ambtshalve, ingediend := d } : Verlengingsverzoek).kan = false ∧
      ({ maatregel := l, grond := g, door := .verzoeker (.aanverwant v), ingediend := d } : Verlengingsverzoek).kan = false ∧
      (let z (m : Beschermingsmaatregel) (g : Beschermingsgrond) (i : Initiatief) : Verlengingsverzoek := { maatregel := { soort := m, vanaf := 1, tot := some 100 }, grond := g, door := i, ingediend := 50 }
       (z m g .beschermer).kan = true ∧ (z .bewind .verkwistingOfSchulden (.verzoeker .college)).kan = true ∧ (z .bewind .toestand (.verzoeker .college)).kan = false) ∧ verlengingHogereVoorziening false = false := by
  refine ⟨by simp [Verlengingsverzoek.kan], by simp [Verlengingsverzoek.kan], by simp [Verlengingsverzoek.kan, Initiatief.mag, Beschermingsmaatregel.magVerzoeken], ⟨by cases m <;> cases g <;> decide, by decide, by decide⟩, rfl⟩

/-- **Is de maatregel afgelopen, dan is het te laat om verlenging te vragen**; op de laatste dag kan het nog. De kantonrechter heeft dan twee maanden. -/
theorem verlengen_teLaat (v : Verlengingsverzoek) (e : Dag) (h : v.maatregel.tot = some e) (l : e ≤ v.ingediend) : v.kan = false ∧ v.beslissenVoor = none ∧
    (let n (j m d : Nat) : Dag := Datum.nr ⟨j, m, d⟩
     let z (op : Dag) : Verlengingsverzoek := { maatregel := { soort := .bewind, vanaf := n 2020 2 10, tot := some (n 2024 2 10) }, door := .beschermer, ingediend := op }
     [(z (n 2024 2 9)).beslissenVoor, (z (n 2024 2 10)).beslissenVoor] = [some (n 2024 4 9), none]) := by
  have k : v.kan = false := by simp [Verlengingsverzoek.kan, LopendeMaatregel.looptOp, h, Nat.not_lt.2 (Nat.le_trans l (Nat.le_max_right _ _))]
  exact ⟨k, by simp [Verlengingsverzoek.beslissenVoor, k], by decide +kernel⟩

/-- Wie tijdens een later vernietigde maatregel handelde. -/
@[artikel "1:384"]
inductive HandelendeVoorVernietiging where
  | beschermer
  | betrokkeneMetToestemming
  | betrokkeneZonderToestemming
  deriving DecidableEq, Repr

/-- Art. 1:384, 1:448 lid 4 en 1:461 lid 4 (en bij verlenging lid 3 van art. 1:389, 1:449 en 1:462): wordt de beschikking in hoger beroep of cassatie vernietigd én het verzoek "alsnog afgewezen", dan eindigt de taak "daags na deze uitspraak": de eerste dag waarop hij niets meer mag. -/
@[artikel "1:384", artikel "1:389" 3, artikel "1:448" 4, artikel "1:449" 3, artikel "1:461" 4, artikel "1:462" 3]
def art1_384_taakTot (vernietigd : Dag) (alsnogAfgewezen : Bool) : Option Dag := if alsnogAfgewezen then some (vernietigd + 1) else none

/-- Tweede zin: wat de vertegenwoordiger intussen deed, of de betrokkene met zijn toestemming, blijft de betrokkene binden. `false`: art. 1:384 zegt het niet. Dat geldt ook voor wat hij zonder toestemming deed; of dat hem bindt, volgt uit zijn bekwaamheid of bevoegdheid op de dag van de handeling. In de gekozen lezing stond hij tot de
vernietiging onder de maatregel (`maatregel_vernietigd`), zodat hij toen onbekwaam of onbevoegd was. Andere lezing: de vernietiging werkt terug, en alleen de handelingen van deze zin blijven zoals zij waren. -/
@[artikel "1:384", artikel "1:389" 3, artikel "1:448" 4, artikel "1:449" 3, artikel "1:461" 4, artikel "1:462" 3]
def art1_384_blijftBinden (door : HandelendeVoorVernietiging) (handeling vernietigd : Dag) (alsnogAfgewezen : Bool := true) : Bool :=
  door != .betrokkeneZonderToestemming && (art1_384_taakTot vernietigd alsnogAfgewezen).any (handeling < ·)

/-- **Verkocht de curator tijdens het hoger beroep de auto, dan blijft die verkocht, ook als het hof de curatele vernietigt.** Kocht de betrokkene zelf zonder toestemming een auto, dan helpt art. 1:384 de verkoper niet. -/
theorem art1_384_auto (h v : Dag) (b : Bool) : art1_384_blijftBinden .beschermer 50 100 = true ∧ art1_384_blijftBinden .betrokkeneMetToestemming 100 100 = true ∧ art1_384_blijftBinden .beschermer 101 100 = false ∧
    art1_384_blijftBinden .betrokkeneZonderToestemming h v b = false ∧ art1_384_blijftBinden .beschermer h v false = false ∧ art1_384_taakTot v true = some (v + 1) ∧ art1_384_taakTot v false = none := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-! ## Verslag en toezicht -/

/-- Waarover het vijfjaarsverslag zich "met name" uitlaat. -/
@[artikel "1:385" 2, artikel "1:446a", artikel "1:459" 3]
inductive Verslagvraag where
  | voortduren
  | minderVerstrekkend
  | verderStrekkend
  deriving DecidableEq, Repr

/-- De curator hoeft niets te zeggen over een verder strekkende voorziening, de bewindvoerder en mentor wel. -/
@[artikel "1:385" 2, artikel "1:446a", artikel "1:459" 3]
def Beschermingsmaatregel.verslagvragen (m : Beschermingsmaatregel) : List Verslagvraag := [.voortduren, .minderVerstrekkend] ++ if m == .curatele then [] else [.verderStrekkend]

/-- Wat de kantonrechter moet horen. -/
@[artikel "1:385" 2, artikel "1:446a", artikel "1:459" 3]
inductive Verslagaanleiding where
  /-- Het vijfjaarlijkse verslag; `rechterEerder`: een eerdere dag die de kantonrechter bepaalt. -/
  | vijfjaarlijks (vorige : Dag) (rechterEerder : Option Dag := none)
  /-- Een feit dat voor de maatregel en het voortduren daarvan van betekenis is; `bekend`: sinds wanneer hij het kent. -/
  | feitVanBetekenis (bekend : Dag)
  deriving DecidableEq, Repr

/-- Art. 1:385 lid 2, 1:446a en 1:459 lid 3: de uiterste dag. Het verslag na vijf jaar of zoveel eerder als de kantonrechter bepaalt; een feit van betekenis "terstond", hier: dezelfde dag. -/
@[artikel "1:385" 2, artikel "1:446a", artikel "1:459" 3]
def Verslagaanleiding.uiterlijk : Verslagaanleiding → Dag
  | .vijfjaarlijks vorige eerder => min (Kalender.jarenLater vorige 5) (eerder.getD (Kalender.jarenLater vorige 5))
  | .feitVanBetekenis bekend => bekend

/-- **Knapt de betrokkene op, dan wacht de curator niet op het vijfjaarsverslag.** De rechter kan dat verslag alleen vervroegen. Alleen de curator hoeft niet te melden dat een zwaardere maatregel nodig is: die is er niet. -/
theorem verslag_termijnen (v e d : Dag) : (Verslagaanleiding.vijfjaarlijks v (some e)).uiterlijk ≤ (Verslagaanleiding.vijfjaarlijks v).uiterlijk ∧ (Verslagaanleiding.feitVanBetekenis d).uiterlijk = d ∧
    (Verslagaanleiding.vijfjaarlijks (Datum.nr ⟨2024, 2, 9⟩)).uiterlijk = Datum.nr ⟨2029, 2, 9⟩ ∧
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.verslagvragen.contains .verderStrekkend) = [false, true, true] := by
  refine ⟨?_, rfl, by decide +kernel, by decide⟩
  simp only [Verslagaanleiding.uiterlijk, Option.getD_some, Option.getD_none, Nat.min_self]
  exact Nat.min_le_left _ _

/-- Hoe de kantonrechter toezicht houdt. -/
@[artikel "1:386" 1, artikel "1:386" 6, artikel "1:436" 5, artikel "1:436" 6, artikel "1:459" 1]
inductive Toezichtsmiddel where
  /-- "Desgevraagd" verslag van zijn werkzaamheden. -/
  | verslagOpVerzoek
  /-- Hem oproepen voor een verhoor, of zijn verschijning in persoon gelasten. -/
  | oproepen
  /-- "Alle door de kantonrechter gewenste inlichtingen." -/
  | inlichtingen
  /-- Inzage van boeken, bescheiden en andere gegevensdragers. -/
  | inzage
  /-- Een afschrift daarvan. -/
  | afschrift
  deriving DecidableEq, Repr

/-- Wat de vertegenwoordiger op verlangen van de kantonrechter moet doen. Curator: art. 1:386 lid 1 en 6, en oproep en inlichtingen zoals de voogd (art. 1:354 via 1:386 lid 1). Bewindvoerder: art. 1:436 lid 5 en 6. Mentor: art. 1:459 lid 1. -/
@[artikel "1:386" 1, artikel "1:386" 6, artikel "1:436" 5, artikel "1:436" 6, artikel "1:459" 1]
def Beschermingsmaatregel.toezicht : Beschermingsmaatregel → List Toezichtsmiddel
  | .curatele => [.verslagOpVerzoek, .oproepen, .inlichtingen, .inzage, .afschrift]
  | .bewind => [.oproepen, .inlichtingen, .inzage, .afschrift]
  | .mentorschap => [.verslagOpVerzoek, .oproepen, .inlichtingen]

/-- **Het dossier van een mentor kan de kantonrechter niet opeisen, dat van een curator of bewindvoerder wel.** Vragen moet ieder van hen beantwoorden. -/
theorem toezicht_dossier (m : Beschermingsmaatregel) : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (fun m => m.toezicht.contains .inzage && m.toezicht.contains .afschrift) = [true, true, false] ∧
    m.toezicht.contains .oproepen = true ∧ m.toezicht.contains .inlichtingen = true := by cases m <;> decide

/-- Art. 1:386 lid 2 en 1:441 lid 1: hoeveel van het vermogen (bij bewind: wat eronder staat) de curator of bewindvoerder doelmatig belegt: alles wat niet "besteed behoort te worden voor een voldoende verzorging". In hele euro's. -/
@[artikel "1:386" 2, artikel "1:441" 1]
def teBeleggen (vermogen nodigVoorVerzorging : Nat) : Nat := vermogen - nodigVoorVerzorging

/-- **De zorg gaat voor het spaargeld**: is alles nodig voor de verzorging, dan wordt er niets belegd. -/
theorem teBeleggen_zorgEerst (v n : Nat) (h : v ≤ n) : teBeleggen v n = 0 ∧ teBeleggen 50000 20000 = 30000 := ⟨Nat.sub_eq_zero_of_le h, rfl⟩

/-- Art. 1:386 lid 3 en 1:436 lid 4: een eigen bankrekening openen, "zo spoedig mogelijk", bij een bank die in Nederland mag werken, tenzij de kantonrechter anders bepaalt. -/
@[artikel "1:386" 3, artikel "1:436" 4]
def eigenRekeningVerplicht (kantonrechterBepaaltAnders : Bool) : Bool := !kantonrechterBepaaltAnders

/-- Hoe een betaling moet lopen. -/
@[artikel "1:386" 3, artikel "1:436" 4]
inductive Rekeninggebruik where
  | overEigenRekening
  /-- Het kan niet anders dan langs een andere weg. -/
  | andereWegToegestaan
  | nietOverEigenRekening
  deriving DecidableEq, Repr

/-- De rekening is er "uitsluitend voor de betalingen die hij bij de vervulling van zijn taak verricht of ontvangt", en die lopen er "zoveel mogelijk" over. -/
@[artikel "1:386" 3, artikel "1:436" 4]
def rekeninggebruik (voorZijnTaak mogelijk : Bool) : Rekeninggebruik := if !voorZijnTaak then .nietOverEigenRekening else if mogelijk then .overEigenRekening else .andereWegToegestaan

/-- **Zijn eigen boodschappen mag een bewindvoerder nooit van die rekening betalen; leefgeld dat alleen contant kan, mag erbuiten om.** Tenzij de kantonrechter anders bepaalt, moet de rekening er zijn. -/
theorem rekeninggebruik_eigenBoodschappen (m : Bool) : rekeninggebruik false m = .nietOverEigenRekening ∧ rekeninggebruik true false = .andereWegToegestaan ∧ rekeninggebruik true true = .overEigenRekening ∧ eigenRekeningVerplicht false = true ∧ eigenRekeningVerplicht true = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:386 lid 1 en 1:445 lid 1: is er een ministerieel model vastgesteld, dan "moet" de rekening en verantwoording daarnaar worden opgemaakt. -/
@[artikel "1:386" 1, artikel "1:445" 1]
def rekeningVormInOrde (modelVastgesteld volgensModel : Bool) : Bool := !modelVastgesteld || volgensModel

/-- **Zonder vastgesteld model is de vorm van de rekening vrij.** -/
theorem rekeningVorm_model (v : Bool) : rekeningVormInOrde false v = true ∧ rekeningVormInOrde true false = false := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
