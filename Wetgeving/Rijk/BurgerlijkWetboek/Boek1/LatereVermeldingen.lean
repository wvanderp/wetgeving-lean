import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden

/-!
# Burgerlijk Wetboek Boek 1, titel 4: latere vermeldingen, buitenlandse akten, geslacht en de Commissie van advies (art. 1:20–1:21 en 1:25–1:29f)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

open Vreemdelingenwet2000 (Verblijf art8_gronden)

/-! ## Latere vermeldingen (art. 1:20–1:20g) -/

/-- Wat aan een bestaande akte wordt toegevoegd. -/
@[artikel "1:20" 1, artikel "1:20" 2]
inductive LatereVermelding where
  | naamskeuze
  | erkenning
  | ontkenningDoorMoeder
  /-- Bij besluit, optie of naturalisatie, of door intrekking daarvan. -/
  | naamswijzigingBijBesluit
  /-- De naam die iemand volgens het recht van zijn andere nationaliteit voert. -/
  | afwijkendeNaamAndereNationaliteit
  | geslachtswijziging
  /-- Lid 1 onder a: een uitspraak over naam, adoptie, erkenning, ouderschap of ontkenning. -/
  | uitspraakNaamOfAfstamming
  /-- Lid 1 onder b. -/
  | nietigverklaring
  | beeindigingPartnerschap
  | omzetting
  /-- Lid 2. -/
  | echtscheidingOfOntbinding
  deriving DecidableEq, Repr

/-- Aan welke akte (art. 1:20a). -/
@[artikel "1:20a" 1, artikel "1:20a" 2]
inductive Moederakte where
  | geboorteakte
  | huwelijksOfPartnerschapsakte
  deriving DecidableEq, Repr

/-- Art. 1:20a lid 1 en 2: vermeldingen over de persoon gaan naar de geboorteakte, die over de relatie naar de huwelijks- of partnerschapsakte. -/
@[artikel "1:20a" 1, artikel "1:20a" 2]
def LatereVermelding.akte : LatereVermelding → Moederakte
  | .nietigverklaring | .beeindigingPartnerschap | .omzetting | .echtscheidingOfOntbinding => .huwelijksOfPartnerschapsakte
  | _ => .geboorteakte

/-- Art. 1:20 lid 1 en 2: wat voor een uitspraak nodig is: ten minste drie maanden oud (lid 1), of in kracht van gewijsde (lid 2). -/
@[artikel "1:20" 1, artikel "1:20" 2]
def LatereVermelding.uitspraakRijp (v : LatereVermelding) (uitspraak op : Dag) (krachtVanGewijsde : Bool) : Bool :=
  match v with
  | .uitspraakNaamOfAfstamming | .nietigverklaring => decide (Kalender.maandenLater uitspraak 3 ≤ op)
  | .echtscheidingOfOntbinding => krachtVanGewijsde
  | _ => true

/-- **Een nietigverklaring wordt na drie maanden vermeld, ook als er nog een rechtsmiddel loopt**; voor een echtscheiding vraagt lid 2 wel dat de
uitspraak onherroepelijk is. De drie maanden zijn de gewone beroepstermijn, maar lid 1 kijkt niet of die is benut. -/
theorem art1_20_nietigverklaringZonderGewijsde (d : Dag) :
    LatereVermelding.nietigverklaring.uitspraakRijp d (Kalender.maandenLater d 3) false = true ∧
      LatereVermelding.echtscheidingOfOntbinding.uitspraakRijp d (Kalender.maandenLater d 3) false = false := by
  simp [LatereVermelding.uitspraakRijp]

/-- Art. 1:20a lid 1 en 3: verandert een geslachtsnaam ook voor de kinderen, of door huwelijk of scheiding, dan komt dat ook in de geboorteakten van
die kinderen. -/
@[artikel "1:20a" 1, artikel "1:20a" 3]
def art1_20a_ookBijKinderen (naamKindVerandertMee : Bool) : Bool := naamKindVerandertMee

/-- Art. 1:20b en 1:20c: een buitenlandse akte of uitspraak met dezelfde uitwerking wordt vermeld, op verzoek of ambtshalve, tenzij de openbare orde zich
verzet; art. 1:18 en 1:18c gelden mee. Bij een ambtshalve vermelding krijgen de betrokkenen een afschrift. -/
@[artikel "1:20b" 1, artikel "1:20b" 2, artikel "1:20c"]
def art1_20b_vermelden (volgensPlaatselijkeVoorschriften bevoegdeInstantie zelfdeUitwerking strijdMetOpenbareOrde : Bool) : Bool :=
  volgensPlaatselijkeVoorschriften && bevoegdeInstantie && zelfdeUitwerking && !strijdMetOpenbareOrde

/-- Art. 1:20e lid 2 en 3, 1:20f en 1:20g: wie de ambtenaar inlicht, en wie de ambtenaar inlicht. -/
@[artikel "1:20e" 1, artikel "1:20e" 2, artikel "1:20e" 3, artikel "1:20f" 1, artikel "1:20f" 2, artikel "1:20g"]
inductive Standbericht where
  /-- De griffier stuurt een uitspraak, niet eerder dan na drie maanden. -/
  | griffierAanAmbtenaar
  /-- De minister stuurt een naamsbesluit, onverwijld. -/
  | ministerAanAmbtenaar
  /-- De notaris stuurt een akte van erkenning, onverwijld. -/
  | notarisAanAmbtenaar
  /-- Afschrift van de aangevulde geboorteakte aan de ambtenaar die de akte van naamskeuze of erkenning opmaakte. -/
  | aanOpmakendeAmbtenaar
  /-- Erkenning of naamswijziging van een minderjarige, aan de bewaarder van het gezagsregister (art. 1:244). -/
  | aanGezagsregister
  deriving DecidableEq, Repr

/-- Art. 1:20e: heeft dit bericht een wachttijd? -/
@[artikel "1:20e" 1, artikel "1:20e" 2, artikel "1:20e" 3]
def Standbericht.verzendenVanaf (b : Standbericht) (stuk : Dag) : Dag :=
  match b with
  | .griffierAanAmbtenaar => art1_24_lid2_verzendenVanaf stuk
  | _ => stuk

/-- Art. 1:20f: een losse akte van naamskeuze of erkenning wordt achttien maanden bewaard na ontvangst van het afschrift. Komt dat niet, dan lopen
die maanden bij een latere vermelding vanaf het opmaken (lid 2); lid 1 regelt dat geval niet. -/
@[artikel "1:20f" 1, artikel "1:20f" 2]
def art1_20f_bewarenTot (latereVermelding : Bool) (opgemaakt : Dag) (afschriftOntvangen : Option Dag) : Option Dag :=
  match afschriftOntvangen with
  | some d => some (Kalender.maandenLater d 18)
  | none => if latereVermelding then some (Kalender.maandenLater opgemaakt 18) else none

/-- Art. 1:21 lid 1 en 2: in Den Haag wordt een akte van inschrijving opgemaakt van een onherroepelijke uitspraak over een huwelijk of partnerschap waarvan
de akte niet in Nederland staat. -/
@[artikel "1:21" 1, artikel "1:21" 2]
def art1_21_inschrijven (krachtVanGewijsde akteInNederland eindeOfNietigheid : Bool) : Bool :=
  krachtVanGewijsde && !akteInNederland && eindeOfNietigheid

/-! ## Buitenlandse akten (art. 1:25–1:25g) -/

/-- Een persoon om wie de akte gaat. -/
@[artikel "1:25" 1, artikel "1:25c" 1]
structure Aktebetrokkene where
  /-- Nu Nederlander, of ooit Nederlander of Nederlands onderdaan niet-Nederlander geweest. -/
  isOfWasNederlander : Bool
  verblijf : Verblijf
  /-- Er moet op grond van Boek 1 een latere vermelding bij de geboorteakte. -/
  latereVermeldingNodig : Bool := false
  deriving Repr

/-- Art. 1:25 lid 1 onder b: rechtmatig verblijf "op grond van artikel 8, onder c en d" van de Vreemdelingenwet 2000: een asielvergunning. "En" leest het
model als "of": niemand heeft tegelijk een vergunning voor bepaalde en voor onbepaalde tijd. -/
@[artikel "1:25" 1]
def Aktebetrokkene.asielstatus (b : Aktebetrokkene) (dag : Dag) : Bool :=
  (art8_gronden b.verblijf dag).any fun r => r == .c || r == .d

/-- Art. 1:25 lid 1, 2 en 5: inschrijven in Den Haag van een geldige buitenlandse akte. Ook voor een vreemdeling, maar dan alleen de geboorteakte en alleen als
er een latere vermelding bij moet. Bij adoptie beveelt de rechtbank het zelf. -/
@[artikel "1:25" 1, artikel "1:25" 2, artikel "1:25" 5]
def Aktebetrokkene.inschrijven (b : Aktebetrokkene) (geboorteakte : Bool) (dag : Dag) : Bool :=
  b.isOfWasNederlander || b.asielstatus dag || (geboorteakte && b.latereVermeldingNodig)

/-- Art. 1:25c lid 1 en 3: ontbreekt een geboorteakte, dan stelt de rechtbank Den Haag de gegevens vast, op verzoek van het openbaar ministerie, een
belanghebbende of de Haagse ambtenaar, en ambtshalve bij adoptie. De groep is dezelfde als bij art. 1:25. -/
@[artikel "1:25c" 1, artikel "1:25c" 2, artikel "1:25c" 3, artikel "1:25d"]
def art1_25c_vaststellen (akteBeschikbaar : Bool) (b : Aktebetrokkene) (dag : Dag) : Bool := !akteBeschikbaar && b.inschrijven true dag

/-- **Voor wie een buitenlandse geboorteakte zou mogen inschrijven, kan de rechtbank er ook een vaststellen als die akte er niet is.** -/
theorem art1_25c_zelfdeGroep (b : Aktebetrokkene) (dag : Dag) : art1_25c_vaststellen false b dag = b.inschrijven true dag := by
  simp [art1_25c_vaststellen]

/-- Art. 1:25 lid 4, 1:44 lid 1 onder i en 1:58 lid 1: heeft deze partner Nederlanderschap of een sterk verblijfsrecht (art. 8 onder b, d of e Vw 2000)? -/
@[artikel "1:25" 4, artikel "1:44" 1, artikel "1:58" 1]
def sterkVerblijfsrecht (nederlander : Bool) (v : Verblijf) (dag : Dag) : Bool :=
  nederlander || (art8_gronden v dag).any fun r => r == .b || r == .d || r == .e

/-- Art. 1:25 lid 4: is een verklaring tegen een schijnhuwelijk nodig? Alleen op verzoek van een belanghebbende, als een van beiden geen Nederlander is en
geen sterk verblijfsrecht heeft; niet na tien jaar of als het huwelijk voorbij is. -/
@[artikel "1:25" 4]
def art1_25_lid4_verklaring (opVerzoek partner1Sterk partner2Sterk geeindigd : Bool) (gesloten op : Dag) : Bool :=
  opVerzoek && !(partner1Sterk && partner2Sterk) && !geeindigd && !decide (Kalender.jarenLater gesloten 10 ≤ op)

/-- Art. 1:25 lid 3, 6, 7 en 8: de Haagse ambtenaar kan ook ambtshalve inschrijven, en stuurt dan een afschrift; kennelijke fouten die uit een Nederlandse
akte of uitspraak blijken verbetert hij zelf, afzonderlijk vermeld. -/
@[artikel "1:25" 3, artikel "1:25" 6, artikel "1:25" 7, artikel "1:25" 8]
def art1_25_ambtshalveVerbeteren (kennelijkeFout blijktUitNederlandseAkteOfUitspraak : Bool) : Bool := kennelijkeFout && blijktUitNederlandseAkteOfUitspraak

/-- Art. 1:25a: een verbetering in het buitenland volgt met een latere vermelding. Alleen voor schrijf- en spelfouten kan dat ambtshalve; voor een misslag
moeten de stukken worden overgelegd. -/
@[artikel "1:25a" 1, artikel "1:25a" 2]
def art1_25a_overnemen (inBuitenlandVerbeterd stukkenOvergelegd schrijfOfSpelfout : Bool) : Bool :=
  inBuitenlandVerbeterd && (stukkenOvergelegd || schrijfOfSpelfout)

/-- De soorten akten die op grond van art. 1:25 kunnen worden ingeschreven. -/
@[artikel "1:25" 1, artikel "1:25b"]
inductive Buitenlandseakte where
  | geboorte
  | huwelijk
  | partnerschap
  | overlijden
  deriving DecidableEq, Repr

/-- Art. 1:25b: aan welke ingeschreven akten latere vermeldingen komen, letterlijk. **De akte van registratie van een partnerschap ontbreekt**, hoewel art. 1:25
die ook laat inschrijven en art. 1:20a er vermeldingen aan koppelt. -/
@[artikel "1:25b"]
def Buitenlandseakte.latereVermeldingLetterlijk : Buitenlandseakte → Bool
  | .partnerschap => false
  | _ => true

/-- Art. 1:25f lid 2 en 3: van de vaststelling maakt de Haagse ambtenaar een akte die als geboorteakte geldt. -/
@[artikel "1:25f" 2, artikel "1:25f" 3]
def art1_25f_geldtAlsGeboorteakte (opgemaaktNaBeschikking : Bool) : Bool := opgemaaktNaBeschikking

/-- Art. 1:25g: ook een buitenlandse vaststelling van geboortegegevens wordt ingeschreven, tenzij de openbare orde zich verzet; bij adoptie beveelt de rechtbank
dat. -/
@[artikel "1:25g" 1, artikel "1:25g" 2]
def art1_25g_inschrijven (volgensPlaatselijkeVoorschriften : Bool) (b : Aktebetrokkene) (dag : Dag) (strijdMetOpenbareOrde : Bool) : Bool :=
  volgensPlaatselijkeVoorschriften && b.inschrijven true dag && !strijdMetOpenbareOrde

/-! ## Verklaring voor recht en weigering (art. 1:26–1:27b) -/

@[artikel "1:26" 1, artikel "1:26" 2]
inductive VerzoekerArt26 where
  | betrokkeneMetBelang
  | ambtenaarBurgerlijkeStand
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:26: de rechtbank verklaart dat een buitenlandse akte of uitspraak geldig is opgemaakt en in een register past. Een authentiek afschrift kan worden
gevraagd (art. 1:26d). -/
@[artikel "1:26" 1, artikel "1:26" 2, artikel "1:26d"]
def art1_26_verklaring (v : VerzoekerArt26) (volgensPlaatselijkeVoorschriften bevoegdeInstantie vatbaarVoorOpneming : Bool) : Bool :=
  v != .ander && volgensPlaatselijkeVoorschriften && bevoegdeInstantie && vatbaarVoorOpneming

vereist WetboekVanBurgerlijkeRechtsvordering art "986" voor art1_26_verklaring omdat "art. 1:26d: over te leggen stukken"

/-- Art. 1:26a, 1:26b, 1:26e en 1:27a: wat de rechtbank er meteen bij kan bevelen. Staat er nog geen akte in Nederland, dan alleen de rechtbank Den Haag. De
griffier stuurt de beschikking naar de ambtenaar. -/
@[artikel "1:26a", artikel "1:26b", artikel "1:26e", artikel "1:27a"]
inductive NevenlastArt26 where
  | latereVermelding
  | inschrijvingInDenHaag
  deriving DecidableEq, Repr

@[artikel "1:26a", artikel "1:26b"]
def art1_26a_last (akteInNederland isRechtbankDenHaag : Bool) : Option NevenlastArt26 :=
  if akteInNederland then some .latereVermelding else if isRechtbankDenHaag then some .inschrijvingInDenHaag else none

/-- Art. 1:27: tegen een weigering kunnen belanghebbende partijen binnen zes weken na verzending naar de rechtbank van de standplaats. Niet bij stuiting van een
huwelijk of een geweigerd afschrift. -/
@[artikel "1:27", artikel "1:27b"]
def art1_27_ontvankelijk (belanghebbendePartij gaatOverStuitingOfAfschrift : Bool) (verzonden verzoek : Dag) : Bool :=
  belanghebbendePartij && !gaatOverStuitingOfAfschrift &&
    (AlgemeneTermijnenwet.einddag verzonden (.weken 6)).any fun e => decide (verzoek ≤ e)

/-! ## Wijziging van het geslacht (art. 1:28–1:28c) -/

/-- Een aangifte tot wijziging van de vermelding van het geslacht. -/
@[artikel "1:28" 1, artikel "1:28" 3, artikel "1:28a" 1]
structure Geslachtsaangifte where
  geboren : Datum
  aangifte : Datum
  overtuiging : Bool := true
  nederlander : Bool := true
  /-- Lid 3: zonder Nederlandse nationaliteit: woont in Nederland sinds deze dag, onafgebroken. -/
  woontInNederlandSinds : Option Dag := none
  verblijfstitel : Bool := false
  /-- Art. 1:28a: de dag van een geldige verklaring van een aangewezen deskundige. -/
  deskundigenverklaring : Option Dag := none
  deriving Repr

/-- Art. 1:28 lid 1, 3 en 4: bevoegd vanaf zestien jaar, ook zonder ouders. Een niet-Nederlander moet een jaar in Nederland wonen met een verblijfstitel. -/
@[artikel "1:28" 1, artikel "1:28" 3, artikel "1:28" 4]
def Geslachtsaangifte.bevoegd (g : Geslachtsaangifte) : Bool :=
  g.overtuiging && g.geboren.leeftijdBereikt g.aangifte 16 &&
    (g.nederlander || (g.verblijfstitel && g.woontInNederlandSinds.any fun d => decide (Kalender.jarenLater d 1 ≤ g.aangifte.nr)))

/-- Art. 1:28a lid 1: de verklaring is hoogstens zes maanden oud. De deskundige geeft haar niet af bij gegronde twijfel (lid 2). -/
@[artikel "1:28a" 1, artikel "1:28a" 2]
def Geslachtsaangifte.verklaringInOrde (g : Geslachtsaangifte) : Bool :=
  g.deskundigenverklaring.any fun d => decide (d ≤ g.aangifte.nr) && decide (g.aangifte.nr ≤ Kalender.maandenLater d 6)

/-- Art. 1:28b lid 1: de ambtenaar voegt de vermelding toe. Op verzoek past hij ook de voornamen aan (lid 2); zonder Nederlandse akte wordt die in Den Haag
ingeschreven (lid 3, art. 1:28 lid 2). -/
@[artikel "1:28b" 1, artikel "1:28b" 2, artikel "1:28b" 3, artikel "1:28" 2]
def Geslachtsaangifte.vermelden (g : Geslachtsaangifte) : Bool := g.bevoegd && g.verklaringInOrde

/-- **Zonder deskundige gaat het niet**, en onder de zestien nooit. -/
theorem art1_28_deskundige (g : Geslachtsaangifte) (h : g.deskundigenverklaring = none ∨ g.geboren.leeftijdBereikt g.aangifte 16 = false) :
    g.vermelden = false := by
  rcases h with h | h <;> simp [Geslachtsaangifte.vermelden, Geslachtsaangifte.verklaringInOrde, Geslachtsaangifte.bevoegd, h]

example : ({ geboren := ⟨2008, 2, 9⟩, aangifte := ⟨2024, 2, 9⟩, deskundigenverklaring := some (Datum.nr ⟨2023, 8, 9⟩) } : Geslachtsaangifte).vermelden = true ∧
    ({ geboren := ⟨2008, 2, 9⟩, aangifte := ⟨2024, 2, 9⟩, deskundigenverklaring := some (Datum.nr ⟨2023, 8, 8⟩) } : Geslachtsaangifte).vermelden = false := by
  decide +kernel

/-- Art. 1:28c lid 1–3: het geslacht waarmee Boek 1 op een dag rekent. De wijziging werkt vanaf de dag van de vermelding en laat bestaande banden staan. Wie na de
wijziging een kind baart, telt voor de afstamming (titel 11) met het oude geslacht. -/
@[artikel "1:28c" 1, artikel "1:28c" 2, artikel "1:28c" 3]
def art1_28c_geslacht (oud nieuw : Geslachtsvermelding) (vermeld op : Dag) (afstammingNaBaren : Bool) : Geslachtsvermelding :=
  if afstammingNaBaren || op < vermeld then oud else nieuw

/-- **Een man die een kind baart, is voor het recht de moeder** (lid 3). -/
theorem art1_28c_barendeMan (v op : Dag) : art1_28c_geslacht .vrouw .man v op true = .vrouw := by simp [art1_28c_geslacht]

/-! ## De Commissie van advies (art. 1:29–1:29f) -/

/-- Uit welke kring een lid komt. -/
@[artikel "1:29a" 2]
inductive Commissiekring where
  | rechterlijkeMacht
  | wetenschap
  | burgerlijkeStand
  | basisregistratiePersonen
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:29a: negen tot vijftien leden, met de voorgeschreven kringen. De minister van Justitie benoemt met die van Binnenlandse Zaken. -/
@[artikel "1:29", artikel "1:29a" 1, artikel "1:29a" 2, artikel "1:29a" 3]
def art1_29a_samenstelling (leden : List Commissiekring) : Bool :=
  decide (9 ≤ leden.length) && decide (leden.length ≤ 15) && decide (1 ≤ leden.count .rechterlijkeMacht) && decide (1 ≤ leden.count .wetenschap) &&
    decide (2 ≤ leden.count .burgerlijkeStand) && decide (2 ≤ leden.count .basisregistratiePersonen)

/-- Art. 1:29b–1:29d: wat de ambtenaar met de Commissie moet. Bij gerede twijfel over een buitenlands gegeven vraagt hij verplicht advies; volgt hij het niet, dan
meldt hij dat aan de Commissie en de officier van justitie. Bindend is het advies niet. -/
@[artikel "1:29b" 1, artikel "1:29b" 2, artikel "1:29c", artikel "1:29d"]
structure Commissieadvies where
  geredeTwijfelBuitenlandsGegeven : Bool
  adviesGevraagd : Bool
  gevolgd : Bool
  afwijkingGemeld : Bool
  deriving DecidableEq, Repr

@[artikel "1:29c", artikel "1:29d"]
def Commissieadvies.nageleefd (a : Commissieadvies) : Bool :=
  (!a.geredeTwijfelBuitenlandsGegeven || a.adviesGevraagd) && (!a.adviesGevraagd || a.gevolgd || a.afwijkingGemeld)

/-- **Afwijken van een gevraagd advies mag, maar niet stilletjes.** Dan moet de afwijking worden gemeld. -/
theorem commissieadvies_afwijken (a : Commissieadvies) (hv : a.adviesGevraagd = true) (hg : a.gevolgd = false) :
    a.nageleefd = a.afwijkingGemeld := by simp [Commissieadvies.nageleefd, hv, hg]

/-- Art. 1:29e en 1:29f: elke vier jaar een rapport over haar eigen werk. -/
@[artikel "1:29e", artikel "1:29f"]
def art1_29f_volgendRapport (vorige : Dag) : Dag := Kalender.jarenLater vorige 4

end Wetgeving.BurgerlijkWetboek
