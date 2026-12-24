import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Voogdij

/-!
# Burgerlijk Wetboek Boek 1, titel 16: curatele (art. 1:380–1:391)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

De grond en de werking (art. 1:378 lid 1 en 2, 1:381 lid 1) staan in `CurateleEnGezag.lean`, wat curatele met bewind en mentorschap deelt in `Beschermingsmaatregelen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het provisionele bewind (art. 1:380) -/

/-- Een tijdelijke bewindvoerder terwijl het verzoek om curatele loopt. -/
@[artikel "1:380" 1, artikel "1:380" 2, artikel "1:380" 3, artikel "1:380" 4, artikel "1:380" 5]
structure ProvisioneelBewind where
  /-- Alle of bepaalde goederen (lid 2). -/
  goederen : List String
  /-- De rechter liet de betrokkene toch zelf handelen. -/
  zelfstandigToegestaan : Bool := false
  /-- Lid 3: nieuwe schulden zijn niet op deze goederen te verhalen. -/
  schuldenUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:380 lid 2: over deze goederen kan de betrokkene alleen met medewerking van de bewindvoerder handelen; voor de rest is hij nog bekwaam. -/
@[artikel "1:380" 2]
def ProvisioneelBewind.magZelf (p : ProvisioneelBewind) (goed : String) (medewerking : Bool) : Bool := !p.goederen.contains goed || p.zelfstandigToegestaan || medewerking

/-- Art. 1:380 lid 3: verhaal van een schuld op deze goederen, tijdens het bewind en de curatele die erop volgt. -/
@[artikel "1:380" 3]
def ProvisioneelBewind.verhaalMogelijk (p : ProvisioneelBewind) (schuldNaBekendmaking : Bool) : Bool := !(p.schuldenUitgesloten && schuldNaBekendmaking)

/-- Art. 1:383 lid 11 en 12: het provisioneel bewind eindigt op de dag dat de curator begint, of bij een afwijzing de dag daarna, tenzij de rechter anders bepaalt; uiterlijk de dag nadat de afwijzing onherroepelijk is. -/
@[artikel "1:383" 11, artikel "1:383" 12]
def provisioneelEinde (afwijzing gewijsde : Dag) (rechterBepaalt : Option Dag) : Dag := min (gewijsde + 1) (rechterBepaalt.getD (afwijzing + 1))

/-! ## Handelingsbekwaamheid (art. 1:381 en 1:382) -/

/-- Wat iemand onder curatele wil doen. -/
@[artikel "1:381" 2, artikel "1:381" 3, artikel "1:381" 4, artikel "1:381" 5, artikel "1:381" 6, artikel "1:382"]
inductive Curandushandeling where
  | gewoon
  /-- Besteden van geld dat de curator voor levensonderhoud gaf, waarvoor het bedoeld is (lid 5). -/
  | leefgeld (volgensBestemming : Bool)
  /-- Procederen over de curatele zelf (lid 6). -/
  | procederenOverCuratele
  /-- Trouwen, erkennen en dergelijke (art. 1:382). -/
  | familierechtelijk
  /-- Verzorging, verpleging, behandeling en begeleiding: hierop past lid 4 art. 1:453 en 1:454 toe. -/
  | zorg
  deriving DecidableEq, Repr

/-- De toestemming van de curator (lid 3). -/
@[artikel "1:381" 3]
inductive Curatortoestemming where
  | geen
  /-- Voor een bepaalde handeling; vormvrij. -/
  | handeling
  /-- Voor een bepaald doel; alleen schriftelijk. -/
  | doel (schriftelijk : Bool)
  deriving DecidableEq, Repr

def Curatortoestemming.geldig : Curatortoestemming → Bool
  | .geen => false
  | .handeling => true
  | .doel s => s

/-- Art. 1:381 lid 2–6 en 1:382: is iemand onder curatele bekwaam? Voor familierechtelijke handelingen kijkt dit alleen naar art. 1:382; dat ook een ander onder curatele soms met toestemming van de kantonrechter kan trouwen (art. 1:38) of erkennen (art. 1:204 lid 5) staat daar. -/
@[artikel "1:381" 2, artikel "1:381" 3, artikel "1:381" 5, artikel "1:381" 6, artikel "1:382"]
def Curandushandeling.bekwaam (h : Curandushandeling) (grond : Art1_378_Grond) (t : Curatortoestemming) : Bool := match h with
  | .leefgeld v => v || t.geldig
  | .procederenOverCuratele => true
  | .familierechtelijk => grond == .drankOfDrugs
  | .gewoon | .zorg => t.geldig

/-- **Een verslaafde onder curatele kan zelf een kind erkennen, iemand met dementie niet zonder rechter.** Met zijn huis kan geen van beiden iets doen zonder de curator. -/
theorem art1_382_verslaafde : Curandushandeling.familierechtelijk.bekwaam .drankOfDrugs .geen = true ∧ Curandushandeling.familierechtelijk.bekwaam .toestand .geen = false ∧
    ∀ g, Curandushandeling.gewoon.bekwaam g .geen = false := by refine ⟨rfl, rfl, fun g => rfl⟩

/-- **"Je mag een auto kopen" kan mondeling, "je mag je inboedel inrichten" alleen op papier.** Bij een minderjarige (art. 1:234 lid 2) geldt die vormeis niet. -/
theorem art1_381_vorm (g : Art1_378_Grond) : Curandushandeling.gewoon.bekwaam g .handeling = true ∧ Curandushandeling.gewoon.bekwaam g (.doel false) = false := ⟨rfl, rfl⟩

/-! ## De curator (art. 1:385 en 1:386) -/

/-- Art. 1:385 lid 1: welke voogdijregels ook voor de curator gelden: art. 1:250, 1:280 onder b, 1:281 lid 1 a en lid 2, 1:322 lid 1 a en c, 1:324, 1:336 en 1:372–1:377, met de kantonrechter als rechter en zonder rol voor de raad. Hier de ontslaggronden van
art. 1:322: onder b, de pensioenleeftijd, ontbreekt. Een curator heeft die grond niet nodig: op eigen verzoek kan hij altijd worden ontslagen (onder d). -/
@[artikel "1:385" 1]
def art1_385_ontslaggrond : Ontslaggrond → Bool
  | .gebrekSindsAanvang | .overname _ _ => true
  | .pensioenleeftijd => false

/-- **Een voogd zit aan zijn taak vast tot een van drie gronden er is, een curator kan altijd zelf ontslag vragen.** -/
theorem art1_385_eigenVerzoek : (Ontslaggrond.overname false true).mogelijk false false = false ∧ beschermerOntslaan true false false = true := by decide

/-- Art. 1:386 lid 1: de curator legt elk jaar rekening af, een voogd alleen als de kantonrechter dat vraagt (art. 1:359). -/
@[artikel "1:386" 1]
def art1_386_rekeningVoor (vorige : Dag) (andersBepaald : Option Dag) : Dag := andersBepaald.getD (Kalender.jarenLater vorige 1)

/-- Art. 1:386 lid 1: op het bewind van de curator zijn de regels voor de voogd van toepassing, dus ook de machtigingen van art. 1:345–1:353. -/
@[artikel "1:386" 1]
def art1_386_machtigingNodig (h : Voogdhandeling) : Bool := h.kantonrechterNodig

/-- **De curator heeft voor de verkoop van het huis de kantonrechter nodig, ook als de betrokkene het zelf wil.** Bij bewind volstaat diens toestemming (art. 1:441 lid 2). -/
theorem art1_386_huis : art1_386_machtigingNodig (.beschikken false) = true := rfl

/-- Art. 1:386 lid 2 en 3: beleggen wat niet voor de verzorging nodig is, en een eigen bankrekening waarover alle betalingen lopen, tenzij de kantonrechter anders bepaalt. -/
@[artikel "1:386" 2, artikel "1:386" 3, artikel "1:436" 4]
def eigenRekeningVerplicht (kantonrechterBepaaltAnders : Bool) : Bool := !kantonrechterBepaaltAnders

/-- Art. 1:386 lid 4: bij wangedrag van een curator gaat de melding niet naar de raad maar naar de officier van justitie, en volgt ontslag. De tekst spreekt nog van "de ontzetting van de voogd op grond van artikel 327 lid 1 onder b"; ontzetting bestaat sinds 2015 niet meer en art. 1:327 heeft geen leden. -/
@[artikel "1:386" 4]
inductive MeldingBewind where
  | raadVoorDeKinderbescherming
  | officierVanJustitie
  deriving DecidableEq, Repr

@[artikel "1:386" 4]
def art1_386_meldenBij (bijCuratele : Bool) : MeldingBewind := if bijCuratele then .officierVanJustitie else .raadVoorDeKinderbescherming

/-- Art. 1:386 lid 5: hadden echtgenoten het bestuur over hun goederen anders verdeeld dan de wet of hun voorwaarden, dan bepaalt de rechter of dat ook voor de curator geldt. Lid 6: de kantonrechter kan alle boeken inzien. -/
@[artikel "1:386" 5, artikel "1:386" 6]
def art1_386_verdelingBindtCurator (afwijkendVerdeeld rechterHandhaaft : Bool) : Bool := afwijkendVerdeeld && rechterHandhaaft

/-! ## Bekendmaking (art. 1:390 en 1:391) -/

/-- Art. 1:390: binnen tien dagen nadat de uitspraak ten uitvoer kan worden gelegd in de Staatscourant. -/
@[artikel "1:390"]
def art1_390_bekendmakenVoor (uitvoerbaar : Dag) : Option Dag := AlgemeneTermijnenwet.einddag uitvoerbaar (.dagen 10)

/-- Een maatregel die in het Centraal Curatele- en bewindregister kan staan. -/
@[artikel "1:391" 1]
structure Registermaatregel where
  soort : Beschermingsmaatregel
  grond : Beschermingsgrond := .toestand
  /-- Art. 1:436 lid 3: de rechter bepaalde dat een bewind wegens lichamelijke of geestelijke toestand over alle goederen wordt ingeschreven. -/
  inschrijvingBepaald : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:391 lid 1: curatele altijd; bewind wegens schulden altijd; ander bewind alleen als de rechter het bepaalde; mentorschap nooit. -/
@[artikel "1:391" 1, artikel "1:436" 3]
def Registermaatregel.ingeschreven (r : Registermaatregel) : Bool := match r.soort with
  | .curatele => true
  | .bewind => r.grond == .verkwistingOfSchulden || r.inschrijvingBepaald
  | .mentorschap => false

/-- **Dat iemand een mentor heeft, staat nergens openbaar**, terwijl een rechtshandeling wel vernietigbaar is tegenover wie het had moeten weten (art. 1:457). -/
theorem art1_391_mentor (g : Beschermingsgrond) (b : Bool) : ({ soort := .mentorschap, grond := g, inschrijvingBepaald := b } : Registermaatregel).ingeschreven = false := rfl

/-- Art. 1:391 lid 2–4: inzage is gratis, een uittreksel kost geld. De inschrijving wordt doorgehaald de dag na afloop van de termijn, bij gewijsde van de opheffing of na bericht van overlijden. -/
@[artikel "1:391" 2, artikel "1:391" 3, artikel "1:391" 4]
def art1_391_doorhalen (termijnEinde opheffingGewijsde berichtOverlijden : Option Dag) : Option Dag := termijnEinde.map (· + 1) <|> opheffingGewijsde <|> berichtOverlijden

vereist WetGriffierechtenBurgerlijkeZaken voor art1_391_doorhalen omdat "art. 1:391 lid 2: de kosten van een uittreksel"

end Wetgeving.BurgerlijkWetboek
