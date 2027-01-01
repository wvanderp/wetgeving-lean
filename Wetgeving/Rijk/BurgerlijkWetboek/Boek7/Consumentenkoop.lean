import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Consumenteninformatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Productaansprakelijkheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ToetsingVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.AannemingVanWerk

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 1: prijs, consumentenkoop en ongevraagd toezenden (art. 7:4–7:7)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De gewone consumentenkoop (art. 7:5 lid 1 onder a, lid 2 en 3) staat in `Overeenkomsten.lean`. Hier staan de uitbreidingen van lid 4–6, de digitale begrippen en wat partijen niet mogen afspreken. De commerciële garantie (art. 7:6a) staat in `Garantie.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De prijs (art. 7:4) -/

/-- Art. 7:4: is geen prijs bepaald, dan een redelijke. Bij het bepalen daarvan telt wat de verkoper toen gewoonlijk vroeg (oordeel). -/
@[artikel "7:4"]
def art7_4_prijs (bepaald : Option Nat) (redelijk : Nat) : Nat := bepaald.getD redelijk

/-- **Vergeten de prijs af te spreken? Dan is er toch een koop, voor een redelijke prijs.** Een prijs die wel is afgesproken geldt, ook als die niet redelijk is. -/
theorem art7_4_vergeten (p r : Nat) : art7_1_koop ⟨.zaakGeven, .geld⟩ = true ∧ art7_4_prijs none r = r ∧ art7_4_prijs (some p) r = p := ⟨rfl, rfl, rfl⟩

/-! ## Digitale begrippen (art. 7:5 lid 1 onder b–i en 7:50aa) -/

/-- Wat iets digitaals doet (art. 7:5 lid 1 onder c en d en 7:50aa onder a en b). -/
@[artikel "7:5" 1, artikel "7:50aa"]
structure DigitaalAanbod where
  /-- Gegevens die in digitale vorm worden geproduceerd en geleverd. -/
  gegevens : Bool := false
  /-- d i: een dienst om gegevens digitaal te creëren, verwerken of opslaan, of er toegang toe te krijgen. -/
  bewerkenOfToegang : Bool := false
  /-- d ii: een dienst om gegevens te delen die gebruikers zelf uploaden of creëren, of ermee te werken. -/
  delenMetGebruikers : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:5 lid 1 onder c en 7:50aa onder a. -/
@[artikel "7:5" 1, artikel "7:50aa"]
def DigitaalAanbod.digitaleInhoud (a : DigitaalAanbod) : Bool := a.gegevens

/-- Art. 7:5 lid 1 onder d en 7:50aa onder b. -/
@[artikel "7:5" 1, artikel "7:50aa"]
def DigitaalAanbod.digitaleDienst (a : DigitaalAanbod) : Bool := a.bewerkenOfToegang || a.delenMetGebruikers

/-- Iets digitaals dat bij een zaak hoort (art. 7:5 lid 1 onder b, 7:5a lid 1 en 7:50ab lid 2). -/
@[artikel "7:5" 1, artikel "7:5a" 1, artikel "7:50ab" 2]
structure DigitaalElement where
  aanbod : DigitaalAanbod := { gegevens := true }
  zaak : Object := {}
  /-- Verwerkt in de zaak of ermee onderling verbonden. -/
  verwerktOfVerbonden : Bool := true
  /-- Zonder het digitale kan de zaak haar functies niet vervullen. -/
  nodigVoorFuncties : Bool := true
  /-- Het wordt volgens de consumentenkoop met de zaak meegeleverd; `none`: dat is niet vast te stellen. Of de verkoper of een derde levert, maakt niet uit. -/
  meegeleverd : Option Bool := some true
  deriving DecidableEq, Repr

/-- Art. 7:5 lid 1 onder b: heeft de zaak hierdoor digitale elementen? -/
@[artikel "7:5" 1]
def DigitaalElement.zaakMetDigitaleElementen (e : DigitaalElement) : Bool :=
  art3_3_lid2_roerend e.zaak && (e.aanbod.digitaleInhoud || e.aanbod.digitaleDienst) && e.verwerktOfVerbonden && e.nodigVoorFuncties

/-- Art. 7:5a lid 1 en 7:50ab lid 2: valt het digitale onder de titel over koop? Ja als het volgens de koop wordt meegeleverd, en ook als niet valt aan te tonen dat het er geen deel van is. -/
@[artikel "7:5a" 1, artikel "7:50ab" 2]
def DigitaalElement.onderKoop (e : DigitaalElement) : Bool := e.zaakMetDigitaleElementen && e.meegeleverd.getD true

/-- **De besturing van een horloge valt onder de koop van het horloge, een los gekochte app niet; bij twijfel hoort het bij de koop.** Een spelletje dat op een laptop is gezet maar niet nodig is om hem te gebruiken, maakt de laptop geen zaak met digitale elementen. -/
theorem art7_5a_horloge : ({} : DigitaalElement).onderKoop = true ∧ ({ meegeleverd := none } : DigitaalElement).onderKoop = true ∧ ({ meegeleverd := some false } : DigitaalElement).onderKoop = false ∧ ({ nodigVoorFuncties := false } : DigitaalElement).onderKoop = false ∧
    ({ verwerktOfVerbonden := false } : DigitaalElement).onderKoop = false ∧ ({ zaak := voorbeeldWoning } : DigitaalElement).onderKoop = false ∧ ({ aanbod := { delenMetGebruikers := true } } : DigitaalElement).onderKoop = true ∧
    ({ aanbod := { bewerkenOfToegang := true } } : DigitaalElement).onderKoop = true ∧ ({ aanbod := {} } : DigitaalElement).onderKoop = false := by decide

/-- **Bij koop en bij productaansprakelijkheid hoort dezelfde digitale dienst bij het product**: verbonden met de zaak en nodig voor een functie. -/
theorem art7_5_alsProduct (e : DigitaalElement) (d : DigitaleDienstBijProduct) (hz : art3_3_lid2_roerend e.zaak = true) (hd : e.aanbod.digitaleDienst = true) (hv : d.geintegreerdOfVerbonden = e.verwerktOfVerbonden) (hn : d.nodigVoorFunctie = e.nodigVoorFuncties) :
    e.zaakMetDigitaleElementen = d.bijbehorend := by simp [DigitaalElement.zaakMetDigitaleElementen, DigitaleDienstBijProduct.bijbehorend, hz, hd, hv, hn]

/-- Eigenschappen waar art. 7:18 en 7:50ae naar vragen (art. 7:5 lid 1 onder e–h en 7:50aa onder i–k). -/
@[artikel "7:5" 1, artikel "7:50aa"]
inductive Gebruikskenmerk where
  /-- Werkt met wat voor dit type gewoonlijk wordt gebruikt, zonder iets om te zetten. -/ | compatibiliteit
  /-- Werkt met andere hardware of software dan gewoonlijk. -/ | interoperabiliteit
  /-- Kan zijn functies vervullen. -/ | functionaliteit
  /-- Houdt bij normaal gebruik zijn functies en prestaties; alleen bij zaken. -/ | duurzaamheid
  deriving DecidableEq, Repr

/-- Art. 7:5 lid 1 onder e en g: welk kenmerk toont het dat de zaak met deze hardware of software werkt? -/
@[artikel "7:5" 1, artikel "7:50aa"]
def samenwerking (gewoonlijkGebruikt zonderOmzetting : Bool) : Option Gebruikskenmerk := if gewoonlijkGebruikt then (if zonderOmzetting then some .compatibiliteit else none) else some .interoperabiliteit

/-- **Een printer die alleen na ombouwen met een gewone computer werkt, is niet compatibel.** Werkt hij ook met een zeldzaam systeem, dan heet dat interoperabel. -/
theorem art7_5_printer (z : Bool) : samenwerking true false = none ∧ samenwerking true true = some .compatibiliteit ∧ samenwerking false z = some .interoperabiliteit := ⟨rfl, rfl, rfl⟩

/-- Art. 7:5 lid 1 onder i: wie is producent: de fabrikant, de importeur naar de Unie of wie zijn naam, merk of ander teken op de zaak zet. -/
@[artikel "7:5" 1]
def art7_5_producent (fabrikant importeurNaarUnie zetNaamErop : Bool) : Bool := fabrikant || importeurNaarUnie || zetNaamErop

/-- **Een huismerk maakt de supermarkt producent**, net als bij productaansprakelijkheid. De importeur is het bij koop ook, terwijl hij daar een aparte rol heeft. -/
theorem art7_5_huismerk (m i : Bool) : art7_5_producent false false true = true ∧ ({ ontwierpOfZetteNaamErop := true } : Makersrol).fabrikant = true ∧ art7_5_producent false true false = true ∧
    art7_5_producent false false false = false ∧ art7_5_producent true m i = true := by cases m <;> cases i <;> decide

/-! ## Wat ook als consumentenkoop geldt (art. 7:5 lid 4–6) -/

/-- Wat er wordt geleverd aan energie (art. 7:5 lid 5). -/
@[artikel "7:5" 5]
inductive Energielevering where
  /-- `beperktVolume`: voor verkoop gereedgemaakt in een beperkt volume of bepaalde hoeveelheid, zoals een gasfles. -/
  | elektriciteitWarmteKoudeOfGas (beperktVolume : Bool)
  | stadsverwarming
  deriving DecidableEq, Repr

/-- De wegen waarlangs de regels over consumentenkoop gaan gelden (art. 7:5). -/
@[artikel "7:5" 1, artikel "7:5" 4, artikel "7:5" 5, artikel "7:5" 6]
inductive Consumentenkoopweg where
  /-- Lid 1–3. -/
  | koop (k : Koopfeiten)
  /-- Lid 4: een zaak die nog gemaakt moet worden, volgens een overeenkomst die ook aanneming van werk is (art. 7:750). -/
  | teMaken (aanneming : Contract) (zaak : Object) (aannemer opdrachtgever : Partij)
  /-- Lid 5. -/
  | energie (e : Energielevering) (afnemer : Partij)
  /-- Lid 6: levering van roerende zaken en ook diensten, door iemand in bedrijf aan een consument. -/
  | zakenEnDiensten (leverancier afnemer : Partij)
  deriving DecidableEq, Repr

/-- Art. 7:5: geldt dit artikel van titel 1 langs deze weg als regel over consumentenkoop? Bij energie niet art. 7:9, 7:11 en 7:19a; bij zaken met diensten juist alleen die drie voor de hele overeenkomst. -/
@[artikel "7:5" 1, artikel "7:5" 4, artikel "7:5" 5, artikel "7:5" 6]
def Consumentenkoopweg.geldt (w : Consumentenkoopweg) (artikel : String) : Bool := match w with
  | .koop k => k.consumentenkoop
  | .teMaken c z a o => art7_750_aanneming c && art3_3_lid2_roerend z && a.inBeroepOfBedrijf && o.consument
  | .energie e a => a.consument && !["9", "11", "19a"].contains artikel && match e with
    | .elektriciteitWarmteKoudeOfGas beperkt => !beperkt
    | .stadsverwarming => true
  | .zakenEnDiensten l a => l.inBeroepOfBedrijf && a.consument && ["9", "11", "19a"].contains artikel

/-- **Een maatkast is ook consumentenkoop, een aanbouw niet, en stroom bijna helemaal.** Voor stroom geldt de levertijd van dertig dagen niet. Bij een keuken met montage geldt voor de levertijd en het risico het hele contract als koop. -/
theorem art7_5_maatkast : let particulier : Partij := ⟨true, false⟩; let bedrijf : Partij := ⟨false, true⟩; let werk : Contract := ⟨.werk .stoffelijkWerk false .bepaald, .geld⟩
    (Consumentenkoopweg.teMaken werk {} bedrijf particulier).geldt "17" = true ∧ (Consumentenkoopweg.teMaken werk voorbeeldWoning bedrijf particulier).geldt "17" = false ∧ (Consumentenkoopweg.teMaken werk {} particulier particulier).geldt "17" = false ∧
    (Consumentenkoopweg.teMaken werk {} bedrijf bedrijf).geldt "17" = false ∧ (Consumentenkoopweg.energie (.elektriciteitWarmteKoudeOfGas false) particulier).geldt "17" = true ∧ (Consumentenkoopweg.energie .stadsverwarming particulier).geldt "28" = true ∧
    ["9", "11", "19a"].map (Consumentenkoopweg.energie .stadsverwarming particulier).geldt = [false, false, false] ∧ (Consumentenkoopweg.energie (.elektriciteitWarmteKoudeOfGas true) particulier).geldt "17" = false ∧ (Consumentenkoopweg.energie .stadsverwarming bedrijf).geldt "28" = false ∧
    ["9", "11", "19a", "21"].map (Consumentenkoopweg.zakenEnDiensten bedrijf particulier).geldt = [true, true, true, false] ∧ (Consumentenkoopweg.zakenEnDiensten particulier particulier).geldt "9" = false := by decide

/-- **Het gas uit de leiding en het gas in de fles vallen allebei onder de regels, maar langs een andere weg.** De fles is een gewone roerende zaak. -/
theorem art7_5_gasfles : (Consumentenkoopweg.koop { contract := ⟨.zaakGeven, .geld⟩, zaak := {}, verkoper := ⟨false, true⟩, koper := ⟨true, false⟩ }).geldt "9" = true ∧ (Consumentenkoopweg.energie (.elektriciteitWarmteKoudeOfGas false) ⟨true, false⟩).geldt "9" = false := by decide

/-- Art. 7:5 lid 4: welke regels gelden als de zaak nog gemaakt moet worden: koop en aanneming naast elkaar, bij strijd die over koop. Zo is het ook bij de consumentenregels van art. 6:230i lid 4. -/
@[artikel "7:5" 4]
def art7_5_lid4_regels {α : Type} (koop aanneming : α) (strijd : Bool) : List α := art6_230i_lid4_plichten koop aanneming strijd

/-- **Bij strijd wint de koop; anders gelden beide regels.** Welke van de twee de klant beter beschermt, doet er naar de tekst niet toe. -/
theorem art7_5_lid4_strijd : art7_5_lid4_regels "koop" "aanneming" true = ["koop"] ∧ art7_5_lid4_regels "koop" "aanneming" false = ["koop", "aanneming"] := ⟨rfl, rfl⟩

/-! ## Wat partijen niet mogen afspreken (art. 7:6) -/

/-- Een beding in een koopovereenkomst (art. 7:6). -/
@[artikel "7:6" 1, artikel "7:6" 2]
structure Koopbeding where
  consumentenkoop : Bool := true
  /-- Het artikel van afdeling 1–7 (art. 7:1–7:38) waarvan het afwijkt, zoals "12"; `none`: het beperkt een ander recht dat de wet de koper bij een tekortkoming geeft, zoals schadevergoeding. -/
  artikel : Option String
  /-- Bij art. 7:13: het wijkt af van de derde zin, over verkoop op afstand of buiten de verkoopruimte. -/
  derdeZin13 : Bool := false
  tenNadeleKoper : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:6 lid 2: mag van dit artikel wel worden afgeweken? Van art. 7:12, 7:13 (eerste en tweede zin), 7:26 en 7:35. Art. 7:26 lid 4 en 5 over woningen houden hun eigen verbod. -/
@[artikel "7:6" 2]
def Koopbeding.vrij (b : Koopbeding) : Bool := match b.artikel with
  | some "12" | some "26" | some "35" => true
  | some "13" => !b.derdeZin13
  | _ => false

/-- Art. 7:6: het gevolg van een beding dat apart is afgesproken. -/
@[artikel "7:6" 1, artikel "7:6" 2]
def Koopbeding.geldigheid (b : Koopbeding) : Geldigheid := if b.consumentenkoop then halfdwingend b.tenNadeleKoper b.vrij else .geldig

/-- Art. 7:6 lid 2, slot: hoe het beding wordt getoetst als het in algemene voorwaarden staat (art. 6:233). Wijkt het ten nadele van de koper af van een van die vier artikelen, dan merkt de wet zelf het als onredelijk bezwarend aan. `anders`: het gewone oordeel. Dat een beding in strijd met een ander artikel dwingend recht schendt, zegt `Koopbeding.geldigheid`. -/
@[artikel "7:6" 2]
def Koopbeding.toets (b : Koopbeding) (anders : Bedingtoets) : Bedingtoets := if b.consumentenkoop && b.tenNadeleKoper && b.vrij then .andereWet else anders

/-- **"Geen garantie, geen geld terug" is bij een winkelaankoop altijd vernietigbaar; "bezorging voor uw rekening" alleen in de kleine letters.** Een particuliere verkoper mag zijn aansprakelijkheid wel uitsluiten. -/
theorem art7_6_geenGarantie : let kleineLetters (b : Koopbeding) : Voorwaardengeval := { beding := ⟨true, false, true⟩, wederpartij := { partij := ⟨true, false⟩ }, toets := b.toets (.openNorm false) }
    ({ artikel := some "21" } : Koopbeding).geldigheid = .vernietigbaar ∧ ({ artikel := none } : Koopbeding).geldigheid = .vernietigbaar ∧ ["12", "13", "26", "35"].map (fun a => ({ artikel := some a } : Koopbeding).geldigheid) = [.geldig, .geldig, .geldig, .geldig] ∧
    ["12", "13", "26", "35"].map (fun a => (kleineLetters { artikel := some a }).vernietigbaar) = [true, true, true, true] ∧ ({ artikel := some "13", derdeZin13 := true } : Koopbeding).geldigheid = .vernietigbaar ∧ ({ artikel := some "21", consumentenkoop := false } : Koopbeding).geldigheid = .geldig ∧
    (kleineLetters { artikel := some "12", tenNadeleKoper := false }).vernietigbaar = false ∧ ({ artikel := some "21", tenNadeleKoper := false } : Koopbeding).geldigheid = .geldig ∧ (kleineLetters { artikel := some "12", consumentenkoop := false }).vernietigbaar = false := by decide

/-- **Een verbod op kleine letters die een consument bij een koop benadelen, is voorgoed.** Bij art. 7:12, 7:13 (eerste en tweede zin), 7:26 en 7:35 merkt art. 7:6 lid 2 het beding zelf als onredelijk bezwarend aan. Bij de andere artikelen, zoals 7:21, is het beding in strijd met dwingend recht (lid 1), en dan doet art. 6:240 lid 1, tweede zin, dat. In beide gevallen helpen gewijzigde omstandigheden de winkel niet (art. 6:242 lid 4). Is er geen consumentenkoop of geen nadeel voor de koper, dan beslist het gewone oordeel. -/
theorem art7_6_verbodBlijft (b : Koopbeding) (w : Bool) : let herzien (b : Koopbeding) (strijd : Bool) := art6_242_wijzigen { omstandighedenGewijzigd := true, daardoorNietMeerGerechtvaardigd := true, toets := b.toets (.openNorm w), strijdMetDwingendRecht := strijd }
    herzien b (b.geldigheid != .geldig) = !(b.consumentenkoop && b.tenNadeleKoper) ∧ herzien { artikel := some "12" } false = false ∧ ({ artikel := some "21" } : Koopbeding).geldigheid = .vernietigbaar := by
  refine ⟨?_, by cases w <;> decide, by decide⟩
  cases h1 : b.consumentenkoop <;> cases h2 : b.tenNadeleKoper <;> cases h3 : b.vrij <;> simp [Koopbeding.geldigheid, Koopbeding.toets, h1, h2, h3, halfdwingend, Wetsstrijd.gevolg, art6_242_wijzigen, Bedingtoets.doorWetAangemerkt]

/-! ## Ongevraagd toegezonden (art. 7:7) -/

/-- Iets dat iemand krijgt zonder het te hebben besteld (art. 7:7). -/
@[artikel "7:7" 1, artikel "7:7" 2]
structure Toezending where
  ontvanger : Partij := ⟨true, false⟩
  /-- Er is een zaak; anders gaat het om bijvoorbeeld een dienst of digitale inhoud. -/
  zaak : Bool := true
  /-- Lid 1: de ontvanger mag redelijkerwijs aannemen dat hij tot een koop moet worden bewogen. -/
  lijktVerkoop : Bool := true
  /-- Lid 1: dat er is toegezonden, is de ontvanger toe te rekenen. -/
  aanOntvangerToeTeRekenen : Bool := false
  /-- Lid 2: ongevraagd geleverd of verricht, zoals bedoeld in art. 6:193i onder f. -/
  ongevraagd : AgressieveLijst := .f_ongevraagd false
  /-- Lid 2, slot: de verzender wordt vertegenwoordigd. Dat maakt voor geen enkele regel uit (`art7_7_lid2_vertegenwoordigd`). -/
  verzenderVertegenwoordigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:7 lid 2: gaat het om een ongevraagde levering aan een consument, als bedoeld in art. 6:193i onder f? -/
@[artikel "7:7" 2]
def Toezending.lid2 (t : Toezending) : Bool := t.ontvanger.consument && match t.ongevraagd with
  | .f_ongevraagd _ => t.ongevraagd.agressief
  | _ => false

/-- Art. 7:7 lid 1 en 2: mag de ontvanger de zaak gratis houden, wat de verzender ook zegt? -/
@[artikel "7:7" 1, artikel "7:7" 2]
def Toezending.magHouden (t : Toezending) : Bool := t.zaak && (t.lijktVerkoop || t.lid2) && !t.aanOntvangerToeTeRekenen

/-- Art. 7:7 lid 1 en 2: ontstaat een plicht om te betalen? De levering zelf geeft die nooit. Zwijgen ook niet als de ontvanger de zaak gratis mag houden, consument of bedrijf (lid 1: "ongeacht enige andersluidende mededeling van de verzender"), en bij een consument evenmin als er geen zaak is of de toezending
hem is toe te rekenen (lid 2). Buiten die gevallen beslist het gewone recht of zwijgen aanvaarding is (`aanvaard`). Leeskeuze: wie uitdrukkelijk ja zegt, sluit alsnog een overeenkomst en betaalt daarom. Andere lezing: "geen verplichting tot betaling ontstaat" geldt dan voor een consument ook. -/
@[artikel "7:7" 1, artikel "7:7" 2]
def Toezending.moetBetalen (t : Toezending) (aanvaard alleenGezwegen : Bool) : Bool := aanvaard && !(alleenGezwegen && (t.lid2 || t.magHouden))

/-- Art. 7:7 lid 3: wat de verzender aan terugzendkosten draagt als de ontvanger de zaak terugstuurt, "in de gevallen, bedoeld in de leden 1–2". Leeskeuze: bij een consument is dat elke ongevraagde levering van een zaak (lid 2, eerste zin), ook als die hem is toe te rekenen en hij haar dus niet mag houden.
Andere lezing: alleen wie de zaak mag houden, stuurt haar op kosten van de verzender terug. -/
@[artikel "7:7" 3]
def Toezending.terugzendkosten (t : Toezending) (kosten : Nat) : Nat := if t.magHouden || (t.zaak && t.lid2) then kosten else 0

/-- **Een pakje sokken dat je niet bestelde, mag je houden, en een factuur erbij verandert dat niet.** Zwijgen is geen ja, ook niet voor een bedrijf, dat het pakje net zo goed mag houden. Wie zelf een proefabonnement aanvroeg, valt er niet onder. Alleen een consument is ook beschermd als er geen zaak is, zoals bij een dienst: daar beslist voor een bedrijf het gewone recht. -/
theorem art7_7_sokken (k : Nat) (a : Bool) : let sokken : Toezending := {}; let bedrijf : Toezending := { ontvanger := ⟨false, true⟩ }
    sokken.magHouden = true ∧ sokken.moetBetalen a true = false ∧ sokken.moetBetalen true false = true ∧ sokken.terugzendkosten k = k ∧ ({ aanOntvangerToeTeRekenen := true, ongevraagd := .f_ongevraagd true } : Toezending).magHouden = false ∧
    ({ aanOntvangerToeTeRekenen := true, ongevraagd := .f_ongevraagd true } : Toezending).terugzendkosten k = 0 ∧ bedrijf.magHouden = true ∧ bedrijf.moetBetalen true true = false ∧ bedrijf.moetBetalen true false = true ∧ { bedrijf with zaak := false }.moetBetalen true true = true ∧ { bedrijf with aanOntvangerToeTeRekenen := true }.moetBetalen true true = true ∧ ({ aanOntvangerToeTeRekenen := true } : Toezending).moetBetalen true true = false ∧ ({ zaak := false } : Toezending).magHouden = false ∧ ({ zaak := false } : Toezending).moetBetalen true true = false ∧
    ({ lijktVerkoop := false } : Toezending).magHouden = true ∧ ({ lijktVerkoop := false, ontvanger := ⟨false, true⟩ } : Toezending).magHouden = false := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Kwam het pakje door de klant zelf, dan mag hij het niet houden, maar het terugsturen kost hem niets** (art. 7:7 lid 3). Een bedrijf in dat geval betaalt het terugsturen zelf, en zonder zaak valt er niets terug te sturen. -/
theorem art7_7_lid3_terugsturen (k : Nat) : let t : Toezending := { aanOntvangerToeTeRekenen := true }
    t.magHouden = false ∧ t.terugzendkosten k = k ∧ { t with ontvanger := ⟨false, true⟩ }.terugzendkosten k = 0 ∧ { t with zaak := false }.terugzendkosten k = 0 ∧ ({ ontvanger := ⟨false, true⟩ } : Toezending).terugzendkosten k = k := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Dat een incassobureau of agent namens de verzender schrijft, verandert niets** (art. 7:7 lid 2, slot): houden, niet betalen en de terugzendkosten blijven gelijk. -/
theorem art7_7_lid2_vertegenwoordigd (t : Toezending) (v a z : Bool) (k : Nat) : { t with verzenderVertegenwoordigd := v }.magHouden = t.magHouden ∧ { t with verzenderVertegenwoordigd := v }.moetBetalen a z = t.moetBetalen a z ∧ { t with verzenderVertegenwoordigd := v }.terugzendkosten k = t.terugzendkosten k := ⟨rfl, rfl, rfl⟩

/-- **Wat de ontvanger mag houden, is ook een oneerlijke handelspraktijk als de verzender er geld voor vraagt** (art. 6:193b lid 3 en 6:193i onder f). -/
theorem art7_7_oneerlijk (t : Toezending) (h : t.lid2 = true) : (Oneerlijkheidsgrond.agressieveLijst t.ongevraagd).oneerlijk = true := by
  cases ho : t.ongevraagd <;> simp_all [Toezending.lid2, Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Oneerlijkheidsgrond.agressief]

end Wetgeving.BurgerlijkWetboek
