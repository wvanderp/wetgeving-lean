import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling

/-!
# Burgerlijk Wetboek Boek 7, titel 7, afdeling 2: lastgeving (art. 7:414 tot en met 7:424)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Lastgeving is een opdracht om voor rekening van een ander rechtshandelingen te verrichten (art. 7:414 lid 1). De bevoegdheid van de lasthebber
(art. 7:415 tot en met 7:417) en het einde van de lastgeving (art. 7:422) lopen parallel met de volmacht van Boek 3 (art. 3:60 tot en met 3:77);
waar dat zo is, staat dat in een stelling. Art. 7:424 past de afdeling toe op andere overeenkomsten van dezelfde vorm.

Art. 7:414 lid 2 (de keuze tussen eigen naam en naam van de lastgever) is een keuze van partijen en heeft geen eigen regel; art. 7:416 geldt
in beide gevallen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Lastgeving (art. 7:414 en 7:415) -/

/-- Art. 7:414 lid 1: lastgeving is de opdracht waarbij de lasthebber "voor rekening van de lastgever een of meer rechtshandelingen" verricht. `rechtshandelingenVoorRekening`: dat is de inhoud van de prestatie. -/
@[artikel "7:414" 1]
def art7_414_lid1_lastgeving (c : Contract) (rechtshandelingenVoorRekening : Bool) : Bool := art7_400_opdracht c && rechtshandelingenVoorRekening

/-- **Een opdracht om rechtshandelingen te verrichten is lastgeving; een koop of een arbeidsovereenkomst niet.** -/
theorem art7_414_lid1_onderscheid : art7_414_lid1_lastgeving ⟨.werk .dienst false .geen, .geen⟩ true = true ∧
    art7_414_lid1_lastgeving ⟨.werk .dienst false .geen, .geen⟩ false = false ∧
    art7_414_lid1_lastgeving ⟨.werk .dienst true .bepaald, .geld⟩ true = false ∧
    art7_414_lid1_lastgeving ⟨.werk .stoffelijkWerk false .geen, .geld⟩ true = false := by decide

/-- Art. 7:415: is de lastgeving met twee of meer lasthebbers aangegaan, dan is ieder van hen bevoegd zelfstandig te handelen. `true` bij twee of meer lasthebbers; de tekst kent geen afwijking. -/
@[artikel "7:415"]
def art7_415_zelfstandig (aantalLasthebbers : Nat) : Bool := decide (2 ≤ aantalLasthebbers)

/-- **Bij lastgeving geldt voor meerdere lasthebbers hetzelfde als bij volmacht (art. 3:65) zonder andersluidende bepaling.** -/
theorem art7_415_als_volmacht : art7_415_zelfstandig 1 = false ∧ art7_415_zelfstandig 2 = art3_65_alleenBevoegd false ∧
    art7_415_zelfstandig 2 = true := by decide

/-! ## De lasthebber als wederpartij en belangenconflict (art. 7:416 tot en met 7:418) -/

/-- Art. 7:416 lid 1 en 2: een lasthebber kan als wederpartij van de lastgever optreden alleen als de inhoud van de rechtshandeling zo nauwkeurig
vaststaat dat strijd tussen beider belangen is uitgesloten. Dat geldt ook als hij alleen in eigen naam mag handelen (lid 2). `inhoudNauwkeurig` is invoer. -/
@[artikel "7:416" 1, artikel "7:416" 2]
def art7_416_lid1_2_wederpartij (wederpartijOptreden inhoudNauwkeurig : Bool) : Bool := !wederpartijOptreden || inhoudNauwkeurig

/-- Art. 7:416 lid 3: is de lastgever een persoon als bedoeld in art. 7:408 lid 3 (een consument), dan is voor een rechtshandeling waarbij de lasthebber
als wederpartij optreedt zijn schriftelijke toestemming vereist, op straffe van vernietigbaarheid. -/
@[artikel "7:416" 3]
def art7_416_lid3_toestemming (lastgeverConsument wederpartijOptreden schriftelijkeToestemming : Bool) : Geldigheid :=
  if lastgeverConsument && wederpartijOptreden && !schriftelijkeToestemming then .vernietigbaar else .geldig

/-- Art. 7:416 lid 4: de lasthebber die in overeenstemming met de vorige leden als wederpartij optreedt, behoudt zijn recht op loon. Treedt hij niet als wederpartij op, dan zegt lid 4 niets en blijft het loon van 7:405 staan; de regel geeft dan `true`. -/
@[artikel "7:416" 4]
def art7_416_lid4_loon (wederpartijOptreden inhoudNauwkeurig lastgeverConsument schriftelijkeToestemming : Bool) : Bool :=
  art7_416_lid1_2_wederpartij wederpartijOptreden inhoudNauwkeurig && art7_416_lid3_toestemming lastgeverConsument wederpartijOptreden schriftelijkeToestemming == .geldig

/-- **Zonder schriftelijke toestemming van een consument is de handeling vernietigbaar, en dan is ook het loon weg.** Met toestemming blijft het loon. -/
theorem art7_416_consument : art7_416_lid3_toestemming true true false = .vernietigbaar ∧ art7_416_lid3_toestemming true true true = .geldig ∧
    art7_416_lid3_toestemming false true false = .geldig ∧ art7_416_lid4_loon true true true false = false ∧
    art7_416_lid4_loon true true true true = true ∧ art7_416_lid4_loon true false false false = false := by decide

/-- **Zelf wederpartij zijn kan alleen als de inhoud vaststaat.** Art. 3:68 laat dat "tenzij anders is bepaald"; voor de lastgeving geldt art. 7:416 lid 1 zonder die uitzondering (zie README). -/
theorem art7_416_lid1_als_3_68 (n : Bool) : art7_416_lid1_2_wederpartij true n = art3_68_selbsteintritt none n := by
  cases n <;> rfl

/-- Art. 7:417 lid 1: een lasthebber mag tevens als lasthebber van de wederpartij optreden alleen als de inhoud zo nauwkeurig vaststaat dat strijd
tussen de belangen van beide lastgevers is uitgesloten. -/
@[artikel "7:417" 1]
def art7_417_lid1_tweeLastgevers (dubbelLasthebber inhoudNauwkeurig : Bool) : Bool := !dubbelLasthebber || inhoudNauwkeurig

/-- Art. 7:417 lid 2: is een van de lastgevers een consument (art. 7:408 lid 3), dan is zijn schriftelijke toestemming vereist voor de geoorloofdheid
van zo'n handeling. Het gevolg is het verlies van loon in lid 3. -/
@[artikel "7:417" 2]
def art7_417_lid2_toestemming (dubbelLasthebber lastgeverConsument schriftelijkeToestemming : Bool) : Bool :=
  !(dubbelLasthebber && lastgeverConsument) || schriftelijkeToestemming

/-- Art. 7:417 lid 3: wie in strijd met lid 1 of 2 handelt, heeft geen recht op loon, onverminderd de schadevergoeding. Bedragen in centen. -/
@[artikel "7:417" 3]
def art7_417_lid3_loon (inStrijd : Bool) (loon : Nat) : Nat := if inStrijd then 0 else loon

/-- Art. 7:417 lid 3, slot: van deze bepaling kan niet ten nadele van de lastgever worden afgeweken. -/
@[artikel "7:417" 3]
def art7_417_lid3_dwingend (afwijkingTenNadeelLastgever : Bool) : Geldigheid := halfdwingend afwijkingTenNadeelLastgever false

/-- Art. 7:417 lid 4: is een van de lastgevers een consument (art. 7:408 lid 3) en gaat de rechtshandeling over de koop, verkoop, huur of verhuur van
een onroerende zaak of een recht daarop, dan heeft de lasthebber geen recht op loon jegens de koper of huurder. `eenLastgeverConsument`: "een der
lastgevers" is consument; dat hoeft niet de koper of huurder te zijn. -/
@[artikel "7:417" 4]
def art7_417_lid4_geenLoon (eenLastgeverConsument onroerendeKoopOfHuur : Bool) : Bool := eenLastgeverConsument && onroerendeKoopOfHuur

/-- Art. 7:417 lid 4, slot: van deze bepaling kan niet ten nadele van de koper of huurder worden afgeweken. -/
@[artikel "7:417" 4]
def art7_417_lid4_dwingend (afwijkingTenNadeelKoperOfHuurder : Bool) : Geldigheid := halfdwingend afwijkingTenNadeelKoperOfHuurder false

/-- **Een consument-lastgever die toestemming geeft, of een handeling zonder dubbele lasthebber, raakt de lasthebber niet aan.** Art. 7:417 lid 2 en de dwingende varianten. -/
theorem art7_417_lid2_voorwaarden : art7_417_lid2_toestemming false false false = true ∧ art7_417_lid2_toestemming true false false = true ∧
    art7_417_lid2_toestemming true true false = false ∧ art7_417_lid2_toestemming true true true = true ∧
    art7_417_lid4_dwingend true = .vernietigbaar ∧ art7_417_lid4_dwingend false = .geldig ∧
    art7_417_lid3_dwingend true = .vernietigbaar ∧ art7_417_lid3_dwingend false = .geldig := by decide

/-- **Een lasthebber die bij strijd tussen de belangen van twee lastgevers handelt, verliest zijn loon. Met een nauwkeurig vastgelegde inhoud niet.** Een
onroerendezaakdeal met een consument-lastgever kost het loon jegens de koper of huurder. -/
theorem art7_417_voorbeelden : art7_417_lid1_tweeLastgevers true false = false ∧ art7_417_lid3_loon (!art7_417_lid1_tweeLastgevers true false) 1000 = 0 ∧
    art7_417_lid3_loon (!art7_417_lid1_tweeLastgevers true true) 1000 = 1000 ∧ art7_417_lid2_toestemming true true false = false ∧
    art7_417_lid4_geenLoon true true = true ∧ art7_417_lid4_geenLoon true false = false ∧ art7_417_lid3_dwingend true = .vernietigbaar := by decide

/-- Art. 7:418 lid 1: heeft, buiten de gevallen van art. 7:416 en 7:417, de lasthebber direct of indirect belang bij de totstandkoming van de
rechtshandeling, dan moet hij de lastgever dat meedelen, tenzij de inhoud zo nauwkeurig vaststaat dat strijd is uitgesloten. -/
@[artikel "7:418" 1]
def art7_418_lid1_meldplicht (belangBijTotstandkoming alGeregeldIn416Of417 inhoudNauwkeurig : Bool) : Bool :=
  belangBijTotstandkoming && !alGeregeldIn416Of417 && !inhoudNauwkeurig

/-- Art. 7:418 lid 2: wie in strijd met lid 1 handelt, heeft geen recht op loon, onverminderd de schadevergoeding. `meldplicht`: lid 1 geldt; `gemeld`: de
lastgever is ingelicht. -/
@[artikel "7:418" 2]
def art7_418_lid2_geenLoon (meldplicht gemeld : Bool) : Bool := meldplicht && !gemeld

/-- Art. 7:418 lid 2, slot: van deze bepaling kan niet ten nadele van de lastgever worden afgeweken. -/
@[artikel "7:418" 2]
def art7_418_lid2_dwingend (afwijkingTenNadeelLastgever : Bool) : Geldigheid := halfdwingend afwijkingTenNadeelLastgever false

/-- **Ook de dwingende bepalingen van 7:418 lid 2 en 7:417 lid 4: van de lastgever en de koper of huurder valt niet af te wijken.** -/
theorem art7_418_lid2_dwingend_stelling : art7_418_lid2_dwingend true = .vernietigbaar ∧ art7_418_lid2_dwingend false = .geldig := by decide

/-- **Een lasthebber die een eigen belang heeft en het niet meldt, verliest zijn loon; meldt hij het, dan niet.** -/
theorem art7_418_meldplicht : art7_418_lid1_meldplicht true false false = true ∧ art7_418_lid1_meldplicht true false true = false ∧
    art7_418_lid1_meldplicht true true false = false ∧ art7_418_lid2_geenLoon (art7_418_lid1_meldplicht true false false) false = true ∧
    art7_418_lid2_geenLoon (art7_418_lid1_meldplicht true false false) true = false := by decide

/-! ## De derde, en de lastgever in de plaats van de lasthebber (art. 7:419 tot en met 7:421) -/

/-- Art. 7:419: handelde de lasthebber in eigen naam met een derde die tekortschiet, dan is die derde binnen de grenzen van zijn schadeplicht uit de wet
mede gehouden tot de schade van de lastgever. Bedragen in centen; `grensUitWet` is de grens die de wet hem stelt. -/
@[artikel "7:419"]
def art7_419_schade (inEigenNaam derdeTekortgeschoten : Bool) (schadeLastgever grensUitWet : Nat) : Nat :=
  if inEigenNaam && derdeTekortgeschoten then min schadeLastgever grensUitWet else 0

/-- **De derde is jegens de lasthebber mede gehouden tot de schade van de lastgever, alleen als de lasthebber in eigen naam handelde, en nooit meer dan de wettelijke grens.** -/
theorem art7_419_grens : art7_419_schade true true 50000 30000 = 30000 ∧ art7_419_schade true true 20000 30000 = 20000 ∧
    art7_419_schade false true 50000 30000 = 0 := by decide

/-- Art. 7:420 lid 1: komt de lasthebber zijn verplichtingen jegens de lastgever niet na, of valt hij in faillissement of schuldsanering, dan kan de lastgever de rechten van de
lasthebber jegens de derde overnemen door een schriftelijke verklaring aan hen beiden, voor zover die rechten in de onderlinge verhouding niet aan de
lasthebber toekomen. Dat laatste is per recht invoer (`onderlingBijLasthebber`). -/
@[artikel "7:420" 1]
def art7_420_lid1_overgang (grondBijLasthebber verklaringLastgever onderlingBijLasthebber : Bool) : Bool :=
  grondBijLasthebber && verklaringLastgever && !onderlingBijLasthebber

/-- Art. 7:420 lid 2: komt de derde zijn verplichtingen jegens de lasthebber niet na, dan heeft de lastgever dezelfde bevoegdheid, tenzij de lasthebber
de lastgever voldoet alsof de derde zijn verplichtingen was nagekomen. -/
@[artikel "7:420" 2]
def art7_420_lid2_overgang (derdeTekortJegensLasthebber lasthebberBetaaltAlsNagekomen verklaringLastgever : Bool) : Bool :=
  derdeTekortJegensLasthebber && !lasthebberBetaaltAlsNagekomen && verklaringLastgever

/-- Art. 7:420 lid 3: de lasthebber noemt op verzoek de naam van de derde. -/
@[artikel "7:420" 3]
def art7_420_lid3_naam (grondVoorOvergang verzoekLastgever naamGenoemd : Bool) : Bool := !(grondVoorOvergang && verzoekLastgever) || naamGenoemd

/-- **Schiet de derde tekort, dan kan de lastgever de vordering overnemen (lid 2), tenzij de lasthebber hem betaalt; de naam van de derde moet hij noemen.** -/
theorem art7_420_lid3_voorwaarden : art7_420_lid3_naam true false false = true ∧ art7_420_lid3_naam false true false = true ∧
    art7_420_lid3_naam true true false = false := by decide

theorem art7_420_overgang : art7_420_lid1_overgang true true false = true ∧ art7_420_lid1_overgang true true true = false ∧
    art7_420_lid2_overgang true false true = true ∧ art7_420_lid2_overgang true true true = false ∧
    art7_420_lid3_naam true true false = false ∧ art7_420_lid3_naam true true true = true := by decide

/-- Art. 7:421 lid 1: gaat de lasthebber tekort jegens de derde, of valt hij in faillissement of schuldsanering, dan kan de derde na schriftelijke mededeling
aan de lasthebber en de lastgever zijn rechten tegen de lastgever uitoefenen, voor zover de lastgever op dat tijdstip op overeenkomstige wijze jegens de
lasthebber gehouden is. `lastgeverGehouden`: invoer. -/
@[artikel "7:421" 1]
def art7_421_lid1_derde (grondBijLasthebber mededelingAanBeiden lastgeverGehouden : Bool) : Bool :=
  grondBijLasthebber && mededelingAanBeiden && lastgeverGehouden

/-- Art. 7:421 lid 2: de lasthebber noemt op verzoek de naam van de lastgever. -/
@[artikel "7:421" 2]
def art7_421_lid2_naam (grondVoorDerde verzoekDerde naamGenoemd : Bool) : Bool := !(grondVoorDerde && verzoekDerde) || naamGenoemd

/-- **De derde kan zich tot de lastgever wenden alleen na mededeling aan beiden, en alleen voor zover de lastgever op dat moment de lasthebber gehouden is.** -/
theorem art7_421_derde : art7_421_lid1_derde true true true = true ∧ art7_421_lid1_derde true false true = false ∧
    art7_421_lid1_derde true true false = false ∧ art7_421_lid2_naam true true false = false ∧
    art7_421_lid2_naam true false false = true ∧ art7_421_lid2_naam false false false = true ∧ art7_421_lid2_naam true true true = true := by decide

/-! ## Einde van de lastgeving (art. 7:422) -/

/-- Art. 7:422 lid 1 en 2: waardoor de lastgeving eindigt, behalve door opzegging overeenkomstig art. 7:408. De gronden zijn die van de volmacht
(art. 3:72), met de uitzonderingen van art. 3:74 lid 1, 2 en 4, die lid 2 van overeenkomstige toepassing verklaart. Een herroeping kent de lastgeving
niet: wie een lastgeving beëindigt, zegt haar op. `o`: het beding over onherroepelijkheid, als er één is. -/
@[artikel "7:422" 1, artikel "7:422" 2]
def art7_422_eindigt (e : Volmachteinde) (o : Option Onherroepelijkheid := none) : Bool :=
  match e with
  | .opzegging | .herroeping => false
  | _ => e.beeindigt o

/-- Art. 7:422 lid 1 onder a, slot: dood of ondercuratelestelling van de lastgever doet de lastgeving pas eindigen op het tijdstip waarop de lasthebber
daarvan kennis krijgt; `none`: hij weet het nog niet. Bij faillissement of schuldsanering telt de dag van het feit. -/
@[artikel "7:422" 1]
def art7_422_lid1a_vanaf (doodOfCuratele : Bool) (lasthebberKent : Option Dag) (feitDag : Dag) : Option Dag :=
  if doodOfCuratele then lasthebberKent else some feitDag

/-- Art. 7:422 lid 2: voor zover de lastgeving een rechtshandeling in het belang van de lasthebber of een derde betreft, kan worden bepaald dat zij
niet eindigt door de dood of ondercuratelestelling van de lastgever. Dit beding is een `Onherroepelijkheid` zoals bij de volmacht (art. 3:74 lid 1);
zonder dat belang werkt het niet. Het andere beding van lid 2, "niet opzegbaar door de lastgever", ligt buiten `art7_422_eindigt` (zie README). -/
@[artikel "7:422" 2]
def art7_422_lid2_beding (belangLasthebberOfDerde : Bool) : Option Onherroepelijkheid :=
  some { belangGevolmachtigdeOfDerde := belangLasthebberOfDerde, overleeftDoodEnCuratele := true }

/-- Art. 7:422 lid 3: eindigt de lastgeving door de dood of ondercuratelestelling van de lastgever, dan is de lasthebber niettemin verplicht al
datgene te doen wat de omstandigheden in het belang van de wederpartij eisen. Dezelfde plicht als art. 7:410 lid 2. Bij faillissement of schuldsanering
van de lastgever geldt deze plicht niet (`doodOfCuratele` false). -/
@[artikel "7:422" 3]
def art7_422_lid3_plicht (doodOfCuratele : Bool) (eindigtVanaf : Option Dag) : Bool := doodOfCuratele && art7_410_lid2_plicht eindigtVanaf

/-- **Na faillissement van de lastgever blijft de lasthebber niet gebonden; na zijn dood of ondercuratelestelling wel.** -/
theorem art7_422_lid3_dood : art7_422_lid3_plicht false (art7_422_lid1a_vanaf false none 100) = false ∧
    art7_422_lid3_plicht true (art7_422_lid1a_vanaf true (some 120) 100) = true ∧ art7_422_lid3_plicht true (art7_422_lid1a_vanaf true none 100) = false := by decide

/-- Art. 7:422 lid 4: eindigt de lastgeving door de dood van de lasthebber, dan zijn zijn erfgenamen die kennis ddragen verplicht al datgene te doen wat
de omstandigheden in het belang van de wederpartij eisen, net als wie in zijn dienst of met wie hij een beroep uitoefende. Dezelfde plicht als art. 7:409 lid 2. -/
@[artikel "7:422" 4]
def art7_422_lid4_plicht (eindigtDoorDood erfgenamenKennen inDienstOfBeroep : Bool) : Bool :=
  art7_409_lid2_plicht eindigtDoorDood erfgenamenKennen inDienstOfBeroep

/-- **Een lastgeving eindigt niet door opzegging, wel door de gronden van art. 3:72 (behalve een herroeping).** -/
theorem art7_422_gronden : art7_422_eindigt .opzegging = false ∧ art7_422_eindigt .herroeping = false ∧
    art7_422_eindigt .doodVolmachtgever = true ∧ art7_422_eindigt .insolventieVolmachtgever = true ∧
    art7_422_eindigt (.doodCurateleOfInsolventieGevolmachtigde false) = true := by decide

/-- **Een beding over de lastgeving in het belang van de lasthebber overleeft de dood en de curatele van de lastgever, niet zijn faillissement.** Zonder
dat belang werkt het beding niet. Art. 3:74 noemt alleen dood en curatele; het faillissement van de volmachtgever beëindigt ook een onherroepelijke
volmacht (art. 3:74 en art. 3:72). -/
theorem art7_422_lid2_belang : art7_422_eindigt .doodVolmachtgever (art7_422_lid2_beding true) = false ∧
    art7_422_eindigt .curateleVolmachtgever (art7_422_lid2_beding true) = false ∧
    art7_422_eindigt .insolventieVolmachtgever (art7_422_lid2_beding true) = true ∧
    art7_422_eindigt .doodVolmachtgever (art7_422_lid2_beding false) = true := by decide

/-- **De dood van de lastgever doet de lastgeving pas eindigen als de lasthebber het weet.** -/
theorem art7_422_lid1a_kennis : art7_422_lid1a_vanaf true none 100 = none ∧ art7_422_lid1a_vanaf true (some 120) 100 = some 120 ∧
    art7_422_lid1a_vanaf false none 100 = some 100 := by decide

/-! ## Opzegging en uitsluiting van de lastgever (art. 7:423) -/

/-- Art. 7:423 lid 1: is bedongen dat de lasthebber een recht van de lastgever in eigen naam en met uitsluiting van de lastgever uitoefent, dan mist de
lastgever die bevoegdheid voor de duur van de overeenkomst, ook jegens derden. De uitsluiting kan niet worden tegengeworpen aan derden die haar niet
kenden en niet behoorden te kennen. `derdeKentOfBehoorde`: de derde kende de uitsluiting of had haar moeten kennen. -/
@[artikel "7:423" 1]
def art7_423_lid1_uitsluitingWerkt (uitsluitingBedongen derdeKentOfBehoorde : Bool) : Bool := uitsluitingBedongen && derdeKentOfBehoorde

/-- Art. 7:423 lid 2: een rechtspersoon die statutair de gezamenlijke belangen van meer lastgevers behartigt, kan afspreken dat de lastgeving niet eindigt
door opzegging op een termijn van minder dan een jaar, noch door dood, ondercuratelestelling, faillissement of schuldsanering van de lastgever. -/
@[artikel "7:423" 2]
def art7_423_lid2_eindigtNiet (beding : Bool) (opzegTermijnMaanden : Nat) (doodCurateleOfFaillissement : Bool) : Bool :=
  beding && (opzegTermijnMaanden < 12 || doodCurateleOfFaillissement)

/-- Art. 7:423 lid 2: het beding is mogelijk alleen voor een rechtspersoon die statutair de gezamenlijke belangen van meer lastgevers behartigt. -/
@[artikel "7:423" 2]
def art7_423_lid2_beding (rechtspersoonGezamenlijkeBelangen : Bool) : Bool := rechtspersoonGezamenlijkeBelangen

/-- Art. 7:423 lid 2, eerste slot: de erfgenamen, of de curator of bewindvoerder, kunnen de overeenkomst toch opzeggen op een termijn van ten minste één
maand. Termijn in maanden. -/
@[artikel "7:423" 2]
def art7_423_lid2_opzegErfgenamen (termijnMaanden : Nat) : Bool := decide (1 ≤ termijnMaanden)

/-- Wie de bevoegdheid van de erfgenamen na de dood van de lastgever krijgt (art. 7:423 lid 2, laatste zin). -/
inductive Bevoegde where
  | erfgenamen
  | partnerVanLastgever
  deriving DecidableEq, Repr

/-- Art. 7:423 lid 2, laatste zin: wordt de nalatenschap van de lastgever ingevolge art. 4:13 van Boek 4 verdeeld, dan komt de bevoegdheid van de erfgenamen
toe aan zijn echtgenoot of geregistreerde partner. De verdeling zelf is de regel van art. 4:13 lid 1 en 6 (`art4_13_vanToepassing`). -/
@[artikel "7:423" 2]
def art7_423_lid2_bevoegde (echtgenootErft : Bool) (relatie : Relatie) (ervendeKinderen : Nat) (afdelingUitgesloten : Bool) : Bevoegde :=
  if art4_13_vanToepassing echtgenootErft relatie ervendeKinderen afdelingUitgesloten then .partnerVanLastgever else .erfgenamen

/-- **Een uitsluiting werkt niet tegen een derde te goeder trouw. Een beding tegen opzegging op korte termijn houdt de lastgeving in stand, en de erfgenamen kunnen met één maand opzeggen.** -/
theorem art7_423_lid1_lid2 : art7_423_lid1_uitsluitingWerkt true true = true ∧ art7_423_lid1_uitsluitingWerkt true false = false ∧
    art7_423_lid1_uitsluitingWerkt false true = false ∧ art7_423_lid2_eindigtNiet true 6 false = true ∧
    art7_423_lid2_eindigtNiet true 12 false = false ∧ art7_423_lid2_eindigtNiet true 12 true = true ∧
    art7_423_lid2_eindigtNiet false 6 true = false ∧ art7_423_lid2_opzegErfgenamen 0 = false ∧ art7_423_lid2_opzegErfgenamen 1 = true := by decide

/-- **Wordt de nalatenschap van de lastgever wettelijk verdeeld, dan gaat de bevoegdheid naar de partner; na scheiding van tafel en bed niet.** -/
theorem art7_423_lid2_bevoegde_voorbeeld : art7_423_lid2_bevoegde true .geregistreerd 1 false = .partnerVanLastgever ∧
    art7_423_lid2_bevoegde true .tafelEnBedGescheiden 1 false = .erfgenamen := by decide

/-! ## Andere overeenkomsten (art. 7:424) -/

/-- Art. 7:424 lid 1: de regels van art. 7:415 tot en met 7:423 gelden voor andere overeenkomsten dan lastgeving, waarbij de ene partij verplicht of
bevoegd is voor rekening van de andere rechtshandelingen te verrichten, voor zover de strekking van die bepalingen daar niet tegen is. -/
@[artikel "7:424" 1]
def art7_424_lid1_analoog (anderDanLastgeving rechtshandelingenVoorRekening strekkingVerzetZich : Bool) : Bool :=
  anderDanLastgeving && rechtshandelingenVoorRekening && !strekkingVerzetZich

/-- Art. 7:424 lid 2: lid 1 is niet van toepassing op overeenkomsten tot het vervoeren of doen vervoeren van personen of zaken. -/
@[artikel "7:424" 2]
def art7_424_lid2_geenVervoer (analoog vervoer : Bool) : Bool := analoog && !vervoer

/-- **De regels van de lastgeving gelden voor een andere overeenkomst met dezelfde vorm, niet voor vervoer.** -/
theorem art7_424_analogie : art7_424_lid2_geenVervoer (art7_424_lid1_analoog true true false) true = false ∧
    art7_424_lid2_geenVervoer (art7_424_lid1_analoog true true false) false = true ∧
    art7_424_lid1_analoog false true false = false ∧ art7_424_lid1_analoog true true true = false := by decide

end Wetgeving.BurgerlijkWetboek
