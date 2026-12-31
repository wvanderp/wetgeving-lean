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

/-- **Een opdracht om rechtshandelingen te verrichten is lastgeving; een arbeidsovereenkomst of aanneming van werk niet.** -/
theorem art7_414_lid1_onderscheid : art7_414_lid1_lastgeving ⟨.werk .dienst false .geen, .geen⟩ true = true ∧
    art7_414_lid1_lastgeving ⟨.werk .dienst false .geen, .geen⟩ false = false ∧
    art7_414_lid1_lastgeving ⟨.werk .dienst true .bepaald, .geld⟩ true = false ∧
    art7_414_lid1_lastgeving ⟨.werk .stoffelijkWerk false .geen, .geld⟩ true = false := by decide

/-- Art. 7:415: is de lastgeving met twee of meer lasthebbers aangegaan, dan is ieder van hen bevoegd zelfstandig te handelen. `none`: er is maar één lasthebber en het artikel zegt niets. De tekst kent geen afwijking. -/
@[artikel "7:415"]
def art7_415_zelfstandig (aantalLasthebbers : Nat) : Option Bool := if 2 ≤ aantalLasthebbers then some true else none

/-- **Bij lastgeving geldt voor meerdere lasthebbers hetzelfde als bij volmacht (art. 3:65) zonder andersluidende bepaling.** -/
theorem art7_415_als_volmacht : art7_415_zelfstandig 2 = some (art3_65_alleenBevoegd false) ∧ art7_415_zelfstandig 1 = none ∧
    art7_415_zelfstandig 2 = some true := by decide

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

/-- Art. 7:417 lid 1 en 2: handelt de lasthebber ten opzichte van deze lastgever "in strijd met het in de vorige leden bepaalde"? -/
@[artikel "7:417" 1, artikel "7:417" 2, artikel "7:417" 3]
def art7_417_inStrijd (dubbelLasthebber inhoudNauwkeurig lastgeverConsument schriftelijkeToestemming : Bool) : Bool :=
  !art7_417_lid1_tweeLastgevers dubbelLasthebber inhoudNauwkeurig || !art7_417_lid2_toestemming dubbelLasthebber lastgeverConsument schriftelijkeToestemming

/-- Art. 7:417 lid 3: wie in strijd met lid 1 of 2 handelt (`art7_417_inStrijd`), heeft geen recht op loon jegens die lastgever, onverminderd de schadevergoeding. Bedragen in centen. -/
@[artikel "7:417" 3]
def art7_417_lid3_loon (inStrijd : Bool) (loon : Nat) : Nat := if inStrijd then 0 else loon

/-- Art. 7:417 lid 3, slot: van deze bepaling kan niet ten nadele van de lastgever worden afgeweken. -/
@[artikel "7:417" 3]
def art7_417_lid3_dwingend (afwijkingTenNadeelLastgever : Bool) : Geldigheid := halfdwingend afwijkingTenNadeelLastgever false

/-- Art. 7:417 lid 4: treedt de lasthebber voor beide partijen op, is een van de lastgevers een consument (art. 7:408 lid 3) en gaat de rechtshandeling over de koop, verkoop, huur of verhuur van
een onroerende zaak of een recht daarop, dan heeft hij geen recht op loon jegens de koper of huurder. `eenLastgeverConsument`: "een der
lastgevers" is consument; dat hoeft niet de koper of huurder te zijn. `jegensKoperOfHuurder`: het gaat om het loon van de koper of huurder. -/
@[artikel "7:417" 4]
def art7_417_lid4_geenLoon (dubbelLasthebber eenLastgeverConsument onroerendeKoopOfHuur jegensKoperOfHuurder : Bool) : Bool :=
  dubbelLasthebber && eenLastgeverConsument && onroerendeKoopOfHuur && jegensKoperOfHuurder

/-- Art. 7:417 lid 4, slot: van deze bepaling kan niet ten nadele van de koper of huurder worden afgeweken. -/
@[artikel "7:417" 4]
def art7_417_lid4_dwingend (afwijkingTenNadeelKoperOfHuurder : Bool) : Geldigheid := halfdwingend afwijkingTenNadeelKoperOfHuurder false

/-- **Een consument-lastgever die toestemming geeft, of een handeling zonder dubbele lasthebber, raakt de lasthebber niet aan.** Art. 7:417 lid 2 en de dwingende varianten. -/
theorem art7_417_lid2_voorwaarden : art7_417_lid2_toestemming false false false = true ∧ art7_417_lid2_toestemming true false false = true ∧
    art7_417_lid2_toestemming true true false = false ∧ art7_417_lid2_toestemming true true true = true ∧
    art7_417_lid4_dwingend true = .vernietigbaar ∧ art7_417_lid4_dwingend false = .geldig ∧
    art7_417_lid3_dwingend true = .vernietigbaar ∧ art7_417_lid3_dwingend false = .geldig := by decide

/-- **Een lasthebber die voor twee partijen optreedt terwijl de inhoud niet vaststaat, of zonder toestemming van een consument, verliest zijn loon.** -/
theorem art7_417_voorbeelden : art7_417_inStrijd true false false false = true ∧ art7_417_inStrijd true true true false = true ∧
    art7_417_inStrijd true true true true = false ∧ art7_417_inStrijd true true false false = false ∧ art7_417_inStrijd false false true false = false ∧
    art7_417_lid3_loon (art7_417_inStrijd true false false false) 1000 = 0 ∧ art7_417_lid3_loon (art7_417_inStrijd true true true true) 1000 = 1000 := by decide

/-- **Een makelaar die voor koper én verkoper werkt, krijgt van de koper niets als een van beiden consument is.** Werkt hij alleen voor de koper, dan geldt lid 4 niet, en van de verkoper mag hij loon vragen. -/
theorem art7_417_lid4_makelaar (d c o j : Bool) : art7_417_lid4_geenLoon d c o j = true ↔ d = true ∧ c = true ∧ o = true ∧ j = true := by
  cases d <;> cases c <;> cases o <;> cases j <;> decide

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

/-- **Een beding dat de lasthebber zijn loon laat houden hoewel hij zijn belang verzweeg, is vernietigbaar als het de lastgever benadeelt.** -/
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

/-- Een recht dat de lastgever van de lasthebber wil overnemen (art. 7:420 lid 1 en 2). -/
@[artikel "7:420" 1, artikel "7:420" 2]
structure Overnemingsrecht where
  /-- De lasthebber sloot de overeenkomst met de derde in eigen naam. -/
  inEigenNaam : Bool := true
  /-- Het recht is "voor overgang vatbaar". -/
  overdraagbaar : Bool := true
  /-- Het komt "in de onderlinge verhouding tussen lastgever en lasthebber aan deze laatste" toe. -/
  onderlingVanLasthebber : Bool := false
  /-- De lastgever verklaarde schriftelijk, aan de lasthebber én de derde, dat het op hem overgaat. -/
  verklaringAanBeiden : Bool := true
  deriving DecidableEq, Repr

/-- Wat aan het overnemen voorafging (art. 7:420 lid 1 en 2). -/
@[artikel "7:420" 1, artikel "7:420" 2]
inductive Overnemingsgrond where
  /-- Lid 1: de lasthebber komt zijn verplichtingen jegens de lastgever niet na, of is failliet of in de schuldsanering. -/
  | bijLasthebber
  /-- Lid 2: de derde komt zijn verplichtingen tegenover de lasthebber niet na. `lasthebberVoldoet`: die voldoet de lastgever alsof de derde was nagekomen. -/
  | bijDerde (lasthebberVoldoet : Bool)
  /-- Geen van beide. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 7:420 lid 1 en 2: mag de lastgever overnemen op deze grond? -/
@[artikel "7:420" 1, artikel "7:420" 2]
def Overnemingsgrond.aanwezig : Overnemingsgrond → Bool
  | .bijLasthebber => true
  | .bijDerde lasthebberVoldoet => !lasthebberVoldoet
  | .geen => false

/-- Art. 7:420 lid 1 en 2: gaat het recht op de lastgever over? Lid 2 geeft hem "dezelfde bevoegdheid", dus met dezelfde grenzen als lid 1. -/
@[artikel "7:420" 1, artikel "7:420" 2]
def art7_420_overgang (g : Overnemingsgrond) (r : Overnemingsrecht) : Bool :=
  g.aanwezig && r.inEigenNaam && r.overdraagbaar && !r.onderlingVanLasthebber && r.verklaringAanBeiden

/-- Art. 7:420 lid 3: de lasthebber noemt op verzoek de naam van de derde. -/
@[artikel "7:420" 3]
def art7_420_lid3_naam (grondVoorOvergang verzoekLastgever naamGenoemd : Bool) : Bool := !(grondVoorOvergang && verzoekLastgever) || naamGenoemd

/-- **Zodra de lastgever een recht zou kunnen overnemen, moet de lasthebber op verzoek de naam van de derde noemen.** -/
theorem art7_420_lid3_voorwaarden : art7_420_lid3_naam true false false = true ∧ art7_420_lid3_naam false true false = true ∧
    art7_420_lid3_naam true true false = false ∧ art7_420_lid3_naam true true true = true := by decide

/-- **Gaat de lasthebber failliet of betaalt de derde niet, dan kan de lastgever de vordering overnemen (lid 1 en 2).** Niet als de lasthebber hem voldoet, in naam van de lastgever handelde, het recht zelf mag houden, of het recht niet kan overgaan. -/
theorem art7_420_overgang_grenzen (g : Overnemingsgrond) : art7_420_overgang g {} = g.aanwezig ∧ art7_420_overgang .bijLasthebber {} = true ∧
    art7_420_overgang (.bijDerde false) {} = true ∧ art7_420_overgang (.bijDerde true) {} = false ∧ art7_420_overgang .geen {} = false ∧
    art7_420_overgang g { inEigenNaam := false } = false ∧ art7_420_overgang g { overdraagbaar := false } = false ∧
    art7_420_overgang g { onderlingVanLasthebber := true } = false ∧ art7_420_overgang g { verklaringAanBeiden := false } = false := by
  rcases g with _ | v | _ <;> first | decide | (cases v <;> decide)

/-- Art. 7:421 lid 1: gaat de lasthebber, die in eigen naam met een derde contracteerde (`inEigenNaam`), tekort jegens die derde, of valt hij in faillissement of schuldsanering, dan kan de derde na schriftelijke mededeling
aan de lasthebber en de lastgever zijn rechten tegen de lastgever uitoefenen, voor zover de lastgever op dat tijdstip op overeenkomstige wijze jegens de
lasthebber gehouden is. `lastgeverGehouden`: invoer. -/
@[artikel "7:421" 1]
def art7_421_lid1_derde (inEigenNaam grondBijLasthebber mededelingAanBeiden lastgeverGehouden : Bool) : Bool :=
  inEigenNaam && grondBijLasthebber && mededelingAanBeiden && lastgeverGehouden

/-- Art. 7:421 lid 2: de lasthebber noemt op verzoek de naam van de lastgever. -/
@[artikel "7:421" 2]
def art7_421_lid2_naam (grondVoorDerde verzoekDerde naamGenoemd : Bool) : Bool := !(grondVoorDerde && verzoekDerde) || naamGenoemd

/-- **De derde kan zich tot de lastgever wenden alleen na mededeling aan beiden, en alleen voor zover de lastgever op dat moment de lasthebber gehouden is.** -/
theorem art7_421_derde : art7_421_lid1_derde true true true true = true ∧ art7_421_lid1_derde true true false true = false ∧
    art7_421_lid1_derde true true true false = false ∧ art7_421_lid1_derde false true true true = false ∧ art7_421_lid1_derde true false true true = false ∧ art7_421_lid2_naam true true false = false ∧
    art7_421_lid2_naam true false false = true ∧ art7_421_lid2_naam false false false = true ∧ art7_421_lid2_naam true true true = true := by decide

/-! ## Einde van de lastgeving (art. 7:422) -/

/-- Waardoor een lastgeving kan eindigen (art. 7:422 lid 1). -/
@[artikel "7:422" 1]
inductive Lastgevingseinde where
  /-- "opzegging overeenkomstig artikel 408". -/
  | opzegging (o : Opzegging)
  | doodLastgever
  | curateleLastgever
  /-- Faillissement of schuldsanering van de lastgever. -/
  | insolventieLastgever
  /-- Onder b: dood van de lasthebber. `andersBepaald`: partijen spraken af dat de lastgeving dan doorloopt; lid 2 verbiedt alleen een afwijking van onder a (lezing, zie README). -/
  | doodLasthebber (andersBepaald : Bool)
  /-- Onder b: curatele, faillissement of schuldsanering van de lasthebber. -/
  | curateleOfInsolventieLasthebber (andersBepaald : Bool)
  deriving DecidableEq, Repr

/-- De dood of ondercuratelestelling van de lastgever: dan telt de kennis van de lasthebber (lid 1 onder a) en loopt zijn zorg door (lid 3). -/
def Lastgevingseinde.doodOfCurateleLastgever : Lastgevingseinde → Bool
  | .doodLastgever | .curateleLastgever => true
  | _ => false

/-- Art. 7:422 lid 1 en 2: beëindigt dit de lastgeving? Lid 1 noemt de opzegging naast de andere gronden ("behalve door" is hier "naast"). `beding`: het beding van lid 2 dat de lastgever niet kan opzeggen
(`onherroepelijk`) of dat dood en curatele de lastgeving niet beëindigen, met art. 3:74 lid 1, tweede zin, 2 en 4 (na een beslissing van de rechtbank: `Bedingverzoek.uitkomst`). Het werkt als de volmacht van Boek 3; opzeggen door de lastgever staat daar voor
herroepen. `tegenover`: tegenover de wederpartij telt het vereiste belang als aanwezig, tenzij het tegendeel haar duidelijk kenbaar is (art. 3:74 lid 2). -/
@[artikel "7:422" 1, artikel "7:422" 2]
def Lastgevingseinde.eindigt (e : Lastgevingseinde) (beding : Option Onherroepelijkheid := none) (tegenover : Bedinggezichtspunt := .onderling) : Bool :=
  match e with
  | .opzegging o => o.toegestaan && (!o.doorOpdrachtgever || Volmachteinde.herroeping.beeindigt beding tegenover)
  | .doodLastgever => Volmachteinde.doodVolmachtgever.beeindigt beding tegenover
  | .curateleLastgever => Volmachteinde.curateleVolmachtgever.beeindigt beding tegenover
  | .insolventieLastgever => Volmachteinde.insolventieVolmachtgever.beeindigt beding tegenover
  | .doodLasthebber andersBepaald | .curateleOfInsolventieLasthebber andersBepaald => (Volmachteinde.doodCurateleOfInsolventieGevolmachtigde andersBepaald).beeindigt beding tegenover

/-- Art. 7:422 lid 1 onder a, slot: de dag waarop de lastgeving eindigt. Dood of ondercuratelestelling van de lastgever werkt pas op het tijdstip waarop de lasthebber
daarvan kennis krijgt (`none`: hij weet het nog niet, of het beding houdt de lastgeving in stand). Anders telt de dag van het feit, bij opzegging de dag waartegen is opgezegd. -/
@[artikel "7:422" 1]
def Lastgevingseinde.vanaf (e : Lastgevingseinde) (beding : Option Onherroepelijkheid) (lasthebberKent : Option Dag) (feitDag : Dag) : Option Dag :=
  if e.eindigt beding then (if e.doodOfCurateleLastgever then lasthebberKent else some feitDag) else none

/-- Een afspraak die de lastgeving langer laat duren dan lid 1 en art. 7:408 lid 1 zeggen (art. 7:422 lid 2). -/
@[artikel "7:422" 2]
inductive Lastgevingsbeding where
  /-- "dat zij niet door de lastgever kan worden opgezegd" -/
  | nietOpzegbaar
  /-- "dat zij niet eindigt door de dood of de ondercuratelestelling van de lastgever" -/
  | overleeftDoodOfCuratele
  /-- Dat zij zijn faillissement of schuldsanering overleeft; die uitzondering geeft lid 2 niet. -/
  | overleeftInsolventie
  deriving DecidableEq, Repr

/-- Art. 7:422 lid 2: mag dit beding? "kan niet worden afgeweken", behalve voor zover de lastgeving een rechtshandeling in het belang van de lasthebber of een derde betreft. `belang`: dat is zo.
Anders is het beding nietig (art. 3:40 lid 2), ook tussen bedrijven; art. 7:413 lid 2 beschermt alleen de consument. -/
@[artikel "7:422" 2]
def Lastgevingsbeding.geldigheid (b : Lastgevingsbeding) (belang : Bool) : Geldigheid :=
  if belang && b != .overleeftInsolventie then .geldig else ({} : Wetsstrijd).gevolg .meerzijdig

/-- Art. 7:422 lid 2: het beding als `Onherroepelijkheid` van Boek 3. Of het vereiste belang er is, weegt `Lastgevingseinde.eindigt` mee, want de wederpartij mag daarop vertrouwen (art. 3:74 lid 2). `none`: een beding dat lid 2 nooit toelaat. -/
@[artikel "7:422" 2]
def Lastgevingsbeding.werking (b : Lastgevingsbeding) (belang : Bool) : Option Onherroepelijkheid :=
  if b != .overleeftInsolventie then
    some { belangGevolmachtigdeOfDerde := belang, onherroepelijk := b == .nietOpzegbaar, overleeftDoodEnCuratele := b == .overleeftDoodOfCuratele }
  else none

/-- Art. 7:422 lid 3: eindigt de lastgeving door de dood of ondercuratelestelling van de lastgever, dan is de lasthebber niettemin verplicht al
datgene te doen wat de omstandigheden in het belang van de wederpartij eisen. Dezelfde plicht als art. 7:410 lid 2. Bij faillissement, schuldsanering of opzegging geldt zij niet. -/
@[artikel "7:422" 3]
def art7_422_lid3_plicht (e : Lastgevingseinde) (eindigtVanaf : Option Dag) : Bool := e.doodOfCurateleLastgever && art7_410_lid2_plicht eindigtVanaf

/-- **Na de dood of ondercuratelestelling van de lastgever moet de lasthebber nog doen wat nodig is; na diens faillissement niet.** Zolang hij van de dood niet weet, loopt de lastgeving zelf nog. -/
theorem art7_422_lid3_dood : art7_422_lid3_plicht .doodLastgever (Lastgevingseinde.doodLastgever.vanaf none (some 120) 100) = true ∧
    art7_422_lid3_plicht .curateleLastgever (Lastgevingseinde.curateleLastgever.vanaf none (some 120) 100) = true ∧
    art7_422_lid3_plicht .doodLastgever (Lastgevingseinde.doodLastgever.vanaf none none 100) = false ∧
    art7_422_lid3_plicht .doodLastgever (Lastgevingseinde.doodLastgever.vanaf (Lastgevingsbeding.overleeftDoodOfCuratele.werking true) (some 120) 100) = false ∧
    art7_422_lid3_plicht .insolventieLastgever (Lastgevingseinde.insolventieLastgever.vanaf none none 100) = false := by decide

/-- Art. 7:422 lid 4: eindigt de lastgeving door de dood van de lasthebber, dan rust op zijn erfgenamen die van de erfopvolging en de lastgeving weten, en op zijn werkgever of vakgenoten,
dezelfde plicht als bij de opdrachtnemer (art. 7:409 lid 2). -/
@[artikel "7:422" 4]
def art7_422_lid4_plicht (e : Lastgevingseinde) (wie : Nazorgplichtige) : Bool := wie.moet (match e with
  | .doodLasthebber _ => e.eindigt
  | _ => false)

/-- **Sterft de lasthebber, dan moet zijn kantoor waarnemen; een erfgenaam alleen als die van de erfenis en de lastgeving weet.** Gaat hij failliet, of loopt de lastgeving volgens afspraak door, dan is er geen nazorg. -/
theorem art7_422_lid4_alsOpdracht (e k : Bool) : art7_422_lid4_plicht (.doodLasthebber false) .werkgeverOfVakgenoot = true ∧
    art7_422_lid4_plicht (.doodLasthebber true) .werkgeverOfVakgenoot = false ∧ art7_422_lid4_plicht (.curateleOfInsolventieLasthebber false) .werkgeverOfVakgenoot = false ∧
    art7_422_lid4_plicht (.doodLasthebber false) (.erfgenaam e k) = (e && k) := by cases e <;> cases k <;> decide

/-- **Een lastgeving eindigt door opzegging, en door dood, curatele of insolventie van een van beiden.** De lastgever kan altijd opzeggen; een beroepsmatige lasthebber alleen zoals art. 7:408 lid 2 zegt. -/
theorem art7_422_gronden : (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with doorOpdrachtgever := true }).eindigt = true ∧
    (Lastgevingseinde.opzegging Opzegging.beroepsmatig).eindigt = false ∧
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with gewichtigeRedenen := true }).eindigt = true ∧
    Lastgevingseinde.doodLastgever.eindigt = true ∧ Lastgevingseinde.curateleLastgever.eindigt = true ∧ Lastgevingseinde.insolventieLastgever.eindigt = true ∧
    (Lastgevingseinde.doodLasthebber false).eindigt = true ∧ (Lastgevingseinde.curateleOfInsolventieLasthebber false).eindigt = true := by decide

/-- **Is de lastgeving er ook in het belang van de lasthebber of een derde, dan mag worden afgesproken dat de lastgever niet kan opzeggen, en dan overleeft zij ook zijn dood en curatele.** Zijn faillissement
nooit. De lasthebber kan nog wel opzeggen. Zonder dat belang is de afspraak nietig, ook tussen bedrijven. -/
theorem art7_422_lid2_belang : let beding := Lastgevingsbeding.nietOpzegbaar.werking true
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with doorOpdrachtgever := true }).eindigt beding = false ∧
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with gewichtigeRedenen := true }).eindigt beding = true ∧
    Lastgevingseinde.doodLastgever.eindigt beding = false ∧ Lastgevingseinde.curateleLastgever.eindigt beding = false ∧ Lastgevingseinde.insolventieLastgever.eindigt beding = true ∧
    Lastgevingseinde.doodLastgever.eindigt (Lastgevingsbeding.overleeftDoodOfCuratele.werking true) = false ∧
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with doorOpdrachtgever := true }).eindigt (Lastgevingsbeding.overleeftDoodOfCuratele.werking true) = true ∧
    Lastgevingsbeding.nietOpzegbaar.geldigheid false = .nietig ∧ Lastgevingsbeding.overleeftInsolventie.geldigheid true = .nietig ∧
    Lastgevingseinde.doodLastgever.eindigt (Lastgevingsbeding.overleeftDoodOfCuratele.werking false) = true := by decide

/-- **De wederpartij mag erop vertrouwen dat het beding klopt** (art. 3:74 lid 2): ontbreekt het belang en was dat haar niet duidelijk kenbaar, dan loopt de lastgeving voor haar door. -/
theorem art7_422_lid2_vertrouwen : let dood := Lastgevingsbeding.overleeftDoodOfCuratele.werking false; let vast := Lastgevingsbeding.nietOpzegbaar.werking false
    Lastgevingseinde.doodLastgever.eindigt dood = true ∧ Lastgevingseinde.doodLastgever.eindigt dood (.wederpartij false) = false ∧
    Lastgevingseinde.curateleLastgever.eindigt dood (.wederpartij false) = false ∧ Lastgevingseinde.insolventieLastgever.eindigt (Lastgevingsbeding.overleeftInsolventie.werking true) (.wederpartij false) = true ∧
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with doorOpdrachtgever := true }).eindigt vast = true ∧
    (Lastgevingseinde.opzegging { Opzegging.beroepsmatig with doorOpdrachtgever := true }).eindigt vast (.wederpartij false) = false ∧
    Lastgevingseinde.doodLastgever.eindigt dood (.wederpartij true) = true := by decide

/-- **De dood van de lastgever doet de lastgeving pas eindigen als de lasthebber het weet, zijn faillissement meteen.** -/
theorem art7_422_lid1a_kennis : Lastgevingseinde.doodLastgever.vanaf none none 100 = none ∧ Lastgevingseinde.doodLastgever.vanaf none (some 120) 100 = some 120 ∧
    Lastgevingseinde.insolventieLastgever.vanaf none none 100 = some 100 := by decide

/-! ## Opzegging en uitsluiting van de lastgever (art. 7:423) -/

/-- Art. 7:423 lid 1, tegenover derden: is bedongen dat de lasthebber een recht van de lastgever in eigen naam en met uitsluiting van de lastgever uitoefent, dan mist de
lastgever die bevoegdheid voor de duur van de overeenkomst, ook jegens derden. De uitsluiting kan niet worden tegengeworpen aan derden die haar niet
kenden en niet behoorden te kennen. `derdeKentOfBehoorde`: de derde kende de uitsluiting of had haar moeten kennen. `looptNog`: de overeenkomst is niet geëindigd. -/
@[artikel "7:423" 1]
def art7_423_lid1_werktTegenDerde (uitsluitingBedongen looptNog derdeKentOfBehoorde : Bool) : Bool := uitsluitingBedongen && looptNog && derdeKentOfBehoorde

/-- Art. 7:423 lid 2, eerste zin: wie mag bedingen dat de lastgeving bijna niet eindigt? De lasthebber "die de uitsluiting bedong" (lid 1), als hij een rechtspersoon is die volgens zijn statuten
de gezamenlijke belangen van meer lastgevers behartigt door hun rechten uit te oefenen. -/
@[artikel "7:423" 2]
def art7_423_lid2_magBedingen (uitsluitingBedongen rechtspersoonGezamenlijkeBelangen : Bool) : Bool := uitsluitingBedongen && rechtspersoonGezamenlijkeBelangen

/-- Wat er gebeurt terwijl het beding van art. 7:423 lid 2 geldt. Termijnen zijn in maanden. -/
@[artikel "7:423" 2]
inductive Collectiefeinde where
  | opzeggingLastgever (termijn : Nat)
  /-- De dood, curatele, het faillissement of de schuldsanering van de lastgever zelf. -/
  | doodCurateleOfInsolventie
  /-- Na zijn dood zeggen de erfgenamen op (of zijn partner, zie `art7_423_lid2_bevoegde`). -/
  | opzeggingErfgenamen (naDood : Bool) (termijn : Nat)
  | opzeggingCurator (naFaillissementOfCuratele : Bool) (termijn : Nat)
  | opzeggingBewindvoerder (naSchuldsanering : Bool) (termijn : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:423 lid 2: beëindigt dit de lastgeving, als het beding geldt? De lastgever moet een jaar of langer van tevoren opzeggen; zijn dood of insolventie beëindigt niets. Zijn erfgenamen, curator of bewindvoerder, elk in het eigen geval,
kunnen opzeggen op een termijn van ten minste één maand. -/
@[artikel "7:423" 2]
def Collectiefeinde.eindigt : Collectiefeinde → Bool
  | .opzeggingLastgever termijn => decide (12 ≤ termijn)
  | .doodCurateleOfInsolventie => false
  | .opzeggingErfgenamen geval termijn | .opzeggingCurator geval termijn | .opzeggingBewindvoerder geval termijn => geval && decide (1 ≤ termijn)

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

/-- **Wie zijn rechten met uitsluiting aan een ander geeft, kan ze zolang niet zelf uitoefenen.** Tegen een derde die daar niets van wist of hoefde te weten, werkt dat niet, en na het einde van de lastgeving ook niet. -/
theorem art7_423_lid1_uitsluiting (b l d : Bool) : art7_423_lid1_werktTegenDerde b l d = true ↔ b = true ∧ l = true ∧ d = true := by
  cases b <;> cases l <;> cases d <;> decide

/-- **Een auteur die zijn rechten bij een belangenorganisatie onderbrengt, kan worden gehouden aan een opzegtermijn van een jaar; zijn erfgenamen aan een maand.** Een gewone bv kan dat niet bedingen. -/
theorem art7_423_lid2_opzeggen : art7_423_lid2_magBedingen true true = true ∧ art7_423_lid2_magBedingen true false = false ∧ art7_423_lid2_magBedingen false true = false ∧
    (Collectiefeinde.opzeggingLastgever 11).eindigt = false ∧ (Collectiefeinde.opzeggingLastgever 12).eindigt = true ∧ Collectiefeinde.doodCurateleOfInsolventie.eindigt = false ∧
    (Collectiefeinde.opzeggingErfgenamen true 1).eindigt = true ∧ (Collectiefeinde.opzeggingErfgenamen true 0).eindigt = false ∧ (Collectiefeinde.opzeggingErfgenamen false 1).eindigt = false ∧
    (Collectiefeinde.opzeggingCurator true 1).eindigt = true ∧ (Collectiefeinde.opzeggingBewindvoerder true 1).eindigt = true := by decide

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
