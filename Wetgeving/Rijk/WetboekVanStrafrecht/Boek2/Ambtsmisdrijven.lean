import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.LevenEnLichaam
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid

/-!
# Wetboek van Strafrecht, Boek 2, titel XXVIII: ambtsmisdrijven (art. 355–380)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 362, 369, 374, 374bis en 375 zijn vervallen. Wie ambtenaar of rechter is, zegt art. 84 (`Functionaris`). Begaat een
ambtenaar een ander misdrijf met schending van zijn ambtsplicht, dan verhoogt art. 44 de straf met een derde (`art44_straf`).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 355–358: bewindslieden en gewapende macht -/

/-- Art. 355: de minister of staatssecretaris die de Grondwet of een andere regeling schendt, met het onderdeel. -/
@[artikel "355"]
def art355 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"355" 0 (gevangenisOfBoete (jaar 3) .vierde) onderdeel
/-- Art. 356: door grove schuld een wet niet uitvoeren. -/
@[artikel "356"]
def art356 : Strafbepaling := strafbaar sr!"356" 0 (hechtenisOfBoete (.maanden 6) .derde)

/-- Wat een bewindspersoon doet. -/
@[artikel "355", artikel "356"]
structure Bewindsfeiten where
  /-- Weet dat de Grondwet, een andere wet of een algemene maatregel van bestuur wordt geschonden. -/
  weetVanSchending : Bool := false
  /-- 1°: een koninklijk besluit medeondertekend. -/
  medeondertekend : Bool := false
  /-- 2°: een koninklijk besluit uitgevoerd, met wie het heeft ondertekend. -/
  uitgevoerdBesluit : Option (List Grondwet.Persoon) := none
  /-- 2°: hij weet wie het besluit heeft ondertekend. -/
  weetWieTekende : Bool := false
  /-- 3°: een beschikking of bevel gegeven of gehandhaafd. -/
  beschikkingOfBevel : Bool := false
  /-- 4°: een bepaling niet uitgevoerd die tot zijn taak hoort of hem is opgedragen. -/
  uitvoeringNagelaten : Bool := false
  opzet : Bool := false
  groveSchuld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 355 onder 2°: hij voert een koninklijk besluit uit en weet dat "de vereiste medeondertekening van een minister of
staatssecretaris" ontbreekt. Die eis komt uit art. 47 Grondwet. -/
@[artikel "355"]
def Bewindsfeiten.uitgevoerdZonderMedeondertekening (f : Bewindsfeiten) : Bool :=
  f.weetWieTekende && f.uitgevoerdBesluit.any fun namen => !namen.any (·.isBewindspersoon)

/-- Art. 355 en 356: welke bepaling geldt? -/
@[artikel "355", artikel "356"]
def Bewindsfeiten.toepasselijk (f : Bewindsfeiten) : Option Strafbepaling :=
  (art355 1).als (f.medeondertekend && f.weetVanSchending) <|> (art355 2).als f.uitgevoerdZonderMedeondertekening <|>
    (art355 3).als (f.beschikkingOfBevel && f.weetVanSchending) <|> (art355 4).als (f.uitvoeringNagelaten && f.opzet) <|>
    art356.als (f.uitvoeringNagelaten && f.groveSchuld)

/-- **Een minister die door grove schuld een onwettig besluit neemt, is niet strafbaar.** Grove schuld telt alleen bij het niet
uitvoeren van een regeling. -/
theorem art356_alleenNalaten (f : Bewindsfeiten) (h : f.uitvoeringNagelaten = false) (h' : f.weetVanSchending = false)
    (h'' : f.uitgevoerdZonderMedeondertekening = false) : f.toepasselijk = none := by
  simp [Bewindsfeiten.toepasselijk, Strafbepaling.als, h, h', h'']

/-- **Wie een besluit uitvoert dat volgens art. 47 Grondwet is ondertekend, pleegt nooit het feit van onderdeel 2°.** Andersom gaat
het niet op: ontbreekt juist de handtekening van de Koning, dan is het besluit ongeldig, maar is de uitvoering niet strafbaar. -/
theorem art355_onder2_art47 (f : Bewindsfeiten) (namen : List Grondwet.Persoon) (h : f.uitgevoerdBesluit = some namen)
    (h47 : Grondwet.art47_ondertekend namen = true) : f.uitgevoerdZonderMedeondertekening = false := by
  simp only [Grondwet.art47_ondertekend, Bool.and_eq_true] at h47
  simp [Bewindsfeiten.uitgevoerdZonderMedeondertekening, h, h47.2]

/-- Een besluit met alleen de handtekening van de Koning uitvoeren is strafbaar; een besluit zonder die handtekening uitvoeren niet,
al voldoen beide niet aan art. 47 Grondwet. -/
theorem art355_onder2_handtekeningen :
    Grondwet.art47_ondertekend [.koning] = false ∧ Grondwet.art47_ondertekend [.ministerPresident] = false ∧
    ({ uitgevoerdBesluit := some [.koning], weetWieTekende := true } : Bewindsfeiten).toepasselijk = some (art355 2) ∧
    ({ uitgevoerdBesluit := some [.ministerPresident], weetWieTekende := true } : Bewindsfeiten).toepasselijk = none := by decide

/-- Art. 357: de bevelhebber die weigert de gewapende macht op wettige vordering in te zetten. -/
@[artikel "357"]
def art357 : Strafbepaling := strafbaar sr!"357" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 357: de bestanddelen. -/
@[artikel "357"]
def art357_vervuld (bevelhebber wettigeVorderingBurgerlijkGezag weigertOfNalaatOpzettelijk : Bool) : Bool :=
  bevelhebber && wettigeVorderingBurgerlijkGezag && weigertOfNalaatOpzettelijk

/-- Art. 358 lid 1: de ambtenaar die de gewapende macht tegen de wet inroept. -/
@[artikel "358" 1]
def art358_lid1 : Strafbepaling := strafbaar sr!"358" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 358 lid 2: en de uitvoering is daardoor verhinderd. -/
@[artikel "358" 2]
def art358_lid2 : Strafbepaling := strafbaar sr!"358" 2 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 358: welk lid geldt? -/
@[artikel "358" 1, artikel "358" 2]
def art358_toepasselijk (ambtenaar opzettelijkIngeroepen tegenWetBevelOfUitspraak uitvoeringVerhinderd : Bool) :
    Option Strafbepaling :=
  (if uitvoeringVerhinderd then art358_lid2 else art358_lid1).als (ambtenaar && opzettelijkIngeroepen && tegenWetBevelOfUitspraak)

/-! ## Art. 359–361: geld, boeken en bewijsstukken -/

/-- Art. 359: verduistering in het ambt. -/
@[artikel "359"]
def art359 : Strafbepaling := strafbaar sr!"359" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 360: controleboeken vervalsen. -/
@[artikel "360"]
def art360 : Strafbepaling := strafbaar sr!"360" 0 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 361: bewijsstukken, akten of registers verduisteren of vernielen. -/
@[artikel "361" 1]
def art361 : Strafbepaling := strafbaar sr!"361" 1 (gevangenisOfBoete (jaar 4 + maand 6) .vijfde)

/-- Wat een ambtenaar opzettelijk doet met wat hij in zijn bediening onder zich heeft. Een ander laten begaan of als
medeplichtige bijstaan telt als zelf doen. -/
@[artikel "359", artikel "360", artikel "361" 1]
inductive Ambtsgoed where
  | geldOfGeldswaardigPapier
  | controleboekVervalst
  /-- Ook bewijs voor een internationaal gerecht (art. 361 lid 2). -/
  | bewijsAkteOfRegister
  deriving DecidableEq, Repr

/-- Art. 359–361: welke bepaling geldt? Ze gelden ook voor wie tijdelijk met een openbare dienst is belast. -/
@[artikel "359", artikel "360", artikel "361" 1, artikel "361" 2]
def ambtsgoed_toepasselijk (ambtenaarOfOpenbareDienst opzet zelfToegelatenOfBijgestaan : Bool) (g : Ambtsgoed) :
    Option Strafbepaling :=
  (match g with | .geldOfGeldswaardigPapier => art359 | .controleboekVervalst => art360 | .bewijsAkteOfRegister => art361).als
    (ambtenaarOfOpenbareDienst && opzet && zelfToegelatenOfBijgestaan)

/-- **Voor een ambtenaar is medeplichtigheid hetzelfde als plegen.** Buiten het ambt trekt art. 49 een derde af. Voor een
kasbeambte die een dief helpt, blijft het zes jaar; de gewone medeplichtige aan diefstal krijgt hoogstens twee jaar en acht
maanden. -/
theorem art359_medeplichtig : ambtsgoed_toepasselijk true true true .geldOfGeldswaardigPapier = some art359 ∧
    3 * art359.gevangenis > 2 * (2 * jaar 4) ∧ jaar 4 - jaar 4 / 3 = jaar 2 + maand 8 := by decide

/-! ## Art. 363–364a: omkoping -/

/-- Art. 363 lid 1: de omgekochte ambtenaar, met het onderdeel. -/
@[artikel "363" 1]
def art363_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"363" 1 (gevangenisOfBoete (jaar 6) .vijfde) onderdeel
/-- Art. 363 lid 2: wie nog ambtenaar moet worden. -/
@[artikel "363" 2]
def art363_lid2 : Strafbepaling := strafbaar sr!"363" 2 (art363_lid1 1).straf
/-- Art. 363 lid 3: een politieke ambtsdrager. -/
@[artikel "363" 3]
def art363_lid3 : Strafbepaling := strafbaar sr!"363" 3 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 364: de omgekochte rechter; lid 1 en 3 bij aannemen, lid 2 en 4 bij vragen. -/
@[artikel "364" 1, artikel "364" 2, artikel "364" 3, artikel "364" 4]
def art364 (lid : Nat) : Strafbepaling :=
  strafbaar sr!"364" lid (gevangenisOfBoete (if lid ≤ 2 then jaar 9 else jaar 12) .vijfde)

/-- Art. 363–364a: welke bepaling geldt voor wie een gift, belofte of dienst aanneemt of vraagt? `politiek`: het feit houdt
verband met de hoedanigheid van minister, staatssecretaris, commissaris van de Koning, gedeputeerde, burgemeester, wethouder of
volksvertegenwoordiger. Bij aannemen moet hij het doel weten of redelijkerwijs vermoeden. Vreemde ambtenaren en rechters tellen
mee, en voormalige ambtenaren bij een beloning (art. 364a). Art. 363 lid 4 en 364 lid 5 staan in `Strafbepaling.voorMogendheid`. -/
@[artikel "363" 1, artikel "363" 2, artikel "363" 3, artikel "364" 1, artikel "364" 2, artikel "364" 3, artikel "364" 4,
  artikel "364a" 1, artikel "364a" 2, artikel "364a" 3]
def omgekocht_toepasselijk (wie : Omgekochte) (doel : Omkoopdoel) (vraagt : Bool) (weetOfVermoedt : Bool := true)
    (politiek : Bool := false) : Option Strafbepaling :=
  let ambt (n : Nat) := if politiek then art363_lid3 else art363_lid1 n
  if !(vraagt || weetOfVermoedt) then none else match wie, doel with
  | .ambtenaar, .bewegen => some (ambt (if vraagt then 3 else 1))
  | .ambtenaar, .beloning | .voormaligAmbtenaar, .beloning => some (ambt (if vraagt then 4 else 2))
  | .aankomend gevolgd, .bewegen => art363_lid2.als gevolgd
  | .rechter, .beslissing => some (art364 (if vraagt then 2 else 1))
  | .rechter, .veroordeling => some (art364 (if vraagt then 4 else 3))
  | _, _ => none

/-- **Geven en nemen sluiten op elkaar aan.** Bij elke soort functionaris en elk doel zijn de gever (art. 177 en 178) en de
ontvanger (art. 363 en 364) samen strafbaar of samen straffeloos, met dezelfde straf, zolang de ontvanger geen politieke
ambtsdrager is. -/
theorem omkoping_spiegel (w : Omgekochte) (d : Omkoopdoel) (v : Bool) :
    (omgekocht_toepasselijk w d v).map (·.straf) = (omkoping_toepasselijk true w d).map (·.straf) := by
  cases w with
  | aankomend g => cases g <;> cases d <;> cases v <;> decide
  | _ => cases d <;> cases v <;> decide

/-- Ook als een buitenlandse mogendheid erachter zit, blijven gever en ontvanger gelijk bestraft: beide een derde hoger. -/
theorem omkoping_spiegel_mogendheid (w : Omgekochte) (d : Omkoopdoel) (v m : Bool) :
    (omgekocht_toepasselijk w d v).map (·.voorMogendheid m |>.straf) = (omkoping_toepasselijk true w d).map (·.voorMogendheid m |>.straf) := by
  cases w with
  | aankomend g => cases g <;> cases d <;> cases v <;> cases m <;> decide
  | _ => cases d <;> cases v <;> cases m <;> decide

/-- **De minister die zich laat omkopen krijgt acht jaar, de omkoper zes.** Lid 3 van art. 363 heeft geen tegenhanger in
art. 177. Voorbereiding is daardoor bij de minister strafbaar en bij zijn omkoper niet. -/
theorem omkoping_politiek : (omgekocht_toepasselijk .ambtenaar .bewegen false true true).map (·.gevangenis) = some (jaar 8) ∧
    (omkoping_toepasselijk true .ambtenaar .bewegen).map (·.gevangenis) = some (jaar 6) ∧
    art363_lid3.voorbereidingStrafbaar = true ∧ art177_lid1.voorbereidingStrafbaar = false := by decide

/-- Art. 364a lid 1: de artikelen waarvoor buitenlandse ambtenaren meetellen. -/
@[artikel "364a" 1]
def art364a_lid1_geldtVoor (a : Artikelnr) : Bool := srs!"358 t/m 361, 363, 365 t/m 371, 376".bevat a

/-! ## Art. 365–371: misbruik van bevoegdheid -/

/-- Art. 365: iemand door misbruik van gezag dwingen. -/
@[artikel "365"]
def art365 : Strafbepaling := strafbaar sr!"365" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 365: de bestanddelen. -/
@[artikel "365"]
def art365_vervuld (ambtenaar misbruikVanGezag dwingtTotDoenNietDoenOfDulden : Bool) : Bool :=
  ambtenaar && misbruikVanGezag && dwingtTotDoenNietDoenOfDulden

/-- **Dwang door een ambtenaar weegt even zwaar als dwang door een burger.** Art. 284 stelt ook twee jaar, met dezelfde boete.
Art. 44 kan de straf voor art. 284 bij een ambtenaar nog met een derde verhogen; bij art. 365 zit de hoedanigheid al in het
feit. -/
theorem art365_gelijk284 : art365.straf = art284.straf ∧ art44_straf art284.straf true true =
    gevangenisOfBoete (jaar 2 + maand 8) .vierde := by decide

/-- Art. 366: knevelarij. -/
@[artikel "366"]
def art366 : Strafbepaling := strafbaar sr!"366" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 366: iets als verschuldigd vorderen, ontvangen of inhouden, wetend dat het niet verschuldigd is. -/
@[artikel "366"]
def art366_vervuld (ambtenaarInFunctie gevorderdOntvangenOfIngehouden alsVerschuldigd weetNietVerschuldigd : Bool) : Bool :=
  ambtenaarInFunctie && gevorderdOntvangenOfIngehouden && alsVerschuldigd && weetNietVerschuldigd

/-- Art. 367 lid 1: de bewaker die een gevangene opzettelijk laat ontsnappen of helpt. -/
@[artikel "367" 1]
def art367_lid1 : Strafbepaling := strafbaar sr!"367" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 367 lid 2: door schuld. -/
@[artikel "367" 2]
def art367_lid2 : Strafbepaling := strafbaar sr!"367" 2 (hechtenisOfBoete (.maanden 2) .tweede)
/-- Art. 367: welk lid geldt? -/
@[artikel "367" 1, artikel "367" 2]
def art367_toepasselijk (ambtenaarMetBewaking rechtmatigVanVrijheidBeroofd ontsnaptOfBevrijd : Bool) (s : Schuld) :
    Option Strafbepaling :=
  let f := ambtenaarMetBewaking && rechtmatigVanVrijheidBeroofd && ontsnaptOfBevrijd
  art367_lid1.als (f && s == .opzet) <|> art367_lid2.als (f && s == .schuld)

/-- **De cipier krijgt minder dan de buitenstaander.** Wie een gevangene bevrijdt, krijgt naar art. 191 vier jaar; de bewaker
die hetzelfde doet, naar art. 367 drie. Leest men art. 367 als bijzondere bepaling (art. 55 lid 2), dan werkt het vertrouwen dat
in de bewaker is gesteld in zijn voordeel. -/
theorem art367_lichterDan191 : art367_lid1.gevangenis + jaar 1 = art191.gevangenis := by decide

/-- Art. 368 lid 1: een wederrechtelijke vrijheidsberoving niet melden of er niet van laten blijken, met het onderdeel. -/
@[artikel "368" 1]
def art368_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"368" 1 (gevangenisOfBoete (jaar 3) .vierde) onderdeel
/-- Art. 368 lid 2: door schuld. -/
@[artikel "368" 2]
def art368_lid2 : Strafbepaling := strafbaar sr!"368" 2 (hechtenisOfBoete (.maanden 3) .tweede)
/-- Art. 368: welke bepaling geldt? `gevorderd`: iemand vorderde van een opsporingsambtenaar om van de vrijheidsberoving te doen
blijken, of hij moest haar aan de hogere macht melden. -/
@[artikel "368" 1, artikel "368" 2]
def art368_toepasselijk (opsporingsambtenaar gevorderd kennisUitBediening nagelaten : Bool) (s : Schuld) : Option Strafbepaling :=
  let onder1 := opsporingsambtenaar && gevorderd && nagelaten
  let onder2 := kennisUitBediening && nagelaten
  (art368_lid1 1).als (onder1 && s == .opzet) <|> (art368_lid1 2).als (onder2 && s == .opzet) <|>
    art368_lid2.als ((onder1 || onder2) && s == .schuld)

/-- Art. 370 lid 1: een ambtenaar die onbevoegd binnentreedt of blijft. -/
@[artikel "370" 1]
def art370_lid1 : Strafbepaling := strafbaar sr!"370" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 370 lid 2: bij een doorzoeking onbevoegd papieren onderzoeken of in beslag nemen. -/
@[artikel "370" 2]
def art370_lid2 : Strafbepaling := strafbaar sr!"370" 2 art370_lid1.straf
/-- Art. 370: welk lid geldt? Beide vragen dat de ambtenaar zijn bevoegdheid overschrijdt of de vormen niet in acht neemt. -/
@[artikel "370" 1, artikel "370" 2]
def art370_toepasselijk (ambtenaar bevoegdheidOverschredenOfVormverzuim binnentredenOndanksBewoner nietVertrokkenOpVordering
    papierenOnderzochtBijDoorzoeking : Bool) : Option Strafbepaling :=
  art370_lid1.als (ambtenaar && ((bevoegdheidOverschredenOfVormverzuim && binnentredenOndanksBewoner) || nietVertrokkenOpVordering)) <|>
    art370_lid2.als (ambtenaar && bevoegdheidOverschredenOfVormverzuim && papierenOnderzochtBijDoorzoeking)

/-- Art. 370 lid 1 voor een woning: de Algemene wet op het binnentreden bepaalt de bevoegdheid en de vormen. Een kleine vormfout telt
naar de letter ook, zoals het niet noemen van het doel. -/
@[artikel "370" 1]
def art370_woning (b : AlgemeneWetOpHetBinnentreden.Binnentreding) : Option Strafbepaling :=
  art370_toepasselijk true (!AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming b) true false false

/-- Een ambtenaar is precies dan strafbaar als hij niet voldoet aan de Algemene wet op het binnentreden. -/
theorem art370_woning_rechtmatig (b : AlgemeneWetOpHetBinnentreden.Binnentreding) :
    art370_woning b = none ↔ AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming b = true := by
  cases h : AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming b <;>
    simp [art370_woning, art370_toepasselijk, Strafbepaling.als, h]

/-- **Zonder machtiging een woning in is een ambtsmisdrijf.** Is er geen dekkende machtiging, geen vrijgesteld ambt en geen acuut
gevaar (art. 2 Algemene wet op het binnentreden), dan geldt art. 370 lid 1. -/
theorem art370_zonderMachtiging (b : AlgemeneWetOpHetBinnentreden.Binnentreding)
    (h : AlgemeneWetOpHetBinnentreden.art2_machtigingInOrde b = false) : art370_woning b = some art370_lid1 := by
  simp [art370_woning, art370_toepasselijk, Strafbepaling.als, AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming, h]

/-- **Een ambtenaar die onbevoegd een woning binnentreedt, riskeert niet meer dan een burger.** Art. 370 stelt dezelfde straf
als huisvredebreuk. -/
theorem art370_gelijk138 : art370_lid1.straf = art138_lid1.straf := by decide

/-- Art. 371: onbevoegd post, telegrammen (lid 1) of gegevens over telecommunicatie (lid 2) opvragen. -/
@[artikel "371" 1, artikel "371" 2]
def art371 (lid : Nat) : Strafbepaling := strafbaar sr!"371" lid (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 371: welk lid geldt? -/
@[artikel "371" 1, artikel "371" 2]
def art371_toepasselijk (ambtenaar bevoegdheidOverschreden postOfTelegram inlichtingenTelecomverkeer : Bool) :
    Option Strafbepaling :=
  (art371 1).als (ambtenaar && bevoegdheidOverschreden && postOfTelegram) <|>
    (art371 2).als (ambtenaar && bevoegdheidOverschreden && inlichtingenTelecomverkeer)

/-- **Post opvragen zonder rechter is strafbaar, tenzij het om de nationale veiligheid gaat.** Een inbreuk die art. 13 lid 2 Grondwet
niet toelaat, overschrijdt altijd de bevoegdheid. Buiten de nationale veiligheid is dat elke inbreuk zonder rechterlijke machtiging. -/
theorem art371_grondwet (b : Grondwet.Communicatie_Inbreuk) (hr : b.machtigingRechter = false)
    (hn : b.inBelangNationaleVeiligheid = false) :
    art371_toepasselijk true (!Grondwet.art13_lid2_toegestaan b) true false = some (art371 1) ∧
    art371_toepasselijk true (!Grondwet.art13_lid2_toegestaan b) false true = some (art371 2) := by
  simp [art371_toepasselijk, Strafbepaling.als, Grondwet.art13_lid2_toegestaan, hr, hn]

/-! ## Art. 372 en 373: schending van de geweldsinstructie -/

/-- Art. 372: schending van de geweldsinstructie door schuld, met letsel (1°), zwaar letsel (2°) of de dood (3°). -/
@[artikel "372"]
def art372 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"372" 0 (gevangenisOfBoete (jaar onderdeel) .vierde) onderdeel

/-- Art. 372 en 373: welk onderdeel geldt? Ook een buitenlandse ambtenaar die hier met toestemming naar volkenrecht optreedt en
geweld mag gebruiken, valt eronder. Welke instructie geldt, zegt art. 90novies (`geldendeInstructie`). -/
@[artikel "372", artikel "373"]
def art372_toepasselijk (geweldsbevoegd instructieDoorSchuldGeschonden : Bool) (g : Letselgevolg) : Option Strafbepaling :=
  (match g with
    | .geen => none | .letsel => some 1 | .zwaarLetsel => some 2 | .dood => some 3).bind fun n =>
    (art372 n).als (geweldsbevoegd && instructieDoorSchuldGeschonden)

vereist Politiewet2012 art "7" voor art372_toepasselijk omdat "wie bevoegd is geweld te gebruiken"

/-- **De agent die door schuld een instructie schendt, staat tussen onachtzaam en roekeloos in.** Bij een dode stelt art. 372
drie jaar; art. 307 stelt twee jaar op schuld en vier op roekeloosheid. Lichter letsel is voor de agent al genoeg, terwijl
art. 308 pas bij zwaar lichamelijk letsel of tijdelijke ziekte ingrijpt. -/
theorem art372_tussenIn : art307_lid1.gevangenis < (art372 3).gevangenis ∧ (art372 3).gevangenis < art307_lid2.gevangenis ∧
    (art372 2).gevangenis = art308_lid2.gevangenis := by decide

/-! ## Art. 376–380: belangenverstrengeling, muntwezen en burgerlijke stand -/

/-- Art. 376: deelnemen aan aannemingen of leveranties onder eigen toezicht. -/
@[artikel "376"]
def art376 : Strafbepaling := strafbaar sr!"376" 0 (gevangenisOfBoete (maand 6) .vijfde)
/-- Art. 376: het toezicht of bestuur moet er zijn op het tijdstip van de handeling. -/
@[artikel "376"]
def art376_vervuld (ambtenaar opzettelijkDeelgenomen bestuurOfToezichtOpDatTijdstip : Bool) : Bool :=
  ambtenaar && opzettelijkDeelgenomen && bestuurOfToezichtOpDatTijdstip

/-- Art. 377: handel in edele metalen door personeel van het muntwezen of een waarborginstelling. -/
@[artikel "377"]
def art377 : Strafbepaling := strafbaar sr!"377" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 377: de muntmeester is uitgezonderd. -/
@[artikel "377"]
def art377_vervuld (ambtenaarMuntwezen muntmeester dienstWaarborginstelling handelInEdeleMetalen : Bool) : Bool :=
  ((ambtenaarMuntwezen && !muntmeester) || dienstWaarborginstelling) && handelInEdeleMetalen

/-- Art. 378: personeel van een waarborginstelling dat een aangeboden voorwerp afdrukt, natrekt of aan een onbevoegde
beschrijft. -/
@[artikel "378"]
def art378 : Strafbepaling := strafbaar sr!"378" 0 (alleenBoete .tweede)
/-- Art. 378: de bestanddelen. -/
@[artikel "378"]
def art378_vervuld (dienstWaarborginstelling aangebodenEdelmetaal afgedruktOfNagetrokken beschrevenAanOnbevoegde : Bool) : Bool :=
  dienstWaarborginstelling && aangebodenEdelmetaal && (afgedruktOfNagetrokken || beschrevenAanOnbevoegde)

/-- **Eén misdrijf kent alleen een geldboete.** Art. 378 stelt geen vrijheidsstraf; de verjaring is daarom zes jaar, en
voorlopige hechtenis of vervangende gevangenisstraf volgt alleen uit andere regels. -/
theorem art378_alleenBoete : art378.gevangenis = 0 ∧ art378.verjaring = some 6 := by decide

/-- Art. 379 lid 1: de ambtenaar van de burgerlijke stand die wetens meewerkt aan een dubbel huwelijk. -/
@[artikel "379" 1]
def art379_lid1 : Strafbepaling := strafbaar sr!"379" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 379 lid 2: bij een ander wettig beletsel. -/
@[artikel "379" 2]
def art379_lid2 : Strafbepaling := strafbaar sr!"379" 2 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 379: welk lid geldt? Art. 90octies stelt het geregistreerd partnerschap gelijk met het huwelijk voor de artikelen die
het noemt (`art90octies_gelijk`). -/
@[artikel "379" 1, artikel "379" 2]
def art379_toepasselijk (ambtenaarBurgerlijkeStand meegewerkt weetVanDubbelHuwelijk weetVanAnderBeletsel : Bool) :
    Option Strafbepaling :=
  art379_lid1.als (ambtenaarBurgerlijkeStand && meegewerkt && weetVanDubbelHuwelijk) <|>
    art379_lid2.als (ambtenaarBurgerlijkeStand && meegewerkt && weetVanAnderBeletsel)

/-- Art. 380: ontzetting van het kiesrecht (lid 1) of van de functies van art. 28 lid 1 onder 4° (lid 2). Ontzetting van het
ambt volgt bij elk ambtsmisdrijf uit art. 29. -/
@[artikel "380" 1, artikel "380" 2]
def art380_bijkomend (p : Wetsplaats) : Bijkomend where
  rechten := (if srs!"355, 357, 358".bevat p.artikel then [.kiesrecht] else []) ++
    (if srs!"359, 363, 364, 366".bevat p.artikel || p == art379_lid1.plaats then [.raadsmanOfBewindvoerder] else [])

/-- **Een omgekochte volksvertegenwoordiger houdt zijn kiesrecht.** Art. 380 lid 1 noemt art. 363 niet, ook niet lid 3. De
omkoper kan evenmin zijn kiesrecht verliezen. -/
theorem omkoping_kiesrecht : Recht.kiesrecht ∉ (art380_bijkomend art363_lid3.plaats).rechten ∧
    Recht.kiesrecht ∉ (omkoping_bijkomend true).rechten := by decide

/-- De strafbepalingen van titel XXVIII. -/
def titelXXVIII : List Strafbepaling :=
  [1, 2, 3, 4].map art355 ++ [art356, art357, art358_lid1, art358_lid2, art359, art360, art361] ++ [1, 2, 3, 4].map art363_lid1 ++
    [art363_lid2, art363_lid3] ++ [1, 2, 3, 4].map art364 ++
    [art365, art366, art367_lid1, art367_lid2, art368_lid1 1, art368_lid1 2, art368_lid2, art370_lid1, art370_lid2, art371 1,
     art371 2, art372 1, art372 2, art372 3, art376, art377, art378, art379_lid1, art379_lid2]

end Wetgeving.WetboekVanStrafrecht
