import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurGebreken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtDuur

/-!
# Burgerlijk Wetboek Boek 7, titel 5: verplichtingen van de verpachter (art. 7:336–7:345)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026), art. 7:336 t/m
7:345, afdeling 6 van titel 5, en art. 7:351, dat 7:339 en 7:340 gebruiken.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Dit bestand bevat: het ter beschikking stellen en laten van het verpachte (7:336), wat een gebrek is (7:337), de herstelplicht en
het verhaal van de kosten (7:339), de vermindering van de pachtprijs (7:340), de schadevergoeding en het beding daarover (7:341 en
7:342), de ontbinding bij een gebrek dat het genot geheel onmogelijk maakt (7:343), de vrijwaring tegen derden (7:344) en de
wederopbouw na brand of storm (7:345).

**Rechten naast elkaar (7:338).** De rechten uit deze afdeling komen de pachter toe "onverminderd alle andere rechten en vorderingen". `art7_338_rechten` laat dat zien
voor ontbinding wegens een tekortkoming (6:265), die bij pacht wel door de rechter gaat (7:376).

**Verwijzingen.** Binnen het BW geen `vereist`, maar bestaande definities in Lean:
- 6:267: `Ontbindingswijze.op` (Boek6/Ontbinding.lean), in 7:343 lid 1.
- 7:325 lid 1: `art7_325_lid1_minimumMaanden` (Boek7/PachtDuur.lean), in 7:345 lid 1. Art. 7:395 tot en met 7:397 sluiten geen artikel van deze afdeling uit, maar voor
  bepaald los land wel 7:325 (`PachtLosLand.lean`). Daarom krijgt alleen de vergelijking met de wettelijke duur het `Pachtregime` als invoer.
- 3:40 lid 2 via `halfdwingend` (Boek7/Overeenkomsten.lean, zoals bij 7:755), in 7:342.
- 7:341: `art7_341_schadeplicht`, in 7:343 lid 2.
- 7:344 lid 1: `Pachtersproces.magNiet`. Dezelfde vordering is de "bewering van recht" van 7:337 lid 3 (`Pachtgebreksoort.derde`).
  Dat koppelt lid 3 aan 7:344; zie de stelling `art7_344_337_koppel`. Lezing: de bewering van
  7:337 lid 3 is de vordering zoals 7:344 lid 1 die beschrijft: uitwinning, een recht waarmee het verpachte niet belast mocht zijn, of
  (lid 3) een vordering van de hoofdverpachter.
7:351 (kleine herstellingen) staat hieronder als `kleinePachterHerstelling`; `PachtPachter.lean` vergelijkt haar met huur.
Geen andere regeling is hier nodig, dus ook geen `vereist`.

**Invoer.** Wat een kleine herstelling is (7:351), is invoer
(`Gebrekfeiten.kleineHerstelling`), en de uitzondering van 7:351 (de herstelling is nodig geworden door het tekortschieten van de
verpachter) is `nodigDoorTekortVerpachter`. De grondkamer (7:345 lid 2) en de Uitvoeringswet grondkamers (BWBR0021912) staan niet in
Lean en zijn niet gelezen; het ontheffingsbesluit is `art7_345_lid2_ontheven`. De rechter (7:345 lid 3) en zijn machtiging zijn
`art7_345_lid3_machtiging`. Er is geen `vereist` naar deze regelingen, omdat hun map niet bestaat.

**Wat bewezen is bij 7:337 lid 1.** Lid 1 is in Lean gelijk aan lid 2 (`art7_337_lid1_geldt`): de verplichtingen van deze afdeling met
betrekking tot gebreken gelden alleen bij een gebrek. Dat is de lezing van de openingszin, geen aparte stelling. Bewezen is alleen
dat `art7_337_lid1_geldt` dezelfde uitkomst geeft als lid 2 (in de stelling `art7_337_gebrek`).

**Lezingen.** Elke keuze die de tekst open laat, met de andere lezing erbij. Twijfelgevallen staan met (twijfel).
1. *7:336, "te laten" (twijfel):* de verpachter belemmert de pachter niet in het gebruik. Andere lezing: hij houdt het verpachte
   ook in die staat. Dat volgt hier uit 7:337 en 7:339, niet uit 7:336.
2. *7:336, "voor zover ... noodzakelijk":* per verpachte is het noodzakelijk ja of nee. Een deel van de zaak is niet gemodelleerd.
3. *7:337 lid 2, toerekening (twijfel):* grammaticaal hoort "niet aan de pachter toe te rekenen" bij "andere omstandigheid", niet bij
   "staat of eigenschap". Wij lezen de bijzin bij beide. Andere lezing (de grammatica): alleen bij de andere omstandigheid. Dan is een
   staat die de pachter zelf veroorzaakte een gebrek, en kan hij op 7:343 ontbinden voor wat hij zelf deed, terwijl 7:339 lid 2 hem de
   herstelplicht al ontneemt. Dat wijkt af van de bedoeling van de regel; daarom deze lezing. De grammatica is hier de onzekere kant.
4. *7:337 lid 3:* elke oorzaak wordt apart getoetst (`Pachtgebreksoort`, zoals `Huurgebreksoort` bij 7:204). Een derde geeft pas een gebrek
   als hij het gebruik feitelijk stoort en daarbij een recht beweert als bedoeld in 7:344. Andere oorzaken, zoals een lekkend dak of een
   gebruiksverbod van de overheid, vallen niet onder lid 3, ook niet als daarnaast een buurman overlast geeft. Het causale "waardoor" van
   lid 2 zit in `genotNietVerwacht`.
5. *7:339 lid 3, verhaal:* het bedrag is het minimum van de gemaakte en de redelijke kosten, en alleen bij verzuim van een bestaande
   plicht. De verrekening met de pachtprijs is de wijze van verhalen en niet gemodelleerd.
6. *7:341, "toen":* "kende of had behoren te kennen" en "te kennen gegeven" gaan over het moment van het aangaan. Andere lezing:
   ook later.
7. *7:339 lid 2 en 7:340 lid 2, aansprakelijkheid van de pachter:* of de pachter "jegens de verpachter aansprakelijk" is voor het
   ontstaan, is invoer (`pachterAansprakelijk`).
8. *7:340 lid 1, begin (twijfel):* "of" betekent: de vroegste van de dag van de kennisgeving en de dag waarop het gebrek de
   verpachter al voldoende bekend was om maatregelen te nemen. Andere lezing: alleen de kennisgeving.
9. *7:340 lid 1, "tot die waarop het gebrek is verholpen":* de dag van verhelping telt niet mee. Andere lezing: wel.
10. *7:340 lid 1, "evenredig" en afronding (modelkeuze):* de pachtprijs over de periode maal de verhouding van het verlies van genot tot
    het volle genot. De tekst zegt niets over afronding; Lean rekent in hele euro's, naar beneden afgerond. De pachtprijs voor de
    periode is invoer. Andere lezing: naar dagen.
11. *7:341, "onverminderd":* de schadeplicht van 7:341 is naast de herstelplicht van 7:339 en niet daarvan afhankelijk. Dat volgt
    uit de structuur van de regel; het is hier niet nog eens bewezen.
12. *7:342, gevolg (twijfel):* het beding is halfdwingend, dus vernietigbaar (3:40 lid 2, `halfdwingend`). De tekst zegt niets over
    het gevolg; dat komt uit Boek 3.
13. *7:343 lid 1, verzoek (twijfel):* "niet verplicht ingevolge 7:339" laat het verzoek buiten beschouwing: ook een gebrek dat de
    pachter nog niet heeft gemeld, kan het genot geheel onmogelijk maken. Andere lezing: pas na een verzoek dat niet wordt ingewilligd.
14. *7:343 lid 1, "op de voet van artikel 267 van Boek 6":* 6:267 geeft de wijze van ontbinden (verklaring of uitspraak). Het recht
    zelf komt uit 7:343, niet uit 6:265 of 6:266: er is geen tekortkoming nodig.
15. *7:344 lid 2 en 3:* bij lid 3 volstaat "een vordering betreffende het ondergepachte" van de hoofdverpachter; die komt in de plaats van de
    omschrijving in lid 1, zoals bij huur (7:211 lid 3). Andere lezing: alleen uitwinning of een recht als in lid 1. Twijfel bij lid 2: de
    kostenregel geldt hier alleen als lid 1 de plicht geeft (de vordering en de kennisgeving). Andere lezing: de vergoeding volgt de
    vordering, ook zonder kennisgeving.
16. *7:345 lid 1, "voorzover ... noodzakelijk":* de plicht is ja of nee per opstal; een deel van de opstallen is niet gemodelleerd.
17. *7:345 lid 1, "kortere dan de wettelijke duur" (twijfel):* komt er bij los land later een schuur van dezelfde verpachter (7:313 lid 3), dan maakt
    dat de bestaande pacht niet "korter": de duur volgt dan de regels voor hoeven. onbepaalde tijd (`none`) is niet korter. Geen wettelijke duur volgens
    7:325 (`none`) betekent ook: niet korter, dus de plicht blijft. Dat geldt ook voor los land waarvoor 7:395 tot en met 7:397 de wettelijke duur uitsluiten.
    Andere lezing voor het laatste: de plicht vervalt dan, of de zes jaar van 7:325 blijven hier de maat.
18. *7:345 lid 2, "of":* de twee gronden voor ontheffing zijn alternatieven: niet verzekerbaar op redelijke voorwaarden, of
    aannemelijk dat de plicht bij het tenietgaan zal vervallen op grond van lid 4 eerste zin. Het besluit van de grondkamer is invoer
    en telt alleen met de voorwaarden.
19. *7:345 lid 3, "afdoende":* de verzekering dekt brand en storm, en het bedrag is genoeg. Is er geen plicht tot wederopbouw, bijvoorbeeld na
    een ontheffing, dan is er ook geen machtiging: het gaat om "de in lid 1 genoemde verplichting". Een verzekering is voor de herbouwwaarde als het verzekerde bedrag de herbouwwaarde niet onderschrijdt
    (de slotzin van lid 3). "Niet of niet afdoende" is het tegendeel.
20. *7:345 lid 4, tweede zin (twijfel):* "door brand ontstane schade" is letterlijk brandschade; stormschade schorst dus niet. Lid 3
    spreekt bij de verzekering wel van "brand- of stormschade", wat de letterlijke lezing steunt. Andere lezing: alle schade door het
    tenietgaan.

**Invoer (open normen en feiten).** Het causale verband van lid 2 ("waardoor") is niet gemodelleerd: `genotNietVerwacht` veronderstelt
het. De soort van de kleine herstelling (7:351) is invoer, net als de uitzondering dat de verpachter ze nodig maakte. Noodzakelijkheid,
toerekenbaarheid, het kennen of behoren te kennen, het genot dat de pachter mag verwachten, de aansprakelijkheid van de pachter, de
uitgaven die redelijkerwijs niet te vergen zijn, onmogelijkheid, de redelijke kosten, onverwijldheid, het geheel onmogelijk maken van
het genot, de herbouwwaarde en de verzekering, de redelijkheid van de niet-gevergde wederopbouw, en de besluiten van de grondkamer en
de rechter.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het ter beschikking stellen en laten (art. 7:336) -/

/-- De feiten over het verpachte bij art. 7:336: is het ter beschikking gesteld, belemmert de verpachter het gebruik, en is het
voor het overeengekomen gebruik noodzakelijk. -/
structure Beschikbaarstelling where
  /-- Art. 7:336: het verpachte is ter beschikking van de pachter gesteld. -/
  terBeschikkingGesteld : Bool := false
  /-- Art. 7:336, "te laten": de verpachter belemmert het gebruik van de pachter (lezing 1). -/
  verpachterBelemmert : Bool := false
  /-- Art. 7:336, "voor zover ... noodzakelijk": dit deel is voor het overeengekomen gebruik noodzakelijk (lezing 2). -/
  noodzakelijkVoorGebruik : Bool
  deriving DecidableEq, Repr

/-- Art. 7:336: de verpachter is verplicht het verpachte ter beschikking van de pachter te stellen en te laten, voor zover dat voor
het overeengekomen gebruik noodzakelijk is. Buiten dat deel geldt de plicht niet. -/
@[artikel "7:336"]
def art7_336_voldaan (b : Beschikbaarstelling) : Bool :=
  !b.noodzakelijkVoorGebruik || (b.terBeschikkingGesteld && !b.verpachterBelemmert)

/-- **Alleen het deel dat voor het gebruik noodzakelijk is, moet ter beschikking staan en gelaten worden. Een belemmering maakt de
plicht niet waar, ook niet als het verpachte ter beschikking is gesteld.** -/
theorem art7_336_noodzakelijk :
    art7_336_voldaan { noodzakelijkVoorGebruik := false } = true ∧
    art7_336_voldaan { noodzakelijkVoorGebruik := true } = false ∧
    art7_336_voldaan { noodzakelijkVoorGebruik := true, terBeschikkingGesteld := true } = true ∧
    art7_336_voldaan { noodzakelijkVoorGebruik := true, terBeschikkingGesteld := true, verpachterBelemmert := true } = false := by
  decide

/-! ## De vordering van een derde (art. 7:344 lid 1) -/

/-- Wat er in een proces van de pachter of onderpachter wordt geëist (art. 7:344). -/
@[artikel "7:344" 1, artikel "7:344" 3]
inductive Pachtersproces where
  /-- Lid 1: een derde vordert "uitwinning": hij eist de zaak op. -/
  | uitwinning
  /-- Lid 1: een derde vordert een recht op de zaak. `volgensPachtToegestaan`: volgens de pachtovereenkomst mocht zij daarmee belast zijn. -/
  | verleningRecht (volgensPachtToegestaan : Bool)
  /-- Lid 3: de hoofdverpachter stelt tegen de onderpachter een vordering in over het ondergepachte. -/
  | doorHoofdverpachter
  deriving DecidableEq, Repr

/-- Art. 7:344 lid 1 en 3: valt deze vordering onder het artikel? "Niet belast had mogen zijn" hoort bij het recht, niet bij de uitwinning. -/
@[artikel "7:344" 1, artikel "7:344" 3]
def Pachtersproces.magNiet : Pachtersproces → Bool
  | .uitwinning | .doorHoofdverpachter => true
  | .verleningRecht toegestaan => !toegestaan

/-! ## Wat een gebrek is (art. 7:337) -/

/-- Waar een mogelijk gebrek uit bestaat (art. 7:337 lid 2 en 3). -/
@[artikel "7:337" 2, artikel "7:337" 3]
inductive Pachtgebreksoort where
  /-- Lid 2: "een staat of eigenschap van de verpachte zaak", zoals een lekkend dak. -/
  | staat
  /-- Lid 2: een "andere ... omstandigheid", zoals een gebruiksverbod van de overheid. -/
  | omstandigheid
  /-- Lid 3: een derde. `feitelijkeStoornis`: hij stoort het gebruik; `bewering`: het recht dat hij beweert, als bedoeld in art. 7:344. -/
  | derde (feitelijkeStoornis : Bool) (bewering : Option Pachtersproces)
  deriving DecidableEq, Repr

/-- De feiten over één mogelijk gebrek (art. 7:337 lid 2 en 3), en de gronden die de artikelen 7:339 en 7:340 gebruiken. Zijn er meer
oorzaken, dan is elk een eigen geval. `genotNietVerwacht` is de open norm van lid 2: daardoor ontbreekt het genot dat de pachter bij het
aangaan mag verwachten van een goed onderhouden zaak van die soort. -/
structure Gebrekfeiten where
  /-- Art. 7:337 lid 2 en 3: waar het om gaat. -/
  soort : Pachtgebreksoort := .staat
  /-- Art. 7:337 lid 2: de staat of omstandigheid is aan de pachter toe te rekenen. Dit is het tegendeel van "niet aan de pachter toe te
  rekenen"; lezing 3 bepaalt dat het voor beide takken geldt. -/
  aanPachterToerekenbaar : Bool := false
  /-- Art. 7:337 lid 2, open norm: het genot dat de pachter mag verwachten, wordt niet verschaft. -/
  genotNietVerwacht : Bool := false
  /-- Art. 7:351 (`kleinePachterHerstelling`): de soort van de kleine herstelling. Of de pachter haar moet verrichten, zie
  `kleinePachterHerstelling`. -/
  kleineHerstelling : Bool := false
  /-- Art. 7:351 (`kleinePachterHerstelling`): de kleine herstelling is nodig geworden door het tekortschieten van de verpachter in het verhelpen
  van gebreken. Dan rust zij niet op de pachter. -/
  nodigDoorTekortVerpachter : Bool := false
  /-- Art. 7:339 lid 2 en 7:340 lid 2: de pachter is jegens de verpachter aansprakelijk voor het ontstaan van het gebrek. Invoer
  (lezing 7). -/
  pachterAansprakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:337 lid 3: een feitelijke stoornis door derden zonder bewering van recht als bedoeld in art. 7:344, en een bewering van recht
zonder feitelijke stoornis, zijn geen gebreken (lezing 4). -/
@[artikel "7:337" 3]
def art7_337_lid3_uitgesloten : Pachtgebreksoort → Bool
  | .staat | .omstandigheid => false
  | .derde stoornis bewering => !(stoornis && bewering.any Pachtersproces.magNiet)

/-- Art. 7:337 lid 2: is er een gebrek? Een staat of eigenschap van de zaak, of een andere omstandigheid, die niet aan de pachter is toe te
rekenen en waardoor het genot ontbreekt dat de pachter mag verwachten (lezing 3), en die lid 3 niet uitsluit. -/
@[artikel "7:337" 2]
def art7_337_lid2_gebrek (g : Gebrekfeiten) : Bool :=
  g.genotNietVerwacht && !g.aanPachterToerekenbaar && !art7_337_lid3_uitgesloten g.soort

/-- Art. 7:337 lid 1: de verpachter heeft met betrekking tot gebreken de verplichtingen van deze afdeling. Die gelden dus alleen als er
een gebrek is in de zin van lid 2 (zie de kop). -/
@[artikel "7:337" 1]
def art7_337_lid1_geldt (g : Gebrekfeiten) : Bool := art7_337_lid2_gebrek g

/-- **Een gebrek is een staat of een andere omstandigheid die niet aan de pachter is toe te rekenen, en die het genot wegneemt dat de
pachter mocht verwachten.** Een gebruiksverbod van de overheid is dus een gebrek. Een staat die de pachter zelf veroorzaakte, niet (lezing 3). -/
theorem art7_337_gebrek (t : Bool) :
    art7_337_lid2_gebrek { genotNietVerwacht := true } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := false } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, soort := .omstandigheid, aanPachterToerekenbaar := t } = !t ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, aanPachterToerekenbaar := t } = !t ∧
    art7_337_lid1_geldt { genotNietVerwacht := true } = true := by
  cases t <;> decide

/-! ## De herstelplicht en het verhaal van de kosten (art. 7:339) -/

/-- Art. 7:351: de pachter is verplicht te zijnen koste de kleine herstellingen te
verrichten, tenzij deze nodig zijn geworden door het tekortschieten van de verpachter in de nakoming van zijn verplichting tot het verhelpen
van gebreken. Deze functie geeft die verplichting van de pachter weer: de soort is invoer (`kleineHerstelling`), de uitzondering telt mee
(`nodigDoorTekortVerpachter`). -/
@[artikel "7:351"]
def kleinePachterHerstelling (g : Gebrekfeiten) : Bool := g.kleineHerstelling && !g.nodigDoorTekortVerpachter

/-- Art. 7:339 lid 1, eerste zin: de verpachter is verplicht op verlangen van de pachter gebreken te verhelpen, tenzij dat onmogelijk is
of uitgaven vereist die in de gegeven omstandigheden redelijkerwijs niet van de verpachter zijn te vergen. `verzoek`: de pachter heeft het
verlangd. `onmogelijk` en `uitgavenNietTeVergen` zijn open normen en invoer. Lid 2 staat er niet in; zie `art7_339_plicht`. -/
@[artikel "7:339" 1]
def art7_339_lid1_herstel (g : Gebrekfeiten) (verzoek onmogelijk uitgavenNietTeVergen : Bool) : Bool :=
  art7_337_lid1_geldt g && verzoek && !onmogelijk && !uitgavenNietTeVergen

/-- Art. 7:339 lid 2: de herstelplicht bestaat niet voor de kleine herstellingen die de pachter krachtens art. 7:351 moet verrichten
(`kleinePachterHerstelling`), en niet voor gebreken waarvoor de pachter jegens de verpachter aansprakelijk is. -/
@[artikel "7:339" 2]
def art7_339_lid2_uitzondering (g : Gebrekfeiten) : Bool := kleinePachterHerstelling g || g.pachterAansprakelijk

/-- Art. 7:339 lid 1 met lid 2: de herstelplicht zoals zij bestaat. -/
@[artikel "7:339" 1, artikel "7:339" 2]
def art7_339_plicht (g : Gebrekfeiten) (verzoek onmogelijk uitgavenNietTeVergen : Bool) : Bool :=
  art7_339_lid1_herstel g verzoek onmogelijk uitgavenNietTeVergen && !art7_339_lid2_uitzondering g

/-- Art. 7:339 lid 3: is de verpachter met het verhelpen in verzuim, dan kan de pachter het zelf verhelpen en de daarvoor gemaakte
kosten verhalen, voor zover zij redelijk waren. Dat kan alleen als de plicht bestaat (lezing 5). `redelijk` is het bedrag dat redelijk was
(invoer). -/
@[artikel "7:339" 3]
def art7_339_lid3_verhaal (plicht verzuim : Bool) (kosten redelijk : Nat) : Nat :=
  if plicht && verzuim then min kosten redelijk else 0

/-- **De herstelplicht geldt op verzoek, en niet als herstel onmogelijk is of te veel kost. Een kleine herstelling die op de pachter rust,
of een gebrek waarvoor de pachter aansprakelijk is, valt eruit. Een kleine herstelling die door het tekortschieten van de verpachter nodig
is geworden, valt er niet uit. Zonder verzuim verhaalt de pachter niets; met verzuim het redelijke deel van zijn kosten, en alleen als de
plicht bestaat.** -/
theorem art7_339_herstel :
    let g : Gebrekfeiten := { genotNietVerwacht := true }
    art7_339_plicht g true false false = true ∧
    art7_339_plicht g false false false = false ∧
    art7_339_plicht g true true false = false ∧
    art7_339_plicht g true false true = false ∧
    art7_339_plicht { g with kleineHerstelling := true } true false false = false ∧
    art7_339_plicht { g with kleineHerstelling := true, nodigDoorTekortVerpachter := true } true false false = true ∧
    art7_339_plicht { g with pachterAansprakelijk := true } true false false = false ∧
    art7_339_lid3_verhaal (art7_339_plicht g true false false) true 100 80 = 80 ∧
    art7_339_lid3_verhaal (art7_339_plicht g true false false) true 50 80 = 50 ∧
    art7_339_lid3_verhaal (art7_339_plicht g true false false) false 100 80 = 0 ∧
    art7_339_lid3_verhaal (art7_339_plicht { g with kleineHerstelling := true } true false false) true 100 80 = 0 := by
  decide

/-! ## De vermindering van de pachtprijs (art. 7:340) -/

/-- Art. 7:340 lid 1: het begin van de vermindering: de vroegste van de dag van de behoorlijke kennisgeving en de dag waarop het gebrek
de verpachter al voldoende bekend was om maatregelen te nemen (lezing 8). `none`: nog geen van beide. -/
@[artikel "7:340" 1]
def art7_340_lid1_ingang (kennisgeving bekend : Option Dag) : Option Dag :=
  match kennisgeving, bekend with
  | none, b => b
  | k, none => k
  | some a, some b => some (min a b)

/-- Art. 7:340 lid 1, "tot die waarop het gebrek is verholpen": loopt de vermindering op dag `d`? Vanaf `ingang`, en tot de dag van
verhelping, die dag zelf niet meegerekend (lezing 9). `eind` is `none` zolang het gebrek niet is verholpen. -/
@[artikel "7:340" 1]
def art7_340_lid1_loopt (ingang eind : Option Dag) (d : Dag) : Bool :=
  match ingang, eind with
  | none, _ => false
  | some i, none => decide (i ≤ d)
  | some i, some e => decide (i ≤ d) && decide (d < e)

/-- Art. 7:340 lid 1, eerste zin: de vermindering is evenredig aan het verlies van genot: de pachtprijs over de periode (`prijs`) maal
het verlies (`verlies`) gedeeld door het volle genot (`totaal`), naar beneden afgerond (lezing 10). -/
@[artikel "7:340" 1]
def art7_340_lid1_bedrag (prijs verlies totaal : Nat) : Nat :=
  if totaal = 0 then 0 else (prijs * min verlies totaal) / totaal

/-- Art. 7:340 lid 1: de pachter lijdt een vermindering van het genot door een gebrek (art. 7:337 lid 2). -/
@[artikel "7:340" 1]
def art7_340_lid1_genotVerloren (g : Gebrekfeiten) : Bool := art7_337_lid2_gebrek g

/-- Art. 7:340 lid 2: geen aanspraak op vermindering voor gebreken die de pachter moet verhelpen (art. 7:351, zie
`kleinePachterHerstelling`) of waarvoor hij aansprakelijk is. Dezelfde uitzondering als in art. 7:339 lid 2. -/
@[artikel "7:340" 2]
def art7_340_lid2_uitgesloten (g : Gebrekfeiten) : Bool := art7_339_lid2_uitzondering g

/-- Art. 7:340 lid 1 en 2 samen: de pachter heeft aanspraak op vermindering van de pachtprijs. -/
@[artikel "7:340" 1, artikel "7:340" 2]
def art7_340_aanspraak (g : Gebrekfeiten) : Bool := art7_340_lid1_genotVerloren g && !art7_340_lid2_uitgesloten g

/-- **De vermindering begint op de vroegste van kennisgeving en bekendheid, en loopt tot de verhelping, die dag niet meegerekend. Zij is
evenredig aan het verlies van genot. Een gebrek dat de pachter moet verhelpen of waarvoor hij aansprakelijk is, geeft geen aanspraak.** -/
theorem art7_340_vermindering :
    let g : Gebrekfeiten := { genotNietVerwacht := true }
    art7_340_lid1_ingang (some 10) (some 5) = some 5 ∧
    art7_340_lid1_ingang (some 10) none = some 10 ∧
    art7_340_lid1_ingang none none = none ∧
    art7_340_lid1_loopt (some 5) (some 8) 7 = true ∧
    art7_340_lid1_loopt (some 5) (some 8) 8 = false ∧
    art7_340_lid1_loopt (some 5) none 1000 = true ∧
    art7_340_lid1_loopt (some 5) none 5 = true ∧
    art7_340_lid1_loopt (some 5) (some 8) 5 = true ∧
    art7_340_lid1_loopt (some 5) (some 8) 4 = false ∧
    art7_340_lid1_loopt none none 7 = false ∧
    art7_340_lid1_bedrag 1000 1 4 = 250 ∧
    art7_340_lid1_bedrag 1000 4 4 = 1000 ∧
    art7_340_lid1_bedrag 1000 0 4 = 0 ∧
    art7_340_lid1_bedrag 1000 1 1 = 1000 ∧
    art7_340_lid1_bedrag 1000 1 0 = 0 ∧
    art7_340_aanspraak g = true ∧
    art7_340_aanspraak { g with kleineHerstelling := true } = false ∧
    art7_340_aanspraak { g with kleineHerstelling := true, nodigDoorTekortVerpachter := true } = true ∧
    art7_340_aanspraak { g with pachterAansprakelijk := true } = false ∧
    art7_340_aanspraak { genotNietVerwacht := false } = false := by
  decide

/-! ## De schadevergoeding en het beding daarover (art. 7:341 en 7:342) -/

/-- De feiten over de schade door een gebrek, voor art. 7:341. `naAangaan`: het gebrek is na het aangaan ontstaan; anders was het er
al bij het aangaan. `toerekenbaar`: het ontstaan is aan de verpachter toe te rekenen (open norm). `kendOfBehoorde`: de verpachter kende
het gebrek bij het aangaan, of had het moeten kennen (open norm). `zeiGeenGebrek`: de verpachter heeft bij het aangaan te kennen gegeven
dat de zaak het gebrek niet had (lezing 6). -/
structure Schadefeiten where
  /-- Art. 7:341: het gebrek heeft schade veroorzaakt. -/
  schadeDoorGebrek : Bool := false
  /-- Art. 7:341: het gebrek is na het aangaan van de overeenkomst ontstaan. -/
  naAangaan : Bool := false
  /-- Art. 7:341: het gebrek is na het aangaan ontstaan en aan de verpachter toe te rekenen (open norm). -/
  toerekenbaar : Bool := false
  /-- Art. 7:341: de verpachter kende het gebrek bij het aangaan, of had het moeten kennen (open norm). -/
  kendOfBehoorde : Bool := false
  /-- Art. 7:341: de verpachter heeft bij het aangaan te kennen gegeven dat de zaak het gebrek niet had. -/
  zeiGeenGebrek : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:341: de verpachter is verplicht de schade door een gebrek te vergoeden, als het gebrek na het aangaan is ontstaan en aan hem
toe te rekenen is, of als het er al bij het aangaan was en hij het kende of had moeten kennen, of toen heeft gezegd dat de zaak het niet
had. Deze plicht staat naast die van 7:339 (lezing 11). -/
@[artikel "7:341"]
def art7_341_schadeplicht (g : Gebrekfeiten) (s : Schadefeiten) : Bool :=
  art7_337_lid1_geldt g && s.schadeDoorGebrek &&
    ((s.naAangaan && s.toerekenbaar) || (!s.naAangaan && (s.kendOfBehoorde || s.zeiGeenGebrek)))

/-- **Na het aangaan is de verpachter schadeplichtig als het gebrek aan hem is toe te rekenen. Was het er al bij het aangaan, dan als hij
het kende of had moeten kennen, of als hij zei dat de zaak het niet had. Zonder schade of zonder gebrek geen plicht.** -/
theorem art7_341_schade :
    let g : Gebrekfeiten := { genotNietVerwacht := true }
    art7_341_schadeplicht g { schadeDoorGebrek := true, naAangaan := true, toerekenbaar := true } = true ∧
    art7_341_schadeplicht g { schadeDoorGebrek := true, naAangaan := true } = false ∧
    art7_341_schadeplicht g { schadeDoorGebrek := true, kendOfBehoorde := true } = true ∧
    art7_341_schadeplicht g { schadeDoorGebrek := true, zeiGeenGebrek := true } = true ∧
    art7_341_schadeplicht g { schadeDoorGebrek := true, toerekenbaar := true } = false ∧
    art7_341_schadeplicht g { naAangaan := true, toerekenbaar := true } = false ∧
    art7_341_schadeplicht { genotNietVerwacht := false } { schadeDoorGebrek := true, naAangaan := true, toerekenbaar := true } = false := by
  decide

/-- Art. 7:342: van art. 7:341 kan niet ten nadele van de pachter worden afgeweken, voor zover het gaat om gebreken die de verpachter bij
het aangaan kende of had behoren te kennen. Een beding dat dat wel doet en ten nadele van de pachter is, is halfdwingend en daarom
vernietigbaar (`halfdwingend`, zoals bij art. 7:755). Dat gevolg komt uit Boek 3, niet uit de tekst van 7:342 zelf (lezing 12). -/
@[artikel "7:342"]
def art7_342_beding (kendOfBehoorde afwijkt tenNadele : Bool) : Geldigheid :=
  halfdwingend tenNadele (!(kendOfBehoorde && afwijkt))

/-- **Een beding dat de schadevergoeding van 7:341 uitsluit voor een gebrek dat de verpachter kende, en dat ten nadele van de pachter is,
is vernietigbaar. Voor een gebrek dat hij niet kende, of een beding dat niet ten nadele is, is er niets aan de hand.** -/
theorem art7_342_beding_stelling :
    art7_342_beding true true true = .vernietigbaar ∧
    art7_342_beding false true true = .geldig ∧
    art7_342_beding true false true = .geldig ∧
    art7_342_beding true true false = .geldig := by
  decide

/-! ## De ontbinding bij een gebrek dat het genot geheel onmogelijk maakt (art. 7:343) -/

/-- Art. 7:343 lid 1: bevoegd tot ontbinden zijn zowel de pachter als de verpachter, als een gebrek dat de verpachter ingevolge art. 7:339
niet verplicht is te verhelpen, het genot dat de pachter mocht verwachten geheel onmogelijk maakt. Voor "niet verplicht" laten wij het
verzoek buiten beschouwing (lezing 13). `genotGeheelOnmogelijk` is invoer. -/
@[artikel "7:343" 1]
def art7_343_lid1_bevoegd (g : Gebrekfeiten) (onmogelijk uitgavenNietTeVergen genotGeheelOnmogelijk : Bool) : Bool :=
  art7_337_lid1_geldt g && !art7_339_plicht g true onmogelijk uitgavenNietTeVergen && genotGeheelOnmogelijk

/-- Art. 7:343 lid 1, "op de voet van artikel 267 van Boek 6": de ontbinding werkt op de dag die 6:267 aangeeft (`Ontbindingswijze.op`).
Het recht komt uit 7:343, niet uit 6:265 of 6:266: er is geen tekortkoming nodig (lezing 14). `none` als er geen bevoegdheid is, of als
de verklaring niet werkt. -/
@[artikel "7:343" 1]
def art7_343_lid1_ontbinding (bevoegd : Bool) (o : Ontbindingswijze) : Option Dag :=
  if bevoegd then o.op else none

/-- Art. 7:343 lid 2: een verplichting van een partij tot schadevergoeding wegens een gebrek omvat ook de schade die door het eindigen
ingevolge lid 1 is veroorzaakt. `schadeVerplicht`: die verplichting bestaat (bijvoorbeeld art. 7:341 voor de verpachter). -/
@[artikel "7:343" 2]
def art7_343_lid2_omvat (schadeVerplicht schadeDoorEindigen : Bool) : Bool := schadeVerplicht && schadeDoorEindigen

/-- **Een gebrek dat de verpachter niet hoeft te verhelpen en dat het genot geheel wegneemt, geeft beide partijen het recht te ontbinden,
op de voet van 6:267. Een gebrek dat hij wel moet verhelpen, niet. Schade door het eindigen valt onder een schadeplicht voor het gebrek,
zoals die van 7:341; zonder zo'n plicht is er niets om eronder te laten vallen.** -/
theorem art7_343_gevolgen :
    let g : Gebrekfeiten := { genotNietVerwacht := true }
    let s : Schadefeiten := { schadeDoorGebrek := true, naAangaan := true, toerekenbaar := true }
    art7_343_lid1_bevoegd g true false true = true ∧
    art7_343_lid1_bevoegd g false false true = false ∧
    art7_343_lid1_bevoegd g false true true = true ∧
    art7_343_lid1_bevoegd g false false false = false ∧
    art7_343_lid1_bevoegd { g with kleineHerstelling := true } false false true = true ∧
    art7_343_lid1_bevoegd { g with pachterAansprakelijk := true } false false true = true ∧
    art7_343_lid1_ontbinding true (.uitspraak 500) = some 500 ∧
    art7_343_lid1_ontbinding false (.uitspraak 500) = none ∧
    art7_343_lid2_omvat (art7_341_schadeplicht g s) true = true ∧
    art7_343_lid2_omvat (art7_341_schadeplicht g { s with toerekenbaar := false }) true = false := by
  decide

/-! ## Alle andere rechten blijven (art. 7:338) -/

/-- Wat een pachter bij een gebrek kan inroepen (art. 7:338). -/
@[artikel "7:338"]
inductive Pachtersrecht where
  /-- Art. 7:339 lid 1. -/
  | herstel
  /-- Art. 7:339 lid 3: zelf herstellen en de kosten verhalen. -/
  | zelfHerstellen
  /-- Art. 7:343 lid 1: ontbinding als herstel niet hoeft en het genot geheel onmogelijk is. -/
  | ontbinding343
  /-- Art. 7:340. -/
  | vermindering
  /-- Art. 7:341. -/
  | schadevergoeding
  /-- Een recht buiten deze afdeling: ontbinding wegens een tekortkoming (art. 6:265). -/
  | ontbinding
  deriving DecidableEq, Repr

/-- Art. 7:338: de rechten uit deze afdeling en die daarbuiten bestaan naast elkaar, elk op zijn eigen voorwaarden. `herstel`: de tekortkoming in de
herstelplicht; `onmogelijk`: herstel is onmogelijk; `teDuur`: het vereist uitgaven die niet van de verpachter zijn te vergen; `genotWeg`: het genot is geheel onmogelijk. -/
@[artikel "7:338"]
def art7_338_rechten (g : Gebrekfeiten) (s : Schadefeiten) (herstel : Tekortkoming) (op : Dag) (gerechtvaardigd : Bool) (onmogelijk : Bool := false) (genotWeg : Bool := false) (teDuur : Bool := false) : List Pachtersrecht :=
  (if art7_339_plicht g true onmogelijk teDuur then [.herstel] else []) ++ (if art7_339_plicht g true onmogelijk teDuur && herstel.inVerzuim op then [.zelfHerstellen] else []) ++ (if art7_340_aanspraak g then [.vermindering] else []) ++ (if art7_341_schadeplicht g s then [.schadevergoeding] else []) ++
    (if art7_343_lid1_bevoegd g onmogelijk teDuur genotWeg then [.ontbinding343] else []) ++
    (if art7_339_plicht g true onmogelijk teDuur && herstel.magOntbinden op gerechtvaardigd then [.ontbinding] else [])

/-- **Een pachter met een lekkende stal hoeft niet te kiezen**: herstel, een lagere pacht, schadevergoeding en ontbinding kunnen naast elkaar. Is de verpachter nog niet in verzuim, dan ontbreken alleen het zelf herstellen en de ontbinding. Zonder gebrek heeft hij niets, en bij
een kleine herstelling geen herstel en geen lagere pacht. Is herstel onmogelijk of te duur, dan kan hij wel ontbinden als het genot helemaal weg is (7:343). -/
theorem art7_338_naastElkaar :
    let g : Gebrekfeiten := { genotNietVerwacht := true }
    let s : Schadefeiten := { schadeDoorGebrek := true, naAangaan := true, toerekenbaar := true }
    let h : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 114] }
    art7_338_rechten g s h 130 true = [.herstel, .zelfHerstellen, .vermindering, .schadevergoeding, .ontbinding] ∧ art7_338_rechten g s h 114 true = [.herstel, .vermindering, .schadevergoeding] ∧
    art7_338_rechten g {} h 130 true = [.herstel, .zelfHerstellen, .vermindering, .ontbinding] ∧ art7_338_rechten { g with kleineHerstelling := true } {} h 130 true = [] ∧
    art7_338_rechten g {} h 130 true true true = [.vermindering, .ontbinding343] ∧ art7_338_rechten g {} h 130 true false true true = [.vermindering, .ontbinding343] ∧ art7_338_rechten g {} h 130 true true = [.vermindering] ∧ art7_338_rechten { g with genotNietVerwacht := false } s h 130 true = [] := by decide

/-! ## De vrijwaring tegen derden (art. 7:344) -/

/-- Art. 7:344 lid 1: na kennisgeving door de pachter is de verpachter gehouden in het geding te komen om de belangen van de pachter te
verdedigen, bij een vordering tot uitwinning of tot verlening van een recht waarmee het verpachte niet belast had mogen zijn. Lid 3: dezelfde plicht
heeft de onderverpachter bij een vordering van de hoofdverpachter over het ondergepachte (lezing 15). `kennisgeving`: de pachter heeft kennisgegeven, ook als
dat niet onverwijld was. -/
@[artikel "7:344" 1, artikel "7:344" 3]
def Pachtersproces.verpachterVerdedigt (p : Pachtersproces) (kennisgeving : Bool) : Bool := p.magNiet && kennisgeving

/-- Art. 7:344 lid 2 en 3: de (onder)verpachter vergoedt alle door de vordering ontstane kosten. `onverwijld`: `none` zonder kennisgeving. Is zij
niet onverwijld geschied, dan alleen de kosten die erna zijn ontstaan. Dit geldt alleen als de plicht van lid 1 bestaat (lezing 15). -/
@[artikel "7:344" 2, artikel "7:344" 3]
def Pachtersproces.kosten (p : Pachtersproces) (onverwijld : Option Bool) (ervoor erna : Nat) : Nat :=
  if p.verpachterVerdedigt onverwijld.isSome then (if onverwijld == some true then ervoor + erna else erna) else 0

/-- **Eist een derde de zaak op, dan moet de verpachter na kennisgeving komen, wat er ook in de pacht staat over rechten van anderen. Eist hij
een recht op de zaak, dan alleen als zij daarmee niet belast mocht zijn. Bij de onderpachter volstaat elke vordering van de
hoofdverpachter.** Een late kennisgeving kost de pachter de kosten van die tijd; zonder kennisgeving krijgt hij niets. -/
theorem art7_344_vrijwaring (v n : Nat) (o : Option Bool) :
    Pachtersproces.uitwinning.verpachterVerdedigt true = true ∧ Pachtersproces.uitwinning.verpachterVerdedigt false = false ∧
    (Pachtersproces.verleningRecht false).verpachterVerdedigt true = true ∧ (Pachtersproces.verleningRecht true).verpachterVerdedigt true = false ∧
    Pachtersproces.doorHoofdverpachter.verpachterVerdedigt true = true ∧
    Pachtersproces.uitwinning.kosten (some true) v n = v + n ∧ Pachtersproces.uitwinning.kosten (some false) v n = n ∧
    Pachtersproces.uitwinning.kosten none v n = 0 ∧ (Pachtersproces.verleningRecht true).kosten o v n = 0 ∧
    Pachtersproces.doorHoofdverpachter.kosten (some true) v n = v + n := by
  cases o <;> simp [Pachtersproces.kosten, Pachtersproces.verpachterVerdedigt, Pachtersproces.magNiet]

/-- Hetzelfde proces tegen een huurder (art. 7:211). -/
def Pachtersproces.bijHuur : Pachtersproces → Huurdersproces
  | .uitwinning => .uitwinning
  | .verleningRecht t => .verleningRecht t
  | .doorHoofdverpachter => .doorHoofdverhuurder

/-- **Een pachter wordt tegen derden net zo beschermd als een huurder**: art. 7:344 en 7:211 geven in elk geval dezelfde plicht en dezelfde kosten. -/
theorem art7_344_als_211 (p : Pachtersproces) (o : Option Bool) (v n : Nat) :
    p.verpachterVerdedigt o.isSome = p.bijHuur.verhuurderVerdedigt o.isSome ∧ p.kosten o v n = p.bijHuur.kosten o v n := by
  cases p <;> cases o <;> simp [Pachtersproces.kosten, Pachtersproces.verpachterVerdedigt, Pachtersproces.magNiet, Pachtersproces.bijHuur,
    Huurdersproces.kosten, Huurdersproces.verhuurderVerdedigt]

/-- **Een derde geeft alleen een gebrek als hij stoort én een recht beweert dat onder 7:344 valt (lid 3).** Alleen overlast, alleen een claim, of
overlast met een recht dat volgens de pacht op de zaak mocht rusten, is geen gebrek. -/
theorem art7_344_337_koppel (s : Bool) (p : Pachtersproces) :
    let g (soort : Pachtgebreksoort) : Gebrekfeiten := { genotNietVerwacht := true, soort := soort }
    art7_337_lid2_gebrek (g (.derde s none)) = false ∧ art7_337_lid2_gebrek (g (.derde false (some p))) = false ∧
    art7_337_lid2_gebrek (g (.derde true (some p))) = p.verpachterVerdedigt true ∧
    art7_337_lid2_gebrek (g (.derde true (some (.verleningRecht true)))) = false := by
  cases s <;> rcases p with _ | t | _ <;> first | decide | (cases t <;> decide)

/-! ## De wederopbouw na brand of storm (art. 7:345) -/

/-- De feiten over de opstallen die door brand of storm zijn tenietgegaan (art. 7:345 lid 1). -/
structure Wederopbouwfeiten where
  /-- Art. 7:345 lid 1: de opstallen zijn door brand of storm tenietgegaan. -/
  tenietDoorBrandOfStorm : Bool := false
  /-- Art. 7:345 lid 1, eerste zin: de wederopbouw is noodzakelijk voor de uitoefening van het bedrijf op het gepachte (lezing 16). -/
  noodzakelijkVoorBedrijf : Bool := false
  /-- Art. 7:345 lid 1, laatste zin: de verpachter is onderverpachter. -/
  onderverpachter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:345 lid 1, tweede zin: de pachtovereenkomst geldt voor kortere dan de wettelijke duur van 7:325 lid 1. `duurMaanden`: de duur in
maanden; `none` is onbepaalde tijd. Is er geen wettelijke duur (`none` van 7:325), dan is niets korter (lezing 17);
dat is ook zo als 7:395 tot en met 7:397 het artikel uitsluiten. -/
@[artikel "7:345" 1]
def art7_345_lid1_kortDanWettelijk (r : Pachtregime) (p : Pachtgoed) (duurMaanden : Option Nat) : Bool :=
  match art7_325_lid1_minimumMaanden r p, duurMaanden with
  | some m, some d => decide (d < m)
  | _, _ => false

/-- Art. 7:345 lid 1: zou de verpachter deze opstallen na brand of storm moeten opbouwen? Alleen als dat voor het bedrijf noodzakelijk is,
niet bij een kortere duur, en niet de onderverpachter. Dat staat al vast vóór er iets is gebeurd; lid 3 rekent ermee. -/
@[artikel "7:345" 1]
def art7_345_lid1_bijVerlies (w : Wederopbouwfeiten) (kortDanWettelijk : Bool) : Bool :=
  w.noodzakelijkVoorBedrijf && !w.onderverpachter && !kortDanWettelijk

/-- Art. 7:345 lid 1, eerste zin: de verpachter is verplicht tot wederopbouw van de door brand of storm tenietgegane opstallen, voor zover
noodzakelijk voor het bedrijf. Geen plicht bij een kortere duur, en niet voor de onderverpachter. Dit is de plicht vóór de ontheffing, het
vervallen en de schorsing. -/
@[artikel "7:345" 1]
def art7_345_lid1_plicht (w : Wederopbouwfeiten) (kortDanWettelijk : Bool) : Bool :=
  w.tenietDoorBrandOfStorm && art7_345_lid1_bijVerlies w kortDanWettelijk

/-- Art. 7:345 lid 2: de voorwaarden waaronder de grondkamer de verpachter op zijn verzoek van de plicht kan ontheffen: het verzoek, vóór
het aangaan of bij een toetsing, en de opstallen zijn niet op redelijke voorwaarden voor de herbouwwaarde verzekerbaar, of het is
aannemelijk dat de plicht bij het tenietgaan zal vervallen op grond van lid 4 eerste zin (lezing 18). -/
@[artikel "7:345" 2]
def art7_345_lid2_voorwaarden (verzoek bijAangaanOfToetsing nietVerzekerbaar aannemelijkVervalt : Bool) : Bool :=
  verzoek && bijAangaanOfToetsing && (nietVerzekerbaar || aannemelijkVervalt)

/-- Art. 7:345 lid 2: de grondkamer heeft ontheven. Dat besluit is invoer; het telt alleen als de voorwaarden van lid 2 zijn vervuld. -/
@[artikel "7:345" 2]
def art7_345_lid2_ontheven (voorwaarden verleend : Bool) : Bool := voorwaarden && verleend

/-- Art. 7:345 lid 3, slotzin: een verzekering voor de herbouwwaarde is een verzekering tot zodanig bedrag dat de plicht van lid 1 ermee
kan worden nagekomen, en afdoende is zij als zij dekt tegen brand en tegen storm (lezing 19). `verzekerd` is het verzekerde bedrag. -/
@[artikel "7:345" 3]
def art7_345_lid3_afdoende (tegenBrand tegenStorm : Bool) (verzekerd herbouwwaarde : Nat) : Bool :=
  tegenBrand && tegenStorm && decide (herbouwwaarde ≤ verzekerd)

/-- Art. 7:345 lid 3, eerste zin: de voorwaarden waaronder de rechter de pachter op diens verzoek kan machtigen een verzekering te sluiten:
de verpachter is niet of niet afdoende verzekerd, de opstallen zijn op redelijke voorwaarden voor de herbouwwaarde verzekerbaar, en de
verpachter biedt geen andere zekerheid dat hij "de in lid 1 genoemde verplichting" zal nakomen. `zouGelden`: die verplichting krijgt hij als de
opstallen tenietgaan (`art7_345_lid1_bijVerlies`, zonder ontheffing). `afdoende`: zie `art7_345_lid3_afdoende`. -/
@[artikel "7:345" 3]
def art7_345_lid3_voorwaarden (zouGelden verzoek verzekerbaarRedelijk afdoende anderszinsZekerheid : Bool) : Bool :=
  zouGelden && verzoek && verzekerbaarRedelijk && !afdoende && !anderszinsZekerheid

/-- Art. 7:345 lid 3: de machtiging van de rechter geldt voor ten hoogste de duur van de lopende pachttermijn. Een aanvullende verzekering
sluit de pachter bij de verzekeraar van de opstallen, tenzij de rechter anders bepaalt. De premie komt voor rekening van de verpachter; dat
bedrag is niet gemodelleerd. `machtigingVerleend` is het besluit van de rechter (invoer). -/
@[artikel "7:345" 3]
def art7_345_lid3_machtiging (voorwaarden machtigingVerleend : Bool) (duurMachtiging lopendeTermijn : Nat)
    (aanvullend bijZelfdeVerzekeraar rechterAnders : Bool) : Bool :=
  voorwaarden && machtigingVerleend && decide (duurMachtiging ≤ lopendeTermijn) &&
    (!aanvullend || bijZelfdeVerzekeraar || rechterAnders)

/-- Art. 7:345 lid 4, eerste zin: de verplichting tot wederopbouw vervalt als zij, de algemene belangen van de landbouw en de bijzondere
omstandigheden in aanmerking genomen, van de verpachter in redelijkheid niet kan worden gevergd. Dat oordeel is invoer.
Doorgeefregel: deze functie geeft het oordeel door en zegt niets over wat "in redelijkheid niet kan worden gevergd" betekent. Wat wel
bewezen is: het oordeel heft de plicht op (`art7_345_verschuldigd`). -/
@[artikel "7:345" 4]
def art7_345_lid4_vervalt (nietGevergd : Bool) : Bool := nietGevergd

/-- Art. 7:345 lid 4, tweede zin: is de pachter aansprakelijk voor de door brand ontstane schade, dan is de wederopbouw geschorst zolang
hij zijn schadevergoeding niet heeft betaald. Alleen brandschade (lezing 20). -/
@[artikel "7:345" 4]
def art7_345_lid4_geschorst (pachterAansprakelijkVoorBrandschade schadeBetaald : Bool) : Bool :=
  pachterAansprakelijkVoorBrandschade && !schadeBetaald

/-- Art. 7:345 lid 1, 2 en 4 samen: de wederopbouw is verschuldigd: de plicht, zonder ontheffing, zonder vervallen en zonder schorsing. -/
@[artikel "7:345" 1, artikel "7:345" 2, artikel "7:345" 4]
def art7_345_verschuldigd (plicht ontheven vervallen geschorst : Bool) : Bool :=
  plicht && !ontheven && !vervallen && !geschorst

/-- **Wederopbouw geldt voor opstallen die door brand of storm zijn tenietgegaan, voor zover voor het bedrijf nodig, en niet bij een
kortere duur of voor de onderverpachter. De machtiging voor een verzekering kan al
worden gevraagd zolang de schuur er nog staat, maar niet als de verpachter haar nooit hoeft op te bouwen. Een ontheffing telt alleen met de voorwaarden van lid 2. Een verzekering dekt als het bedrag de
herbouwwaarde niet onderschrijdt; een machtiging van de rechter blijft binnen de lopende termijn.** -/
theorem art7_345_wederopbouw :
    let w : Wederopbouwfeiten := { tenietDoorBrandOfStorm := true, noodzakelijkVoorBedrijf := true }
    let losLand : Pachtgoed := { land := true, landbouw := true }
    let hoeve : Pachtgoed := { gebouwen := true, land := true, landbouw := true }
    art7_345_lid1_kortDanWettelijk .gewoon losLand (some 60) = true ∧
    art7_345_lid1_kortDanWettelijk .gewoon losLand (some 72) = false ∧
    art7_345_lid1_kortDanWettelijk .gewoon losLand none = false ∧
    art7_345_lid1_kortDanWettelijk .gewoon hoeve (some 100) = true ∧
    art7_345_lid1_kortDanWettelijk .gewoon hoeve (some 144) = false ∧
    art7_345_lid1_plicht w (art7_345_lid1_kortDanWettelijk .gewoon losLand (some 60)) = false ∧
    art7_345_lid1_plicht w (art7_345_lid1_kortDanWettelijk .gewoon hoeve (some 144)) = true ∧
    art7_345_lid1_plicht { w with onderverpachter := true } false = false ∧
    art7_345_lid1_plicht { w with noodzakelijkVoorBedrijf := false } false = false ∧
    art7_345_lid2_voorwaarden true true true false = true ∧
    art7_345_lid2_voorwaarden true true false true = true ∧
    art7_345_lid2_voorwaarden true true false false = false ∧
    art7_345_lid2_voorwaarden false true true true = false ∧
    art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true true false) true = true ∧
    art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true false false) true = false ∧
    art7_345_lid1_plicht { w with tenietDoorBrandOfStorm := false } false = false ∧
    art7_345_lid2_voorwaarden true false true true = false ∧
    art7_345_lid3_afdoende true true 100 100 = true ∧
    art7_345_lid3_afdoende true true 99 100 = false ∧
    art7_345_lid3_afdoende true false 100 100 = false ∧
    art7_345_lid3_afdoende false true 100 100 = false ∧
    art7_345_lid3_voorwaarden true true true false false = true ∧
    art7_345_lid3_voorwaarden (art7_345_lid1_bijVerlies { w with onderverpachter := true } false) true true false false = false ∧
    art7_345_lid3_voorwaarden (art7_345_lid1_bijVerlies { w with tenietDoorBrandOfStorm := false } false) true true false false = true ∧
    art7_345_lid3_voorwaarden true false true false false = false ∧
    art7_345_lid3_voorwaarden true true false false false = false ∧
    art7_345_lid3_voorwaarden true true true true false = false ∧
    art7_345_lid3_voorwaarden true true true false true = false ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) true 12 12 true true false = true ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) true 13 12 true true false = false ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) true 12 12 true false false = false ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) true 12 12 true false true = true ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) true 12 12 false false false = true ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true true false false) false 12 12 true true false = false ∧
    art7_345_lid4_geschorst true false = true ∧
    art7_345_lid4_geschorst true true = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false (art7_345_lid4_vervalt false) false = true ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false (art7_345_lid4_vervalt true) false = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) (art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true true false) true) false false = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false false (art7_345_lid4_geschorst true false) = false := by
  decide

/-- **Een pacht van vijf jaar is bij gewone pacht van los land korter dan de wettelijke duur, en dan hoeft de verpachter niet te herbouwen. Bij een hectare, bij bieten en onder 7:397 is er
geen wettelijke duur om korter dan te zijn, en blijft de plicht (lezing 17, twijfel).** -/
theorem art7_345_losLand :
    let land : Pachtgoed := { land := true, landbouw := true }
    let w : Wederopbouwfeiten := { tenietDoorBrandOfStorm := true, noodzakelijkVoorBedrijf := true }
    vijfRegimes.map (art7_345_lid1_kortDanWettelijk · land (some 60)) = [true, false, false, false, false] ∧
    vijfRegimes.map (fun r => art7_345_lid1_plicht w (art7_345_lid1_kortDanWettelijk r land (some 60))) = [false, true, true, true, true] := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
