import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtDuur

/-!
# Burgerlijk Wetboek Boek 7, titel 5: verplichtingen van de verpachter (art. 7:336–7:345)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026), art. 7:336 t/m
7:345, afdeling 6 van titel 5. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Dit bestand bevat: het ter beschikking stellen en laten van het verpachte (7:336), wat een gebrek is (7:337), de herstelplicht en
het verhaal van de kosten (7:339), de vermindering van de pachtprijs (7:340), de schadevergoeding en het beding daarover (7:341 en
7:342), de ontbinding bij een gebrek dat het genot geheel onmogelijk maakt (7:343), de vrijwaring tegen derden (7:344) en de
wederopbouw na brand of storm (7:345).

**Geen regel.** Art. 7:338 bevat geen verplichting van de verpachter. Het zegt dat de rechten van de pachter uit deze afdeling
hem toekomen, onverminderd alle andere rechten en vorderingen. Dat is een regel over de cumulatie van rechten van de pachter, geen
norm voor de verpachter, en er is daarom geen regel voor geschreven.

**Verwijzingen.** Binnen het BW geen `vereist`, maar bestaande definities in Lean:
- 6:267: `Ontbindingswijze.op` (Boek6/Ontbinding.lean), in 7:343 lid 1.
- 7:325 lid 1: `art7_325_lid1_minimumMaanden` (Boek7/PachtDuur.lean), in 7:345 lid 1.
- 3:40 lid 2 via `halfdwingend` (Boek7/Overeenkomsten.lean, zoals bij 7:755), in 7:342.
- 7:341: `art7_341_schadeplicht`, in 7:343 lid 2.
- 7:344 lid 1: `art7_344_lid1_vordering`. Dezelfde vordering is de "bewering van recht" van 7:337 lid 3 (`art7_337_lid3_bewering`).
  Dat koppelt lid 3 aan 7:344; de stelling `art7_344_337_koppel` bewijst dat het dezelfde feiten zijn. Lezing: de bewering van
  7:337 lid 3 is de vordering zoals 7:344 lid 1 die beschrijft, met beide feiten (uitwinning of verlening, en niet belast mogen zijn).
7:351 (kleine herstellingen) staat wel in de bron, maar niet in Lean, en is een open verwijzing binnen het BW: geen `vereist`, alleen
de docstring van `kleinePachterHerstelling`.
Geen andere regeling is hier nodig, dus ook geen `vereist`.

**Nog niet in Lean, dus invoer.** Art. 7:351 staat niet in Lean; de soort van de kleine herstelling is invoer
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
4. *7:337 lid 3 (lezing, twijfel):* de uitsluiting is op de stoornis, niet op de staat. Een feitelijke stoornis door derden zonder bewering
   van recht, en een bewering zonder stoornis, zijn als andere omstandigheid geen gebrek; beide samen niet (`stoornisDerden != bewering`).
   Een staat die er los naast bestaat, wordt door die zin niet uitgesloten: met een staat blijft het gebrek bestaan, ook bij een
   stoornis door derden of een bewering. Het causale "waardoor" van lid 2 (de staat of omstandigheid veroorzaakt het ontbreken van genot)
   is niet gemodelleerd; `genotNietVerwacht` veronderstelt het (twijfel). Andere lezing: de uitsluiting geldt ook voor de staat in dat
   geval; dan moet de staat-tak naast een stoornis door derden onderuit.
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
15. *7:344 lid 2 en 3:* lid 3 zegt "de voorgaande leden van overeenkomstige toepassing": dezelfde soort vordering als in lid 1
    (uitwinning of verlening van een recht), met dezelfde kennisgeving. Andere lezing: elke vordering van de hoofdverpachter over het
    ondergepachte. Twijfel bij lid 2: in Lean geldt de kostenregel alleen als lid 1 de plicht geeft (de vordering en de kennisgeving).
    De tekst zegt dat niet uitdrukkelijk. Andere lezing: de vergoeding volgt de vordering, ook zonder kennisgeving.
16. *7:345 lid 1, "voorzover ... noodzakelijk":* de plicht is ja of nee per opstal; een deel van de opstallen is niet gemodelleerd.
17. *7:345 lid 1, "kortere dan de wettelijke duur" (twijfel):* onbepaalde tijd (`none`) is niet korter. Geen wettelijke duur volgens
    7:325 (`none`) betekent ook: niet korter. Andere lezing voor het laatste: de plicht vervalt dan.
18. *7:345 lid 2, "of":* de twee gronden voor ontheffing zijn alternatieven: niet verzekerbaar op redelijke voorwaarden, of
    aannemelijk dat de plicht bij het tenietgaan zal vervallen op grond van lid 4 eerste zin. Het besluit van de grondkamer is invoer
    en telt alleen met de voorwaarden.
19. *7:345 lid 3, "afdoende":* een verzekering is voor de herbouwwaarde als het verzekerde bedrag de herbouwwaarde niet onderschrijdt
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

/-- De vordering van een derde tegen de pachter, zoals art. 7:344 lid 1 die beschrijft: een vordering tot uitwinning of tot verlening van
een recht, waarmee het verpachte volgens de pachtovereenkomst niet belast had mogen zijn. -/
structure Derdenvordering where
  /-- Art. 7:344 lid 1: de vordering strekt tot uitwinning of tot verlening van een recht. -/
  uitwinningOfRecht : Bool := false
  /-- Art. 7:344 lid 1: het verpachte had daarmee volgens de pachtovereenkomst niet belast mogen zijn. -/
  nietMogenBelast : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:344 lid 1: de vordering van de derde is een vordering tot uitwinning of verlening van een recht waarmee het verpachte niet
belast had mogen zijn. Dezelfde vordering is de "bewering van recht" van art. 7:337 lid 3 (zie `art7_337_lid3_bewering`). -/
@[artikel "7:344" 1]
def art7_344_lid1_vordering (v : Derdenvordering) : Bool := v.uitwinningOfRecht && v.nietMogenBelast

/-! ## Wat een gebrek is (art. 7:337) -/

/-- De feiten over het verpachte die bepalen of er een gebrek is (art. 7:337 lid 2 en 3), en de gronden die de artikelen 7:339 en
7:340 gebruiken. `genotNietVerwacht` is de open norm van lid 2: het genot dat de pachter bij het aangaan mag verwachten van een goed
onderhouden zaak van die soort, wordt niet geleverd. Alle velden zijn feiten of open normen; de standaardwaarde is steeds "niet waar". -/
structure Gebrekfeiten where
  /-- Art. 7:337 lid 2: een staat of eigenschap van de verpachte zaak. -/
  staatOfEigenschap : Bool := false
  /-- Art. 7:337 lid 2: een andere omstandigheid dan een staat of eigenschap van de zaak. -/
  andereOmstandigheid : Bool := false
  /-- Art. 7:337 lid 2: de staat of omstandigheid is aan de pachter toe te rekenen. Dit is het tegendeel van "niet aan de pachter toe te
  rekenen"; lezing 3 bepaalt dat het voor beide takken geldt. -/
  aanPachterToerekenbaar : Bool := false
  /-- Art. 7:337 lid 2, open norm: het genot dat de pachter mag verwachten, wordt niet verschaft. -/
  genotNietVerwacht : Bool := false
  /-- Art. 7:337 lid 3: een feitelijke stoornis door derden. Zonder bewering van recht (de vordering van 7:344 lid 1, zie `vordering`) is
  zij geen gebrek (lezing 4). -/
  stoornisDerden : Bool := false
  /-- Art. 7:337 lid 3: de bewering van recht als bedoeld in art. 7:344, dat is de vordering van 7:344 lid 1 (zie `art7_337_lid3_bewering`).
  Zonder feitelijke stoornis is zij geen gebrek (lezing 4). -/
  vordering : Derdenvordering := {}
  /-- Art. 7:351 (niet in Lean; invoer): de soort van de kleine herstelling. Of de pachter haar moet verrichten, zie
  `kleinePachterHerstelling`. -/
  kleineHerstelling : Bool := false
  /-- Art. 7:351 (niet in Lean; invoer): de kleine herstelling is nodig geworden door het tekortschieten van de verpachter in het verhelpen
  van gebreken. Dan rust zij niet op de pachter. -/
  nodigDoorTekortVerpachter : Bool := false
  /-- Art. 7:339 lid 2 en 7:340 lid 2: de pachter is jegens de verpachter aansprakelijk voor het ontstaan van het gebrek. Invoer
  (lezing 7). -/
  pachterAansprakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:337 lid 3: de bewering van recht is de vordering van art. 7:344 lid 1. Dit is de koppeling met 7:344: het zijn dezelfde feiten
(zie de stelling `art7_344_337_koppel`). -/
@[artikel "7:337" 3]
def art7_337_lid3_bewering (g : Gebrekfeiten) : Bool := art7_344_lid1_vordering g.vordering

/-- Art. 7:337 lid 3: een feitelijke stoornis door derden zonder bewering van recht, of een bewering van recht zonder feitelijke stoornis,
is geen gebrek. Zijn beide er, dan geldt lid 3 niet. De uitsluiting geldt voor de andere omstandigheid, niet voor de staat (lezing 4). -/
@[artikel "7:337" 3]
def art7_337_lid3_uitgesloten (g : Gebrekfeiten) : Bool := g.stoornisDerden != art7_337_lid3_bewering g

/-- Art. 7:337 lid 2: is er een gebrek? Een staat of eigenschap van de zaak, of een andere omstandigheid, die niet aan de pachter is toe te
rekenen en waardoor het genot ontbreekt dat de pachter mag verwachten (lezing 3). Lid 3 sluit op de andere omstandigheid de stoornis door derden en de bewering van
recht uit; een staat valt daar niet onder (lezing 4). -/
@[artikel "7:337" 2]
def art7_337_lid2_gebrek (g : Gebrekfeiten) : Bool :=
  g.genotNietVerwacht && !g.aanPachterToerekenbaar &&
    (g.staatOfEigenschap || (g.andereOmstandigheid && !art7_337_lid3_uitgesloten g))

/-- Art. 7:337 lid 1: de verpachter heeft met betrekking tot gebreken de verplichtingen van deze afdeling. Die gelden dus alleen als er
een gebrek is in de zin van lid 2 (zie de kop). -/
@[artikel "7:337" 1]
def art7_337_lid1_geldt (g : Gebrekfeiten) : Bool := art7_337_lid2_gebrek g

/-- **Een gebrek is een staat of een andere omstandigheid die niet aan de pachter is toe te rekenen, en die het genot wegneemt dat de
pachter mocht verwachten. Een stoornis door een derde of een bewering van recht zonder de andere is als andere omstandigheid geen gebrek (lid 3); een staat blijft staan.
Een staat die de pachter zelf veroorzaakte, is geen gebrek (lezing 3).** -/
theorem art7_337_gebrek :
    let v : Derdenvordering := { uitwinningOfRecht := true, nietMogenBelast := true }
    art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := false, staatOfEigenschap := true } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true, aanPachterToerekenbaar := true } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true, aanPachterToerekenbaar := true } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true, stoornisDerden := true } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true, vordering := v } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true, stoornisDerden := true, vordering := v } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true, stoornisDerden := true } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true, vordering := v } = true ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true, stoornisDerden := true, vordering := v } = true ∧
    art7_337_lid1_geldt { genotNietVerwacht := true, staatOfEigenschap := true } = art7_337_lid2_gebrek { genotNietVerwacht := true, staatOfEigenschap := true } := by
  decide

/-- **Een stoornis door derden zonder bewering, of een bewering zonder stoornis, valt onder lid 3. Beide samen vallen er niet onder.** -/
theorem art7_337_lid3_uitsluiting :
    let v : Derdenvordering := { uitwinningOfRecht := true, nietMogenBelast := true }
    art7_337_lid3_uitgesloten { stoornisDerden := true } = true ∧
    art7_337_lid3_uitgesloten { vordering := v } = true ∧
    art7_337_lid3_uitgesloten { stoornisDerden := true, vordering := v } = false ∧
    art7_337_lid3_uitgesloten { vordering := { v with nietMogenBelast := false } } = false := by
  decide

/-! ## De herstelplicht en het verhaal van de kosten (art. 7:339) -/

/-- Art. 7:351 (niet in Lean, dus geen regel; de bron staat in de kop): de pachter is verplicht te zijnen koste de kleine herstellingen te
verrichten, tenzij deze nodig zijn geworden door het tekortschieten van de verpachter in de nakoming van zijn verplichting tot het verhelpen
van gebreken. Deze functie geeft die verplichting van de pachter weer: de soort is invoer (`kleineHerstelling`), de uitzondering telt mee
(`nodigDoorTekortVerpachter`). -/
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
    let g : Gebrekfeiten := { genotNietVerwacht := true, staatOfEigenschap := true }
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
    let g : Gebrekfeiten := { genotNietVerwacht := true, staatOfEigenschap := true }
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
    art7_340_aanspraak { genotNietVerwacht := false, staatOfEigenschap := true } = false := by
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
    let g : Gebrekfeiten := { genotNietVerwacht := true, staatOfEigenschap := true }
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
    let g : Gebrekfeiten := { genotNietVerwacht := true, staatOfEigenschap := true }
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

/-! ## De vrijwaring tegen derden (art. 7:344) -/

/-- Art. 7:344 lid 1: na kennisgeving door de pachter is de verpachter gehouden in het geding te komen om de belangen van de pachter te
verdedigen, bij de vordering van art. 7:344 lid 1 (`art7_344_lid1_vordering`). `kennisgeving`: de pachter heeft kennisgegeven, ook als
dat niet onverwijld was. -/
@[artikel "7:344" 1]
def art7_344_lid1_plicht (v : Derdenvordering) (kennisgeving : Bool) : Bool :=
  art7_344_lid1_vordering v && kennisgeving

/-- Art. 7:344 lid 2: de verpachter vergoedt alle door de vordering ontstane kosten. Is de kennisgeving niet onverwijld geschied, dan
alleen de kosten die na de kennisgeving zijn ontstaan. Dit geldt alleen als de plicht van lid 1 bestaat (twijfel, lezing 15). `onverwijld`:
invoer. -/
@[artikel "7:344" 2]
def art7_344_lid2_kosten (plicht onverwijld : Bool) (kostenTotaal kostenNaKennisgeving : Nat) : Nat :=
  if plicht then (if onverwijld then kostenTotaal else kostenNaKennisgeving) else 0

/-- Art. 7:344 lid 3: wordt tegen de onderpachter een vordering betreffende het ondergepachte ingesteld door de hoofdverpachter, dan gelden
de leden 1 en 2 overeenkomstig voor de onderverpachter. `hoofdverpachterVordert` en `betreftOndergepachte` zijn feiten; de vordering is van
dezelfde soort als in lid 1 (lezing 15). -/
@[artikel "7:344" 3]
def art7_344_lid3_onderverpachter (hoofdverpachterVordert betreftOndergepachte : Bool) (v : Derdenvordering) (kennisgeving : Bool) : Bool :=
  hoofdverpachterVordert && betreftOndergepachte && art7_344_lid1_plicht v kennisgeving

/-- Art. 7:344 lid 3, met lid 2: de kosten die de onderverpachter moet vergoeden. De voorgaande leden gelden overeenkomstig, dus ook
lid 2, op dezelfde voorwaarden als voor de verpachter. -/
@[artikel "7:344" 2, artikel "7:344" 3]
def art7_344_lid3_kosten (hoofdverpachterVordert betreftOndergepachte : Bool) (v : Derdenvordering) (kennisgeving onverwijld : Bool)
    (kostenTotaal kostenNaKennisgeving : Nat) : Nat :=
  art7_344_lid2_kosten (art7_344_lid3_onderverpachter hoofdverpachterVordert betreftOndergepachte v kennisgeving) onverwijld
    kostenTotaal kostenNaKennisgeving

/-- **Na kennisgeving moet de verpachter in het geding komen bij een vordering tot uitwinning of verlening waarmee het verpachte niet belast
mocht zijn. Hij vergoedt dan alle kosten bij een onverwijlde kennisgeving, anders alleen wat na de kennisgeving ontstond. Voor de
onderverpachter, bij een vordering van de hoofdverpachter op het ondergepachte, geldt hetzelfde.** -/
theorem art7_344_vrijwaring :
    let v : Derdenvordering := { uitwinningOfRecht := true, nietMogenBelast := true }
    art7_344_lid1_plicht v true = true ∧
    art7_344_lid1_plicht v false = false ∧
    art7_344_lid1_plicht { v with nietMogenBelast := false } true = false ∧
    art7_344_lid1_plicht { v with uitwinningOfRecht := false } true = false ∧
    art7_344_lid2_kosten (art7_344_lid1_plicht v true) true 100 50 = 100 ∧
    art7_344_lid2_kosten (art7_344_lid1_plicht v true) false 100 50 = 50 ∧
    art7_344_lid2_kosten (art7_344_lid1_plicht v false) true 100 50 = 0 ∧
    art7_344_lid3_onderverpachter true true v true = true ∧
    art7_344_lid3_onderverpachter false true v true = false ∧
    art7_344_lid3_onderverpachter true false v true = false ∧
    art7_344_lid3_onderverpachter true true v false = false ∧
    art7_344_lid3_kosten true true v true true 100 50 = 100 ∧
    art7_344_lid3_kosten true true v true false 100 50 = 50 ∧
    art7_344_lid3_kosten true false v true true 100 50 = 0 := by
  decide

/-- **De bewering van art. 7:337 lid 3 is de vordering van art. 7:344 lid 1, met dezelfde feiten. Een feitelijke stoornis door derden zonder
bewering van recht als bedoeld in art. 7:344 is geen gebrek (lid 3). Een vordering die 7:344 niet toelaat, telt dus niet als bewering.** -/
theorem art7_344_337_koppel :
    let v : Derdenvordering := { uitwinningOfRecht := true, nietMogenBelast := true }
    let w : Derdenvordering := { v with nietMogenBelast := false }
    let u : Derdenvordering := { v with uitwinningOfRecht := false }
    art7_337_lid3_bewering { vordering := w } = false ∧
    art7_337_lid3_uitgesloten { stoornisDerden := true, vordering := u } = true ∧
    art7_344_lid1_plicht w true = false ∧
    art7_337_lid3_uitgesloten { stoornisDerden := true, vordering := w } = true ∧
    art7_337_lid3_uitgesloten { stoornisDerden := true, vordering := v } = false ∧
    art7_337_lid2_gebrek { genotNietVerwacht := true, andereOmstandigheid := true, vordering := v } = false := by
  decide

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
maanden; `none` is onbepaalde tijd. Is er geen wettelijke duur (`none` van 7:325), dan is niets korter (lezing 17). -/
@[artikel "7:345" 1]
def art7_345_lid1_kortDanWettelijk (p : Pachtgoed) (duurMaanden : Option Nat) : Bool :=
  match art7_325_lid1_minimumMaanden p, duurMaanden with
  | some m, some d => decide (d < m)
  | _, _ => false

/-- Art. 7:345 lid 1, eerste zin: de verpachter is verplicht tot wederopbouw van de door brand of storm tenietgegane opstallen, voor zover
noodzakelijk voor het bedrijf. Geen plicht bij een kortere duur, en niet voor de onderverpachter. Dit is de plicht vóór de ontheffing, het
vervallen en de schorsing. -/
@[artikel "7:345" 1]
def art7_345_lid1_plicht (w : Wederopbouwfeiten) (kortDanWettelijk : Bool) : Bool :=
  w.tenietDoorBrandOfStorm && w.noodzakelijkVoorBedrijf && !w.onderverpachter && !kortDanWettelijk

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
kan worden nagekomen (lezing 19). `verzekerd` is het verzekerde bedrag, `herbouwwaarde` de herbouwwaarde. -/
@[artikel "7:345" 3]
def art7_345_lid3_afdoende (verzekerd herbouwwaarde : Nat) : Bool := decide (herbouwwaarde ≤ verzekerd)

/-- Art. 7:345 lid 3, eerste zin: de voorwaarden waaronder de rechter de pachter op diens verzoek kan machtigen een verzekering te sluiten:
de verpachter is niet of niet afdoende verzekerd, de opstallen zijn op redelijke voorwaarden voor de herbouwwaarde verzekerbaar, en de
verpachter biedt geen andere zekerheid. `afdoende`: zie `art7_345_lid3_afdoende`. -/
@[artikel "7:345" 3]
def art7_345_lid3_voorwaarden (verzoek verzekerbaarRedelijk afdoende anderszinsZekerheid : Bool) : Bool :=
  verzoek && verzekerbaarRedelijk && !afdoende && !anderszinsZekerheid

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
kortere duur of voor de onderverpachter. Een ontheffing telt alleen met de voorwaarden van lid 2. Een verzekering dekt als het bedrag de
herbouwwaarde niet onderschrijdt; een machtiging van de rechter blijft binnen de lopende termijn.** -/
theorem art7_345_wederopbouw :
    let w : Wederopbouwfeiten := { tenietDoorBrandOfStorm := true, noodzakelijkVoorBedrijf := true }
    let losLand : Pachtgoed := { land := true, landbouw := true }
    let hoeve : Pachtgoed := { gebouwen := true, land := true, landbouw := true }
    art7_345_lid1_kortDanWettelijk losLand (some 60) = true ∧
    art7_345_lid1_kortDanWettelijk losLand (some 72) = false ∧
    art7_345_lid1_kortDanWettelijk losLand none = false ∧
    art7_345_lid1_kortDanWettelijk hoeve (some 100) = true ∧
    art7_345_lid1_kortDanWettelijk hoeve (some 144) = false ∧
    art7_345_lid1_plicht w (art7_345_lid1_kortDanWettelijk losLand (some 60)) = false ∧
    art7_345_lid1_plicht w (art7_345_lid1_kortDanWettelijk hoeve (some 144)) = true ∧
    art7_345_lid1_plicht { w with onderverpachter := true } false = false ∧
    art7_345_lid1_plicht { w with noodzakelijkVoorBedrijf := false } false = false ∧
    art7_345_lid2_voorwaarden true true true false = true ∧
    art7_345_lid2_voorwaarden true true false true = true ∧
    art7_345_lid2_voorwaarden true true false false = false ∧
    art7_345_lid2_voorwaarden false true true true = false ∧
    art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true true false) true = true ∧
    art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true false false) true = false ∧
    art7_345_lid3_afdoende 100 100 = true ∧
    art7_345_lid3_afdoende 99 100 = false ∧
    art7_345_lid3_voorwaarden true true false false = true ∧
    art7_345_lid3_voorwaarden true true true false = false ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true false false) true 12 12 true true false = true ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true false false) true 13 12 true true false = false ∧
    art7_345_lid3_machtiging (art7_345_lid3_voorwaarden true true false false) true 12 12 true false false = false ∧
    art7_345_lid4_geschorst true false = true ∧
    art7_345_lid4_geschorst true true = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false (art7_345_lid4_vervalt false) false = true ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false (art7_345_lid4_vervalt true) false = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) (art7_345_lid2_ontheven (art7_345_lid2_voorwaarden true true true false) true) false false = false ∧
    art7_345_verschuldigd (art7_345_lid1_plicht w false) false false (art7_345_lid4_geschorst true false) = false := by
  decide

end Wetgeving.BurgerlijkWetboek
