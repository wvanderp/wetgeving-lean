import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtLosLand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap

/-!
# Burgerlijk Wetboek Boek 7, titel 5: de vorm en de goedkeuring door de grondkamer (art. 7:317–7:324)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026), art. 7:317
t/m 7:324. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Dit bestand bevat: de vorm (7:317), de goedkeuringsplicht (7:318), de weigeringsgronden van de grondkamer met de uitzonderingen van de
leden 2 t/m 5 en 7 (7:319), wat de grondkamer doet bij onthouding (7:320), de inzendingsplicht, de gevolgen en de
bindende werking (7:321 t/m 7:323), en het ontwerp (7:324). De pachtovereenkomst en wat verpacht wordt (7:311–7:316) staan
in `HuurEnPacht.lean` en `PachtAlgemeen.lean` en worden hier gebruikt. Ook gebruikt: art. 7:314 (pleegkind,
`PachtAlgemeen.lean`) en art. 1:3 (verwantschap, `Boek1/Verwantschap.lean`).

**Los land.** Art. 7:395 tot en met 7:397 sluiten deze artikelen geheel of deels uit voor bepaalde pacht van los land
(`PachtLosLand.lean`). Elke regel met een rechtsgevolg krijgt daarom het `Pachtregime` als invoer, bij `Goedkeuringsvraag` als veld.
Bij een perceel van ten hoogste een hectare (7:395) geldt van 7:317 tot en met 7:324 niets, bij teeltpacht (7:396) alleen 7:317, en onder 7:397 alles
behalve 7:319 lid 1 onder c en d, en onder a als de duur zes jaar of korter is. Definities die alleen feiten beschrijven of dagen tellen, hebben geen regime.

**De grondkamer staat niet in Lean.** Het besluit van de grondkamer en van de Centrale Grondkamer is daarom invoer:
`Goedkeuringsvraag` beschrijft de feiten die de grondkamer toetst, en `verleend` (7:319 lid 2) en `wijzigen`
(`Grondkamerkeuze`, 7:320 lid 1) zijn haar keuzes. De regeling die ontbreekt is de Uitvoeringswet grondkamers (BWBR0021912, de wet ter
uitvoering van titel 5 over de samenstelling en werkwijze van de grondkamers en de Centrale Grondkamer, inwerkingtreding
1 januari 2024). Zij staat niet in Lean en is niet gelezen; alleen de kop van de XML in de bron-map is gezien. Zij heeft
geen map in Lean, dus er is hier geen `vereist` naar gelegd.

**Andere regelingen en artikelen die ontbreken.**
- 7:327 en 7:393 staan in `boek7.xml` en zijn gelezen. De AMvB's die zij noemen (7:327 lid 1 en 7:393 lid 3), en het
  grondkamerbesluit van 7:327 lid 3, zijn niet gelezen en niet opgehaald. De grens zelf staat in `art7_327_lid1_grens` (PachtPrijs); de bedragen daarin zijn invoer. Er staat
  geen `vereist` naar deze AMvB's: `controleer` weigert een `vereist` naar een regeling die in Lean nog niet bestaat, en
  een `vereist` binnen het BW kan alleen naar een artikel dat er al is. Het verband staat hier en in de docstring van
  `art7_319_lid1_a`.
- 7:393 staat in afdeling 12 (bijzondere pachtovereenkomsten), paragraaf 2 (verpachting binnen reservaten). Lid 1: de
  vergoeding onder 7:389 lid 2 onder c is geen pachtprijs. Lid 2: zij kan niet hoger zijn dan de pachtprijs van een door
  de grondkamer goedgekeurde overeenkomst. Lid 3: de AMvB over de hoogst toelaatbare vergoeding. Onderdeel a van 7:319 lid 1
  noemt "393" zonder lid; de grens komt uit lid 3.
- 7:325 (de duur) staat in `PachtDuur.lean`, met de ingang van 7:322 lid 1. De grens van 7:327 staat in `PachtPrijs.lean`.
- 7:389 lid 2 noemt 7:319 lid 1 onder b (bepaalde natuurverplichtingen gelden niet als buitensporig). Dat hoort bij 7:389;
  hier is onderdeel b de invoer zonder die uitzondering.
- Gecontroleerd op de tekst: 7:296 e.v. komt in 7:319 niet voor.

**Niet geregeld voor de wijziging of de beëindiging.** Het gevolg van 7:322 lid 1 geldt alleen voor de pachtovereenkomst
(lezing 13); voor de wijziging en de beëindiging is het `none`. De bevoegdheid van 7:324 lid 4 geldt alleen voor de
ontwerp-pachtovereenkomst; voor de wijziging en de beëindiging is niets geregeld (`none`).

**Lezingen.** Elke keuze die de tekst open laat, staat hier met de andere lezing erbij. Nummers 8, 10, 13, 14 en 15 zijn
twijfelgevallen.
1. *7:319 lid 1 onder e, 1° t/m 3°:* de grondkamer is "onder meer bevoegd als schadelijk ... aan te merken". Een geval van 1° t/m 3° is dus
   pas een weigeringsgrond als zij het zo aanmerkt (`aangemerktAlsSchadelijk`, invoer). Lid 3 en lid 5 nemen alleen die bevoegdheid
   weg, niet het algemene oordeel. Andere lezing: elk geval van 1° t/m 3° is vanzelf schadelijk.
2. *7:319 lid 2:* de grondkamer "kan" goedkeuren; dat is een bevoegdheid, geen plicht. Wij houden de weigering staan tot de
   grondkamer die bevoegdheid gebruikt (`verleend`), en alleen waar de voorwaarden gelden. De voorwaarde is "bijzondere
   omstandigheden", en daarnaast dat weigering onredelijk zou zijn of zou indruisen tegen het landbouwbelang; die "of" lezen
   wij als een keuze tussen die twee.
3. *7:319 lid 3:* de tekst noemt "onder c en onder e met betrekking tot 1°, 2° en 3°". Wij lezen dat als: c helemaal, en e
   alleen voor 1° t/m 3°. Onderdeel d noemt lid 3 niet, dus blijft d staan. Andere lezing: ook d. (c heeft geen 1° t/m 3°;
   dat is een drafting-kwestie, geen tikfout.)
4. *7:319 lid 3, "bloed- of aanverwanten in de rechte lijn":* een aanverwant staat in dezelfde lijn als de echtgenoot of partner aan
   wiens kant hij familie is (art. 1:3 lid 2). Beide zijn een `Verwantschap` met de toets `rechteLijn`.
5. *7:319 lid 1 onder a:* "hoger dan" is strikt. De verdere inhoud is invoer; de tekst zegt niet hoe die in een bedrag
   wordt omgerekend.
6. *7:319 lid 6:* "de wet" is breder dan titel 5; daarom is `strijdigMetDeWet` apart van onderdeel f. Strijd met een andere wet
   is geen weigeringsgrond: lid 1 zegt "keurt ... goed, tenzij" a t/m f. Het beding blijft wel ongeldig, ook na de goedkeuring.
7. *7:321 lid 3 en 7:322 lid 1:* "niet voldaan aan 321 lid 1" lezen wij als: geen van de partijen heeft tijdig ingezonden; de
   eerste inzending telt. Andere lezing: per partij.
8. *7:323 lid 1 (twijfel):* de tekst zegt "aan een overeenkomst tot wijziging of – voorzover die niet reeds feitelijk is
   uitgevoerd – aan een overeenkomst tot beëindiging". Wij lezen de voorwaarde alleen bij de beëindiging. Andere lezing: zij
   geldt ook voor de wijziging; dan valt een wijziging die feitelijk is uitgevoerd vrij.
9. *7:323 lid 2:* "later dan overeengekomen" is strikt; "uiterlijk op het tijdstip van inzending" is inbegrepen. "De overeenkomst" is
   die van lid 1, dus de wijziging of de beëindiging; voor de pachtovereenkomst regelt 7:322 de ingang van de duur. Andere lezing: ook
   de pachtovereenkomst.
10. *7:324 lid 2 (twijfel):* de grondkamer "kan haar goedkeuring afhankelijk stellen van wijzigingen"; dat is discretionair.
   Lean maakt er een vaste uitkomst van: de voorwaarden zijn de weigeringsgronden van 7:319 (`art7_324_lid2_voorwaarden`).
   Andere lezing: de grondkamer kiest zelf welke wijzigingen zij vraagt; de Lean-uitkomst is dan een bovengrens. Lid 2 noemt
   7:319 leden 1 t/m 5, niet lid 7; of dat bedoeld is, is niet nagegaan.
11. *7:321, 7:322 lid 1, 7:323 lid 2 en 7:324 lid 3:* "binnen twee maanden, nadat": een inzending op de dag zelf telt, en de laatste dag ook. Is die
   laatste dag een zaterdag, zondag of feestdag, dan telt de eerstvolgende werkdag nog mee (`binnenPachtmaanden`, Algemene termijnenwet).
12. *7:322 lid 1, "niet is voldaan":* de termijn van 7:321 moet voorbij zijn. Tot die dag is er nog niets verzuimd, ook als niemand
   heeft ingezonden (`peil`).
13. *7:322 lid 1 voor de wijziging (keuze):* lid 1 spreekt van "de pachtovereenkomst" die voor onbepaalde tijd geldt en niet
   opzegbaar is. Wij passen het gevolg alleen op de pachtovereenkomst toe (`aangaan`); voor de wijziging en de beëindiging
   is het `none`. Andere lezing: het gevolg geldt ook voor de wijziging, zodat de gewijzigde overeenkomst voor onbepaalde
   tijd geldt zonder betalingsvordering. Dat staat niet in de tekst, want de wijziging is niet de pachtovereenkomst.
14. *7:397 lid 3 met 7:320 lid 1 (twijfel):* kan de overeenkomst niet zo worden gewijzigd dat zij onder 7:397 blijft vallen, dan blijft van
   "wijzigt ... of vernietigt" alleen de vernietiging over. Lid 3 zegt dat zelf niet. Andere lezing: de grondkamer keurt dan alsnog goed.
15. *7:322 bij 7:397 (twijfel):* 7:322 is daar niet uitgesloten en 7:325 wel. Het gevolg van te laat inzenden geldt dus ook daar, maar een "in artikel 325
   bedoelde duur" is er niet, zodat na de goedkeuring de overeengekomen ingang geldt en lid 2 niets te vervroegen heeft. Andere lezing:
   7:322 verschuift dan de overeengekomen duur.
16. *7:317 lid 2:* "de overeenkomst" is elk van de drie overeenkomsten van lid 1, dus ook een mondelinge wijziging of beëindiging. De andere lezing: alleen de pachtovereenkomst zelf.
17. *7:317 lid 3:* alleen een nietig beding wordt door de rechter in overeenstemming met de wet gebracht. Een vernietigbaar beding blijft staan tot het is vernietigd.
18. *7:317 lid 1:* de tekst zegt niet welk gevolg een mondelinge handeling heeft (nietig of alleen niet af te dwingen). Wij modelleren alleen de vorm. Lid 2 geeft één gevolg, de vordering.

**Beperkingen van de stellingen.**
- *7:319 lid 4:* `art7_319_lid4_persoonTeltNiet` bewijst alleen dat de functie voor onderdeel e het veld `persoonPachterGoed` niet
  leest. Of het oordeel over e de pachter indirect meeneemt, ligt bij de aanroeper.

**Invoer (open normen en feiten).** "Meest gerede partij" en "zoveel mogelijk overeenkomstig de bedoelingen" (7:317). De open normen buitensporig (b), ondoelmatig (c), minder doelmatig (d), schade aan de
algemene belangen en de 1°–3°-feiten (e), strijdigheid met titel 5 (f) en met de wet (lid 6), bijzondere omstandigheden,
onredelijkheid, landbouwbelang, verantwoorde bedrijfsvoering, omgevingsplan, en de verdere inhoud van een overeenkomst.
Daarnaast de keuzes van de grondkamer: `verleend` en `Grondkamerkeuze`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voorbeelden: gewone pacht en vier keer los land (art. 7:395 tot en met 7:397) -/

/-- Een akker van twee hectare voor zes jaar, zonder keuze voor 7:396 of 7:397: gewone pacht. -/
def gewoneAkker : Loslandpacht := { akkerZesJaar with bepaald397 := false }

/-- Een akker van precies een hectare: 7:395 geldt. -/
def akkerHectare : Loslandpacht := { gewoneAkker with oppervlakte := 10000 }

/-- Een akker van twee hectare voor tien jaar, met de keuze voor 7:397: lid 2 geldt. -/
def akkerTienJaar : Loslandpacht := { akkerZesJaar with eersteDagNa := some (Datum.nr ⟨2036, 4, 1⟩) }

/-- Vijf regimes op 1 juni 2026, steeds in deze volgorde: gewone pacht, een hectare (7:395), bieten (7:396), zes jaar (7:397 lid 1) en tien jaar (7:397 lid 2).
De stellingen over los land lopen deze lijst langs. -/
def vijfRegimes : List Pachtregime :=
  [gewoneAkker, akkerHectare, bietenland, akkerZesJaar, akkerTienJaar].map (·.regime (Datum.nr ⟨2026, 6, 1⟩))

/-- **In elk van de vijf voorbeelden geldt precies de uitsluiting die ervoor bedoeld is, en in het eerste geen.** -/
theorem vijfRegimes_welke :
    vijfRegimes = [.gewoon, { klein := true }, { teelt := true }, { hoogstensZes := true }, { langerDanZes := true }] := by
  decide +kernel

/-! ## De vorm (art. 7:317) -/

/-- De handelingen die schriftelijk moeten (art. 7:317 lid 1). -/
@[artikel "7:317" 1]
inductive Pachthandeling where
  /-- De pachtovereenkomst. -/
  | aangaan
  /-- De overeenkomst tot wijziging van een pachtovereenkomst. -/
  | wijziging
  /-- De overeenkomst tot beëindiging van een pachtovereenkomst. -/
  | beeindiging
  deriving DecidableEq, Repr

/-- Art. 7:317 lid 1: is aan de vorm voldaan? Alleen als de handeling schriftelijk is, voor alle drie de handelingen. Geldt 7:317 niet, dan is geen geschrift nodig. -/
@[artikel "7:317" 1]
def art7_317_lid1_vormVoldaan (r : Pachtregime) (h : Pachthandeling) (schriftelijk : Bool) : Bool :=
  !r.geldt { artikel := 317, lid := some 1 } || match h with
  | .aangaan | .wijziging | .beeindiging => schriftelijk

/-- **Voor alle drie de handelingen telt een mondelinge afspraak niet als vorm zolang 7:317 geldt. Een schriftelijke is altijd goed.** -/
theorem art7_317_lid1_schriftelijk (r : Pachtregime) (h : Pachthandeling) :
    art7_317_lid1_vormVoldaan r h false = !r.geldt { artikel := 317, lid := some 1 } ∧ art7_317_lid1_vormVoldaan r h true = true := by
  cases h <;> simp [art7_317_lid1_vormVoldaan]

/-- Art. 7:317 lid 2: zolang de overeenkomst (elk van de drie van lid 1) niet schriftelijk is aangegaan, kan de meest gerede partij de schriftelijke vastlegging vorderen. `meestGerede` is invoer: wie dat is, is een oordeel. Zonder 7:317 is er geen vordering. -/
@[artikel "7:317" 2]
def art7_317_lid2_vorderbaar (r : Pachtregime) (schriftelijkAangegaan meestGerede : Bool) : Bool :=
  r.geldt { artikel := 317, lid := some 2 } && !schriftelijkAangegaan && meestGerede

/-- **De vordering om het op schrift te zetten bestaat zolang het er niet staat, en alleen voor de meest gerede partij.** -/
theorem art7_317_lid2_ophoudt :
    art7_317_lid2_vorderbaar .gewoon true true = false ∧
    art7_317_lid2_vorderbaar .gewoon true false = false ∧
    art7_317_lid2_vorderbaar .gewoon false false = false ∧
    art7_317_lid2_vorderbaar .gewoon false true = true := by
  decide

/-- Wat de rechter met een beding doet als hij de overeenkomst vastlegt (art. 7:317 lid 3). -/
inductive Vastgelegd where
  /-- Het beding was niet nietig en blijft zoals bedongen. -/
  | zoalsBedongen
  /-- Het beding was nietig en is in overeenstemming met de wet gebracht. `naarBedoeling`: zo veel mogelijk naar de bedoelingen van partijen. Dat oordeel is van de rechter: invoer. -/
  | inWetGebracht (naarBedoeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:317 lid 3: legt de rechter de overeenkomst vast "in het in het vorige lid bedoelde geval" (`gevorderd`: de vordering van lid 2 slaagt), dan worden nietige bedingen zo veel mogelijk naar de bedoelingen van partijen in overeenstemming met de wet gebracht. Of een beding nietig is, volgt uit `Geldigheid` (Boek 3). -/
@[artikel "7:317" 3]
def art7_317_lid3_vastlegging (r : Pachtregime) (gevorderd : Bool) (g : Geldigheid) (naarBedoeling : Bool) : Option Vastgelegd :=
  if r.geldt { artikel := 317, lid := some 3 } && gevorderd then
    match g with
    | .nietig => some (.inWetGebracht naarBedoeling)
    | .geldig | .vernietigbaar => some .zoalsBedongen
  else none

/-- **Een nietig beding legt de rechter niet vast zoals bedongen: hij brengt het in overeenstemming met de wet. Een vernietigbaar beding blijft staan tot het is vernietigd. Staat de overeenkomst al op schrift, dan legt hij niets vast.** -/
theorem art7_317_lid3_nietigNiet (b : Bool) :
    art7_317_lid3_vastlegging .gewoon (art7_317_lid2_vorderbaar .gewoon false true) .nietig b = some (.inWetGebracht b) ∧
    art7_317_lid3_vastlegging .gewoon (art7_317_lid2_vorderbaar .gewoon false true) .vernietigbaar b = some .zoalsBedongen ∧
    art7_317_lid3_vastlegging .gewoon (art7_317_lid2_vorderbaar .gewoon false true) .geldig b = some .zoalsBedongen ∧
    art7_317_lid3_vastlegging .gewoon (art7_317_lid2_vorderbaar .gewoon true true) .nietig b = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Een akker van een hectare mag je mondeling pachten, en vastlegging is dan niet af te dwingen (7:395 lid 1).** Bij gewone pacht, bij bieten (7:396) en onder 7:397
moet het op schrift. -/
theorem art7_317_losLand :
    (∀ h ∈ [Pachthandeling.aangaan, .wijziging, .beeindiging], vijfRegimes.map (art7_317_lid1_vormVoldaan · h false) = [false, true, false, false, false]) ∧
    vijfRegimes.map (art7_317_lid2_vorderbaar · false true) = [true, false, true, true, true] ∧
    vijfRegimes.map (art7_317_lid3_vastlegging · true .geldig true) =
      [some .zoalsBedongen, none, some .zoalsBedongen, some .zoalsBedongen, some .zoalsBedongen] := by
  decide +kernel

/-! ## De feiten die de grondkamer toetst (art. 7:319) -/

/-- De feiten over een pachtovereenkomst, een wijziging of een beëindiging die de grondkamer toetst (art. 7:319
lid 1 onder a t/m f en de leden 2 t/m 5). Open normen zijn `Bool`-velden: het oordeel is invoer. Bedragen zijn hele
euro's. -/
structure Goedkeuringsvraag where
  /-- Welke bepalingen art. 7:395 tot en met 7:397 voor deze overeenkomst uitsluiten. -/
  regime : Pachtregime
  /-- Art. 7:319 lid 1 onder a: de overeengekomen pachtprijs dan wel de vergoeding, daarbij in aanmerking genomen de
  verdere inhoud van de overeenkomst. -/
  waarde : Nat := 0
  /-- Art. 7:319 lid 1 onder a: wat ingevolge art. 7:327 lid 1 en 3 (pachtprijs) onderscheidenlijk art. 7:393 (vergoeding)
  is toegelaten. Voor de pachtprijs is dat `art7_327_lid1_grens` (PachtPrijs). `none`: er is geen grens. -/
  hoogsteToegelaten : Option Nat
  /-- Art. 7:319 lid 1 onder b: de overige verplichtingen voor de pachter moeten als buitensporig worden beschouwd. -/
  buitensporigeVerplichtingen : Bool := false
  /-- Art. 7:319 lid 1 onder c: de overeenkomst zou leiden tot een ondoelmatige verkaveling of ligging van het land ten
  opzichte van de bedrijfsgebouwen of de woning. -/
  ondoelmatigeVerkaveling : Bool := false
  /-- Art. 7:319 lid 1 onder d, aanhef: het land is begrepen geweest in een ruil- of herverkaveling, of ligt in de
  IJsselmeerpolders. -/
  ruilOfPolder : Bool := false
  /-- Art. 7:319 lid 1 onder d, 1°: een verkaveling of ligging die minder doelmatig is dan de bestaande. -/
  minderDoelmatig : Bool := false
  /-- Art. 7:319 lid 1 onder d, 2°: de bedrijfsgrootte na de overeenkomst (eenheid: invoer). -/
  bedrijfsgrootteNa : Nat := 0
  /-- Art. 7:319 lid 1 onder d, 2°: de bestaande bedrijfsgrootte (dezelfde eenheid). -/
  bedrijfsgrootteBestaand : Nat := 0
  /-- Art. 7:319 lid 1 onder e: de overeenkomst zou algemene belangen van de landbouw schaden. -/
  schaadtAlgemeneBelangen : Bool := false
  /-- Art. 7:319 lid 1 onder e: de grondkamer gebruikt haar bevoegdheid om een geval van 1° t/m 3° als schadelijk "aan te merken". -/
  aangemerktAlsSchadelijk : Bool := false
  /-- Art. 7:319 lid 1 onder e, 1°: een zo geringe bedrijfsgrootte dat de ondernemer zijn volledige arbeidskracht op het
  bedrijf niet productief kan maken. -/
  arbeidskrachtOnbenut : Bool := false
  /-- Art. 7:319 lid 1 onder e, 2°: gebruik van het land ter verkrijging van neveninkomsten, anders dan voor
  zelfvoorziening. -/
  neveninkomsten : Bool := false
  /-- Art. 7:319 lid 1 onder e, 3°, eerste deel: vergroting van een bedrijf waarvan uitbreiding voor de ondernemer niet
  van overwegende betekenis is. -/
  vergrotingZonderOverwegendBelang : Bool := false
  /-- Art. 7:319 lid 1 onder e, 3°, tweede deel: in de nabijheid behoeven een of meer kleine bedrijven uitbreiding. -/
  kleineBedrijvenNabij : Bool := false
  /-- Art. 7:319 lid 1 onder f: de overeenkomst bevat bepalingen die in strijd zijn met deze titel. Afwijken van een bepaling die volgens het
  regime niet geldt, is geen strijd. -/
  strijdigMetTitel5 : Bool := false
  /-- Art. 7:319 lid 2: bijzondere omstandigheden. -/
  bijzondereOmstandigheden : Bool := false
  /-- Art. 7:319 lid 2, eerste zin: weigering op grond van die omstandigheden zou onredelijk zijn. -/
  weigeringOnredelijk : Bool := false
  /-- Art. 7:319 lid 2, eerste zin: weigering zou indruisen tegen het landbouwbelang. -/
  weigeringIndruistTegenLandbouwbelang : Bool := false
  /-- Art. 7:319 lid 2, tweede zin: omstandigheden in de persoon van de verpachter maken goedkeuring in het belang van een
  verantwoorde bedrijfsvoering wenselijk. Alleen voor onderdeel d. -/
  verpachterVerantwoordeBedrijfsvoering : Bool := false
  /-- Art. 7:319 lid 3: de overeenkomst is met een echtgenoot of geregistreerde partner. -/
  echtOfGeregistreerdPartner : Bool := false
  /-- Art. 7:319 lid 3: de bloedverwantschap tussen de partijen (art. 1:3 lid 1); `none` is geen band. -/
  verwantschap : Option Verwantschap := none
  /-- Art. 7:319 lid 3: de aanverwantschap tussen de partijen (art. 1:3 lid 2), bijvoorbeeld met een schoonzoon; `none` is geen band. -/
  aanverwantschap : Option Verwantschap := none
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, eerste kenmerk (art. 7:314: duurzaam). -/
  pleegDuurzaam : Bool := false
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, tweede kenmerk (art. 7:314: onderhouden). -/
  pleegOnderhouden : Bool := false
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, derde kenmerk (art. 7:314: opgevoed). -/
  pleegOpgevoed : Bool := false
  /-- Art. 7:319 lid 3: de overeenkomst is met een medepachter. -/
  medepachter : Bool := false
  /-- Art. 7:319 lid 4: de persoon van de pachter. Telt niet mee bij onderdeel e; zie `art7_319_lid4_persoonTeltNiet`. -/
  persoonPachterGoed : Bool := false
  /-- Art. 7:319 lid 5: er is een verklaring van burgemeester en wethouders van de gemeente waar het land ligt. -/
  verklaringBenW : Bool := false
  /-- Art. 7:319 lid 5: volgens die verklaring is het land opgenomen in een goedgekeurd omgevingsplan, met een niet tot de landbouw
  betrekkelijke functie. -/
  omgevingsplanNietLandbouw : Bool := false
  /-- Art. 7:319 lid 6: de overeenkomst bevat bepalingen die in strijd zijn met de wet (breder dan titel 5). -/
  strijdigMetDeWet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:319 lid 3: de overeenkomst is met een naaste, te weten een echtgenoot, een geregistreerde partner, een
bloed- of aanverwant in de rechte lijn (art. 1:3), een pleegkind (art. 7:314) of een medepachter. Dan blijven onderdeel c en de
1°–3° van onderdeel e buiten toepassing. -/
@[artikel "7:319" 3]
def art7_319_lid3_naaste (v : Goedkeuringsvraag) : Bool :=
  v.echtOfGeregistreerdPartner || v.verwantschap.any Verwantschap.rechteLijn || v.aanverwantschap.any Verwantschap.rechteLijn ||
    art7_314_pleegkind v.pleegDuurzaam v.pleegOnderhouden v.pleegOpgevoed || v.medepachter

/-- Art. 7:319 lid 5: uit een verklaring van burgemeester en wethouders blijkt dat een goedgekeurd omgevingsplan het land een niet tot de landbouw betrekkelijke functie geeft. Dan
blijven onderdeel c, onderdeel d en de 1°–3° van onderdeel e buiten toepassing. -/
@[artikel "7:319" 5]
def art7_319_lid5_omgevingsplan (v : Goedkeuringsvraag) : Bool := v.verklaringBenW && v.omgevingsplanNietLandbouw

/-! ## De weigeringsgronden (art. 7:319 lid 1) -/

/-- Art. 7:319 lid 1 onder a: de pachtprijs of vergoeding, met de verdere inhoud, is hoger dan wat is toegelaten.
Geen uitzondering in de leden 2 t/m 5. Zonder grens kan de prijs niet te hoog zijn. -/
@[artikel "7:319" 1]
def art7_319_lid1_a (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'a' } && v.hoogsteToegelaten.any fun g => decide (g < v.waarde)

/-- Art. 7:319 lid 1 onder b: de overige verplichtingen voor de pachter zijn buitensporig. Open norm. Geen uitzondering
in de leden 2 t/m 5; lid 2 helpt hier niet. -/
@[artikel "7:319" 1]
def art7_319_lid1_b (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'b' } && v.buitensporigeVerplichtingen

/-- Art. 7:319 lid 1 onder c: de overeenkomst leidt tot een ondoelmatige verkaveling of ligging. Lid 3 (naaste) en lid 5
(omgevingsplan) maken c buiten toepassing; lid 2 kan toch goedkeuren. -/
@[artikel "7:319" 1]
def art7_319_lid1_c (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'c' } && v.ondoelmatigeVerkaveling && !art7_319_lid3_naaste v && !art7_319_lid5_omgevingsplan v

/-- Art. 7:319 lid 1 onder d: het land is in een ruil- of herverkaveling geweest of ligt in de IJsselmeerpolders, en de
overeenkomst leidt tot een minder doelmatige verkaveling of ligging (1°) of tot een geringere bedrijfsgrootte (2°).
Lid 3 noemt d niet, dus familie maakt d niet buiten toepassing. Lid 5 wel. -/
@[artikel "7:319" 1]
def art7_319_lid1_d (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'd' } && v.ruilOfPolder && (v.minderDoelmatig || decide (v.bedrijfsgrootteNa < v.bedrijfsgrootteBestaand)) &&
    !art7_319_lid5_omgevingsplan v

/-- Art. 7:319 lid 1 onder e: een van de 1°–3°-gevallen, zonder dat de tekst ze uitput ("onder meer"; zie de kop). -/
@[artikel "7:319" 1]
def art7_319_lid1_e_opsomming (v : Goedkeuringsvraag) : Bool :=
  v.arbeidskrachtOnbenut || v.neveninkomsten || (v.vergrotingZonderOverwegendBelang && v.kleineBedrijvenNabij)

/-- Art. 7:319 lid 1 onder e: de overeenkomst schaadt de algemene belangen van de landbouw, of de grondkamer merkt een
van de 1°–3°-gevallen als schadelijk aan (lezing 1). De 1°–3°-gevallen vallen weg bij een naaste (lid 3) of bij een omgevingsplan (lid 5). De persoon van
de pachter telt niet mee (lid 4). -/
@[artikel "7:319" 1]
def art7_319_lid1_e (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'e' } && (v.schaadtAlgemeneBelangen ||
    (v.aangemerktAlsSchadelijk && art7_319_lid1_e_opsomming v && !art7_319_lid3_naaste v && !art7_319_lid5_omgevingsplan v))

/-- Art. 7:319 lid 1 onder f: de overeenkomst bevat bepalingen die in strijd zijn met titel 5. Geen uitzondering in de
leden 2 t/m 5; lid 2 helpt hier niet. -/
@[artikel "7:319" 1]
def art7_319_lid1_f (v : Goedkeuringsvraag) : Bool :=
  v.regime.geldt { artikel := 319, lid := some 1, onderdeel := some 'f' } && v.strijdigMetTitel5

/-! ## De uitzonderingen van lid 2 (art. 7:319 lid 2) -/

/-- Art. 7:319 lid 2, eerste zin: de grondkamer kan bij c, d en e goedkeuren, als er bijzondere omstandigheden zijn en
weigering onredelijk zou zijn of zou indruisen tegen het landbouwbelang. -/
@[artikel "7:319" 2]
def art7_319_lid2_bijzonder (v : Goedkeuringsvraag) : Bool :=
  v.bijzondereOmstandigheden && (v.weigeringOnredelijk || v.weigeringIndruistTegenLandbouwbelang)

/-- Art. 7:319 lid 2, tweede zin: bij onderdeel d kan de grondkamer ook goedkeuren, als omstandigheden in de persoon van
de verpachter een verantwoorde bedrijfsvoering wenselijk maken. -/
@[artikel "7:319" 2]
def art7_319_lid2_verpachter (v : Goedkeuringsvraag) : Bool := v.verpachterVerantwoordeBedrijfsvoering

/-- De onderdelen van art. 7:319 lid 1. -/
inductive Onderdeel319 where
  /-- Onder a: de pachtprijs of vergoeding is hoger dan toegelaten. -/
  | a
  /-- Onder b: de verplichtingen voor de pachter zijn buitensporig. -/
  | b
  /-- Onder c: de ondoelmatige verkaveling of ligging. -/
  | c
  /-- Onder d: de herverkaveling of de polder met een minder doelmatige verkaveling of kleinere bedrijfsgrootte. -/
  | d
  /-- Onder e: schade aan de algemene belangen van de landbouw. -/
  | e
  /-- Onder f: bepalingen in strijd met titel 5. -/
  | f
  deriving DecidableEq, Repr

/-- Doet dit onderdeel van art. 7:319 lid 1 zich voor? -/
def Onderdeel319.geldt : Onderdeel319 → Goedkeuringsvraag → Bool
  | .a, v => art7_319_lid1_a v
  | .b, v => art7_319_lid1_b v
  | .c, v => art7_319_lid1_c v
  | .d, v => art7_319_lid1_d v
  | .e, v => art7_319_lid1_e v
  | .f, v => art7_319_lid1_f v

/-- Kan de grondkamer dit onderdeel met lid 2 toch goedkeuren? Alleen c, d en e; bij d ook met de tweede zin van lid 2.
Onderdelen a, b en f kent lid 2 niet. -/
def Onderdeel319.lid2Mogelijk : Onderdeel319 → Goedkeuringsvraag → Bool
  | .a, _ => false
  | .b, _ => false
  | .c, v => art7_319_lid2_bijzonder v
  | .d, v => art7_319_lid2_bijzonder v || art7_319_lid2_verpachter v
  | .e, v => art7_319_lid2_bijzonder v
  | .f, _ => false

/-- De onderdelen van art. 7:319 lid 1 die de goedkeuring verhinderen. `verleend`: de grondkamer heeft van de
bevoegdheid van lid 2 gebruikgemaakt. Die helpt alleen waar lid 2 het toestaat. -/
def weigeringsgronden (v : Goedkeuringsvraag) (verleend : Bool) : List Onderdeel319 :=
  ([.a, .b, .c, .d, .e, .f] : List Onderdeel319).filter fun o => o.geldt v && !(verleend && o.lid2Mogelijk v)

/-- Art. 7:319 lid 1: de grondkamer keurt de overeenkomst goed, tenzij een van de onderdelen zich voordoet en lid 2 dat
niet opheft. Strijd met een andere wet dan titel 5 staat daar niet bij (lezing 6). Deze toets geldt voor
de pachtovereenkomst, de wijziging en de beëindiging; voor de wijziging en de beëindiging is zij ook in lid 7 genoemd. Een onderdeel dat
7:395 tot en met 7:397 uitsluiten, is geen weigeringsgrond. Is het hele artikel uitgesloten, dan is er geen toets; `true` zegt dan alleen dat niets de overeenkomst
tegenhoudt. -/
@[artikel "7:319" 1]
def art7_319_lid1_keurtGoed (v : Goedkeuringsvraag) (verleend : Bool) : Bool :=
  (weigeringsgronden v verleend).isEmpty

/-- Art. 7:319 lid 4: bij de toetsing aan lid 1 onder e mag de grondkamer niet letten op de persoon van de pachter. Deze
stelling bewijst alleen dat de functie voor e het veld `persoonPachterGoed` niet leest. Zij kan niet bewijzen dat de
invoer over e (de ondernemer, de bedrijfsvoering) niet indirect de pachter meeneemt; dat ligt bij de aanroeper (zie de
kop). -/
theorem art7_319_lid4_persoonTeltNiet (v : Goedkeuringsvraag) (p : Bool) :
    art7_319_lid1_e { v with persoonPachterGoed := p } = art7_319_lid1_e v := rfl

/-- Art. 7:319 lid 6: voor de geldigheid van bepalingen die in strijd met de wet zijn, kan op de goedkeuring door de
grondkamer geen beroep worden gedaan. Titel 5 hoort ook bij "de wet". `none`: 7:319 geldt niet, en dan is er ook geen goedkeuring om een beroep op te doen. -/
@[artikel "7:319" 6]
def art7_319_lid6_beroepOpGoedkeuring (v : Goedkeuringsvraag) : Option Bool :=
  if v.regime.geldt { artikel := 319, lid := some 6 } then some (!(v.strijdigMetDeWet || v.strijdigMetTitel5)) else none

/-- Art. 7:319 lid 7: wat in de leden 1 t/m 6 is bepaald, geldt overeenkomstig voor de overeenkomst tot wijziging en die
tot beëindiging. Voor de pachtovereenkomst zelf gelden de leden 1 t/m 6 rechtstreeks. -/
@[artikel "7:319" 7]
def art7_319_lid7_overeenkomstig (h : Pachthandeling) : Bool := h == .wijziging || h == .beeindiging

/-- Art. 7:319 lid 7: de toetsing van lid 1 tot en met 5
geldt overeenkomstig voor de wijziging en de beëindiging. Voor de pachtovereenkomst zelf geeft deze functie `none`; daar
gelden de leden 1 t/m 6 rechtstreeks, en dezelfde toets zit in `art7_319_lid1_keurtGoed`. Ook `none` als 7:319 niet geldt. -/
@[artikel "7:319" 7]
def art7_319_lid7_keurtGoed (h : Pachthandeling) (v : Goedkeuringsvraag) (verleend : Bool) : Option Bool :=
  if v.regime.geldt { artikel := 319, lid := some 7 } && art7_319_lid7_overeenkomstig h then some (art7_319_lid1_keurtGoed v verleend) else none

/-- **Een ondoelmatige verkaveling wordt alleen goedgekeurd als de grondkamer lid 2 toepast, met bijzondere
omstandigheden en een onredelijke of landbouwschadelijke weigering. Een naaste (lid 3) of een omgevingsplan (lid 5)
maakt c buiten toepassing.** -/
theorem art7_319_lid1_c_uitzonderingen :
    let c : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, ondoelmatigeVerkaveling := true }
    art7_319_lid1_keurtGoed c false = false ∧
    art7_319_lid1_keurtGoed c true = false ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true, weigeringOnredelijk := true } true = true ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true, weigeringOnredelijk := true } false = false ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true } true = false ∧
    art7_319_lid1_keurtGoed { c with weigeringIndruistTegenLandbouwbelang := true } true = false ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true, weigeringIndruistTegenLandbouwbelang := true } true = true ∧
    art7_319_lid1_keurtGoed { c with omgevingsplanNietLandbouw := true } false = false ∧
    art7_319_lid1_keurtGoed { c with verklaringBenW := true } false = false ∧
    art7_319_lid1_keurtGoed { c with medepachter := true } false = true ∧
    art7_319_lid1_keurtGoed { c with verklaringBenW := true, omgevingsplanNietLandbouw := true } false = true := by
  decide

/-- **Een pachtprijs boven de toegelaten grens weigert, ook als de grondkamer lid 2 zou toepassen. Precies op de grens
gaat het goed.** -/
theorem art7_319_lid1_a_grens :
    let v : Goedkeuringsvraag := { regime := .gewoon, waarde := 101, hoogsteToegelaten := some 100, bijzondereOmstandigheden := true, weigeringOnredelijk := true }
    art7_319_lid1_keurtGoed v false = false ∧
    art7_319_lid1_keurtGoed v true = false ∧
    art7_319_lid1_keurtGoed { v with waarde := 100 } false = true := by
  decide

/-- **Buitensporige verplichtingen en strijd met titel 5 blijven weigeringsgronden, ook met de voorwaarden van lid 2 en
een verlening. Lid 2 kent alleen c, d en e.** -/
theorem art7_319_lid1_b_f_geenLid2 :
    let b : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, buitensporigeVerplichtingen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true, verpachterVerantwoordeBedrijfsvoering := true }
    let f : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, strijdigMetTitel5 := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true, verpachterVerantwoordeBedrijfsvoering := true }
    art7_319_lid1_keurtGoed b true = false ∧
    art7_319_lid1_keurtGoed f true = false ∧
    art7_319_lid1_keurtGoed { b with buitensporigeVerplichtingen := false } true = true := by
  decide

/-- **Bij een ruil- of polderkavel en een minder doelmatige verkaveling of kleinere bedrijfsgrootte weigert de grondkamer.
Familie maakt d niet buiten toepassing, omdat lid 3 d niet noemt; een omgevingsplan wel (lid 5). Alleen de
verpachter-omstandigheden van lid 2 (tweede zin) helpen bij d zonder bijzondere omstandigheden.** -/
theorem art7_319_lid1_d_grootte :
    let d : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, ruilOfPolder := true, bedrijfsgrootteBestaand := 10, bedrijfsgrootteNa := 9 }
    art7_319_lid1_keurtGoed d false = false ∧
    art7_319_lid1_keurtGoed { d with bedrijfsgrootteNa := 10 } false = true ∧
    art7_319_lid1_keurtGoed { d with ruilOfPolder := false } false = true ∧
    art7_319_lid1_keurtGoed { d with medepachter := true } false = false ∧
    art7_319_lid1_keurtGoed { d with verklaringBenW := true, omgevingsplanNietLandbouw := true } false = true ∧
    art7_319_lid1_keurtGoed { regime := .gewoon, hoogsteToegelaten := some 0, ruilOfPolder := true, minderDoelmatig := true } false = false ∧
    art7_319_lid1_keurtGoed { d with verpachterVerantwoordeBedrijfsvoering := true } true = true ∧
    art7_319_lid1_keurtGoed { d with verpachterVerantwoordeBedrijfsvoering := true } false = false := by
  decide

/-- **Schade aan de algemene belangen weigert altijd, ook bij familie. De gevallen 1° t/m 3° weigeren alleen als de grondkamer ze als
schadelijk aanmerkt, en niet bij familie of een omgevingsplan. Een uitzondering van lid 2 helpt bij e, maar alleen met bijzondere
omstandigheden.** -/
theorem art7_319_lid1_e_gevallen :
    let e : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, neveninkomsten := true, aangemerktAlsSchadelijk := true }
    art7_319_lid1_keurtGoed e false = false ∧
    art7_319_lid1_keurtGoed { e with aangemerktAlsSchadelijk := false } false = true ∧
    art7_319_lid1_keurtGoed { e with neveninkomsten := false } false = true ∧
    art7_319_lid1_keurtGoed { e with neveninkomsten := false, arbeidskrachtOnbenut := true } false = false ∧
    art7_319_lid1_keurtGoed { e with medepachter := true } false = true ∧
    art7_319_lid1_keurtGoed { e with medepachter := true, schaadtAlgemeneBelangen := true } false = false ∧
    art7_319_lid1_keurtGoed { e with verklaringBenW := true, omgevingsplanNietLandbouw := true } false = true ∧
    art7_319_lid1_keurtGoed { e with neveninkomsten := false, vergrotingZonderOverwegendBelang := true } false = true ∧
    art7_319_lid1_keurtGoed { e with neveninkomsten := false, vergrotingZonderOverwegendBelang := true, kleineBedrijvenNabij := true } false = false ∧
    art7_319_lid1_keurtGoed { e with schaadtAlgemeneBelangen := true, weigeringOnredelijk := true } true = false ∧
    art7_319_lid1_keurtGoed { e with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } true = true ∧
    art7_319_lid1_keurtGoed { e with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } false = false := by
  decide

/-- **Een beding dat met een andere wet strijdt, houdt de goedkeuring niet tegen, maar wordt er ook niet door gered (lid 6). Strijd met titel 5
houdt haar wel tegen (lid 1 onder f). Voor de wijziging en de beëindiging geldt hetzelfde (lid 7).** -/
theorem art7_319_lid6_lid7 (h : Pachthandeling) (hh : h ≠ .aangaan) :
    let w : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, strijdigMetDeWet := true }
    art7_319_lid6_beroepOpGoedkeuring w = some false ∧
    art7_319_lid6_beroepOpGoedkeuring { w with strijdigMetDeWet := false } = some true ∧
    art7_319_lid6_beroepOpGoedkeuring { w with strijdigMetDeWet := false, strijdigMetTitel5 := true } = some false ∧
    art7_319_lid1_keurtGoed w false = true ∧
    art7_319_lid1_keurtGoed { w with strijdigMetTitel5 := true } false = false ∧
    art7_319_lid7_keurtGoed h w false = some true ∧
    art7_319_lid7_keurtGoed h { w with strijdigMetTitel5 := true } false = some false ∧
    art7_319_lid7_keurtGoed .aangaan w false = none := by
  cases h <;> first | exact absurd rfl hh | decide

/-- **Een echtgenoot of partner, een bloed- of aanverwant in de rechte lijn, een pleegkind of een medepachter maakt c buiten
toepassing. Een schoonzoon telt dus mee, een broer of zwager niet.** -/
theorem art7_319_lid3_naasten :
    let c : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := some 0, ondoelmatigeVerkaveling := true }
    art7_319_lid1_keurtGoed { c with echtOfGeregistreerdPartner := true } false = true ∧
    art7_319_lid1_keurtGoed { c with verwantschap := some { omhoog := 0, omlaag := 2 } } false = true ∧
    art7_319_lid1_keurtGoed { c with verwantschap := some { omhoog := 1, omlaag := 1 } } false = false ∧
    art7_319_lid1_keurtGoed { c with aanverwantschap := some { omhoog := 0, omlaag := 1 } } false = true ∧
    art7_319_lid1_keurtGoed { c with aanverwantschap := some { omhoog := 1, omlaag := 1 } } false = false ∧
    art7_319_lid1_keurtGoed { c with pleegDuurzaam := true, pleegOnderhouden := true, pleegOpgevoed := true } false = true ∧
    art7_319_lid1_keurtGoed { c with pleegDuurzaam := true, pleegOnderhouden := true } false = false ∧
    art7_319_lid1_keurtGoed { c with medepachter := true } false = true := by
  decide

/-- **Een overeenkomst waar alles op aan te merken valt.** Bij gewone pacht zijn alle zes onderdelen een weigeringsgrond. Bij een hectare en bij bieten toetst de grondkamer
niets. Onder 7:397 vallen c en d af (de verkaveling), en bij zes jaar of korter ook a (de prijs), tot een maatregel van bestuur de prijsregels weer laat gelden (lid 4). -/
theorem art7_319_losLand :
    let v (r : Pachtregime) : Goedkeuringsvraag :=
      { regime := r, waarde := 101, hoogsteToegelaten := some 100, buitensporigeVerplichtingen := true, ondoelmatigeVerkaveling := true, ruilOfPolder := true
        minderDoelmatig := true, schaadtAlgemeneBelangen := true, strijdigMetTitel5 := true }
    let maatregel : Prijsmaatregel := { staatsblad := Datum.nr ⟨2026, 1, 5⟩, inwerking := Datum.nr ⟨2026, 4, 1⟩ }
    vijfRegimes.map (fun r => weigeringsgronden (v r) false) = [[.a, .b, .c, .d, .e, .f], [], [], [.b, .e, .f], [.a, .b, .e, .f]] ∧
    weigeringsgronden (v (akkerZesJaar.regime (Datum.nr ⟨2026, 6, 1⟩) (some maatregel))) false = [.a, .b, .e, .f] ∧
    vijfRegimes.map (fun r => art7_319_lid6_beroepOpGoedkeuring (v r)) = [some false, none, none, some false, some false] ∧
    vijfRegimes.map (fun r => art7_319_lid7_keurtGoed .wijziging (v r) false) = [some false, none, none, some false, some false] ∧
    vijfRegimes.map (fun r => art7_319_lid1_keurtGoed { regime := r, hoogsteToegelaten := none, ondoelmatigeVerkaveling := true } false) =
      [false, true, true, true, true] := by
  decide +kernel

/-! ## Goedkeuring en wat de grondkamer doet (art. 7:318 en 7:320) -/

/-- Art. 7:318 lid 1: de pachtovereenkomst, de overeenkomst tot wijziging en die tot beëindiging behoeven goedkeuring
van de grondkamer. -/
@[artikel "7:318" 1]
def art7_318_lid1_goedkeuringNodig (r : Pachtregime) (h : Pachthandeling) : Bool :=
  r.geldt { artikel := 318, lid := some 1 } && match h with
  | .aangaan | .wijziging | .beeindiging => true

/-- Art. 7:318 lid 2: bij een overeenkomst tot beëindiging vervalt het vereiste van goedkeuring door de feitelijke
uitvoering van de overeenkomst. -/
@[artikel "7:318" 2]
def art7_318_lid2_vervalt (r : Pachtregime) (h : Pachthandeling) (feitelijkUitgevoerd : Bool) : Bool :=
  r.geldt { artikel := 318, lid := some 2 } && decide (h = .beeindiging) && feitelijkUitgevoerd

/-- Art. 7:318 lid 1 en 2 samen: is er goedkeuring nodig? -/
@[artikel "7:318" 1, artikel "7:318" 2]
def art7_318_vereist (r : Pachtregime) (h : Pachthandeling) (feitelijkUitgevoerd : Bool) : Bool :=
  art7_318_lid1_goedkeuringNodig r h && !art7_318_lid2_vervalt r h feitelijkUitgevoerd

/-- **Een uitgevoerde beëindiging heeft geen goedkeuring meer nodig. Een uitgevoerde wijziging wel, en een niet
uitgevoerde beëindiging ook.** -/
theorem art7_318_feitelijk :
    art7_318_vereist .gewoon .beeindiging true = false ∧ art7_318_vereist .gewoon .wijziging true = true ∧
    art7_318_vereist .gewoon .beeindiging false = true := by
  decide

/-- **Een akker van een hectare en een bietenland pacht je zonder goedkeuring; onder 7:397 blijft zij nodig.** Het bietenland heeft haar nog wel nodig tot de dag waarop het ter
registratie is ingezonden. -/
theorem art7_318_losLand :
    (∀ h ∈ [Pachthandeling.aangaan, .wijziging, .beeindiging], vijfRegimes.map (art7_318_vereist · h false) = [true, false, false, true, true]) ∧
    vijfRegimes.map (art7_318_lid2_vervalt · .beeindiging true) = [true, false, false, true, true] ∧
    art7_318_vereist (bietenland.regime (Datum.nr ⟨2026, 4, 14⟩)) .aangaan false = true ∧
    art7_318_vereist (bietenland.regime (Datum.nr ⟨2026, 4, 15⟩)) .aangaan false = false := by
  decide +kernel

/-- De uitkomst van de grondkamer bij een overeenkomst die zij niet (zonder meer) goedkeurt. -/
inductive Goedkeuringsuitkomst where
  /-- De overeenkomst is goedgekeurd. -/
  | goedgekeurd
  /-- De overeenkomst is gewijzigd op de punten die de goedkeuring verhinderden (art. 7:320 lid 1). -/
  | gewijzigd (punten : List Onderdeel319)
  /-- De overeenkomst is vernietigd (art. 7:320 lid 1). -/
  | vernietigd (punten : List Onderdeel319)
  deriving DecidableEq, Repr

/-- Wat de grondkamer kiest als zij haar goedkeuring onthoudt (art. 7:320 lid 1). -/
@[artikel "7:320" 1]
inductive Grondkamerkeuze where
  | vernietigen
  /-- Zij wil wijzigen. `voor` is de getoetste overeenkomst, dus die waarvan het regime komt, en `na` is zij na de wijziging (7:397 lid 3). -/
  | wijzigen (voor na : Loslandpacht)
  deriving DecidableEq, Repr

/-- Art. 7:320 lid 1: onthoudt de grondkamer haar goedkeuring, dan wijzigt zij de overeenkomst op het punt of de punten
die de goedkeuring verhinderen, of vernietigt zij haar. `keuze` is invoer, maar een overeenkomst onder 7:397 kan zij alleen zo wijzigen dat
die daaronder blijft vallen; anders vernietigt zij (7:397 lid 3, lezing 14). Zonder punten is er niets te onthouden. `none`: 7:320 geldt niet. -/
@[artikel "7:320" 1, artikel "7:397" 3]
def art7_320_lid1_uitkomst (r : Pachtregime) (punten : List Onderdeel319) (keuze : Grondkamerkeuze) : Option Goedkeuringsuitkomst :=
  if r.geldt { artikel := 320, lid := some 1 } then
    match punten, keuze with
    | [], _ => some .goedgekeurd
    | _ :: _, .vernietigen => some (.vernietigd punten)
    | _ :: _, .wijzigen voor na => some (if art7_397_lid3_magWijzigen voor na then .gewijzigd punten else .vernietigd punten)
  else none

/-- Art. 7:320 lid 2, eerste zin: de gewijzigde overeenkomst geldt als tussen partijen aangegane en goedgekeurde
overeenkomst. Een vernietigde niet. -/
@[artikel "7:320" 2]
def Goedkeuringsuitkomst.geldtAlsGoedgekeurd : Goedkeuringsuitkomst → Bool
  | .goedgekeurd => true
  | .gewijzigd _ => true
  | .vernietigd _ => false

/-- Art. 7:320 lid 2, tweede zin: de grondkamer regelt de gevolgen zo nodig bij vernietiging, en bij wijziging in verband
met lid 1 onder c, d en e. -/
@[artikel "7:320" 2]
def Goedkeuringsuitkomst.gevolgenZoNodig : Goedkeuringsuitkomst → Bool
  | .goedgekeurd => false
  | .vernietigd _ => true
  | .gewijzigd punten => punten.any fun o => o == .c || o == .d || o == .e

/-- **Een wijziging op a of b vraagt geen regeling van de gevolgen. Vernietiging, en een wijziging op c, d of e, wel. Een
gewijzigde overeenkomst geldt als goedgekeurd; een vernietigde niet.** -/
theorem art7_320_lid1_lid2 :
    art7_320_lid1_uitkomst .gewoon [] (.wijzigen gewoneAkker gewoneAkker) = some .goedgekeurd ∧
    art7_320_lid1_uitkomst .gewoon [.a] (.wijzigen gewoneAkker gewoneAkker) = some (.gewijzigd [.a]) ∧
    art7_320_lid1_uitkomst .gewoon [.a, .c] .vernietigen = some (.vernietigd [.a, .c]) ∧
    (art7_320_lid1_uitkomst .gewoon [.a] (.wijzigen gewoneAkker gewoneAkker)).map (·.geldtAlsGoedgekeurd) = some true ∧
    (art7_320_lid1_uitkomst .gewoon [.a] .vernietigen).map (·.geldtAlsGoedgekeurd) = some false ∧
    (art7_320_lid1_uitkomst .gewoon [.a] (.wijzigen gewoneAkker gewoneAkker)).map (·.gevolgenZoNodig) = some false ∧
    (art7_320_lid1_uitkomst .gewoon [.a, .c] (.wijzigen gewoneAkker gewoneAkker)).map (·.gevolgenZoNodig) = some true ∧
    (art7_320_lid1_uitkomst .gewoon [.a] .vernietigen).map (·.gevolgenZoNodig) = some true := by
  decide

/-- **Een goedgekeurde overeenkomst regelt geen gevolgen. Een wijziging op d of e wel, net als op c; op b niet.** -/
theorem art7_320_lid2_punten :
    (Goedkeuringsuitkomst.goedgekeurd).geldtAlsGoedgekeurd = true ∧
    (Goedkeuringsuitkomst.goedgekeurd).gevolgenZoNodig = false ∧
    (art7_320_lid1_uitkomst .gewoon [.a, .d] (.wijzigen gewoneAkker gewoneAkker)).map (·.gevolgenZoNodig) = some true ∧
    (art7_320_lid1_uitkomst .gewoon [.a, .e] (.wijzigen gewoneAkker gewoneAkker)).map (·.gevolgenZoNodig) = some true ∧
    (art7_320_lid1_uitkomst .gewoon [.b] (.wijzigen gewoneAkker gewoneAkker)).map (·.gevolgenZoNodig) = some false := by
  decide

/-- **Een pacht van zes jaar onder 7:397 kan de grondkamer niet zo wijzigen dat het gewone pacht wordt: dan vernietigt zij (7:397 lid 3).** Blijft de overeenkomst onder
7:397, zoals bij een verlenging tot tien jaar, dan mag wijzigen wel. Bij een hectare en bij bieten doet zij niets. -/
theorem art7_320_losLand :
    vijfRegimes.map (art7_320_lid1_uitkomst · [.b] .vernietigen) = [some (.vernietigd [.b]), none, none, some (.vernietigd [.b]), some (.vernietigd [.b])] ∧
    (let r := akkerZesJaar.regime (Datum.nr ⟨2026, 6, 1⟩)
     art7_320_lid1_uitkomst r [.b] (.wijzigen akkerZesJaar gewoneAkker) = some (.vernietigd [.b]) ∧
     art7_320_lid1_uitkomst r [.b] (.wijzigen akkerZesJaar akkerTienJaar) = some (.gewijzigd [.b]) ∧
     art7_320_lid1_uitkomst r [] (.wijzigen akkerZesJaar gewoneAkker) = some .goedgekeurd) := by
  decide +kernel

/-! ## Inzending, gevolgen en binding (art. 7:321–7:323) -/

/-- Art. 7:321 lid 1 en 2: de inzending van de pachtovereenkomst, de wijziging of de beëindiging moet "binnen twee maanden, nadat zij is
aangegaan" (lezing 11). Wat vóór het aangaan is ingezonden, is een ontwerp (art. 7:324) en telt niet. -/
@[artikel "7:321" 1, artikel "7:321" 2]
def art7_321_binnenTwee (aangegaan ingezonden : Dag) : Bool :=
  binnenPachtmaanden aangegaan 2 ingezonden

/-- Art. 7:321 lid 1: de pachtovereenkomst en de overeenkomst tot wijziging moeten worden ingezonden. -/
@[artikel "7:321" 1]
def art7_321_lid1_verplicht (r : Pachtregime) (h : Pachthandeling) : Bool :=
  r.geldt { artikel := 321, lid := some 1 } && match h with
  | .aangaan | .wijziging => true
  | .beeindiging => false

/-- Art. 7:321 lid 2: de overeenkomst tot beëindiging moet worden ingezonden. -/
@[artikel "7:321" 2]
def art7_321_lid2_verplicht (r : Pachtregime) (h : Pachthandeling) : Bool :=
  r.geldt { artikel := 321, lid := some 2 } && decide (h = .beeindiging)

/-- Art. 7:321 lid 3: zodra een van de partijen aan de verplichting heeft voldaan, is die van de andere partij vervallen.
`ikVoldaan`: mijn inzending is gedaan; `anderVoldaan`: die van de ander. -/
@[artikel "7:321" 3]
def art7_321_lid3_verplichtingBlijft (r : Pachtregime) (ikVoldaan anderVoldaan : Bool) : Bool :=
  r.geldt { artikel := 321, lid := some 3 } && !ikVoldaan && !anderVoldaan

/-- **De termijn is twee maanden, en de inzending door één partij maakt de plicht van de ander af. Zonder inzending
blijft de plicht van beide partijen bestaan.** Na 1 maart 2026 is het op vrijdag 1 mei nog binnen de termijn, op 2 mei niet. Na 7 september 2026 vallen de
twee maanden op een zaterdag; dan is maandag 9 november nog op tijd. -/
theorem art7_321_termijnEnLid3 :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    art7_321_binnenTwee aangegaan (Datum.nr ⟨2026, 5, 1⟩) = true ∧
    art7_321_binnenTwee aangegaan (Datum.nr ⟨2026, 5, 2⟩) = false ∧
    art7_321_binnenTwee aangegaan aangegaan = true ∧
    art7_321_binnenTwee aangegaan (Datum.nr ⟨2026, 2, 28⟩) = false ∧
    art7_321_binnenTwee (Datum.nr ⟨2026, 9, 7⟩) (Datum.nr ⟨2026, 11, 9⟩) = true ∧
    art7_321_binnenTwee (Datum.nr ⟨2026, 9, 7⟩) (Datum.nr ⟨2026, 11, 10⟩) = false ∧
    art7_321_lid3_verplichtingBlijft .gewoon false true = false ∧
    art7_321_lid3_verplichtingBlijft .gewoon false false = true ∧
    art7_321_lid3_verplichtingBlijft .gewoon true false = false := by
  decide +kernel

/-- **Aangaan en wijziging moeten worden ingezonden (lid 1), de beëindiging volgens lid 2. Een beëindiging valt niet
onder lid 1, een aangaan niet onder lid 2.** -/
theorem art7_321_lid1_lid2_soorten :
    art7_321_lid1_verplicht .gewoon .aangaan = true ∧
    art7_321_lid1_verplicht .gewoon .wijziging = true ∧
    art7_321_lid1_verplicht .gewoon .beeindiging = false ∧
    art7_321_lid2_verplicht .gewoon .aangaan = false ∧
    art7_321_lid2_verplicht .gewoon .beeindiging = true := by
  decide

/-- Art. 7:321 lid 4: op de overeenkomst die de rechter ingevolge art. 7:317 lid 3 schriftelijk heeft vastgelegd, past de
grondkamer de artikelen 319 en 320 ambtshalve toe. Dus de uitkomst is die van 320 lid 1 op de weigeringsgronden van 319.
`doorRechterVastgelegd`: de rechter heeft de overeenkomst zo vastgelegd; anders past lid 4 niet (`none`), net als wanneer 7:321 niet geldt. -/
@[artikel "7:321" 4]
def art7_321_lid4_ambtshalve (doorRechterVastgelegd : Bool) (v : Goedkeuringsvraag) (verleend : Bool) (keuze : Grondkamerkeuze) :
    Option Goedkeuringsuitkomst :=
  if v.regime.geldt { artikel := 321, lid := some 4 } && doorRechterVastgelegd then art7_320_lid1_uitkomst v.regime (weigeringsgronden v verleend) keuze else none

/-- **Een overeenkomst die de rechter heeft vastgelegd, en waarop de grondkamer een weigeringsgrond ziet, wordt ambtshalve
gewijzigd op dat punt. Een andere overeenkomst niet.** -/
theorem art7_321_lid4_voorbeeld :
    let v : Goedkeuringsvraag := { regime := .gewoon, waarde := 101, hoogsteToegelaten := some 100 }
    art7_321_lid4_ambtshalve true v false (.wijzigen gewoneAkker gewoneAkker) = some (.gewijzigd [.a]) ∧ art7_321_lid4_ambtshalve false v false (.wijzigen gewoneAkker gewoneAkker) = none := by
  decide

/-- **Een weigering van de pachtovereenkomst of de wijziging blijft na 7:320 niet ongewijzigd goedgekeurd: de uitkomst is
vernietigd, of gewijzigd op de punten die de goedkeuring verhinderen. De gewijzigde
overeenkomst geldt als goedgekeurd (7:320 lid 2). 7:319, 7:320 en 7:321 lid 4 gebruiken dezelfde weigeringsgronden.** -/
theorem art7_319_320_321_koppel :
    let w : Goedkeuringsvraag := { regime := .gewoon, waarde := 101, hoogsteToegelaten := some 100, strijdigMetTitel5 := true }
    weigeringsgronden w false = [.a, .f] ∧
    art7_319_lid1_keurtGoed w false = false ∧
    art7_319_lid7_keurtGoed .wijziging w false = some false ∧
    art7_320_lid1_uitkomst .gewoon (weigeringsgronden w false) .vernietigen = some (.vernietigd [.a, .f]) ∧
    art7_320_lid1_uitkomst .gewoon (weigeringsgronden w false) (.wijzigen gewoneAkker gewoneAkker) = some (.gewijzigd [.a, .f]) ∧
    (art7_320_lid1_uitkomst .gewoon (weigeringsgronden w false) .vernietigen).map (·.geldtAlsGoedgekeurd) = some false ∧
    (art7_320_lid1_uitkomst .gewoon (weigeringsgronden w false) (.wijzigen gewoneAkker gewoneAkker)).map (·.geldtAlsGoedgekeurd) = some true ∧
    art7_321_lid4_ambtshalve true w false .vernietigen = some (.vernietigd [.a, .f]) ∧
    art7_321_lid4_ambtshalve true w false (.wijzigen gewoneAkker gewoneAkker) = some (.gewijzigd [.a, .f]) := by
  decide

/-- **Een akker van een hectare en een bietenland hoeven niet ter goedkeuring te worden ingezonden; onder 7:397 moet dat wel.** Een bietenland dat de rechter op schrift stelt (7:317
geldt daar), toetst de grondkamer ook niet ambtshalve. -/
theorem art7_321_losLand :
    vijfRegimes.map (art7_321_lid1_verplicht · .aangaan) = [true, false, false, true, true] ∧
    vijfRegimes.map (art7_321_lid2_verplicht · .beeindiging) = [true, false, false, true, true] ∧
    vijfRegimes.map (art7_321_lid3_verplichtingBlijft · false false) = [true, false, false, true, true] ∧
    vijfRegimes.map (fun r => art7_321_lid4_ambtshalve true { regime := r, hoogsteToegelaten := none, buitensporigeVerplichtingen := true } false .vernietigen) =
      [some (.vernietigd [.b]), none, none, some (.vernietigd [.b]), some (.vernietigd [.b])] := by
  decide +kernel

/-- Art. 7:322 lid 1: de gevolgen van het niet tijdig inzenden. De verpachter kan geen betaling vorderen, de overeenkomst
geldt voor onbepaalde tijd en is niet opzegbaar. -/
structure Gevolg322 where
  /-- Kan de verpachter een rechtsvordering tot betaling van de pachtprijs instellen? -/
  betalingVorderbaar : Bool
  /-- De pachtovereenkomst geldt voor onbepaalde tijd. -/
  onbepaaldeTijd : Bool
  /-- Kan een van de partijen de pachtovereenkomst opzeggen? -/
  opzegbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 7:322 lid 1: is er op dag `peil` niet voldaan aan art. 321 lid 1 (de twee maanden zijn om en geen inzending was op tijd; de eerste telt, lid 3) en heeft de
grondkamer nog niet goedgekeurd, dan geldt het gevolg. Lid 1 spreekt van "de pachtovereenkomst" die voor onbepaalde tijd
geldt en niet opzegbaar is; het gevolg geldt daarom alleen voor de pachtovereenkomst (`aangaan`). Voor de wijziging en de
beëindiging is niets geregeld (`none`); zie lezing 13 in de kop. `eersteInzending` is `none` als niemand heeft ingezonden.
De duur van art. 7:325 is hier niet uitgewerkt; de ingang volgt uit 7:322 lid 1 (aanvang van het pachtjaar volgend op dat van de inzending, mogelijk vóór de goedkeuring) en staat in PachtDuur.lean. Ook `none` als 7:322 niet geldt. -/
@[artikel "7:322" 1]
def art7_322_lid1_gevolg (r : Pachtregime) (h : Pachthandeling) (aangegaan : Dag) (eersteInzending : Option Dag)
    (goedgekeurd : Bool) (peil : Dag) : Option Gevolg322 :=
  let nietTijdig : Bool :=
    decide (pachttermijnEinde aangegaan 2 < peil) && eersteInzending.all fun d => !art7_321_binnenTwee aangegaan d
  if r.geldt { artikel := 322, lid := some 1 } && decide (h = .aangaan) && nietTijdig && !goedgekeurd then some ⟨false, true, false⟩ else none


/-- **Zonder tijdige inzending is de pacht voor onbepaalde tijd, niet opzegbaar, en vordert de verpachter geen betaling,
zolang de grondkamer niet heeft goedgekeurd. Een tijdige eerste inzending houdt dat tegen; een latere niet. Zolang de twee maanden lopen, is er nog geen gevolg.** -/
theorem art7_322_lid1_gevolgen :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    let peil := Datum.nr ⟨2026, 6, 1⟩
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan none false peil = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan (some (Datum.nr ⟨2026, 5, 2⟩)) false peil = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan (some (Datum.nr ⟨2026, 5, 1⟩)) false peil = none ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan (some (Datum.nr ⟨2026, 4, 1⟩)) false peil = none ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan none true peil = none ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan none false (Datum.nr ⟨2026, 5, 1⟩) = none ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan none false (Datum.nr ⟨2026, 5, 2⟩) = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .gewoon .aangaan (Datum.nr ⟨2026, 9, 7⟩) none false (Datum.nr ⟨2026, 11, 9⟩) = none ∧
    art7_322_lid1_gevolg .gewoon .aangaan (Datum.nr ⟨2026, 9, 7⟩) none false (Datum.nr ⟨2026, 11, 10⟩) = some ⟨false, true, false⟩ := by
  decide +kernel

/-- **Bij een wijziging en een beëindiging geldt dit gevolg niet, ook niet als niemand tijdig heeft ingezonden. Alleen de
pachtovereenkomst krijgt het.** -/
theorem art7_322_lid1_alleenPachtovereenkomst :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    let peil := Datum.nr ⟨2026, 6, 1⟩
    art7_322_lid1_gevolg .gewoon .wijziging aangegaan none false peil = none ∧
    art7_322_lid1_gevolg .gewoon .beeindiging aangegaan none false peil = none ∧
    art7_322_lid1_gevolg .gewoon .wijziging aangegaan (some (Datum.nr ⟨2026, 5, 2⟩)) false peil = none := by
  decide +kernel

/-- Art. 7:322 lid 2: op verzoek van een partij kan de grondkamer in bijzondere gevallen bepalen dat de in artikel 325
bedoelde duur op een eerder tijdstip ingaat. Geldt 7:325 niet, dan is er zo'n duur niet (lezing 15). -/
@[artikel "7:322" 2]
def art7_322_lid2_eerder (r : Pachtregime) (verzoekVanPartij bijzonderGeval : Bool) : Bool :=
  r.geldt { artikel := 322, lid := some 2 } && r.geldt { artikel := 325, lid := some 1 } && verzoekVanPartij && bijzonderGeval


/-- **De grondkamer kan de duur alleen naar voren halen op verzoek én in een bijzonder geval.** -/
theorem art7_322_lid2_bijzonder :
    art7_322_lid2_eerder .gewoon false true = false ∧
    art7_322_lid2_eerder .gewoon true false = false ∧
    art7_322_lid2_eerder .gewoon true true = true := by
  decide

/-- **Wie een akker van een hectare of een bietenland niet inzendt, houdt gewoon zijn overeenkomst. Onder 7:397 heeft te laat inzenden wel gevolgen**, maar er is daar geen duur van
7:325 die de grondkamer eerder kan laten ingaan. -/
theorem art7_322_losLand :
    vijfRegimes.map (art7_322_lid1_gevolg · .aangaan (Datum.nr ⟨2026, 3, 1⟩) none false (Datum.nr ⟨2026, 6, 1⟩)) =
      [some ⟨false, true, false⟩, none, none, some ⟨false, true, false⟩, some ⟨false, true, false⟩] ∧
    vijfRegimes.map (art7_322_lid2_eerder · true true) = [true, false, false, false, false] := by
  decide +kernel

/-- Hoe ver partijen aan een wijziging of beëindiging vastzitten (art. 7:323 lid 1). -/
@[artikel "7:323" 1]
inductive Gebondenheid323 where
  /-- "slechts in zoverre gebonden, dat zij niet eenzijdig kunnen terugtreden". -/
  | nietEenzijdigTerug
  /-- Gebonden als aan elke overeenkomst. -/
  | volledig
  deriving DecidableEq, Repr

/-- Art. 7:323 lid 1: aan een wijziging, en aan een beëindiging die niet feitelijk is uitgevoerd, zijn partijen vóór de goedkeuring slechts
in zoverre gebonden dat zij niet eenzijdig kunnen terugtreden. Daarna zijn zij gewoon gebonden. Een uitgevoerde beëindiging heeft geen
goedkeuring meer nodig (7:318 lid 2) en bindt ook. Voor de pachtovereenkomst zelf zegt de tekst niets (`none`). De voorwaarde
"voorzover niet feitelijk uitgevoerd" lezen wij alleen bij de beëindiging (lezing 8 in de kop). Is volgens 7:318 geen goedkeuring nodig of geldt 7:323 niet, dan
zijn partijen meteen gewoon gebonden. -/
@[artikel "7:323" 1]
def art7_323_lid1_gebonden (r : Pachtregime) (h : Pachthandeling) (goedgekeurd feitelijkUitgevoerd : Bool) : Option Gebondenheid323 :=
  if h == .aangaan then none
  else if r.geldt { artikel := 323, lid := some 1 } && art7_318_vereist r h feitelijkUitgevoerd && !goedgekeurd then some .nietEenzijdigTerug
  else some .volledig

/-- **Vóór de goedkeuring kan geen van beide partijen eenzijdig terug, en na de goedkeuring zitten zij volledig vast. Een uitgevoerde
beëindiging bindt ook zonder goedkeuring; een uitgevoerde wijziging niet meer dan een andere.** -/
theorem art7_323_lid1_terugtreden (u : Bool) :
    art7_323_lid1_gebonden .gewoon .wijziging false u = some .nietEenzijdigTerug ∧
    art7_323_lid1_gebonden .gewoon .wijziging true u = some .volledig ∧
    art7_323_lid1_gebonden .gewoon .beeindiging false false = some .nietEenzijdigTerug ∧
    art7_323_lid1_gebonden .gewoon .beeindiging false true = some .volledig ∧
    art7_323_lid1_gebonden .gewoon .beeindiging true u = some .volledig ∧
    art7_323_lid1_gebonden .gewoon .aangaan true u = none := by
  cases u <;> decide

/-- Art. 7:323 lid 2: is de overeenkomst niet binnen twee maanden ter goedkeuring ingezonden, dan kan de grondkamer de
ingang van de wijziging of beëindiging later laten zijn dan overeengekomen, maar niet later dan de inzending (lezing 9). -/
@[artikel "7:323" 2]
def art7_323_lid2_ingang (r : Pachtregime) (h : Pachthandeling) (aangegaan overeengekomen inzending ingang : Dag) : Bool :=
  r.geldt { artikel := 323, lid := some 2 } && h != .aangaan && decide (pachttermijnEinde aangegaan 2 < inzending) && decide (overeengekomen < ingang) && decide (ingang ≤ inzending)

/-- **Alleen bij late inzending kan de grondkamer de ingang later laten zijn, en niet na de inzending zelf.** Vallen de twee maanden op een zaterdag, dan is
maandag 9 november 2026 nog niet te laat. -/
theorem art7_323_lid2_ingangLater :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    let overeengekomen := Datum.nr ⟨2026, 3, 15⟩
    let laat := Datum.nr ⟨2026, 6, 1⟩
    art7_323_lid2_ingang .gewoon .wijziging aangegaan overeengekomen laat (Datum.nr ⟨2026, 4, 1⟩) = true ∧
    art7_323_lid2_ingang .gewoon .wijziging aangegaan overeengekomen laat laat = true ∧
    art7_323_lid2_ingang .gewoon .wijziging aangegaan overeengekomen laat overeengekomen = false ∧
    art7_323_lid2_ingang .gewoon .wijziging aangegaan overeengekomen laat (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    art7_323_lid2_ingang .gewoon .wijziging aangegaan overeengekomen (Datum.nr ⟨2026, 5, 1⟩) (Datum.nr ⟨2026, 4, 1⟩) = false ∧
    art7_323_lid2_ingang .gewoon .aangaan aangegaan overeengekomen laat laat = false ∧
    art7_323_lid2_ingang .gewoon .beeindiging aangegaan overeengekomen laat laat = true ∧
    (let sept := Datum.nr ⟨2026, 9, 7⟩
     art7_323_lid2_ingang .gewoon .wijziging sept sept (Datum.nr ⟨2026, 11, 9⟩) (Datum.nr ⟨2026, 10, 1⟩) = false ∧
     art7_323_lid2_ingang .gewoon .wijziging sept sept (Datum.nr ⟨2026, 11, 10⟩) (Datum.nr ⟨2026, 10, 1⟩) = true) := by
  decide +kernel

/-- **Een wijziging of beëindiging van de pacht van een hectare of een bietenland bindt meteen, zonder goedkeuring, en de grondkamer kan de ingang niet verschuiven.** Onder 7:397 gaat
het zoals bij gewone pacht. -/
theorem art7_323_losLand :
    (∀ h ∈ [Pachthandeling.wijziging, .beeindiging], vijfRegimes.map (art7_323_lid1_gebonden · h false false) =
      [some .nietEenzijdigTerug, some .volledig, some .volledig, some .nietEenzijdigTerug, some .nietEenzijdigTerug]) ∧
    vijfRegimes.map (art7_323_lid2_ingang · .wijziging (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2026, 3, 15⟩) (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 4, 1⟩)) =
      [true, false, false, true, true] := by
  decide +kernel

/-! ## Het ontwerp (art. 7:324) -/

/-- Art. 7:324 lid 1: wie een pachtovereenkomst of een wijziging wil aangaan, kan een ontwerp ter goedkeuring inzenden.
Voor een beëindiging kan dat niet. -/
@[artikel "7:324" 1]
def art7_324_lid1_ontwerp (r : Pachtregime) (h : Pachthandeling) : Bool :=
  r.geldt { artikel := 324, lid := some 1 } && !decide (h = .beeindiging)

/-- Art. 7:324 lid 2: de grondkamer beoordeelt het ontwerp met toepassing van art. 7:319 leden 1 t/m 5. De tekst laat haar
kiezen of zij goedkeuring afhankelijk stelt van wijzigingen; hier is dat een vaste uitkomst: de voorwaarden zijn de
weigeringsgronden. Leeg betekent: zonder voorwaarden goedkeuren (lezing 10 in de kop). `none`: 7:324 geldt niet. -/
@[artikel "7:324" 2]
def art7_324_lid2_voorwaarden (v : Goedkeuringsvraag) (verleend : Bool) : Option (List Onderdeel319) :=
  if v.regime.geldt { artikel := 324, lid := some 2 } then some (weigeringsgronden v verleend) else none

/-- **Een ontwerp kan voor een pachtovereenkomst of een wijziging worden ingezonden, niet voor een beëindiging. Zonder
weigeringsgronden is er geen voorwaarde; strijd met een andere wet dan titel 5 is er geen (lezing 6).** -/
theorem art7_324_lid1_lid2 :
    art7_324_lid1_ontwerp .gewoon .aangaan = true ∧
    art7_324_lid1_ontwerp .gewoon .wijziging = true ∧
    art7_324_lid1_ontwerp .gewoon .beeindiging = false ∧
    art7_324_lid2_voorwaarden { regime := .gewoon, hoogsteToegelaten := some 100, waarde := 120 } false = some [.a] ∧
    art7_324_lid2_voorwaarden { regime := .gewoon, hoogsteToegelaten := some 100, waarde := 100, strijdigMetDeWet := true } false = some [] := by
  decide

/-- Art. 7:324 lid 3: wordt binnen twee maanden nadat de grondkamer of de Centrale Grondkamer een ontwerp heeft
goedgekeurd, een overeenkomst ingezonden die gelijk is aan het goedgekeurde ontwerp, dan is de grondkamer tot
goedkeuring gehouden. Ook een inzending op de dag van de goedkeuring zelf telt (lezing 11). -/
@[artikel "7:324" 3]
def art7_324_lid3_gehouden (r : Pachtregime) (ontwerpGoedgekeurd ingezonden : Dag) (gelijkAanOntwerp : Bool) : Bool :=
  r.geldt { artikel := 324, lid := some 3 } && gelijkAanOntwerp && binnenPachtmaanden ontwerpGoedgekeurd 2 ingezonden

/-- **De grondkamer is tot goedkeuring gehouden als de gelijke overeenkomst binnen twee maanden komt, niet later en niet
met andere inhoud.** Vallen de twee maanden op een zaterdag, dan telt maandag 9 november 2026 nog mee. -/
theorem art7_324_lid3_tweeMaanden :
    let g := Datum.nr ⟨2026, 3, 1⟩
    art7_324_lid3_gehouden .gewoon g (Datum.nr ⟨2026, 5, 1⟩) true = true ∧
    art7_324_lid3_gehouden .gewoon g (Datum.nr ⟨2026, 5, 2⟩) true = false ∧
    art7_324_lid3_gehouden .gewoon g (Datum.nr ⟨2026, 4, 1⟩) false = false ∧
    art7_324_lid3_gehouden .gewoon g g true = true ∧
    art7_324_lid3_gehouden .gewoon g (Datum.nr ⟨2026, 2, 28⟩) true = false ∧
    art7_324_lid3_gehouden .gewoon (Datum.nr ⟨2026, 9, 7⟩) (Datum.nr ⟨2026, 11, 9⟩) true = true ∧
    art7_324_lid3_gehouden .gewoon (Datum.nr ⟨2026, 9, 7⟩) (Datum.nr ⟨2026, 11, 10⟩) true = false := by
  decide +kernel

/-- Art. 7:324 lid 4: over een verzoek tot goedkeuring van een ontwerp-pachtovereenkomst kan niet meer worden beslist, nadat
de in het ontwerp als pachter genoemde persoon als zodanig op het goed is toegelaten. De tekst noemt alleen die
ontwerp-pachtovereenkomst: voor een wijziging is niets geregeld (`none`), en een beëindiging kan geen ontwerp zijn (lid 1). Ook `none` als 7:324 niet geldt. -/
@[artikel "7:324" 4]
def art7_324_lid4_beslisbaar (r : Pachtregime) (h : Pachthandeling) (alsPachterToegelaten : Bool) : Option Bool :=
  match h with
  | .aangaan => if r.geldt { artikel := 324, lid := some 4 } then some (!alsPachterToegelaten) else none
  | .wijziging | .beeindiging => none

/-- **Na de toelating als pachter kan de grondkamer over de ontwerp-pachtovereenkomst niet meer beslissen. Voor een wijziging
is niets geregeld.** -/
theorem art7_324_lid4_toelating :
    art7_324_lid4_beslisbaar .gewoon .aangaan true = some false ∧
    art7_324_lid4_beslisbaar .gewoon .aangaan false = some true ∧
    art7_324_lid4_beslisbaar .gewoon .wijziging true = none := by
  decide

/-- **Voor een akker van een hectare of een bietenland is er geen ontwerp om goed te keuren. Onder 7:397 kan dat wel**, en ook dan telt de verkaveling niet mee. -/
theorem art7_324_losLand :
    vijfRegimes.map (art7_324_lid1_ontwerp · .aangaan) = [true, false, false, true, true] ∧
    vijfRegimes.map (fun r => art7_324_lid2_voorwaarden { regime := r, hoogsteToegelaten := none, ondoelmatigeVerkaveling := true, strijdigMetTitel5 := true } false) =
      [some [.c, .f], none, none, some [.f], some [.f]] ∧
    vijfRegimes.map (art7_324_lid3_gehouden · (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2026, 4, 1⟩) true) = [true, false, false, true, true] ∧
    vijfRegimes.map (art7_324_lid4_beslisbaar · .aangaan false) = [some true, none, none, some true, some true] := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
