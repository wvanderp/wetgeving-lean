import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtAlgemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 7, titel 5: goedkeuring door de grondkamer (art. 7:318–7:324)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026), art. 7:318
t/m 7:324. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Dit bestand bevat: de goedkeuringsplicht (7:318), de weigeringsgronden van de grondkamer met de uitzonderingen van de
leden 2 t/m 5 en 7 (7:319), wat de grondkamer doet bij onthouding (7:320), de inzendingsplicht, de gevolgen en de
bindende werking (7:321 t/m 7:323), en het ontwerp (7:324). Pachtovereenkomst, handelingen en vorm (7:311–7:317) staan
in `HuurEnPacht.lean` en `PachtAlgemeen.lean` en worden hier gebruikt. Ook gebruikt: art. 7:314 (pleegkind,
`PachtAlgemeen.lean`) en art. 1:3 (verwantschap, `Boek1/Verwantschap.lean`).

**De grondkamer staat niet in Lean.** Het besluit van de grondkamer en van de Centrale Grondkamer is daarom invoer:
`Goedkeuringsvraag` beschrijft de feiten die de grondkamer toetst, en `verleend` (7:319 lid 2) en `wijzigen`
(7:320 lid 1) zijn haar keuzes. De regeling die ontbreekt is de Uitvoeringswet grondkamers (BWBR0021912, de wet ter
uitvoering van titel 5 over de samenstelling en werkwijze van de grondkamers en de Centrale Grondkamer, inwerkingtreding
1 januari 2024). Zij staat niet in Lean en is niet gelezen; alleen de kop van de XML in de bron-map is gezien. Zij heeft
geen map in Lean, dus er is hier geen `vereist` naar gelegd.

**Andere regelingen en artikelen die ontbreken.**
- 7:327 en 7:393 staan in `boek7.xml` en zijn gelezen. De AMvB's die zij noemen (7:327 lid 1 en 7:393 lid 3), en het
  grondkamerbesluit van 7:327 lid 3, zijn niet gelezen en niet opgehaald. Het getal `hoogsteToegelaten` is invoer. Bij
  `art7_319_lid1_a` staan `vereist`-regels naar 7:327 lid 1 en lid 3 en naar 7:393 lid 3.
- 7:393 staat in afdeling 12 (bijzondere pachtovereenkomsten), paragraaf 2 (verpachting binnen reservaten). Lid 1: de
  vergoeding onder 7:389 lid 2 onder c is geen pachtprijs. Lid 2: zij kan niet hoger zijn dan de pachtprijs van een door
  de grondkamer goedgekeurde overeenkomst. Lid 3: de AMvB over de hoogst toelaatbare vergoeding. Onderdeel a van 7:319 lid 1
  noemt "393" zonder lid; de grens komt uit lid 3.
- 7:325 (de duur, volgende afdeling): `vereist` bij `art7_322_lid1_gevolg` (lid 1) en `art7_322_lid2_eerder` (lid 2).
- 7:389 lid 2 noemt 7:319 lid 1 onder b (bepaalde natuurverplichtingen gelden niet als buitensporig). Dat hoort bij 7:389;
  hier is onderdeel b de invoer zonder die uitzondering.
- Gecontroleerd op de tekst: 7:296 e.v. komt in 7:319 niet voor.

**Niet geregeld voor de wijziging of de beëindiging.** Het gevolg van 7:322 lid 1 geldt alleen voor de pachtovereenkomst
(lezing 13); voor de wijziging en de beëindiging is het `none`. De bevoegdheid van 7:324 lid 4 geldt alleen voor de
ontwerp-pachtovereenkomst; voor de wijziging en de beëindiging is niets geregeld (`none`).

**Lezingen.** Elke keuze die de tekst open laat, staat hier met de andere lezing erbij. Nummers 1, 8, 10, 12 en 13 zijn
twijfelgevallen.
1. *7:319 lid 1 onder e, 1° t/m 3° (twijfel):* de tekst zegt "onder meer" en "bevoegd ... aan te merken". Wij nemen elk van
   de gevallen 1° t/m 3° als schadelijk, dus als weigeringsgrond; lid 3 en lid 5 halen alleen die gevallen eraf, niet het
   algemene oordeel. Andere lezing: de opsomming is alleen een bevoegdheid om het open oordeel te vormen. Dan zijn 1° t/m 3°
   alleen invoer voor `schaadtAlgemeneBelangen`, en vervallen de uitzonderingen daarop.
2. *7:319 lid 2:* de grondkamer "kan" goedkeuren; dat is een bevoegdheid, geen plicht. Wij houden de weigering staan tot de
   grondkamer die bevoegdheid gebruikt (`verleend`), en alleen waar de voorwaarden gelden. De voorwaarde is "bijzondere
   omstandigheden", en daarnaast dat weigering onredelijk zou zijn of zou indruisen tegen het landbouwbelang; die "of" lezen
   wij als een keuze tussen die twee.
3. *7:319 lid 3:* de tekst noemt "onder c en onder e met betrekking tot 1°, 2° en 3°". Wij lezen dat als: c helemaal, en e
   alleen voor 1° t/m 3°. Onderdeel d noemt lid 3 niet, dus blijft d staan. Andere lezing: ook d. (c heeft geen 1° t/m 3°;
   dat is een drafting-kwestie, geen tikfout.)
4. *7:319 lid 3, verwantschap (beperking):* verwantschap is `Verwantschap.rechteLijn`, zonder zijlijn; bloedverwantschap in de
   rechte lijn telt. Aanverwantschap (art. 1:3 lid 2: aanverwantschap in dezelfde graad als de bloedverwantschap van de
   andere echtgenoot of partner) is niet gemodelleerd, want `Verwantschap` kent alleen de bloedgraad. Aanverwanten vallen dus
   buiten de stelling `art7_319_lid3_naastenZonderAanverwant`. Uitbreiden is open.
5. *7:319 lid 1 onder a:* "hoger dan" is strikt. De verdere inhoud is invoer; de tekst zegt niet hoe die in een bedrag
   wordt omgerekend.
6. *7:319 lid 6:* "de wet" is breder dan titel 5; daarom is `strijdigMetDeWet` apart van onderdeel f.
7. *7:321 lid 3 en 7:322 lid 1:* "niet voldaan aan 321 lid 1" lezen wij als: geen van de partijen heeft tijdig ingezonden; de
   eerste inzending telt. Andere lezing: per partij.
8. *7:323 lid 1 (twijfel):* de tekst zegt "aan een overeenkomst tot wijziging of – voorzover die niet reeds feitelijk is
   uitgevoerd – aan een overeenkomst tot beëindiging". Wij lezen de voorwaarde alleen bij de beëindiging. Andere lezing: zij
   geldt ook voor de wijziging; dan valt een wijziging die feitelijk is uitgevoerd vrij.
9. *7:323 lid 2:* "later dan overeengekomen" is strikt; "uiterlijk op het tijdstip van inzending" is inbegrepen.
10. *7:324 lid 2 (twijfel):* de grondkamer "kan haar goedkeuring afhankelijk stellen van wijzigingen"; dat is discretionair.
   Lean maakt er een vaste uitkomst van: de voorwaarden zijn de weigeringsgronden van 7:319 (`art7_324_lid2_voorwaarden`).
   Andere lezing: de grondkamer kiest zelf welke wijzigingen zij vraagt; de Lean-uitkomst is dan een bovengrens. Lid 2 noemt
   7:319 leden 1 t/m 5, niet lid 7; of dat bedoeld is, is niet nagegaan.
11. *7:324 lid 3:* "nadat" is strikt; "binnen twee maanden" is inbegrepen.
12. *7:319 lid 6 (keuze, twijfel):* lid 6 zegt dat op de goedkeuring geen beroep kan worden gedaan voor de geldigheid van een
   bepaling die in strijd met de wet is. Wij kiezen: strijd met de wet is een weigeringsgrond voor alle drie de handelingen
   (`Onderdeel319.wet`, in `art7_319_lid1_keurtGoed`). Dan toetsen de pachtovereenkomst, de wijziging en de beëindiging
   hetzelfde; lid 7 past dat toe op de wijziging en de beëindiging. Andere lezing: lid 6 zegt alleen dat zo'n bepaling
   ongeldig blijft en de goedkeuring daar niets aan verandert; dan hoort `wet` niet bij de weigeringsgronden, en vervalt de
   wetstoets uit lid 7. De tekst geeft het gevolg voor de goedkeuring zelf niet expliciet, dus deze keuze is de onzekerste.
13. *7:322 lid 1 voor de wijziging (keuze):* lid 1 spreekt van "de pachtovereenkomst" die voor onbepaalde tijd geldt en niet
   opzegbaar is. Wij passen het gevolg alleen op de pachtovereenkomst toe (`aangaan`); voor de wijziging en de beëindiging
   is het `none`. Andere lezing: het gevolg geldt ook voor de wijziging, zodat de gewijzigde overeenkomst voor onbepaalde
   tijd geldt zonder betalingsvordering. Dat staat niet in de tekst, want de wijziging is niet de pachtovereenkomst.

**Beperkingen van de stellingen.**
- *7:319 lid 4:* `art7_319_lid4_persoonTelt` is `rfl`. Hij bewijst alleen dat de functie voor onderdeel e het veld
  `persoonPachterGoed` niet leest. Onderdeel e (1° en 3°) gaat over de ondernemer en het gebruik van het land; de invoervelden
  kunnen lid 4 niet afdwingen. Of het oordeel over e de pachter indirect meeneemt, ligt bij de aanroeper.
- *Aanverwantschap:* zie lezing 4.

**Invoer (open normen en feiten).** De open normen buitensporig (b), ondoelmatig (c), minder doelmatig (d), schade aan de
algemene belangen en de 1°–3°-feiten (e), strijdigheid met titel 5 (f) en met de wet (lid 6), bijzondere omstandigheden,
onredelijkheid, landbouwbelang, verantwoorde bedrijfsvoering, omgevingsplan, en de verdere inhoud van een overeenkomst.
Daarnaast de keuzes van de grondkamer: `verleend` en `wijzigen`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De feiten die de grondkamer toetst (art. 7:319) -/

/-- De feiten over een pachtovereenkomst, een wijziging of een beëindiging die de grondkamer toetst (art. 7:319
lid 1 onder a t/m f en de leden 2 t/m 5). Open normen zijn `Bool`-velden: het oordeel is invoer. Bedragen zijn hele
euro's. -/
structure Goedkeuringsvraag where
  /-- Art. 7:319 lid 1 onder a: de overeengekomen pachtprijs dan wel de vergoeding, daarbij in aanmerking genomen de
  verdere inhoud van de overeenkomst. -/
  waarde : Nat := 0
  /-- Art. 7:319 lid 1 onder a: wat ingevolge art. 7:327 lid 1 en 3 (pachtprijs) onderscheidenlijk art. 7:393 (vergoeding)
  is toegelaten. Invoer; zie de kop. -/
  hoogsteToegelaten : Nat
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
  /-- Art. 7:319 lid 1 onder f: de overeenkomst bevat bepalingen die in strijd zijn met deze titel. -/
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
  /-- Art. 7:319 lid 3: de bloedverwantschap tussen de partijen (art. 1:3 lid 1); `none` is geen band. Aanverwantschap (lid 2) is hier niet gemodelleerd. -/
  verwantschap : Option Verwantschap := none
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, eerste kenmerk (art. 7:314: duurzaam). -/
  pleegDuurzaam : Bool := false
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, tweede kenmerk (art. 7:314: onderhouden). -/
  pleegOnderhouden : Bool := false
  /-- Art. 7:319 lid 3: de pachter is een pleegkind, derde kenmerk (art. 7:314: opgevoed). -/
  pleegOpgevoed : Bool := false
  /-- Art. 7:319 lid 3: de overeenkomst is met een medepachter. -/
  medepachter : Bool := false
  /-- Art. 7:319 lid 4: de persoon van de pachter. Telt niet mee bij onderdeel e; zie `art7_319_lid4_persoonTelt`. -/
  persoonPachterGoed : Bool := false
  /-- Art. 7:319 lid 5: een goedgekeurd omgevingsplan heeft voor het land een niet tot de landbouw betrekkelijke functie
  gekregen, blijkend uit een verklaring van burgemeester en wethouders. -/
  omgevingsplanNietLandbouw : Bool := false
  /-- Art. 7:319 lid 6: de overeenkomst bevat bepalingen die in strijd zijn met de wet (breder dan titel 5). -/
  strijdigMetDeWet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:319 lid 3: de overeenkomst is met een naaste, te weten een echtgenoot, een geregistreerde partner, een
bloedverwant in de rechte lijn (art. 1:3), een pleegkind (art. 7:314) of een medepachter. Dan blijven onderdeel c en de
1°–3° van onderdeel e buiten toepassing. Aanverwanten (art. 1:3 lid 2) tellen hier niet mee: `Verwantschap` kent alleen de
bloedgraad (zie de kop). -/
@[artikel "7:319" 3]
def art7_319_lid3_naaste (v : Goedkeuringsvraag) : Bool :=
  v.echtOfGeregistreerdPartner || v.verwantschap.any Verwantschap.rechteLijn ||
    art7_314_pleegkind v.pleegDuurzaam v.pleegOnderhouden v.pleegOpgevoed || v.medepachter

/-- Art. 7:319 lid 5: een goedgekeurd omgevingsplan geeft het land een niet tot de landbouw betrekkelijke functie. Dan
blijven onderdeel c, onderdeel d en de 1°–3° van onderdeel e buiten toepassing. -/
@[artikel "7:319" 5]
def art7_319_lid5_omgevingsplan (v : Goedkeuringsvraag) : Bool := v.omgevingsplanNietLandbouw

/-! ## De weigeringsgronden (art. 7:319 lid 1) -/

/-- Art. 7:319 lid 1 onder a: de pachtprijs of vergoeding, met de verdere inhoud, is hoger dan wat is toegelaten.
Geen uitzondering in de leden 2 t/m 5. -/
@[artikel "7:319" 1]
def art7_319_lid1_a (v : Goedkeuringsvraag) : Bool := decide (v.hoogsteToegelaten < v.waarde)

vereist BurgerlijkWetboek art "7:327" lid 1 voor art7_319_lid1_a omdat "de hoogst toelaatbare pachtprijs bij AMvB; lid 3 (nadere regels van de grondkamers) hoort erbij"
vereist BurgerlijkWetboek art "7:327" lid 3 voor art7_319_lid1_a omdat "nadere regels van de grondkamers per gebied, bij besluit en na een jaar vervallend; het besluit is geen regeling in Lean"
vereist BurgerlijkWetboek art "7:393" lid 3 voor art7_319_lid1_a omdat "de hoogst toelaatbare vergoeding bij AMvB; lid 2 begrenst de vergoeding op de pachtprijs van de goedgekeurde overeenkomst"

/-- Art. 7:319 lid 1 onder b: de overige verplichtingen voor de pachter zijn buitensporig. Open norm. Geen uitzondering
in de leden 2 t/m 5; lid 2 helpt hier niet. -/
@[artikel "7:319" 1]
def art7_319_lid1_b (v : Goedkeuringsvraag) : Bool := v.buitensporigeVerplichtingen

/-- Art. 7:319 lid 1 onder c: de overeenkomst leidt tot een ondoelmatige verkaveling of ligging. Lid 3 (naaste) en lid 5
(omgevingsplan) maken c buiten toepassing; lid 2 kan toch goedkeuren. -/
@[artikel "7:319" 1]
def art7_319_lid1_c (v : Goedkeuringsvraag) : Bool :=
  v.ondoelmatigeVerkaveling && !art7_319_lid3_naaste v && !art7_319_lid5_omgevingsplan v

/-- Art. 7:319 lid 1 onder d: het land is in een ruil- of herverkaveling geweest of ligt in de IJsselmeerpolders, en de
overeenkomst leidt tot een minder doelmatige verkaveling of ligging (1°) of tot een geringere bedrijfsgrootte (2°).
Lid 3 noemt d niet, dus familie maakt d niet buiten toepassing. Lid 5 wel. -/
@[artikel "7:319" 1]
def art7_319_lid1_d (v : Goedkeuringsvraag) : Bool :=
  v.ruilOfPolder && (v.minderDoelmatig || decide (v.bedrijfsgrootteNa < v.bedrijfsgrootteBestaand)) &&
    !art7_319_lid5_omgevingsplan v

/-- Art. 7:319 lid 1 onder e: een van de 1°–3°-gevallen, zonder dat de tekst ze uitput ("onder meer"; zie de kop). -/
@[artikel "7:319" 1]
def art7_319_lid1_e_opsomming (v : Goedkeuringsvraag) : Bool :=
  v.arbeidskrachtOnbenut || v.neveninkomsten || (v.vergrotingZonderOverwegendBelang && v.kleineBedrijvenNabij)

/-- Art. 7:319 lid 1 onder e: de overeenkomst schaadt de algemene belangen van de landbouw, of een van de 1°–3°-gevallen
doet zich voor. De 1°–3°-gevallen vallen weg bij een naaste (lid 3) of bij een omgevingsplan (lid 5). De persoon van
de pachter telt niet mee (lid 4). -/
@[artikel "7:319" 1]
def art7_319_lid1_e (v : Goedkeuringsvraag) : Bool :=
  v.schaadtAlgemeneBelangen ||
    (art7_319_lid1_e_opsomming v && !art7_319_lid3_naaste v && !art7_319_lid5_omgevingsplan v)

/-- Art. 7:319 lid 1 onder f: de overeenkomst bevat bepalingen die in strijd zijn met titel 5. Geen uitzondering in de
leden 2 t/m 5; lid 2 helpt hier niet. -/
@[artikel "7:319" 1]
def art7_319_lid1_f (v : Goedkeuringsvraag) : Bool := v.strijdigMetTitel5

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
  /-- Lid 6: strijd met de wet. Geen beroep op de goedkeuring voor de geldigheid; de toets geldt voor alle drie de
  handelingen (lid 7 voor de wijziging en de beëindiging). -/
  | wet
  deriving DecidableEq, Repr

/-- Doet dit onderdeel van art. 7:319 lid 1 zich voor? -/
def Onderdeel319.geldt : Onderdeel319 → Goedkeuringsvraag → Bool
  | .a, v => art7_319_lid1_a v
  | .b, v => art7_319_lid1_b v
  | .c, v => art7_319_lid1_c v
  | .d, v => art7_319_lid1_d v
  | .e, v => art7_319_lid1_e v
  | .f, v => art7_319_lid1_f v
  | .wet, v => v.strijdigMetDeWet

/-- Kan de grondkamer dit onderdeel met lid 2 toch goedkeuren? Alleen c, d en e; bij d ook met de tweede zin van lid 2.
Onderdelen a, b en f kent lid 2 niet. -/
def Onderdeel319.lid2Mogelijk : Onderdeel319 → Goedkeuringsvraag → Bool
  | .a, _ => false
  | .b, _ => false
  | .c, v => art7_319_lid2_bijzonder v
  | .d, v => art7_319_lid2_bijzonder v || art7_319_lid2_verpachter v
  | .e, v => art7_319_lid2_bijzonder v
  | .f, _ => false
  | .wet, _ => false

/-- De onderdelen van art. 7:319 lid 1 die de goedkeuring verhinderen. `verleend`: de grondkamer heeft van de
bevoegdheid van lid 2 gebruikgemaakt. Die helpt alleen waar lid 2 het toestaat. -/
def weigeringsgronden (v : Goedkeuringsvraag) (verleend : Bool) : List Onderdeel319 :=
  ([.a, .b, .c, .d, .e, .f, .wet] : List Onderdeel319).filter fun o => o.geldt v && !(verleend && o.lid2Mogelijk v)

/-- Art. 7:319 lid 1: de grondkamer keurt de overeenkomst goed, tenzij een van de onderdelen zich voordoet en lid 2 dat
niet opheft. Die onderdelen zijn a t/m f van lid 1 en de wetstoets van lid 6 (`Onderdeel319.wet`). Deze toets geldt voor
de pachtovereenkomst, de wijziging en de beëindiging; voor de wijziging en de beëindiging is zij ook in lid 7 genoemd. -/
@[artikel "7:319" 1]
def art7_319_lid1_keurtGoed (v : Goedkeuringsvraag) (verleend : Bool) : Bool :=
  (weigeringsgronden v verleend).isEmpty

/-- Art. 7:319 lid 4: bij de toetsing aan lid 1 onder e mag de grondkamer niet letten op de persoon van de pachter. Deze
stelling bewijst alleen dat de functie voor e het veld `persoonPachterGoed` niet leest. Zij kan niet bewijzen dat de
invoer over e (de ondernemer, de bedrijfsvoering) niet indirect de pachter meeneemt; dat ligt bij de aanroeper (zie de
kop). -/
theorem art7_319_lid4_persoonTelt (v : Goedkeuringsvraag) (p : Bool) :
    art7_319_lid1_e { v with persoonPachterGoed := p } = art7_319_lid1_e v := rfl

/-- Art. 7:319 lid 6: voor de geldigheid van bepalingen die in strijd met de wet zijn, kan op de goedkeuring door de
grondkamer geen beroep worden gedaan. -/
@[artikel "7:319" 6]
def art7_319_lid6_beroepOpGoedkeuring (v : Goedkeuringsvraag) : Bool := !v.strijdigMetDeWet

/-- Art. 7:319 lid 7: wat in de leden 1 t/m 6 is bepaald, geldt overeenkomstig voor de overeenkomst tot wijziging en die
tot beëindiging. Voor de pachtovereenkomst zelf gelden de leden 1 t/m 6 rechtstreeks. -/
@[artikel "7:319" 7]
def art7_319_lid7_overeenkomstig (h : Pachthandeling) : Bool := h == .wijziging || h == .beeindiging

/-- Art. 7:319 lid 7: de toetsing van lid 1, en de wetstoets van lid 6 (strijdig met de wet, geen beroep op de goedkeuring),
gelden overeenkomstig voor de wijziging en de beëindiging. Voor de pachtovereenkomst zelf geeft deze functie `none`; daar
gelden de leden 1 t/m 6 rechtstreeks, en dezelfde toets zit in `art7_319_lid1_keurtGoed`. -/
@[artikel "7:319" 7]
def art7_319_lid7_keurtGoed (h : Pachthandeling) (v : Goedkeuringsvraag) (verleend : Bool) : Option Bool :=
  if art7_319_lid7_overeenkomstig h then some (art7_319_lid1_keurtGoed v verleend) else none

/-- **Een ondoelmatige verkaveling wordt alleen goedgekeurd als de grondkamer lid 2 toepast, met bijzondere
omstandigheden en een onredelijke of landbouwschadelijke weigering. Een naaste (lid 3) of een omgevingsplan (lid 5)
maakt c buiten toepassing.** -/
theorem art7_319_lid1_c_uitzonderingen :
    let c : Goedkeuringsvraag := { hoogsteToegelaten := 0, ondoelmatigeVerkaveling := true }
    art7_319_lid1_keurtGoed c false = false ∧
    art7_319_lid1_keurtGoed c true = false ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true, weigeringOnredelijk := true } true = true ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true, weigeringOnredelijk := true } false = false ∧
    art7_319_lid1_keurtGoed { c with bijzondereOmstandigheden := true } true = false ∧
    art7_319_lid1_keurtGoed { c with medepachter := true } false = true ∧
    art7_319_lid1_keurtGoed { c with omgevingsplanNietLandbouw := true } false = true := by
  decide

/-- **Een pachtprijs boven de toegelaten grens weigert, ook als de grondkamer lid 2 zou toepassen. Precies op de grens
gaat het goed.** -/
theorem art7_319_lid1_a_grens :
    let v : Goedkeuringsvraag := { waarde := 101, hoogsteToegelaten := 100, bijzondereOmstandigheden := true, weigeringOnredelijk := true }
    art7_319_lid1_keurtGoed v false = false ∧
    art7_319_lid1_keurtGoed v true = false ∧
    art7_319_lid1_keurtGoed { v with waarde := 100 } false = true := by
  decide

/-- **Buitensporige verplichtingen en strijd met titel 5 blijven weigeringsgronden, ook met de voorwaarden van lid 2 en
een verlening. Lid 2 kent alleen c, d en e.** -/
theorem art7_319_lid1_b_f_geenLid2 :
    let b : Goedkeuringsvraag := { hoogsteToegelaten := 0, buitensporigeVerplichtingen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true, verpachterVerantwoordeBedrijfsvoering := true }
    let f : Goedkeuringsvraag := { hoogsteToegelaten := 0, strijdigMetTitel5 := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true, verpachterVerantwoordeBedrijfsvoering := true }
    art7_319_lid1_keurtGoed b true = false ∧
    art7_319_lid1_keurtGoed f true = false ∧
    art7_319_lid1_keurtGoed { b with buitensporigeVerplichtingen := false } true = true := by
  decide

/-- **Bij een ruil- of polderkavel en een minder doelmatige verkaveling of kleinere bedrijfsgrootte weigert de grondkamer.
Familie maakt d niet buiten toepassing, omdat lid 3 d niet noemt; een omgevingsplan wel (lid 5). Alleen de
verpachter-omstandigheden van lid 2 (tweede zin) helpen bij d zonder bijzondere omstandigheden.** -/
theorem art7_319_lid1_d_grootte :
    let d : Goedkeuringsvraag := { hoogsteToegelaten := 0, ruilOfPolder := true, bedrijfsgrootteBestaand := 10, bedrijfsgrootteNa := 9 }
    art7_319_lid1_keurtGoed d false = false ∧
    art7_319_lid1_keurtGoed { d with bedrijfsgrootteNa := 10 } false = true ∧
    art7_319_lid1_keurtGoed { d with ruilOfPolder := false } false = true ∧
    art7_319_lid1_keurtGoed { d with medepachter := true } false = false ∧
    art7_319_lid1_keurtGoed { d with omgevingsplanNietLandbouw := true } false = true ∧
    art7_319_lid1_keurtGoed { hoogsteToegelaten := 0, ruilOfPolder := true, minderDoelmatig := true } false = false ∧
    art7_319_lid1_keurtGoed { d with verpachterVerantwoordeBedrijfsvoering := true } true = true ∧
    art7_319_lid1_keurtGoed { d with verpachterVerantwoordeBedrijfsvoering := true } false = false := by
  decide

/-- **Schade aan de algemene belangen weigert altijd, ook bij familie. De gevallen 1° t/m 3° weigeren niet bij familie
of een omgevingsplan. Een uitzondering van lid 2 helpt bij e, maar alleen met bijzondere omstandigheden.** -/
theorem art7_319_lid1_e_gevallen :
    let e : Goedkeuringsvraag := { hoogsteToegelaten := 0, neveninkomsten := true }
    art7_319_lid1_keurtGoed e false = false ∧
    art7_319_lid1_keurtGoed { e with medepachter := true } false = true ∧
    art7_319_lid1_keurtGoed { e with medepachter := true, schaadtAlgemeneBelangen := true } false = false ∧
    art7_319_lid1_keurtGoed { e with omgevingsplanNietLandbouw := true } false = true ∧
    art7_319_lid1_keurtGoed { hoogsteToegelaten := 0, vergrotingZonderOverwegendBelang := true } false = true ∧
    art7_319_lid1_keurtGoed { hoogsteToegelaten := 0, vergrotingZonderOverwegendBelang := true, kleineBedrijvenNabij := true } false = false ∧
    art7_319_lid1_keurtGoed { e with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } true = true ∧
    art7_319_lid1_keurtGoed { e with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } false = false := by
  decide

/-- **Een strijdige bepaling kan niet worden gered met een beroep op de goedkeuring (lid 6). Lid 7 past dat toe op de
wijziging en de beëindiging: die keurt de grondkamer niet goed als alleen de wetstoets faalt, en wel goed als die slaagt.** -/
theorem art7_319_lid6_lid7 :
    let w : Goedkeuringsvraag := { hoogsteToegelaten := 0, strijdigMetDeWet := true }
    let v : Goedkeuringsvraag := { hoogsteToegelaten := 0 }
    art7_319_lid6_beroepOpGoedkeuring w = false ∧
    art7_319_lid6_beroepOpGoedkeuring { w with strijdigMetDeWet := false } = true ∧
    art7_319_lid7_keurtGoed .wijziging w false = some false ∧
    art7_319_lid7_keurtGoed .beeindiging w false = some false ∧
    art7_319_lid7_keurtGoed .aangaan w false = none ∧
    art7_319_lid7_keurtGoed .wijziging v false = some true ∧
    art7_319_lid7_keurtGoed .beeindiging { w with strijdigMetDeWet := false } false = some true ∧
    art7_319_lid7_keurtGoed .wijziging { hoogsteToegelaten := 0, strijdigMetTitel5 := true } false = some false := by
  decide

/-- **Een echtgenoot of partner, een bloedverwant in de rechte lijn, een pleegkind of een medepachter maakt c buiten
toepassing. Een bloedverwant in de zijlijn telt niet mee. Aanverwanten zijn hier niet getest: `Verwantschap` kent alleen
de bloedgraad.** -/
theorem art7_319_lid3_naastenZonderAanverwant :
    let c : Goedkeuringsvraag := { hoogsteToegelaten := 0, ondoelmatigeVerkaveling := true }
    art7_319_lid1_keurtGoed { c with echtOfGeregistreerdPartner := true } false = true ∧
    art7_319_lid1_keurtGoed { c with verwantschap := some { omhoog := 0, omlaag := 2 } } false = true ∧
    art7_319_lid1_keurtGoed { c with verwantschap := some { omhoog := 1, omlaag := 1 } } false = false ∧
    art7_319_lid1_keurtGoed { c with pleegDuurzaam := true, pleegOnderhouden := true, pleegOpgevoed := true } false = true ∧
    art7_319_lid1_keurtGoed { c with pleegDuurzaam := true, pleegOnderhouden := true } false = false ∧
    art7_319_lid1_keurtGoed { c with medepachter := true } false = true := by
  decide

/-- **Strijd met de wet houdt alle drie de handelingen tegen: de pachtovereenkomst (lid 1 en 6), de wijziging en de
beëindiging (lid 7). Verlening van lid 2 helpt daar niet bij. Zonder die strijd keurt de grondkamer alle drie goed.** -/
theorem art7_319_lid6_drieHandelingen :
    let w : Goedkeuringsvraag := { hoogsteToegelaten := 0, strijdigMetDeWet := true }
    let v : Goedkeuringsvraag := { hoogsteToegelaten := 0 }
    art7_319_lid1_keurtGoed w false = false ∧
    art7_319_lid1_keurtGoed w true = false ∧
    art7_319_lid7_keurtGoed .wijziging w false = some false ∧
    art7_319_lid7_keurtGoed .beeindiging w false = some false ∧
    art7_319_lid1_keurtGoed v false = true ∧
    art7_319_lid7_keurtGoed .wijziging v false = some true ∧
    art7_319_lid7_keurtGoed .beeindiging v false = some true := by
  decide

/-! ## Goedkeuring en wat de grondkamer doet (art. 7:318 en 7:320) -/

/-- Art. 7:318 lid 1: de pachtovereenkomst, de overeenkomst tot wijziging en die tot beëindiging behoeven goedkeuring
van de grondkamer. -/
@[artikel "7:318" 1]
def art7_318_lid1_goedkeuringNodig (h : Pachthandeling) : Bool :=
  match h with
  | .aangaan | .wijziging | .beeindiging => true

/-- Art. 7:318 lid 2: bij een overeenkomst tot beëindiging vervalt het vereiste van goedkeuring door de feitelijke
uitvoering van de overeenkomst. -/
@[artikel "7:318" 2]
def art7_318_lid2_vervalt (h : Pachthandeling) (feitelijkUitgevoerd : Bool) : Bool :=
  decide (h = .beeindiging) && feitelijkUitgevoerd

/-- **Een uitgevoerde beëindiging heeft geen goedkeuring meer nodig. Een uitgevoerde wijziging wel, en een niet
uitgevoerde beëindiging ook.** -/
theorem art7_318_feitelijk :
    (art7_318_lid1_goedkeuringNodig .beeindiging && !art7_318_lid2_vervalt .beeindiging true) = false ∧
    (art7_318_lid1_goedkeuringNodig .wijziging && !art7_318_lid2_vervalt .wijziging true) = true ∧
    (art7_318_lid1_goedkeuringNodig .beeindiging && !art7_318_lid2_vervalt .beeindiging false) = true := by
  decide

/-- De uitkomst van de grondkamer bij een overeenkomst die zij niet (zonder meer) goedkeurt. -/
inductive Goedkeuringsuitkomst where
  /-- De overeenkomst is goedgekeurd. -/
  | goedgekeurd
  /-- De overeenkomst is gewijzigd op de punten die de goedkeuring verhinderden (art. 7:320 lid 1). -/
  | gewijzigd (punten : List Onderdeel319)
  /-- De overeenkomst is vernietigd (art. 7:320 lid 1). -/
  | vernietigd (punten : List Onderdeel319)
  deriving DecidableEq, Repr

/-- Art. 7:320 lid 1: onthoudt de grondkamer haar goedkeuring, dan wijzigt zij de overeenkomst op het punt of de punten
die de goedkeuring verhinderen, of vernietigt zij haar. `wijzigen` is haar keuze (invoer). Zonder punten is er niets te
onthouden. -/
@[artikel "7:320" 1]
def art7_320_lid1_uitkomst (punten : List Onderdeel319) (wijzigen : Bool) : Goedkeuringsuitkomst :=
  match punten with
  | [] => .goedgekeurd
  | _ :: _ => if wijzigen then .gewijzigd punten else .vernietigd punten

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
    art7_320_lid1_uitkomst [] true = .goedgekeurd ∧
    art7_320_lid1_uitkomst [.a] true = .gewijzigd [.a] ∧
    art7_320_lid1_uitkomst [.a, .c] false = .vernietigd [.a, .c] ∧
    (art7_320_lid1_uitkomst [.a] true).geldtAlsGoedgekeurd = true ∧
    (art7_320_lid1_uitkomst [.a] false).geldtAlsGoedgekeurd = false ∧
    (art7_320_lid1_uitkomst [.a] true).gevolgenZoNodig = false ∧
    (art7_320_lid1_uitkomst [.a, .c] true).gevolgenZoNodig = true ∧
    (art7_320_lid1_uitkomst [.a] false).gevolgenZoNodig = true := by
  decide

/-- **Een goedgekeurde overeenkomst regelt geen gevolgen. Een wijziging op d of e wel, net als op c; op b niet.** -/
theorem art7_320_lid2_punten :
    (Goedkeuringsuitkomst.goedgekeurd).geldtAlsGoedgekeurd = true ∧
    (Goedkeuringsuitkomst.goedgekeurd).gevolgenZoNodig = false ∧
    (art7_320_lid1_uitkomst [.a, .d] true).gevolgenZoNodig = true ∧
    (art7_320_lid1_uitkomst [.a, .e] true).gevolgenZoNodig = true ∧
    (art7_320_lid1_uitkomst [.b] true).gevolgenZoNodig = false := by
  decide

/-! ## Inzending, gevolgen en binding (art. 7:321–7:323) -/

/-- Art. 7:321 lid 1 en 2: de inzending van de pachtovereenkomst, de wijziging of de beëindiging moet binnen twee maanden
na het aangaan. -/
@[artikel "7:321" 1, artikel "7:321" 2]
def art7_321_binnenTwee (aangegaan ingezonden : Dag) : Bool :=
  decide (ingezonden ≤ maandenLater aangegaan 2)

/-- Art. 7:321 lid 1: de pachtovereenkomst en de overeenkomst tot wijziging moeten worden ingezonden. -/
@[artikel "7:321" 1]
def art7_321_lid1_verplicht (h : Pachthandeling) : Bool :=
  match h with
  | .aangaan | .wijziging => true
  | .beeindiging => false

/-- Art. 7:321 lid 2: de overeenkomst tot beëindiging moet worden ingezonden. -/
@[artikel "7:321" 2]
def art7_321_lid2_verplicht (h : Pachthandeling) : Bool := decide (h = .beeindiging)

/-- Art. 7:321 lid 3: zodra een van de partijen aan de verplichting heeft voldaan, is die van de andere partij vervallen.
`ikVoldaan`: mijn inzending is gedaan; `anderVoldaan`: die van de ander. -/
@[artikel "7:321" 3]
def art7_321_lid3_verplichtingBlijft (ikVoldaan anderVoldaan : Bool) : Bool := !ikVoldaan && !anderVoldaan

/-- **De termijn is twee maanden, en de inzending door één partij maakt de plicht van de ander af. Zonder inzending
blijft de plicht van beide partijen bestaan.** Op 1 mei is het nog binnen de termijn, op 2 mei niet. -/
theorem art7_321_termijnEnLid3 :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    art7_321_binnenTwee aangegaan (Datum.nr ⟨2026, 5, 1⟩) = true ∧
    art7_321_binnenTwee aangegaan (Datum.nr ⟨2026, 5, 2⟩) = false ∧
    art7_321_lid3_verplichtingBlijft false true = false ∧
    art7_321_lid3_verplichtingBlijft false false = true ∧
    art7_321_lid3_verplichtingBlijft true false = false := by
  decide +kernel

/-- **Aangaan en wijziging moeten worden ingezonden (lid 1), de beëindiging volgens lid 2. Een beëindiging valt niet
onder lid 1, een aangaan niet onder lid 2.** -/
theorem art7_321_lid1_lid2_soorten :
    art7_321_lid1_verplicht .aangaan = true ∧
    art7_321_lid1_verplicht .wijziging = true ∧
    art7_321_lid1_verplicht .beeindiging = false ∧
    art7_321_lid2_verplicht .aangaan = false ∧
    art7_321_lid2_verplicht .beeindiging = true := by
  decide

/-- Art. 7:321 lid 4: op de overeenkomst die de rechter ingevolge art. 7:317 lid 3 schriftelijk heeft vastgelegd, past de
grondkamer de artikelen 319 en 320 ambtshalve toe. Dus de uitkomst is die van 320 lid 1 op de weigeringsgronden van 319.
Elke door de rechter vastgelegde overeenkomst valt eronder; het soort vastlegging maakt geen verschil. -/
@[artikel "7:321" 4]
def art7_321_lid4_ambtshalve (v : Goedkeuringsvraag) (verleend wijzigen : Bool) : Goedkeuringsuitkomst :=
  art7_320_lid1_uitkomst (weigeringsgronden v verleend) wijzigen

/-- **Een overeenkomst die de rechter heeft vastgelegd, en waarop de grondkamer een weigeringsgrond ziet, wordt ambtshalve
gewijzigd op dat punt.** -/
theorem art7_321_lid4_voorbeeld :
    let v : Goedkeuringsvraag := { waarde := 101, hoogsteToegelaten := 100 }
    art7_321_lid4_ambtshalve v false true = .gewijzigd [.a] := by
  decide

/-- **Een weigering van de pachtovereenkomst of de wijziging blijft na 7:320 niet ongewijzigd goedgekeurd: de uitkomst is
vernietigd, of gewijzigd op de punten die de goedkeuring verhinderen (met de wetstoets als een van die punten). De gewijzigde
overeenkomst geldt als goedgekeurd (7:320 lid 2). 7:319, 7:320 en 7:321 lid 4 gebruiken dezelfde weigeringsgronden.** -/
theorem art7_319_320_321_koppel :
    let w : Goedkeuringsvraag := { waarde := 101, hoogsteToegelaten := 100, strijdigMetDeWet := true }
    weigeringsgronden w false = [.a, .wet] ∧
    art7_319_lid1_keurtGoed w false = false ∧
    art7_319_lid7_keurtGoed .wijziging w false = some false ∧
    art7_320_lid1_uitkomst (weigeringsgronden w false) false = .vernietigd [.a, .wet] ∧
    art7_320_lid1_uitkomst (weigeringsgronden w false) true = .gewijzigd [.a, .wet] ∧
    (art7_320_lid1_uitkomst (weigeringsgronden w false) false).geldtAlsGoedgekeurd = false ∧
    (art7_320_lid1_uitkomst (weigeringsgronden w false) true).geldtAlsGoedgekeurd = true ∧
    art7_321_lid4_ambtshalve w false false = .vernietigd [.a, .wet] ∧
    art7_321_lid4_ambtshalve w false true = .gewijzigd [.a, .wet] := by
  decide

/-- Art. 7:322 lid 1: de gevolgen van het niet tijdig inzenden. De verpachter kan geen betaling vorderen, de overeenkomst
geldt voor onbepaalde tijd en is niet opzegbaar. -/
structure Gevolg322 where
  /-- De verpachter kan geen rechtsvordering tot betaling van de pachtprijs instellen. -/
  betalingVorderbaar : Bool
  /-- De pachtovereenkomst geldt voor onbepaalde tijd. -/
  onbepaaldeTijd : Bool
  /-- De pachtovereenkomst is niet door een van de partijen opzegbaar. -/
  opzegbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 7:322 lid 1: is er niet tijdig ingezonden (art. 321 lid 1 en lid 3, de eerste inzending telt) en heeft de
grondkamer nog niet goedgekeurd, dan geldt het gevolg. Lid 1 spreekt van "de pachtovereenkomst" die voor onbepaalde tijd
geldt en niet opzegbaar is; het gevolg geldt daarom alleen voor de pachtovereenkomst (`aangaan`). Voor de wijziging en de
beëindiging is niets geregeld (`none`); zie lezing 13 in de kop. `eersteInzending` is `none` als niemand heeft ingezonden.
De duur die na goedkeuring ingaat (art. 7:325) is hier niet uitgewerkt. -/
@[artikel "7:322" 1]
def art7_322_lid1_gevolg (h : Pachthandeling) (aangegaan : Dag) (eersteInzending : Option Dag)
    (goedgekeurd : Bool) : Option Gevolg322 :=
  let nietTijdig : Bool :=
    match eersteInzending with
    | none => true
    | some d => !art7_321_binnenTwee aangegaan d
  if decide (h = .aangaan) && nietTijdig && !goedgekeurd then some ⟨false, true, false⟩ else none

vereist BurgerlijkWetboek art "7:325" voor art7_322_lid1_gevolg omdat "de duur die na goedkeuring ingaat bij de aanvang van het pachtjaar na de inzending; volgende afdeling"

/-- **Zonder tijdige inzending is de pacht voor onbepaalde tijd, niet opzegbaar, en vordert de verpachter geen betaling,
zolang de grondkamer niet heeft goedgekeurd. Een tijdige eerste inzending houdt dat tegen; een latere niet.** -/
theorem art7_322_lid1_gevolgen :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    art7_322_lid1_gevolg .aangaan aangegaan none false = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .aangaan aangegaan (some (Datum.nr ⟨2026, 5, 2⟩)) false = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .aangaan aangegaan (some (Datum.nr ⟨2026, 5, 1⟩)) false = none ∧
    art7_322_lid1_gevolg .aangaan aangegaan (some (Datum.nr ⟨2026, 4, 1⟩)) false = none ∧
    art7_322_lid1_gevolg .aangaan aangegaan none true = none := by
  decide +kernel

/-- **Bij een wijziging en een beëindiging geldt dit gevolg niet, ook niet als niemand tijdig heeft ingezonden. Alleen de
pachtovereenkomst krijgt het.** -/
theorem art7_322_lid1_alleenPachtovereenkomst :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    art7_322_lid1_gevolg .wijziging aangegaan none false = none ∧
    art7_322_lid1_gevolg .beeindiging aangegaan none false = none ∧
    art7_322_lid1_gevolg .wijziging aangegaan (some (Datum.nr ⟨2026, 5, 2⟩)) false = none := by
  decide +kernel

/-- Art. 7:322 lid 2: op verzoek van een partij kan de grondkamer in bijzondere gevallen bepalen dat de in artikel 325
bedoelde duur op een eerder tijdstip ingaat. -/
@[artikel "7:322" 2]
def art7_322_lid2_eerder (verzoekVanPartij bijzonderGeval : Bool) : Bool := verzoekVanPartij && bijzonderGeval

vereist BurgerlijkWetboek art "7:325" voor art7_322_lid2_eerder omdat "de in art. 7:325 bedoelde duur, die op verzoek eerder ingaat; volgende afdeling"

/-- **De grondkamer kan de duur alleen naar voren halen op verzoek én in een bijzonder geval.** -/
theorem art7_322_lid2_bijzonder :
    art7_322_lid2_eerder false true = false ∧
    art7_322_lid2_eerder true false = false ∧
    art7_322_lid2_eerder true true = true := by
  decide

/-- Art. 7:323 lid 1: aan een wijziging, en aan een beëindiging die niet feitelijk is uitgevoerd, zijn partijen gebonden tot
de grondkamer heeft goedgekeurd: zij kunnen niet eenzijdig terugtreden. Voor de pachtovereenkomst zelf zegt de tekst niets;
daarom `none`. De voorwaarde "voorzover niet feitelijk uitgevoerd" lezen wij bij de beëindiging alleen (lezing 8 in de kop). -/
@[artikel "7:323" 1]
def art7_323_lid1_bindend (h : Pachthandeling) (goedgekeurd feitelijkUitgevoerd : Bool) : Option Bool :=
  match h with
  | .aangaan => none
  | .wijziging => some (!goedgekeurd)
  | .beeindiging => some (!goedgekeurd && !feitelijkUitgevoerd)

/-- **Een wijziging is niet terug te draaien tot goedkeuring, ook niet als zij al is uitgevoerd. Een beëindiging die al
is uitgevoerd, wel.** -/
theorem art7_323_lid1_terugtreden :
    art7_323_lid1_bindend .wijziging false false = some true ∧
    art7_323_lid1_bindend .wijziging true false = some false ∧
    art7_323_lid1_bindend .wijziging false true = some true ∧
    art7_323_lid1_bindend .beeindiging false false = some true ∧
    art7_323_lid1_bindend .beeindiging false true = some false ∧
    art7_323_lid1_bindend .aangaan false false = none := by
  decide

/-- Art. 7:323 lid 2: is de overeenkomst niet binnen twee maanden ter goedkeuring ingezonden, dan kan de grondkamer de
ingang later laten zijn dan overeengekomen, maar niet later dan de inzending. -/
@[artikel "7:323" 2]
def art7_323_lid2_ingang (aangegaan overeengekomen inzending ingang : Dag) : Bool :=
  decide (maandenLater aangegaan 2 < inzending) && decide (overeengekomen < ingang) && decide (ingang ≤ inzending)

/-- **Alleen bij late inzending kan de grondkamer de ingang later laten zijn, en niet na de inzending zelf.** -/
theorem art7_323_lid2_ingangLater :
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    let overeengekomen := Datum.nr ⟨2026, 3, 15⟩
    let laat := Datum.nr ⟨2026, 6, 1⟩
    art7_323_lid2_ingang aangegaan overeengekomen laat (Datum.nr ⟨2026, 4, 1⟩) = true ∧
    art7_323_lid2_ingang aangegaan overeengekomen laat laat = true ∧
    art7_323_lid2_ingang aangegaan overeengekomen laat overeengekomen = false ∧
    art7_323_lid2_ingang aangegaan overeengekomen laat (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    art7_323_lid2_ingang aangegaan overeengekomen (Datum.nr ⟨2026, 5, 1⟩) (Datum.nr ⟨2026, 4, 1⟩) = false := by
  decide +kernel

/-! ## Het ontwerp (art. 7:324) -/

/-- Art. 7:324 lid 1: wie een pachtovereenkomst of een wijziging wil aangaan, kan een ontwerp ter goedkeuring inzenden.
Voor een beëindiging kan dat niet. -/
@[artikel "7:324" 1]
def art7_324_lid1_ontwerp (h : Pachthandeling) : Bool := !decide (h = .beeindiging)

/-- Art. 7:324 lid 2: de grondkamer beoordeelt het ontwerp met toepassing van art. 7:319 leden 1 t/m 5. De tekst laat haar
kiezen of zij goedkeuring afhankelijk stelt van wijzigingen; hier is dat een vaste uitkomst: de voorwaarden zijn de
weigeringsgronden. Leeg betekent: zonder voorwaarden goedkeuren (lezing 10 in de kop). -/
@[artikel "7:324" 2]
def art7_324_lid2_voorwaarden (v : Goedkeuringsvraag) (verleend : Bool) : List Onderdeel319 :=
  weigeringsgronden v verleend

/-- **Een ontwerp kan voor een pachtovereenkomst of een wijziging worden ingezonden, niet voor een beëindiging. Zonder
weigeringsgronden is er geen voorwaarde.** -/
theorem art7_324_lid1_lid2 :
    art7_324_lid1_ontwerp .aangaan = true ∧
    art7_324_lid1_ontwerp .wijziging = true ∧
    art7_324_lid1_ontwerp .beeindiging = false ∧
    art7_324_lid2_voorwaarden { hoogsteToegelaten := 100, waarde := 120 } false = [.a] ∧
    art7_324_lid2_voorwaarden { hoogsteToegelaten := 100, waarde := 100 } false = [] := by
  decide

/-- Art. 7:324 lid 3: wordt binnen twee maanden nadat de grondkamer of de Centrale Grondkamer een ontwerp heeft
goedgekeurd, een overeenkomst ingezonden die gelijk is aan het goedgekeurde ontwerp, dan is de grondkamer tot
goedkeuring gehouden. "Nadat" telt als strikt later dan de goedkeuring. -/
@[artikel "7:324" 3]
def art7_324_lid3_gehouden (ontwerpGoedgekeurd ingezonden : Dag) (gelijkAanOntwerp : Bool) : Bool :=
  gelijkAanOntwerp && decide (ontwerpGoedgekeurd < ingezonden) &&
    decide (ingezonden ≤ maandenLater ontwerpGoedgekeurd 2)

/-- **De grondkamer is tot goedkeuring gehouden als de gelijke overeenkomst binnen twee maanden komt, niet later en niet
met andere inhoud.** -/
theorem art7_324_lid3_tweeMaanden :
    let g := Datum.nr ⟨2026, 3, 1⟩
    art7_324_lid3_gehouden g (Datum.nr ⟨2026, 5, 1⟩) true = true ∧
    art7_324_lid3_gehouden g (Datum.nr ⟨2026, 5, 2⟩) true = false ∧
    art7_324_lid3_gehouden g (Datum.nr ⟨2026, 4, 1⟩) false = false ∧
    art7_324_lid3_gehouden g g true = false := by
  decide +kernel

/-- Art. 7:324 lid 4: over een verzoek tot goedkeuring van een ontwerp-pachtovereenkomst kan niet meer worden beslist, nadat
de in het ontwerp als pachter genoemde persoon als zodanig op het goed is toegelaten. De tekst noemt alleen die
ontwerp-pachtovereenkomst: voor een wijziging is niets geregeld (`none`), en een beëindiging kan geen ontwerp zijn (lid 1). -/
@[artikel "7:324" 4]
def art7_324_lid4_beslisbaar (h : Pachthandeling) (alsPachterToegelaten : Bool) : Option Bool :=
  match h with
  | .aangaan => some (!alsPachterToegelaten)
  | .wijziging | .beeindiging => none

/-- **Na de toelating als pachter kan de grondkamer over de ontwerp-pachtovereenkomst niet meer beslissen. Voor een wijziging
is niets geregeld.** -/
theorem art7_324_lid4_toelating :
    art7_324_lid4_beslisbaar .aangaan true = some false ∧
    art7_324_lid4_beslisbaar .aangaan false = some true ∧
    art7_324_lid4_beslisbaar .wijziging true = none := by
  decide

end Wetgeving.BurgerlijkWetboek
