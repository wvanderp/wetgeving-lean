import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtDuur

/-!
# Burgerlijk Wetboek Boek 7, titel 5: de pachtprijs (art. 7:327–7:333 en 7:335)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026),
art. 7:327 t/m 7:333 en 7:335. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Artikel 7:334 is vervallen en heeft geen regel. Artikel 7:329 heeft geen genummerde leden; de ene alinea bevat wel een
norm (een beding dat lasten ten dele bij de pachter legt), dus heeft zij een regel.

Dit bestand bevat: de hoogst toelaatbare pachtprijs (7:327), die de grens levert die 7:319 lid 1 onder a gebruikt; de
tegenprestatie en de vorm van de pachtprijs (7:328); de lasten van landinrichting, reconstructie en herinrichting (7:329);
de vermindering van de pachtprijs (7:330); de verhogingen (7:331 en 7:332); de herziening van rechtswege en op verzoek
(7:333); en de uitsluiting van 6:258 voor de tegenprestatie en de vergoeding (7:335).

**Niet in Lean.** De AMvB van 7:327 lid 1 (de regelen over de hoogst toelaatbare pachtprijs) en de nadere regelen van de
grondkamers (lid 3) staan niet in Lean en zijn niet opgehaald; hun bedragen en besluiten zijn daarom invoer. De stukken van
de grondkamer en de Centrale Grondkamer, en de Uitvoeringswet grondkamers (BWBR0021912), staan niet in Lean en zijn niet
gelezen. Ook de Landinrichtingswet, de Wet inrichting landelijk gebied, de Reconstructiewet Midden-Delfland, de
Reconstructiewet concentratiegebieden en de Herinrichtingswet Oost-Groningen en de Gronings-Drentse Veenkoloniën staan niet
in Lean en zijn niet gelezen. De Omgevingswet staat in Lean, maar niet de artikelen over landinrichting (12.3) en de kosten en omslag daarvan (13.8 t/m
13.10). 7:329 verwijst daarnaar met `vereist`; die status blijft open tot die artikelen in Lean staan. De grens voor reservaten (7:393, "onderscheidenlijk 393" in 7:319 lid 1 onder a)
staat niet in dit bestand.

**Los land.** Art. 7:395 tot en met 7:397 sluiten 7:327, 7:328, 7:332 en 7:333 uit voor bepaalde pacht van los land, en 7:395 ook 7:326 en 7:329 (`PachtLosLand.lean`).
Bij pacht voor langer dan zes jaar onder 7:397 lid 2 gelden de prijsregels wel, en bij zes jaar of korter zodra een maatregel van bestuur dat zegt (7:397 lid 4). Elke regel met een
rechtsgevolg uit die artikelen krijgt daarom het `Pachtregime` als invoer. 7:330, 7:331 en 7:335 worden nergens uitgesloten en hebben geen regime. Of een besluit van de
grondkamer geldt (7:327 lid 3 en 4), hangt niet af van een overeenkomst en heeft er ook geen.

**Lezingen.** Elke keuze die de tekst open laat, staat hier met de andere lezing erbij. Nummers 1, 2, 3 en 11 zijn
twijfelgevallen.

1. *Grens van 7:319 lid 1 onder a (7:327 lid 1 en lid 3). Twijfel.* Onder a is de pachtprijs hoger dan "ingevolge het
   bepaalde krachtens de artikelen 327 lid 1 en 327 lid 3 … is toegelaten". Wij lezen dat cumulatief: de toegelaten grens
   is de lagere van de AMvB-grens en het bedrag van een geldig besluit van de grondkamer (`min`). Een besluit verlaagt de
   grens dus, maar verhoogt hem niet. Andere lezing: "met inachtneming van" laat de grondkamer de grens ook verhogen; dan
   telt het besluit ook boven de AMvB-grens.
2. *Geldigheid van een besluit (7:327 lid 3 en lid 4). Twijfel.* Lid 4 zegt dat de besluiten "behoeven de goedkeuring" en
   "worden ... bekendgemaakt". Wij lezen beide als eis voor de geldigheid. Andere lezing: de bekendmaking is alleen een
   plicht, zonder gevolg voor de geldigheid.
3. *Laatste dag (7:327 lid 3, 7:330 lid 3, 7:331 lid 2, 7:332 lid 2 en 7:333 lid 2). Twijfel.* Een vordering die zes maanden na het einde van het pachtjaar vervalt, kan
   nog op de laatste dag van die zes maanden worden ingesteld. Loopt het pachtjaar tot en met 30 september, dan is dat 31 maart. Bij "binnen een tijdvak van een jaar na"
   (7:333 lid 2) telt de laatste dag ook mee. Beide lopen via `termijnEindeMaanden` en `termijnEinde` (Boek 3). Een besluit van de grondkamer dat "vervalt een jaar na" zijn inwerkingtreding, is geen
   termijn waarbinnen iemand iets moet doen: het geldt op de dag een jaar later niet meer. Een besluit of verzoek van vóór de inwerkingtreding telt nooit.
4. *Pachtjaar en pachtseizoen (7:330 lid 3, 7:331 lid 2, 7:332 lid 2 en 7:333 lid 4).* De vervaltermijn loopt vanaf het einde van
   "het pachtjaar of het pachtseizoen, waarover de pachtprijs verschuldigd is"; `einde` is dat van de periode die geldt. "Pachtjaar" is in `boek7.xml` niet gedefinieerd
   (zie lezing 3 van `PachtDuur.lean`). Wij nemen de eerste dag ná die periode (`einde`) en het nummer van het
   pachtjaar van inwerkingtreding als invoer, zoals in PachtDuur lezing 1. De aanvang van elk pachtjaar is invoer.
5. *Buitengewone omstandigheden (7:330 lid 1).* De tekst koppelt de buitengewone omstandigheden als oorzaak aan beide
   gevallen: een aanzienlijk lagere opbrengst, en het tijdelijk gemist genot. Wij nemen de buitengewone omstandigheden als
   vereiste, en de twee gevallen als alternatief.
6. *Lid 2 (7:330).* Een omstandigheid van lid 2 geeft "geen aanleiding", maar houdt een andere oorzaak niet tegen: hagel telt ook in een
   jaar met lage prijzen. Daarom wordt elke oorzaak apart getoetst (`Verminderingsoorzaak`). Of de opbrengst aanzienlijk minder was door
   twee oorzaken samen, is niet gemodelleerd. Andere lezing: een geval van lid 2 sluit alles uit. Onder b staan twee open normen ("toe te rekenen" en "redelijkerwijs had kunnen voorkomen") die wij
   als alternatief lezen. Elk van de drie onderdelen sluit die oorzaak op zich uit.
7. *Afzien van een verhoging (7:333 lid 1). Zekerheid.* De verpachter kan "geheel of ten dele" afzien, en alleen een verhoging;
   een verlaging gaat altijd door. Het model kent alleen geheel afzien (`geheelAfgezien`). Bij gedeeltelijk afzien blijft de
   herziening bestaan, met een lager bedrag. Dat bedrag is invoer en niet gemodelleerd.
8. *Verzoektermijn van drie jaar (7:333 lid 3).* Het verzoek moet vóór de eerste dag ná de periode liggen, zoals 7:326
   lid 1 in `PachtDuur.lean` (lezing 1 daar).
9. *Tegenprestatie: 7:326 lid 1 en 7:333 lid 3.* 7:326 lid 1 sluit de tegenprestatie uit. De herziening daarvan regelt 7:333 lid 3,
   telkens na drie jaar in plaats van na een pachttermijn (7:325); de stelling `art7_333_lid3_326_lid1_koppel` laat dat zien.
10. *Ingang van de herziening (7:333 lid 4).* Lid 1 en 2: het pachtjaar volgend op het pachtjaar van inwerkingtreding van
    de wijziging, zoals 7:322 lid 1 in `PachtDuur.lean`. Lid 3: de eerste dag ná de vorige driejarige periode.
11. *Afwijking en de toets van lid 4 (7:328). Twijfel.* Lid 4 zegt dat de tegenprestatie bij een goedgekeurde afwijking
    "wordt beoordeeld naar de strekking" van 7:327 lid 1 en 2 (`art7_327_lid2_strekking`; de twee open normen daarin zijn invoer).
    Wij lezen dat als vervanging: bij een goedgekeurde afwijking telt alleen dat oordeel, en de toets van lid 1 en 2 valt weg.
    Andere lezing: lid 1 en 2 blijven ook gelden, naast het oordeel.
12. *Vorm van de pachtprijs (7:328 lid 2).* De drie eisen (uitsluitend naar tijdruimte; niet van de prijs van produkten of
    andere factoren afhankelijk; in Nederlands geld) gelden samen; elk is een zelfstandige grond om af te vallen.
13. *Bijkomstige verplichtingen (7:328 lid 1).* "Bijkomstig" is niet gedefinieerd. Of er naast de pachtprijs iets anders
    is bedongen dan bijkomstige verplichtingen, is invoer (`anders`).
14. *Lasten van de genoemde regelingen (7:329).* Landinrichting, reconstructie en herinrichting zijn elk één categorie;
    welke wet het is, is invoer. Bij landinrichting op grond van de Omgevingswet nemen wij de lasten die de verpachter als eigenaar
    kan treffen: de kosten van herverkaveling en de omslag (13.9 lid 2 en 4) met de heffing (13.10). De kosten die de provincie
    draagt (13.8) en die van andere openbare lichamen (13.9 lid 1) laten wij buiten beschouwing. Het beding is alleen gedekt voor een deel ("ten dele"); een volledige overname valt er niet
    onder. "Zijn of zullen worden opgelegd" is invoer.
15. *6:258 (7:335 en 7:326 lid 4).* 7:335 sluit een wijziging op grond van 6:258 uit voor de tegenprestatie en de vergoeding, 7:326 lid 4
    voor de andere bepalingen. Samen blijft er bij gewone pacht niets over (`pachtwijziging258`). Bij een perceel van ten hoogste een hectare geldt 7:326 niet en 7:335 wel: daar kan 6:258 dus voor de andere bepalingen. "De vergoeding" is die van 7:389 lid 2 onder c (7:393 lid 1).
    Ontbinding op grond van 6:258 noemen beide artikelen niet; dat is niet gemodelleerd.

**Invoer (open normen en besluiten).** De AMvB-grens en de nadere besluiten van de grondkamer (7:327), de open normen van
7:327 lid 2, de bijkomstige verplichtingen (7:328), de buitengewone omstandigheden (7:330 lid 1, 7:331 lid 1 en 7:332 lid 1),
de feiten van lasten en werken (7:331 en 7:332), de open normen van 7:333 lid 2 en 3 (redelijkheid en billijkheid, gewijzigde
omstandigheden), de aanvang van de pachtjaren (lezing 4), en de feiten van het verzoek op grond van 6:258.

**Niet gemodelleerd.** De bedragen van een vermindering, verhoging of herziening: het gaat hier om of er recht is, niet om
hoeveel. Het bedrag bij gedeeltelijk afzien (lezing 7). Het moment waarop de grondkamer een afwijking verleent (7:328 lid 3). De partij
die verzoekt. Wat 7:393 regelt.

**Beperkingen van de stellingen.** `art7_327_319_a_grens` bewijst de verbinding tussen de grens en 7:319 onder a, niet het
bedrag van de grens. De laatste dagen en de verzoektermijnen zijn gemodelleerd zoals de lezingen 3 en 8 zeggen; een andere
lezing maakt de stellingen daarover onjuist, en dat is met opzet zichtbaar gemaakt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De hoogst toelaatbare pachtprijs (art. 7:327) -/

/-- Art. 7:327 lid 4: de besluiten van lid 3 behoeven de goedkeuring van de Minister en worden in de Staatscourant bekendgemaakt.
Hier zijn beide eisen voor de geldigheid van zo'n besluit (lezing 2). -/
@[artikel "7:327" 4]
def art7_327_lid4_eisen (goedgekeurd bekendgemaakt : Bool) : Bool :=
  goedgekeurd && bekendgemaakt

/-- Art. 7:327 lid 3: de grondkamer kan, met inachtneming van de AMvB-regelen van lid 1, nadere regelen over de pachtprijs
vaststellen. Zo'n besluit vervalt een jaar na het tijdstip van zijn inwerkingtreding (`inwerking`), dus niet meer op de vervaldag
zelf (lezing 3), en geldt ook niet vóór dat tijdstip. `peil` is de dag waarop het besluit wordt getoetst. Het besluit moet ook aan lid 4 voldoen (lezing 2). -/
@[artikel "7:327" 3]
def art7_327_lid3_geldig (inwerking peil : Dag) (goedgekeurd bekendgemaakt : Bool) : Bool :=
  art7_327_lid4_eisen goedgekeurd bekendgemaakt && decide (inwerking ≤ peil) && decide (peil < eersteDagNaMaanden inwerking 12)

/-- Art. 7:327 lid 2: de regelen strekken tot pachtprijzen in een redelijke verhouding tot de bedrijfsuitkomsten bij een behoorlijke
bedrijfsvoering, met dien verstande dat de redelijke belangen van de verpachter mede in acht worden genomen. Beide zijn open
normen (invoer). Naar deze strekking beoordeelt de grondkamer ook een afwijkende tegenprestatie (7:328 lid 4). -/
@[artikel "7:327" 2]
def art7_327_lid2_strekking (redelijkeVerhouding verpachterMeegewogen : Bool) : Bool :=
  redelijkeVerhouding && verpachterMeegewogen

/-- Art. 7:327 lid 1 en lid 3: de hoogst toelaatbare pachtprijs, de grens die 7:319 lid 1 onder a gebruikt. `none`: 7:327 geldt niet, dus er is geen grens. `amvb` is de grens van
de AMvB-regelen (invoer). `besluit` is een nader besluit van de grondkamer, met de feiten van `art7_327_lid3_geldig`. Is het besluit
geldig, dan is de grens de lagere van die twee (lezing 1); anders geldt de AMvB-grens. -/
@[artikel "7:327" 1, artikel "7:327" 3]
def art7_327_lid1_grens (r : Pachtregime) (amvb : Nat) (besluit : Option Nat) (inwerking peil : Dag) (goedgekeurd bekendgemaakt : Bool) : Option Nat :=
  if r.geldt { artikel := 327, lid := some 1 } then
    match besluit with
    | some g => if art7_327_lid3_geldig inwerking peil goedgekeurd bekendgemaakt then some (min amvb g) else some amvb
    | none => some amvb
  else none

/-- **De grens van 7:327 is de grens die 7:319 lid 1 onder a gebruikt. Een pachtprijs boven de grens weigert de grondkamer, ook met
een geldig nader besluit. Een besluit boven de AMvB-grens, of een besluit dat niet geldig is, verandert niets (lezing 1 en 2).
Precies op de grens gaat het goed.** -/
theorem art7_327_319_a_grens :
    let v : Goedkeuringsvraag := { regime := .gewoon, waarde := 95, hoogsteToegelaten := none }
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens .gewoon 100 none 0 0 true true } = false ∧
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens .gewoon 100 (some 90) 0 0 true true } = true ∧
    art7_319_lid1_a { v with waarde := 90, hoogsteToegelaten := art7_327_lid1_grens .gewoon 100 (some 90) 0 0 true true } = false ∧
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens .gewoon 100 (some 90) 0 0 false true } = false ∧
    art7_319_lid1_a { v with waarde := 120, hoogsteToegelaten := art7_327_lid1_grens .gewoon 100 (some 150) 0 0 true true } = true := by
  decide

/-- **Onder 7:397 lid 1 en bij een hectare of bieten mag de prijs vrij worden afgesproken: er is geen grens, en dus keurt de grondkamer een hoge prijs niet af.** Voor langer dan zes jaar geldt de
grens wel, en voor zes jaar of korter ook zodra een maatregel van bestuur dat zegt (7:397 lid 4). -/
theorem art7_327_losLand :
    let grens (r : Pachtregime) := art7_327_lid1_grens r 100 none 0 0 true true
    let metMaatregel := akkerZesJaar.regime (Datum.nr ⟨2026, 6, 1⟩) (some { staatsblad := Datum.nr ⟨2026, 1, 5⟩, inwerking := Datum.nr ⟨2026, 4, 1⟩ })
    vijfRegimes.map grens = [some 100, none, none, none, some 100] ∧ grens metMaatregel = some 100 ∧
    vijfRegimes.map (fun r => art7_319_lid1_keurtGoed { regime := r, waarde := 500, hoogsteToegelaten := grens r } false) = [false, true, true, true, false] ∧
    (∀ r ∈ vijfRegimes, art7_319_lid1_a { regime := .gewoon, waarde := 500, hoogsteToegelaten := grens r } = (grens r).isSome) := by
  decide +kernel

/-- **Een besluit van de grondkamer telt niet vóór zijn inwerkingtreding, niet op de vervaldag zelf, en niet zonder goedkeuring of bekendmaking (lezing 2 en 3).** -/
theorem art7_327_lid3_lid4_eisen :
    art7_327_lid3_geldig (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2027, 8, 31⟩) true true = true ∧
    art7_327_lid3_geldig (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2027, 9, 1⟩) true true = false ∧
    art7_327_lid3_geldig 10 9 true true = false ∧
    art7_327_lid3_geldig 10 10 true true = true ∧
    art7_327_lid3_geldig 0 0 false true = false ∧
    art7_327_lid3_geldig 0 0 true false = false := by
  decide +kernel

/-- **Een regel die de belangen van de verpachter niet meeweegt, voldoet niet aan de strekking van lid 2.** -/
theorem art7_327_lid2_verpachter :
    art7_327_lid2_strekking true false = false ∧ art7_327_lid2_strekking true true = true := by
  decide

/-! ## De tegenprestatie en de vorm van de pachtprijs (art. 7:328) -/

/-- De vorm van een bedrag dat als pachtprijs is bedongen (art. 7:328 lid 2). -/
structure Pachtprijsvorm where
  /-- Het bedrag is uitsluitend naar tijdruimte bepaald. -/
  naarTijdruimte : Bool
  /-- Het bedrag is niet van de prijs van produkten of andere factoren afhankelijk gesteld. -/
  nietAfhankelijk : Bool
  /-- Het bedrag is in Nederlands geld. -/
  inNederlandsGeld : Bool
  deriving DecidableEq, Repr

/-- De tegenprestatie van de pachter, als feiten. -/
structure PachtTegenprestatie where
  /-- De tegenprestatie is een pachtprijs, met of zonder bijkomstige verplichtingen. -/
  pachtprijs : Bool
  /-- Naast de pachtprijs is iets anders bedongen dan bijkomstige verplichtingen (invoer; lezing 13). -/
  anders : Bool := false
  /-- De vorm van de pachtprijs. -/
  vorm : Pachtprijsvorm
  deriving DecidableEq, Repr

/-- Art. 7:328 lid 1: als tegenprestatie kan slechts een pachtprijs worden bedongen, met of zonder bijkomstige verplichtingen.
Zonder 7:328 is elke tegenprestatie goed. -/
@[artikel "7:328" 1]
def art7_328_lid1_tegenprestatie (r : Pachtregime) (t : PachtTegenprestatie) : Bool :=
  !r.geldt { artikel := 328, lid := some 1 } || (t.pachtprijs && !t.anders)

/-- Art. 7:328 lid 2: als pachtprijs kan slechts een bedrag worden bedongen dat uitsluitend naar tijdruimte is bepaald, niet van de
prijs van produkten of andere factoren afhankelijk is gesteld, en in Nederlands geld is. De drie eisen gelden samen (lezing 12). Zonder 7:328 is
elke vorm goed. -/
@[artikel "7:328" 2]
def art7_328_lid2_vorm (r : Pachtregime) (v : Pachtprijsvorm) : Bool :=
  !r.geldt { artikel := 328, lid := some 2 } || (v.naarTijdruimte && v.nietAfhankelijk && v.inNederlandsGeld)

/-- Art. 7:328 lid 3: de grondkamer kan, hetzij vóór het aangaan op verzoek van een der partijen, hetzij bij de toetsing, afwijking
van lid 1 en 2 goedkeuren. `verleend` is het besluit van de grondkamer (invoer). -/
@[artikel "7:328" 3]
def art7_328_lid3_afwijking (r : Pachtregime) (opVerzoekVoorAangaan bijDeToetsing verleend : Bool) : Bool :=
  r.geldt { artikel := 328, lid := some 3 } && (opVerzoekVoorAangaan || bijDeToetsing) && verleend

/-- Art. 7:328 lid 4: heeft de grondkamer zulk een goedkeuring verleend, dan wordt de tegenprestatie beoordeeld naar de strekking
van 7:327 lid 1 en 2 (`art7_327_lid2_strekking`). Zonder afwijking gelden lid 1 en 2 (lezing 11: een afwijking vervangt die toets). Zonder 7:328 is elke
tegenprestatie toegelaten. -/
@[artikel "7:328" 4]
def art7_328_lid4_toegelaten (r : Pachtregime) (t : PachtTegenprestatie) (afwijking redelijkeVerhouding verpachterMeegewogen : Bool) : Bool :=
  if r.geldt { artikel := 328, lid := some 4 } && afwijking then art7_327_lid2_strekking redelijkeVerhouding verpachterMeegewogen
  else art7_328_lid1_tegenprestatie r t && art7_328_lid2_vorm r t.vorm

/-- **Elk van de drie eisen van de vorm is een zelfstandige grond om af te vallen (lezing 12).** -/
theorem art7_328_lid2_cumulatief :
    art7_328_lid2_vorm .gewoon ⟨false, true, true⟩ = false ∧ art7_328_lid2_vorm .gewoon ⟨true, false, true⟩ = false ∧
    art7_328_lid2_vorm .gewoon ⟨true, true, false⟩ = false ∧ art7_328_lid2_vorm .gewoon ⟨true, true, true⟩ = true := by
  decide

/-- **Naast de pachtprijs iets anders bedingen maakt de tegenprestatie ongeldig, ook met een goede vorm. Een vorm die niet deugt, is
alleen toegelaten met een goedgekeurde afwijking; dan telt het oordeel naar de strekking, niet de vorm (lezing 11 en 13).** -/
theorem art7_328_lid1_2_4 (b c : Bool) :
    art7_328_lid4_toegelaten .gewoon { pachtprijs := true, anders := true, vorm := ⟨true, true, true⟩ } false b c = false ∧
    art7_328_lid4_toegelaten .gewoon { pachtprijs := true, vorm := ⟨true, false, true⟩ } false b c = false ∧
    art7_328_lid4_toegelaten .gewoon { pachtprijs := true, vorm := ⟨true, true, true⟩ } false b c = true ∧
    art7_328_lid4_toegelaten .gewoon { pachtprijs := false, vorm := ⟨true, true, true⟩ } false b c = false ∧
    art7_328_lid4_toegelaten .gewoon { pachtprijs := true, vorm := ⟨true, false, true⟩ } (art7_328_lid3_afwijking .gewoon true false true) b c = (b && c) := by
  cases b <;> cases c <;> decide

/-- **Een afwijking kan alleen op verzoek van een partij vóór het aangaan, of bij de toetsing, en alleen als de grondkamer haar goedkeurt.** -/
theorem art7_328_lid3_eisen :
    art7_328_lid3_afwijking .gewoon false false true = false ∧ art7_328_lid3_afwijking .gewoon true false false = false ∧
    art7_328_lid3_afwijking .gewoon false true true = true := by
  decide

/-- **Een pachtprijs die van de melkprijs afhangt, of een deel van de oogst: dat mag bij een hectare, bij bieten en onder 7:397 lid 1, en bij gewone pacht en voor langer dan zes jaar niet
zonder goedkeuring van de grondkamer.** -/
theorem art7_328_losLand :
    let melkprijs : PachtTegenprestatie := { pachtprijs := true, vorm := ⟨true, false, true⟩ }
    let oogst : PachtTegenprestatie := { pachtprijs := false, vorm := ⟨true, true, true⟩ }
    vijfRegimes.map (art7_328_lid1_tegenprestatie · oogst) = [false, true, true, true, false] ∧
    vijfRegimes.map (art7_328_lid2_vorm · melkprijs.vorm) = [false, true, true, true, false] ∧
    vijfRegimes.map (art7_328_lid3_afwijking · true false true) = [true, false, false, false, true] ∧
    (∀ t ∈ [melkprijs, oogst], ∀ a : Bool, vijfRegimes.map (art7_328_lid4_toegelaten · t a false false) = [false, true, true, true, false]) := by
  decide +kernel

/-! ## Lasten van landinrichting en herinrichting (art. 7:329) -/

/-- De publiekrechtelijke regelingen die 7:329 noemt, gegroepeerd naar soort. Welke wet het is, en of de last erop berust, is invoer. -/
inductive Lastenregime329 where
  /-- Landinrichting: de Landinrichtingswet, de Wet inrichting landelijk gebied, of landinrichting op grond van de Omgevingswet (art. 12.3). -/
  | landinrichting
  /-- Reconstructie: de Reconstructiewet Midden-Delfland of de Reconstructiewet concentratiegebieden. -/
  | reconstructie
  /-- Herinrichting: de Herinrichtingswet Oost-Groningen en de Gronings-Drentse Veenkoloniën. -/
  | herinrichting
  deriving DecidableEq, Repr

/-- Art. 7:329, de enige alinea (zonder lidnummer): bedongen kan worden dat de lasten die de verpachter ten gevolge van de genoemde
landinrichting, reconstructie of herinrichting zijn of zullen worden opgelegd, ten dele ten laste van de pachter komen. `regime` is
de genoemde regeling waaronder de last is opgelegd; `none` als geen van die regelingen. `tenDele`: het beding legt een deel bij de
pachter, niet het geheel (lezing 14). Voor landinrichting op grond van de Omgevingswet (art. 12.3) gaat het om de lasten die de
eigenaar treffen: de kosten van herverkaveling en de omslag over de eigenaren (art. 13.9 lid 2 en 4), met de heffing van art. 13.10.
Die artikelen staan niet in Lean; zie de `vereist`-regels hieronder. `r` is het regime van 7:395 tot en met 7:397: bij een perceel van ten hoogste een hectare geldt 7:329 niet; dan
blijft het verbod van 7:399a over (`art7_399a_lastenbeding` in `PachtBijzonder.lean`). -/
@[artikel "7:329"]
def art7_329_bedingGedekt (r : Pachtregime) (regime : Option Lastenregime329) (tenDele : Bool) : Bool :=
  r.geldt { artikel := 329 } && regime.isSome && tenDele

vereist Omgevingswet art "12.3" voor art7_329_bedingGedekt omdat "landinrichting op grond van de Omgevingswet (de regeling die 7:329 noemt)"
vereist Omgevingswet art "13.9" voor art7_329_bedingGedekt omdat "kosten van herverkaveling en de omslag over de eigenaren: lasten die de verpachter als eigenaar kan treffen"

/-- **Een beding dat lasten volledig bij de pachter legt, valt niet onder 7:329. Een last uit een andere regeling valt er ook niet
onder (lezing 14).** -/
theorem art7_329_tenDele :
    art7_329_bedingGedekt .gewoon (some Lastenregime329.reconstructie) true = true ∧
    art7_329_bedingGedekt .gewoon (some Lastenregime329.landinrichting) false = false ∧
    art7_329_bedingGedekt .gewoon none true = false := by
  decide

/-- **Het beding van 7:329 bestaat ook bij bieten en onder 7:397.** Alleen bij een hectare geldt het artikel niet. 7:328 beperkt de tegenprestatie daar niet, maar 7:399a geldt er wel, en dat maakt
het beding nietig (`art7_399a_waterschap`). -/
theorem art7_329_losLand :
    vijfRegimes.map (art7_329_bedingGedekt · (some .landinrichting) true) = [true, false, true, true, true] ∧
    (∀ r ∈ vijfRegimes, art7_329_bedingGedekt r (some .landinrichting) true = false →
      art7_328_lid1_tegenprestatie r { pachtprijs := true, anders := true, vorm := ⟨true, true, true⟩ } = true) := by
  decide +kernel

/-! ## Vermindering van de pachtprijs (art. 7:330) -/

/-- Eén oorzaak in een pachtjaar of pachtseizoen, met wat zij aanrichtte (art. 7:330). De open normen zijn invoer. -/
@[artikel "7:330" 1, artikel "7:330" 2]
structure Verminderingsoorzaak where
  /-- Lid 1: het is een buitengewone omstandigheid (open norm). -/
  buitengewoon : Bool := false
  /-- Lid 1: ten gevolge hiervan is de opbrengst aanzienlijk minder geweest dan bij het aangaan te verwachten was. -/
  opbrengstMinder : Bool := false
  /-- Lid 1: ten gevolge hiervan heeft de pachter tijdelijk het genot van het gepachte geheel of voor een deel moeten missen. -/
  genotMist : Bool := false
  /-- Lid 2 onder a: het is een verlaging van de prijs van de voortbrengselen van het bedrijf. -/
  prijsdaling : Bool := false
  /-- Lid 2 onder b: zij is aan de pachter toe te rekenen. -/
  toerekenbaar : Bool := false
  /-- Lid 2 onder b: de pachter had de gevolgen door verzekering of op andere wijze redelijkerwijs kunnen voorkomen. -/
  voorkombaar : Bool := false
  /-- Lid 2 onder c: de schade kan de pachter op een ander verhalen. -/
  verhaalbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:330 lid 1: een buitengewone omstandigheid waardoor de opbrengst aanzienlijk minder is geweest, of de pachter tijdelijk het genot
heeft moeten missen (lezing 5). -/
@[artikel "7:330" 1]
def Verminderingsoorzaak.aanleiding (o : Verminderingsoorzaak) : Bool :=
  o.buitengewoon && (o.opbrengstMinder || o.genotMist)

/-- Art. 7:330 lid 2: geen aanleiding geven een prijsdaling, een omstandigheid die aan de pachter is toe te rekenen of waarvan hij de gevolgen
had kunnen voorkomen, en schade die hij op een ander kan verhalen (lezing 6). -/
@[artikel "7:330" 2]
def Verminderingsoorzaak.uitgesloten (o : Verminderingsoorzaak) : Bool :=
  o.prijsdaling || o.toerekenbaar || o.voorkombaar || o.verhaalbaar

/-- Art. 7:330 lid 1 en 2: de pachter heeft aanspraak op vermindering als ten minste één oorzaak aanleiding geeft en niet onder lid 2 valt. -/
@[artikel "7:330" 1, artikel "7:330" 2]
def art7_330_vermindering (oorzaken : List Verminderingsoorzaak) : Bool :=
  oorzaken.any fun o => o.aanleiding && !o.uitgesloten

/-- Hulpdefinitie voor de termijnen die vervallen "zes maanden na het eindigen van het pachtjaar of het pachtseizoen, waarover de pachtprijs
verschuldigd is" (7:330 lid 3, 7:331 lid 2 en 7:332 lid 2): telt de vordering nog? `einde` is de eerste dag ná het pachtjaar, dus de zes maanden lopen vanaf de dag ervoor. De laatste dag
telt mee (lezing 3 en 4). -/
def vervaltZesMaandenNa (einde vordering : Dag) : Bool :=
  decide (vordering ≤ termijnEindeMaanden (einde - 1) 6)

/-- Art. 7:330 lid 3: de vordering van de pachter vervalt zes maanden na het eindigen van het pachtjaar of pachtseizoen (`einde`, lezing 4). -/
@[artikel "7:330" 3]
def art7_330_lid3_tijdig (einde vordering : Dag) : Bool :=
  vervaltZesMaandenNa einde vordering

/-- **Een oorzaak van lid 2 geeft zelf geen vermindering, maar houdt een andere oorzaak niet tegen.** Hagel die de oogst vernielt en waartegen de pachter zich niet kon verzekeren, telt dus
ook in een jaar waarin de melkprijs daalt. -/
theorem art7_330_lid2_perOorzaak (o : Verminderingsoorzaak) (rest : List Verminderingsoorzaak)
    (h : o.prijsdaling = true ∨ o.toerekenbaar = true ∨ o.voorkombaar = true ∨ o.verhaalbaar = true) :
    art7_330_vermindering (o :: rest) = art7_330_vermindering rest ∧
    art7_330_vermindering [{ buitengewoon := true, opbrengstMinder := true, prijsdaling := true }, { buitengewoon := true, opbrengstMinder := true }] = true := by
  refine ⟨?_, by decide⟩
  rcases h with h | h | h | h <;> simp [art7_330_vermindering, Verminderingsoorzaak.uitgesloten, h]

/-- **Een vordering kan tot en met de laatste dag van de zes maanden na het pachtjaar (lezing 3 en 4).** Na een pachtjaar tot en met 30 september 2026 is dat 31 maart 2027. Na een
pachtseizoen tot en met 28 februari telt heel augustus mee, en na een seizoen tot en met 30 augustus is de laatste dag 28 februari, of 29 februari in een schrikkeljaar. -/
theorem art7_330_lid3_zesMaanden :
    let tijdig (einde vordering : Datum) := art7_330_lid3_tijdig einde.nr vordering.nr
    tijdig ⟨2026, 10, 1⟩ ⟨2027, 3, 31⟩ = true ∧ tijdig ⟨2026, 10, 1⟩ ⟨2027, 4, 1⟩ = false ∧
    tijdig ⟨2026, 3, 1⟩ ⟨2026, 8, 31⟩ = true ∧ tijdig ⟨2026, 3, 1⟩ ⟨2026, 9, 1⟩ = false ∧
    tijdig ⟨2026, 8, 31⟩ ⟨2027, 2, 28⟩ = true ∧ tijdig ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = false ∧
    tijdig ⟨2027, 8, 31⟩ ⟨2028, 2, 29⟩ = true ∧ tijdig ⟨2027, 8, 31⟩ ⟨2028, 3, 1⟩ = false := by
  decide +kernel

/-- **Lid 1 vraagt een buitengewone omstandigheid met een van de twee gevolgen: een lagere opbrengst of gemist genot. Zonder
buitengewone omstandigheden is er geen aanspraak, ook niet bij een lagere opbrengst (lezing 5).** -/
theorem art7_330_lid1_gevallen :
    art7_330_vermindering [{ buitengewoon := true, opbrengstMinder := true }] = true ∧
    art7_330_vermindering [{ buitengewoon := true, genotMist := true }] = true ∧
    art7_330_vermindering [{ opbrengstMinder := true, genotMist := true }] = false ∧
    art7_330_vermindering [{ buitengewoon := true }] = false ∧ art7_330_vermindering [] = false := by
  decide

/-! ## Verhoging van de pachtprijs (art. 7:331 en 7:332) -/

/-- Art. 7:331 lid 1: de verpachter heeft aanspraak op verhoging over een pachtjaar of pachtseizoen waarin de lasten die publiekrechtelijke lichamen
hem hebben opgelegd wegens buitengewone werken, waardoor het bedrijf van de pachter gebaat wordt, aanzienlijk hoger zijn geweest dan
bij het aangaan te verwachten was. Alle vier de feiten moeten gelden. -/
@[artikel "7:331" 1]
def art7_331_lid1_aanspraak (lastenOpgelegd wegensBuitengewoneWerken bedrijfGebaat aanzienlijkHoger : Bool) : Bool :=
  lastenOpgelegd && wegensBuitengewoneWerken && bedrijfGebaat && aanzienlijkHoger

/-- Art. 7:331 lid 2: de vordering van de verpachter vervalt zes maanden na het eindigen van het pachtjaar of pachtseizoen (lezing 3 en 4). -/
@[artikel "7:331" 2]
def art7_331_lid2_tijdig (einde vordering : Dag) : Bool :=
  vervaltZesMaandenNa einde vordering

/-- Art. 7:332 lid 1: de verpachter heeft aanspraak op verhoging over een pachtjaar of pachtseizoen, indien hij voor eigen rekening buitengewone
werken heeft uitgevoerd die het bedrijf van de pachter dermate baten dat een verhoging kan worden verlangd. Zonder 7:332 is er geen aanspraak. -/
@[artikel "7:332" 1]
def art7_332_lid1_aanspraak (r : Pachtregime) (voorEigenRekening buitengewoneWerken dermateGebaat : Bool) : Bool :=
  r.geldt { artikel := 332, lid := some 1 } && voorEigenRekening && buitengewoneWerken && dermateGebaat

/-- Art. 7:332 lid 2: de vordering van de verpachter vervalt zes maanden na het eindigen van het pachtjaar of pachtseizoen (lezing 3 en 4). -/
@[artikel "7:332" 2]
def art7_332_lid2_tijdig (r : Pachtregime) (einde vordering : Dag) : Bool :=
  r.geldt { artikel := 332, lid := some 2 } && vervaltZesMaandenNa einde vordering

/-- **De drie vervaltermijnen van 7:330 lid 3, 7:331 lid 2 en 7:332 lid 2 zijn gelijk: een zelfde laatste dag (lezing 3).** Waar 7:332 niet geldt, is er geen vordering van dat artikel. -/
theorem art7_330_331_332_termijn (r : Pachtregime) (e v : Dag) :
    art7_330_lid3_tijdig e v = art7_331_lid2_tijdig e v ∧
    art7_332_lid2_tijdig r e v = (r.geldt { artikel := 332, lid := some 2 } && art7_331_lid2_tijdig e v) :=
  ⟨rfl, rfl⟩

/-- **Een verhoging vraagt bij 7:331 dat de lasten, de werken, de gebaatheid en de hoogte alle vier gelden. Bij 7:332 vraagt zij eigen
rekening, buitengewone werken en de dermate gebaatheid.** -/
theorem art7_331_332_grondslag (a b c d : Bool) :
    (art7_331_lid1_aanspraak a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) ∧
    (art7_332_lid1_aanspraak .gewoon a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Legt de verpachter op eigen kosten een drainage aan, dan kan hij bij een hectare, bij bieten en onder 7:397 lid 1 geen hogere pachtprijs vorderen.** Bij gewone pacht en voor langer dan zes
jaar wel. -/
theorem art7_332_losLand :
    vijfRegimes.map (art7_332_lid1_aanspraak · true true true) = [true, false, false, false, true] ∧
    vijfRegimes.map (art7_332_lid2_tijdig · (Datum.nr ⟨2026, 10, 1⟩) (Datum.nr ⟨2027, 3, 31⟩)) = [true, false, false, false, true] := by
  decide +kernel

/-! ## Herziening van de tegenprestatie en de pachtprijs (art. 7:333) -/

/-- Art. 7:333 lid 1: de pachtprijs wordt van rechtswege herzien overeenkomstig de wijziging van de regelen krachtens 7:327 lid 1
(`regelGewijzigd`). De verpachter kan, onder schriftelijke mededeling, geheel of ten dele van een verhoging afzien. `verhoging`: de
herziening is een verhoging; `geheelAfgezien`: de verpachter heeft geheel afgezien. Een verlaging gaat altijd door. Bij gedeeltelijk
afzien blijft de herziening bestaan, met een lager bedrag; dat bedrag is invoer en niet gemodelleerd (lezing 7). Zonder 7:333 is er geen herziening. -/
@[artikel "7:333" 1]
def art7_333_lid1_vanRechtswege (r : Pachtregime) (regelGewijzigd verhoging geheelAfgezien schriftelijk : Bool) : Bool :=
  r.geldt { artikel := 333, lid := some 1 } && regelGewijzigd && !(verhoging && geheelAfgezien && schriftelijk)

/-- Art. 7:333 lid 2: binnen een tijdvak van een jaar na de inwerkingtreding van een wijziging van de regelen van 7:327 lid 1 kunnen de
pachter of de verpachter de grondkamer verzoeken de tegenprestatie te herzien. Een verzoek van vóór de inwerkingtreding telt niet, de laatste
dag van het jaar wel (lezing 3). -/
@[artikel "7:333" 2]
def art7_333_lid2_tijdig (r : Pachtregime) (inwerkingWijziging verzoek : Dag) : Bool :=
  r.geldt { artikel := 333, lid := some 2 } && decide (inwerkingWijziging ≤ verzoek) && decide (verzoek ≤ termijnEinde inwerkingWijziging 1)

/-- Art. 7:333 lid 2 en lid 3: de grondkamer herziet de tegenprestatie indien redelijkheid en billijkheid dit verlangen, of gewijzigde
omstandigheden dit rechtvaardigen. Beide zijn open normen (invoer). Lid 2 en 3 zijn altijd samen uitgesloten. -/
@[artikel "7:333" 2, artikel "7:333" 3]
def art7_333_lid2_herziet (r : Pachtregime) (redelijkEnBillijk gewijzigdeOmstandigheden : Bool) : Bool :=
  r.geldt { artikel := 333, lid := some 2 } && (redelijkEnBillijk || gewijzigdeOmstandigheden)

/-- Art. 7:333 lid 3: voor het verstrijken van een pachtperiode van drie jaren kunnen de pachter of de verpachter de grondkamer
verzoeken de tegenprestatie te herzien. `begin` is de eerste dag van die periode; het verzoek moet vóór de eerste dag ná de drie jaar
liggen (lezing 8). -/
@[artikel "7:333" 3]
def art7_333_lid3_verzoek (r : Pachtregime) (begin verzoek : Dag) : Bool :=
  r.geldt { artikel := 333, lid := some 3 } && decide (begin ≤ verzoek) && decide (verzoek < eersteDagNaMaanden begin 36)

/-- Art. 7:333 lid 4, eerste zin: de herziening van lid 1 en 2 gaat in met ingang van het pachtjaar volgend op het pachtjaar waarin de
wijziging in werking is getreden. `aanvang j` is de aanvang van pachtjaar `j`, en `wijzigingPachtjaar` het nummer van dat pachtjaar
(lezing 4 en 10). -/
@[artikel "7:333" 4]
def art7_333_lid4_ingangLid1en2 (aanvang : Nat → Dag) (wijzigingPachtjaar : Nat) : Dag :=
  aanvang (wijzigingPachtjaar + 1)

/-- Art. 7:333 lid 4, tweede zin: de herziening van lid 3 gaat in met ingang van de nieuwe driejarige periode, dat is de eerste dag ná
de vorige periode van drie jaar, die op `begin` begon (lezing 10). -/
@[artikel "7:333" 4]
def art7_333_lid4_ingangLid3 (begin : Dag) : Dag :=
  eersteDagNaMaanden begin 36

/-- **Een wijziging van de regelen leidt van rechtswege tot herziening. Een verhoging die de verpachter geheel en schriftelijk heeft
afgezien, gaat niet door. Gedeeltelijk afzien, of geheel afzien zonder schriftelijke mededeling, laat de herziening bestaan. Een
verlaging gaat altijd door (lezing 7).** -/
theorem art7_333_lid1_vanRechtswege_gevallen :
    art7_333_lid1_vanRechtswege .gewoon true true true true = false ∧
    art7_333_lid1_vanRechtswege .gewoon true true true false = true ∧
    art7_333_lid1_vanRechtswege .gewoon true true false true = true ∧
    art7_333_lid1_vanRechtswege .gewoon true false true true = true ∧
    art7_333_lid1_vanRechtswege .gewoon false true false false = false := by
  decide

/-- **Een verzoek telt vanaf de inwerkingtreding van de wijziging tot en met een jaar later (lezing 3), en na 28 februari 2027 tot en met 29 februari 2028. Zonder een van de twee gronden herziet
de grondkamer niet; één is genoeg.** -/
theorem art7_333_lid2_binnenJaar :
    let tijdig (inwerking verzoek : Datum) := art7_333_lid2_tijdig .gewoon inwerking.nr verzoek.nr
    tijdig ⟨2026, 7, 1⟩ ⟨2026, 6, 30⟩ = false ∧ tijdig ⟨2026, 7, 1⟩ ⟨2026, 7, 1⟩ = true ∧
    tijdig ⟨2026, 7, 1⟩ ⟨2027, 7, 1⟩ = true ∧ tijdig ⟨2026, 7, 1⟩ ⟨2027, 7, 2⟩ = false ∧
    tijdig ⟨2027, 2, 28⟩ ⟨2028, 2, 29⟩ = true ∧ tijdig ⟨2027, 2, 28⟩ ⟨2028, 3, 1⟩ = false ∧
    art7_333_lid2_herziet .gewoon false true = true ∧ art7_333_lid2_herziet .gewoon true false = true ∧ art7_333_lid2_herziet .gewoon false false = false := by
  decide +kernel

/-- **De tegenprestatie valt niet onder 7:326 lid 1, maar onder 7:333 lid 3, en daar gaat het om drie jaar in plaats van een pachttermijn van
zes of twaalf.** Van een pacht van los land die op 1 oktober 2026 begint, kan de prijs tot en met 30 september 2029 worden aangekaart voor de
eerste herziening, andere bepalingen tot en met 30 september 2032. De herziening gaat in ná het verzoek (lezing 9). -/
theorem art7_333_lid3_326_lid1_koppel (r : Pachtregime) (b v : Dag) (h : art7_333_lid3_verzoek r b v = true) :
    v < art7_333_lid4_ingangLid3 b ∧ art7_326_lid1_verzoekMag r v (art7_333_lid4_ingangLid3 b) true = false ∧
    (let begin := Datum.nr ⟨2026, 10, 1⟩
     let eind := art7_325_lid1_eersteDagNa .gewoon { land := true, landbouw := true } begin
     art7_333_lid4_ingangLid3 begin = Datum.nr ⟨2029, 10, 1⟩ ∧ art7_333_lid3_verzoek .gewoon (Datum.nr ⟨2028, 2, 29⟩) (Datum.nr ⟨2031, 2, 28⟩) = true ∧
     art7_333_lid3_verzoek .gewoon begin begin = true ∧ art7_333_lid3_verzoek .gewoon begin (begin - 1) = false ∧
     art7_333_lid3_verzoek .gewoon begin (Datum.nr ⟨2029, 9, 30⟩) = true ∧ art7_333_lid3_verzoek .gewoon begin (Datum.nr ⟨2029, 10, 1⟩) = false ∧
     eind = some (Datum.nr ⟨2032, 10, 1⟩) ∧ eind.any (art7_326_lid1_verzoekMag .gewoon (Datum.nr ⟨2032, 9, 30⟩) · false) = true) := by
  refine ⟨by simp only [art7_333_lid3_verzoek, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2, by simp [art7_326_lid1_verzoekMag], by decide +kernel⟩

/-- **Waar de prijs vrij is, wordt hij ook niet herzien**: niet van rechtswege als de regels wijzigen, en niet op verzoek. Dat is zo bij een hectare, bij bieten en onder 7:397 lid 1, en niet bij
pacht voor langer dan zes jaar. -/
theorem art7_333_losLand :
    let d := Datum.nr ⟨2026, 7, 1⟩
    vijfRegimes.map (art7_333_lid1_vanRechtswege · true false false false) = [true, false, false, false, true] ∧
    vijfRegimes.map (art7_333_lid2_tijdig · d d) = [true, false, false, false, true] ∧
    vijfRegimes.map (art7_333_lid2_herziet · true true) = [true, false, false, false, true] ∧
    vijfRegimes.map (art7_333_lid3_verzoek · d d) = [true, false, false, false, true] := by
  decide +kernel

/-- **De herziening van lid 1 en 2 gaat in op het eerste begin van een pachtjaar ná de inwerkingtreding van de wijziging. De wijziging
valt in pachtjaar `j` (`aanvang j ≤ inwerking < aanvang (j + 1)`); de aanvangen van de pachtjaren volgen elkaar in tijd (`aanvang` is
niet-dalend, invoer). Dan ligt de ingang ná de inwerkingtreding, en geen eerder begin van een pachtjaar ná die datum ligt vóór de
ingang (lezing 4 en 10).** -/
theorem art7_333_lid4_naWijziging (aanvang : Nat → Dag) (hMono : ∀ {a b : Nat}, a ≤ b → aanvang a ≤ aanvang b)
    (j : Nat) (inwerking : Dag)
    (hJaar : aanvang j ≤ inwerking ∧ inwerking < aanvang (j + 1)) :
    inwerking < art7_333_lid4_ingangLid1en2 aanvang j ∧
    ∀ k, inwerking < aanvang k → art7_333_lid4_ingangLid1en2 aanvang j ≤ aanvang k := by
  constructor
  · unfold art7_333_lid4_ingangLid1en2
    exact hJaar.2
  · intro k hk
    unfold art7_333_lid4_ingangLid1en2
    rcases Nat.lt_or_ge k (j + 1) with h | h
    · have h1 : aanvang k ≤ aanvang j := hMono (Nat.le_of_lt_succ h)
      have h2 := hJaar.1
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hk) (Nat.lt_irrefl _)
    · exact hMono h

/-! ## Geen 6:258 voor de tegenprestatie en de vergoeding (art. 7:335) -/

/-- Art. 7:335: op grond van artikel 258 van Boek 6 kan geen wijziging van de tegenprestatie dan wel van de vergoeding worden gevorderd. -/
@[artikel "7:335"]
def art7_335_uitgesloten (o : Pachtonderwerp258) : Bool := o == .tegenprestatie || o == .vergoeding

/-- Art. 7:326 lid 4 en 7:335 samen: kan bij pacht een wijziging op grond van art. 6:258 worden gevorderd? `v` is het verzoek uit Boek 6
(lezing 15). -/
@[artikel "7:326" 4, artikel "7:335"]
def pachtwijziging258 (r : Pachtregime) (o : Pachtonderwerp258) (v : Omstandighedenverzoek) : Bool :=
  !art7_326_lid4_uitgesloten r o && !art7_335_uitgesloten o && v.toewijsbaar

/-- **Waar 7:326 geldt, zoals bij gewone pacht, kan de rechter niets wijzigen op grond van 6:258: niet de prijs of de vergoeding (7:335), en ook niet een andere bepaling
(7:326 lid 4), hoe onvoorzien de omstandigheden ook zijn.** Elk van de twee artikelen sluit een ander deel uit. -/
theorem art7_335_geen258 (r : Pachtregime) (hr : r.geldt { artikel := 326, lid := some 4 } = true) (o : Pachtonderwerp258) (v : Omstandighedenverzoek) :
    pachtwijziging258 r o v = false ∧ (art7_326_lid4_uitgesloten r o = !art7_335_uitgesloten o) ∧
    (Omstandighedenverzoek.mk true true true false).toewijsbaar = true := by
  cases o <;> simp [pachtwijziging258, art7_326_lid4_uitgesloten, art7_335_uitgesloten, hr] <;> decide

/-- **Bij een akker van ten hoogste een hectare kan de rechter een andere bepaling dan de prijs wel wijzigen op grond van 6:258.** 7:395 sluit 7:326 uit, maar 7:335 niet: de prijs blijft dus ook daar
buiten bereik. Bij bieten en onder 7:397 kan het voor geen van beide. -/
theorem art7_335_losLand :
    let v := Omstandighedenverzoek.mk true true true false
    vijfRegimes.map (pachtwijziging258 · .andereBepaling v) = [false, true, false, false, false] ∧
    (∀ o ∈ [Pachtonderwerp258.tegenprestatie, .vergoeding], vijfRegimes.map (pachtwijziging258 · o v) = [false, false, false, false, false]) := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
