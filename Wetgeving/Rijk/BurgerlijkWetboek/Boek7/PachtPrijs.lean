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
3. *Vervaldag (7:327 lid 3, 7:330 lid 3, 7:331 lid 2, 7:332 lid 2 en 7:333 lid 2). Twijfel.* Een termijn die "vervalt
   zes maanden na" of "een jaar na" is, telt op de vervaldag zelf niet meer: een verzoek of besluit op die dag is te laat
   of ongeldig, en de dag ervoor telt nog. Andere lezing: de vervaldag is de laatste dag die nog telt.
4. *Pachtjaar (7:330 lid 3, 7:331 lid 2, 7:332 lid 2 en 7:333 lid 4).* "Pachtjaar" is in `boek7.xml` niet gedefinieerd
   (zie lezing 3 van `PachtDuur.lean`). Wij nemen de eerste dag ná het pachtjaar (`eindePachtjaar`) en het nummer van het
   pachtjaar van inwerkingtreding als invoer, zoals in PachtDuur lezing 1. De aanvang van elk pachtjaar is invoer.
5. *Buitengewone omstandigheden (7:330 lid 1).* De tekst koppelt de buitengewone omstandigheden als oorzaak aan beide
   gevallen: een aanzienlijk lagere opbrengst, en het tijdelijk gemist genot. Wij nemen de buitengewone omstandigheden als
   vereiste, en de twee gevallen als alternatief.
6. *Lid 2 (7:330).* Onder b staan twee open normen ("toe te rekenen" en "redelijkerwijs had kunnen voorkomen") die wij
   als alternatief lezen. Elk van de drie onderdelen van lid 2 sluit de vermindering op zich uit.
7. *Afzien van een verhoging (7:333 lid 1). Zekerheid.* De verpachter kan "geheel of ten dele" afzien, en alleen een verhoging;
   een verlaging gaat altijd door. Het model kent alleen geheel afzien (`geheelAfgezien`). Bij gedeeltelijk afzien blijft de
   herziening bestaan, met een lager bedrag. Dat bedrag is invoer en niet gemodelleerd.
8. *Verzoektermijn van drie jaar (7:333 lid 3).* Het verzoek moet vóór de eerste dag ná de periode liggen, zoals 7:326
   lid 1 in `PachtDuur.lean` (lezing 1 daar).
9. *Tegenprestatie: 7:326 lid 1 en 7:333 lid 3.* 7:326 lid 1 sluit de tegenprestatie uit. De herziening daarvan regelt
   7:333 lid 3, met dezelfde termijn; de stelling `art7_333_lid3_326_lid1_koppel` laat dat zien.
10. *Ingang van de herziening (7:333 lid 4).* Lid 1 en 2: het pachtjaar volgend op het pachtjaar van inwerkingtreding van
    de wijziging, zoals 7:322 lid 1 in `PachtDuur.lean`. Lid 3: de eerste dag ná de vorige driejarige periode.
11. *Afwijking en de toets van lid 4 (7:328). Twijfel.* Lid 4 zegt dat de tegenprestatie bij een goedgekeurde afwijking
    "wordt beoordeeld naar de strekking" van 7:327 lid 1 en 2. Het oordeel daarover van de grondkamer is invoer (`beoordeling`).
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
15. *6:258 (7:335).* 7:335 sluit het verzoek op grond van 6:258 uit voor de tegenprestatie en de vergoeding. De vergoeding
    is niet gedefinieerd; of de vordering daarover gaat, is invoer. Over de overige onderdelen zegt 7:335 niets; daar blijft het
    toewijsbaar-oordeel van 6:258 staan. Die onderdelen zijn hier niet gemodelleerd; 7:326 lid 4 (in `PachtDuur.lean`) sluit
    6:258 uit voor de herziening op grond van 7:326.

**Invoer (open normen en besluiten).** De AMvB-grens en de nadere besluiten van de grondkamer (7:327), de open normen van
7:327 lid 2, de bijkomstige verplichtingen (7:328), de buitengewone omstandigheden (7:330 lid 1, 7:331 lid 1 en 7:332 lid 1),
de feiten van lasten en werken (7:331 en 7:332), de open normen van 7:333 lid 2 en 3 (redelijkheid en billijkheid, gewijzigde
omstandigheden), de aanvang van de pachtjaren (lezing 4), en de feiten van het verzoek op grond van 6:258.

**Niet gemodelleerd.** De bedragen van een vermindering, verhoging of herziening: het gaat hier om of er recht is, niet om
hoeveel. Het bedrag bij gedeeltelijk afzien (lezing 7). Het moment waarop de grondkamer een afwijking verleent (7:328 lid 3). De partij
die verzoekt. Wat 7:393 regelt.

**Beperkingen van de stellingen.** `art7_327_319_a_grens` bewijst de verbinding tussen de grens en 7:319 onder a, niet het
bedrag van de grens. De vervaldagen en de verzoektermijnen zijn gemodelleerd zoals de lezingen 3 en 8 zeggen; een andere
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
zelf (lezing 3). `peil` is de dag waarop het besluit wordt getoetst. Het besluit moet ook aan lid 4 voldoen (lezing 2). -/
@[artikel "7:327" 3]
def art7_327_lid3_geldig (inwerking peil : Dag) (goedgekeurd bekendgemaakt : Bool) : Bool :=
  art7_327_lid4_eisen goedgekeurd bekendgemaakt && decide (peil < maandenLater inwerking 12)

/-- Art. 7:327 lid 2: de regelen strekken tot pachtprijzen in een redelijke verhouding tot de bedrijfsuitkomsten bij een behoorlijke
bedrijfsvoering, met dien verstande dat de redelijke belangen van de verpachter mede in acht worden genomen. Beide zijn open
normen (invoer). Het oordeel van 7:328 lid 4 gaat naar deze strekking; het oordeel zelf is invoer. -/
@[artikel "7:327" 2]
def art7_327_lid2_strekking (redelijkeVerhouding verpachterMeegewogen : Bool) : Bool :=
  redelijkeVerhouding && verpachterMeegewogen

/-- Art. 7:327 lid 1 en lid 3: de hoogst toelaatbare pachtprijs, de grens die 7:319 lid 1 onder a gebruikt. `amvb` is de grens van
de AMvB-regelen (invoer). `besluit` is een nader besluit van de grondkamer, met de feiten van `art7_327_lid3_geldig`. Is het besluit
geldig, dan is de grens de lagere van die twee (lezing 1); anders geldt de AMvB-grens. -/
@[artikel "7:327" 1, artikel "7:327" 3]
def art7_327_lid1_grens (amvb : Nat) (besluit : Option Nat) (inwerking peil : Dag) (goedgekeurd bekendgemaakt : Bool) : Nat :=
  match besluit with
  | some g => if art7_327_lid3_geldig inwerking peil goedgekeurd bekendgemaakt then min amvb g else amvb
  | none => amvb

/-- **De grens van 7:327 is de grens die 7:319 lid 1 onder a gebruikt. Een pachtprijs boven de grens weigert de grondkamer, ook met
een geldig nader besluit. Een besluit boven de AMvB-grens, of een besluit dat niet geldig is, verandert niets (lezing 1 en 2).
Precies op de grens gaat het goed.** -/
theorem art7_327_319_a_grens :
    let v : Goedkeuringsvraag := { waarde := 95, hoogsteToegelaten := 0 }
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens 100 none 0 0 true true } = false ∧
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens 100 (some 90) 0 0 true true } = true ∧
    art7_319_lid1_a { v with waarde := 90, hoogsteToegelaten := art7_327_lid1_grens 100 (some 90) 0 0 true true } = false ∧
    art7_319_lid1_a { v with hoogsteToegelaten := art7_327_lid1_grens 100 (some 90) 0 0 false true } = false ∧
    art7_319_lid1_a { v with waarde := 120, hoogsteToegelaten := art7_327_lid1_grens 100 (some 150) 0 0 true true } = true := by
  decide

/-- **Een besluit van de grondkamer telt niet op de vervaldag zelf, en niet zonder goedkeuring of bekendmaking (lezing 2 en 3).** -/
theorem art7_327_lid3_lid4_eisen :
    art7_327_lid3_geldig 0 (maandenLater 0 12 - 1) true true = true ∧
    art7_327_lid3_geldig 0 (maandenLater 0 12) true true = false ∧
    art7_327_lid3_geldig 0 0 false true = false ∧
    art7_327_lid3_geldig 0 0 true false = false := by
  decide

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

/-- Art. 7:328 lid 1: als tegenprestatie kan slechts een pachtprijs worden bedongen, met of zonder bijkomstige verplichtingen. -/
@[artikel "7:328" 1]
def art7_328_lid1_tegenprestatie (t : PachtTegenprestatie) : Bool :=
  t.pachtprijs && !t.anders

/-- Art. 7:328 lid 2: als pachtprijs kan slechts een bedrag worden bedongen dat uitsluitend naar tijdruimte is bepaald, niet van de
prijs van produkten of andere factoren afhankelijk is gesteld, en in Nederlands geld is. De drie eisen gelden samen (lezing 12). -/
@[artikel "7:328" 2]
def art7_328_lid2_vorm (v : Pachtprijsvorm) : Bool :=
  v.naarTijdruimte && v.nietAfhankelijk && v.inNederlandsGeld

/-- Art. 7:328 lid 3: de grondkamer kan, hetzij vóór het aangaan op verzoek van een der partijen, hetzij bij de toetsing, afwijking
van lid 1 en 2 goedkeuren. `verleend` is het besluit van de grondkamer (invoer). -/
@[artikel "7:328" 3]
def art7_328_lid3_afwijking (opVerzoekVoorAangaan bijDeToetsing verleend : Bool) : Bool :=
  (opVerzoekVoorAangaan || bijDeToetsing) && verleend

/-- Art. 7:328 lid 4: heeft de grondkamer zulk een goedkeuring verleend, dan wordt de tegenprestatie beoordeeld naar de strekking
van 7:327 lid 1 en 2. Het oordeel daarover van de grondkamer is invoer (`beoordeling`; lezing 11). Zonder afwijking gelden lid 1
en 2 (lezing 11: een afwijking vervangt die toets). -/
@[artikel "7:328" 4]
def art7_328_lid4_toegelaten (t : PachtTegenprestatie) (afwijking beoordeling : Bool) : Bool :=
  if afwijking then beoordeling else art7_328_lid1_tegenprestatie t && art7_328_lid2_vorm t.vorm

/-- **Elk van de drie eisen van de vorm is een zelfstandige grond om af te vallen (lezing 12).** -/
theorem art7_328_lid2_cumulatief :
    art7_328_lid2_vorm ⟨false, true, true⟩ = false ∧ art7_328_lid2_vorm ⟨true, false, true⟩ = false ∧
    art7_328_lid2_vorm ⟨true, true, false⟩ = false ∧ art7_328_lid2_vorm ⟨true, true, true⟩ = true := by
  decide

/-- **Naast de pachtprijs iets anders bedingen maakt de tegenprestatie ongeldig, ook met een goede vorm. Een vorm die niet deugt, is
alleen toegelaten met een goedgekeurde afwijking; dan telt het oordeel naar de strekking, niet de vorm (lezing 11 en 13).** -/
theorem art7_328_lid1_2_4 (b : Bool) :
    art7_328_lid4_toegelaten { pachtprijs := true, anders := true, vorm := ⟨true, true, true⟩ } false b = false ∧
    art7_328_lid4_toegelaten { pachtprijs := true, vorm := ⟨true, false, true⟩ } false b = false ∧
    art7_328_lid4_toegelaten { pachtprijs := true, vorm := ⟨true, false, true⟩ } (art7_328_lid3_afwijking true false true) b = b := by
  cases b <;> decide

/-- **Een goedgekeurde afwijking vervangt de toets van lid 1 en 2 door het oordeel naar de strekking. Zonder afwijking geldt die toets
(lezing 11).** -/
theorem art7_328_lid4_vervangt (t : PachtTegenprestatie) (beoordeling : Bool) :
    art7_328_lid4_toegelaten t true beoordeling = beoordeling ∧
    art7_328_lid4_toegelaten t false beoordeling = (art7_328_lid1_tegenprestatie t && art7_328_lid2_vorm t.vorm) := by
  constructor <;> simp [art7_328_lid4_toegelaten]

/-- **Een afwijking kan alleen op verzoek van een partij vóór het aangaan, of bij de toetsing, en alleen als de grondkamer haar goedkeurt.** -/
theorem art7_328_lid3_eisen :
    art7_328_lid3_afwijking false false true = false ∧ art7_328_lid3_afwijking true false false = false ∧
    art7_328_lid3_afwijking false true true = true := by
  decide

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
Die artikelen staan niet in Lean; zie de `vereist`-regels hieronder. -/
@[artikel "7:329"]
def art7_329_bedingGedekt (regime : Option Lastenregime329) (tenDele : Bool) : Bool :=
  regime.isSome && tenDele

vereist Omgevingswet art "12.3" voor art7_329_bedingGedekt omdat "landinrichting op grond van de Omgevingswet (de regeling die 7:329 noemt)"
vereist Omgevingswet art "13.9" voor art7_329_bedingGedekt omdat "kosten van herverkaveling en de omslag over de eigenaren: lasten die de verpachter als eigenaar kan treffen"

/-- **Een beding dat lasten volledig bij de pachter legt, valt niet onder 7:329. Een last uit een andere regeling valt er ook niet
onder (lezing 14).** -/
theorem art7_329_tenDele :
    art7_329_bedingGedekt (some Lastenregime329.reconstructie) true = true ∧
    art7_329_bedingGedekt (some Lastenregime329.landinrichting) false = false ∧
    art7_329_bedingGedekt none true = false := by
  decide

/-! ## Vermindering van de pachtprijs (art. 7:330) -/

/-- De feiten over een pachtjaar of pachtseizoen die 7:330 toetst. De open normen zijn invoer. -/
structure Verminderingsfeiten where
  /-- Buitengewone omstandigheden (open norm). -/
  buitengewoon : Bool
  /-- De opbrengst van het bedrijf is aanzienlijk minder geweest dan bij het aangaan te verwachten was. -/
  opbrengstMinder : Bool
  /-- De pachter heeft tijdelijk het genot van het gepachte geheel of een deel moeten missen. -/
  genotMist : Bool
  /-- Lid 2 onder a: een verlaging van de prijs van de voortbrengselen van het bedrijf. -/
  prijsdaling : Bool
  /-- Lid 2 onder b: omstandigheden die aan de pachter zijn toe te rekenen. -/
  toerekenbaar : Bool
  /-- Lid 2 onder b: omstandigheden waarvan de pachter de gevolgen door verzekering of op andere wijze redelijkerwijs had kunnen
  voorkomen. -/
  voorkombaar : Bool
  /-- Lid 2 onder c: schade die de pachter op een ander kan verhalen. -/
  verhaalbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 7:330 lid 1: de pachter heeft aanspraak op vermindering over een pachtjaar waarin tengevolge van buitengewone omstandigheden
de opbrengst aanzienlijk minder is geweest, of de pachter tijdelijk het genot heeft moeten missen (lezing 5). -/
@[artikel "7:330" 1]
def art7_330_lid1_aanspraak (f : Verminderingsfeiten) : Bool :=
  f.buitengewoon && (f.opbrengstMinder || f.genotMist)

/-- Art. 7:330 lid 2: tot vermindering geven geen aanleiding een prijsdaling, een omstandigheid die aan de pachter is toe te rekenen
of die hij had kunnen voorkomen, en schade die hij op een ander kan verhalen (lezing 6). `true` als een van die gevallen zich
voordoet. -/
@[artikel "7:330" 2]
def art7_330_lid2_uitgesloten (f : Verminderingsfeiten) : Bool :=
  f.prijsdaling || (f.toerekenbaar || f.voorkombaar) || f.verhaalbaar

/-- Lid 1 en lid 2 samen: er is vermindering als er aanspraak is en geen van de gevallen van lid 2 zich voordoet. -/
def art7_330_vermindering (f : Verminderingsfeiten) : Bool :=
  art7_330_lid1_aanspraak f && !art7_330_lid2_uitgesloten f

/-- Hulpdefinitie voor de termijnen die vervallen "zes maanden na het eindigen van het pachtjaar" (7:330 lid 3, 7:331 lid 2 en
7:332 lid 2): een verzoek of vordering telt als het vóór de vervaldag ligt (lezing 3 en 4). -/
def vervaltZesMaandenNa (einde verzoek : Dag) : Bool :=
  decide (verzoek < maandenLater einde 6)

/-- Art. 7:330 lid 3: de vordering van de pachter vervalt zes maanden na het eindigen van het pachtjaar (`eindePachtjaar`,
lezing 4). -/
@[artikel "7:330" 3]
def art7_330_lid3_tijdig (eindePachtjaar vordering : Dag) : Bool :=
  vervaltZesMaandenNa eindePachtjaar vordering

/-- **Een prijsdaling, een omstandigheid die aan de pachter is toe te rekenen of die hij kon voorkomen, of schade die op een ander
verhaalbaar is, sluit de vermindering uit, ook bij buitengewone omstandigheden (lezing 6).** -/
theorem art7_330_lid2_sluitUit (f : Verminderingsfeiten)
    (h : f.prijsdaling = true ∨ f.toerekenbaar = true ∨ f.voorkombaar = true ∨ f.verhaalbaar = true) :
    art7_330_vermindering f = false := by
  rcases h with h | h | h | h <;>
    simp [art7_330_vermindering, art7_330_lid1_aanspraak, art7_330_lid2_uitgesloten, h]

/-- **Een vordering telt tot de dag vóór de vervaldag, zes maanden na het eindigen van het pachtjaar. Op de vervaldag zelf telt zij
niet meer (lezing 3 en 4).** -/
theorem art7_330_lid3_zesMaanden :
    art7_330_lid3_tijdig 0 (maandenLater 0 6 - 1) = true ∧ art7_330_lid3_tijdig 0 (maandenLater 0 6) = false := by
  decide

/-- **Lid 1 vraagt buitengewone omstandigheden, en daarnaast een van de twee gevallen: een lagere opbrengst of gemist genot. Zonder
buitengewone omstandigheden is er geen aanspraak, ook niet bij een lagere opbrengst (lezing 5).** -/
theorem art7_330_lid1_gevallen :
    art7_330_lid1_aanspraak ⟨true, true, false, false, false, false, false⟩ = true ∧
    art7_330_lid1_aanspraak ⟨true, false, true, false, false, false, false⟩ = true ∧
    art7_330_lid1_aanspraak ⟨false, true, true, false, false, false, false⟩ = false ∧
    art7_330_lid1_aanspraak ⟨true, false, false, false, false, false, false⟩ = false := by
  decide

/-! ## Verhoging van de pachtprijs (art. 7:331 en 7:332) -/

/-- Art. 7:331 lid 1: de verpachter heeft aanspraak op verhoging over een pachtjaar waarin de lasten die publiekrechtelijke lichamen
hem hebben opgelegd wegens buitengewone werken, waardoor het bedrijf van de pachter gebaat wordt, aanzienlijk hoger zijn geweest dan
bij het aangaan te verwachten was. Alle vier de feiten moeten gelden. -/
@[artikel "7:331" 1]
def art7_331_lid1_aanspraak (lastenOpgelegd wegensBuitengewoneWerken bedrijfGebaat aanzienlijkHoger : Bool) : Bool :=
  lastenOpgelegd && wegensBuitengewoneWerken && bedrijfGebaat && aanzienlijkHoger

/-- Art. 7:331 lid 2: de vordering van de verpachter vervalt zes maanden na het eindigen van het pachtjaar (lezing 3 en 4). -/
@[artikel "7:331" 2]
def art7_331_lid2_tijdig (eindePachtjaar vordering : Dag) : Bool :=
  vervaltZesMaandenNa eindePachtjaar vordering

/-- Art. 7:332 lid 1: de verpachter heeft aanspraak op verhoging over een pachtjaar, indien hij voor eigen rekening buitengewone
werken heeft uitgevoerd die het bedrijf van de pachter dermate baten dat een verhoging kan worden verlangd. -/
@[artikel "7:332" 1]
def art7_332_lid1_aanspraak (voorEigenRekening buitengewoneWerken dermateGebaat : Bool) : Bool :=
  voorEigenRekening && buitengewoneWerken && dermateGebaat

/-- Art. 7:332 lid 2: de vordering van de verpachter vervalt zes maanden na het eindigen van het pachtjaar (lezing 3 en 4). -/
@[artikel "7:332" 2]
def art7_332_lid2_tijdig (eindePachtjaar vordering : Dag) : Bool :=
  vervaltZesMaandenNa eindePachtjaar vordering

/-- **De drie vervaltermijnen van 7:330 lid 3, 7:331 lid 2 en 7:332 lid 2 zijn gelijk: een zelfde vervaldag (lezing 3).** -/
theorem art7_330_331_332_termijn (e v : Dag) :
    art7_330_lid3_tijdig e v = art7_331_lid2_tijdig e v ∧ art7_331_lid2_tijdig e v = art7_332_lid2_tijdig e v :=
  ⟨rfl, rfl⟩

/-- **Een verhoging vraagt bij 7:331 dat de lasten, de werken, de gebaatheid en de hoogte alle vier gelden. Bij 7:332 vraagt zij eigen
rekening, buitengewone werken en de dermate gebaatheid.** -/
theorem art7_331_332_grondslag :
    art7_331_lid1_aanspraak true true true true = true ∧ art7_331_lid1_aanspraak true true true false = false ∧
    art7_332_lid1_aanspraak true true true = true ∧ art7_332_lid1_aanspraak false true true = false := by
  decide

/-! ## Herziening van de tegenprestatie en de pachtprijs (art. 7:333) -/

/-- Art. 7:333 lid 1: de pachtprijs wordt van rechtswege herzien overeenkomstig de wijziging van de regelen krachtens 7:327 lid 1
(`regelGewijzigd`). De verpachter kan, onder schriftelijke mededeling, geheel of ten dele van een verhoging afzien. `verhoging`: de
herziening is een verhoging; `geheelAfgezien`: de verpachter heeft geheel afgezien. Een verlaging gaat altijd door. Bij gedeeltelijk
afzien blijft de herziening bestaan, met een lager bedrag; dat bedrag is invoer en niet gemodelleerd (lezing 7). -/
@[artikel "7:333" 1]
def art7_333_lid1_vanRechtswege (regelGewijzigd verhoging geheelAfgezien schriftelijk : Bool) : Bool :=
  regelGewijzigd && !(verhoging && geheelAfgezien && schriftelijk)

/-- Art. 7:333 lid 2: binnen een tijdvak van een jaar na de inwerkingtreding van een wijziging van de regelen van 7:327 lid 1 kunnen de
pachter of de verpachter de grondkamer verzoeken de tegenprestatie te herzien. De vervaldag van dat jaar telt niet mee (lezing 3). -/
@[artikel "7:333" 2]
def art7_333_lid2_tijdig (inwerkingWijziging verzoek : Dag) : Bool :=
  decide (verzoek < maandenLater inwerkingWijziging 12)

/-- Art. 7:333 lid 2 en lid 3: de grondkamer herziet de tegenprestatie indien redelijkheid en billijkheid dit verlangen, of gewijzigde
omstandigheden dit rechtvaardigen. Beide zijn open normen (invoer). -/
@[artikel "7:333" 2, artikel "7:333" 3]
def art7_333_lid2_herziet (redelijkEnBillijk gewijzigdeOmstandigheden : Bool) : Bool :=
  redelijkEnBillijk || gewijzigdeOmstandigheden

/-- Art. 7:333 lid 3: voor het verstrijken van een pachtperiode van drie jaren kunnen de pachter of de verpachter de grondkamer
verzoeken de tegenprestatie te herzien. `eersteDagNa` is de eerste dag ná die periode; het verzoek moet vóór die dag liggen (lezing 8). -/
@[artikel "7:333" 3]
def art7_333_lid3_verzoek (eersteDagNa verzoek : Dag) : Bool :=
  decide (verzoek < eersteDagNa)

/-- Art. 7:333 lid 4, eerste zin: de herziening van lid 1 en 2 gaat in met ingang van het pachtjaar volgend op het pachtjaar waarin de
wijziging in werking is getreden. `aanvang j` is de aanvang van pachtjaar `j`, en `wijzigingPachtjaar` het nummer van dat pachtjaar
(lezing 4 en 10). -/
@[artikel "7:333" 4]
def art7_333_lid4_ingangLid1en2 (aanvang : Nat → Dag) (wijzigingPachtjaar : Nat) : Dag :=
  aanvang (wijzigingPachtjaar + 1)

/-- Art. 7:333 lid 4, tweede zin: de herziening van lid 3 gaat in met ingang van de nieuwe driejarige periode, dat is de eerste dag ná
de vorige periode (lezing 10). -/
@[artikel "7:333" 4]
def art7_333_lid4_ingangLid3 (eersteDagNa : Dag) : Dag :=
  eersteDagNa

/-- **Een wijziging van de regelen leidt van rechtswege tot herziening. Een verhoging die de verpachter geheel en schriftelijk heeft
afgezien, gaat niet door. Gedeeltelijk afzien, of geheel afzien zonder schriftelijke mededeling, laat de herziening bestaan. Een
verlaging gaat altijd door (lezing 7).** -/
theorem art7_333_lid1_vanRechtswege_gevallen :
    art7_333_lid1_vanRechtswege true true true true = false ∧
    art7_333_lid1_vanRechtswege true true true false = true ∧
    art7_333_lid1_vanRechtswege true true false true = true ∧
    art7_333_lid1_vanRechtswege true false true true = true ∧
    art7_333_lid1_vanRechtswege false true false false = false := by
  decide

/-- **Een verzoek binnen een jaar kan de grondkamer honoreren; op de vervaldag en later niet meer. Zonder de gronden herziet zij niet
(lezing 3).** -/
theorem art7_333_lid2_binnenJaar :
    art7_333_lid2_tijdig 0 (maandenLater 0 12 - 1) = true ∧ art7_333_lid2_tijdig 0 (maandenLater 0 12) = false ∧
    art7_333_lid2_herziet false true = true ∧ art7_333_lid2_herziet false false = false := by
  decide

/-- **De tegenprestatie valt niet onder 7:326 lid 1, maar onder 7:333 lid 3. Het verzoek over de tegenprestatie is tijdig in dezelfde
gevallen als 7:326 lid 1 voor de andere bepalingen zou zijn, en de herziening gaat in ná dat verzoek (lezing 9).** -/
theorem art7_333_lid3_326_lid1_koppel (e v : Dag) :
    art7_326_lid1_verzoekMag v e true = false ∧
    art7_333_lid3_verzoek e v = art7_326_lid1_verzoekMag v e false ∧
    (art7_333_lid3_verzoek e v = true → v < art7_333_lid4_ingangLid3 e) := by
  refine ⟨by simp [art7_326_lid1_verzoekMag], ?_, ?_⟩
  · simp [art7_333_lid3_verzoek, art7_326_lid1_verzoekMag]
  · intro h
    unfold art7_333_lid4_ingangLid3
    unfold art7_333_lid3_verzoek at h
    exact of_decide_eq_true h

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

/-- Art. 7:335: op grond van artikel 258 van Boek 6 kan geen wijziging van de tegenprestatie dan wel van de vergoeding worden
gevorderd. `overTegenprestatieOfVergoeding`: de vordering gaat over die tegenprestatie of vergoeding. `o` is het verzoek op grond van
6:258 uit Boek 6 (lezing 15). -/
@[artikel "7:335"]
def art7_335_vorderbaar (overTegenprestatieOfVergoeding : Bool) (o : Omstandighedenverzoek) : Bool :=
  !overTegenprestatieOfVergoeding && o.toewijsbaar

/-- **Een 6:258-verzoek om de tegenprestatie of de vergoeding te wijzigen, is niet vorderbaar, ook als het in alle andere opzichten
toewijsbaar is. Over de overige onderdelen zegt 7:335 niets; daar blijft het toewijsbaar-oordeel staan (lezing 15).** -/
theorem art7_335_tegenprestatie :
    art7_335_vorderbaar true (Omstandighedenverzoek.mk true true true false) = false ∧
    (Omstandighedenverzoek.mk true true true false).toewijsbaar = true ∧
    art7_335_vorderbaar false (Omstandighedenverzoek.mk true true true false) = true := by
  decide

end Wetgeving.BurgerlijkWetboek
