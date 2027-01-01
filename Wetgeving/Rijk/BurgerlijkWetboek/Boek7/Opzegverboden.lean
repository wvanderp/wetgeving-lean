import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidConcurrentie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOpgaveWijziging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidPolitiekVerlof
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ontslaggronden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OpzegverbodMedezeggenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OvergangOnderneming

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de opzegverboden (art. 7:670 en 7:670a lid 2 tot en met 4)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Lid 1 en 11 staan in `OpzegverbodZiekte.lean`, met art. 7:670a lid 1; lid 4, 10, 12 en 13 in `OpzegverbodMedezeggenschap.lean`; lid 8 in `OvergangOnderneming.lean`. Hier komen zij samen: `Opzegfeiten.verboden` geeft alle verboden die op een dag gelden, `Opzeggeval.resterend` wat daarvan
overblijft na art. 7:670a. Lid 1 tot en met 4 en 10 verbieden opzegging *gedurende* een toestand, om welke reden dan ook; lid 5 tot en met 9 verbieden opzegging *wegens* iets. `Opzegverbod.gedurendeLid` maakt dat verschil, ook voor verboden in andere wetten. Het herroepen van de instemming
(art. 7:670a lid 5 tot en met 8) staat in `OpzeggingMetInstemming.lean`, het gevolg van een verboden opzegging in art. 7:681.

**Lezingen.**
1. *Gedurende de zwangerschap (lid 2).* Wie zwangerschapsverlof geniet, is zwanger. Het verbod geldt ook als de werkgever niets wist en geen verklaring heeft; over het gevolg van het uitblijven van een verklaring zegt lid 2 niets.
2. *Na werkhervatting, zes weken (lid 2).* De zes weken lopen vanaf het einde van het bevallingsverlof of van de ziekte door zwangerschap of bevalling die daarop aansluit, ook als zij later weer begint. Ziekteperioden die zonder onderbreking op elkaar volgen en allemaal door zwangerschap of bevalling komen, zijn samen één periode. Beschermd is zij vanaf de dag waarop zij weer werkt. Andere lezing: de zes weken lopen vanaf die dag.
3. *Verlof in delen (lid 2).* Na elk deel van het bevallingsverlof lopen zes weken. Andere lezing: alleen na het laatste deel.
4. *Wegens (lid 5 tot en met 9).* Het verbod geldt als de verboden reden een van de redenen van de opzegging is. Andere lezing: alleen als zij de doorslag gaf.
5. *Geldend maakt (lid 9).* Alleen de werknemer die zelf om zijn recht vraagt. Wie een collega bijstond of een klacht indiende, beschermt alleen het benadelingsverbod van het artikel zelf (`art7_670_lid9_smaller`).
6. *De zondag (lid 9).* De wet noemt de instemming voor een bijzonder geval en die voor 40 of meer zondagen. Wie weigert op een zondag te werken terwijl hij dat heeft bedongen, heeft die bescherming niet.
7. *Naar aard en strekking vergelijkbaar.* Art. 21 Wet op de ondernemingsraden en dezelfde regels in andere wetten verbieden nadeel *uit hoofde van* een functie. Naar hun aard lijken zij op lid 5 tot en met 9, zodat art. 7:670a hen niet opzijzet. Andere lezing: naar hun strekking lijken zij op lid 4 en 10.
8. *Het verlof (7:670a lid 2 onder d en lid 3 onder a).* "met dien verstande dat de opzegging niet kan betreffen": zolang een werkneemster zwangerschaps- of bevallingsverlof geniet, werkt de uitzondering voor haar niet. De partner met verlof volgens art. 3:1a Wet arbeid en zorg heeft die bescherming niet.
9. *Verband (7:670a lid 2 onder e).* Dat wordt per verbod bekeken. Andere lezing: houdt de opzegging met één verbod verband, dan blijven zij allemaal gelden.
10. *Ten minste 26 weken op de arbeidsplaats (7:670a lid 3).* 182 dagen, geteld tot de dag van opzegging.
11. *Op staande voet (7:670a lid 2 onder c).* De verboden vervallen alleen als aan art. 7:677 lid 1 is voldaan. Andere lezing: het is genoeg dat de werkgever zich daarop beroept.
12. *Afwijken (lid 14).* De werknemer mag meer bescherming krijgen dan lid 3 geeft, in elke vorm. Andere lezing: ook dat kan alleen collectief. Van de andere leden kan niet ten nadele worden afgeweken; dat volgt uit hun strekking (art. 3:40 lid 2).
13. *Verlof voor een deel van de vergadering (lid 6).* Wie langer wegblijft dan zijn verlof duurt, had voor de rest geen verlof en is niet beschermd. Andere lezing: wie voor een deel verlof heeft, kan om die vergadering nooit worden opgezegd.
14. *Een andere regeling (lid 6 met 7:643 lid 4).* Heeft een raadslid uit zo'n groep verlof, door die regeling zelf of door een afspraak met zijn werkgever, dan heeft hij "daarvoor verlof" voor een vergadering die art. 7:643 lid 1 noemt, en is hij beschermd. Andere lezing: art. 7:643 blijft voor die groep buiten toepassing, dus is het geen "vergadering als bedoeld in artikel 643".
   De tweede zin van lid 6 helpt deze groep niet: zij gaat over de tijd tot "de rechter omtrent het verlof" beschikt, en die weg geeft alleen art. 7:643 lid 2, dat voor de groep buiten toepassing blijft; anders zou de bescherming zonder verlof nooit eindigen. Andere lezing: zij geldt ook als partijen het oneens zijn over verlof volgens de andere regeling, tot een rechter daarover beslist.

**Invoer.** Waarom de werkgever opzegt. De Wet arbeid en zorg, de Wet flexibel werken en de Wet arbeidsvoorwaarden gedetacheerde werknemers in de Europese Unie staan niet in Lean.
Verboden op onderscheid, zoals art. 8 van de Algemene wet gelijke behandeling, noemt art. 7:681 lid 1 apart onder c; zij zijn hier geen opzegverbod.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Medezeggenschapsrol art21_verboden)
open Arbeidsomstandighedenwet (Bijstandspositie)

/-! ## Zwangerschap en bevalling (art. 7:670 lid 2) -/

/-- Van wie een verklaring over de zwangerschap komt. -/
@[artikel "7:670" 2]
inductive Zwangerschapsverklaarder where
  | arts | verloskundige | ander
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 2, tweede zin: voldoet wat de werkneemster gaf aan wat de werkgever "kan … verlangen"? `verlangd`: hij heeft erom gevraagd. -/
@[artikel "7:670" 2]
def art7_670_lid2_gestaafd (verlangd : Bool) (verklaring : Option Zwangerschapsverklaarder) : Bool := !verlangd || verklaring == some .arts || verklaring == some .verloskundige

/-- **Vraagt de werkgever bewijs van de zwangerschap, dan is een briefje van een arts of verloskundige genoeg**, en een zelftest niet. Vraagt hij niets, dan hoeft zij niets te laten zien. -/
theorem art7_670_lid2_briefje : [some .arts, some .verloskundige, some .ander, none].map (art7_670_lid2_gestaafd true) = [true, true, false, false] ∧ art7_670_lid2_gestaafd false none = true := by decide

/-- De laatste dag van de delen van het bevallingsverlof die een einde hebben. -/
@[artikel "7:670" 2]
def Kraamverlof.einden (v : Kraamverlof) : List Dag := (if v.bevallen.isSome then v.totEnMet.toList else []) ++ v.later.map (·.2)

/-- Art. 7:670 lid 2: de laatste dag van de ongeschiktheid door bevalling of zwangerschap die aansluit op verlof dat op dag `einde` eindigde; zonder zulke ongeschiktheid `einde` zelf. Stukken die op elkaar aansluiten, zijn samen één periode. -/
@[artikel "7:670" 2]
def Ziekteverloop.eindeNaVerlof (z : Ziekteverloop) (verlof : Kraamverlof) (einde op : Dag) : Dag :=
  (z.stukken op).foldl (fun tot s => if s.van == tot + 1 && s.telt && s.oorzaak == .zwangerschapNaVerlof verlof.van then s.tot else tot) einde

/-- Art. 7:670 lid 2, derde zin: valt dag `op` na de werkhervatting in de zes weken na het verlof of de aansluitende ongeschiktheid? `hervat`: de dagen waarop zij het werk hervatte. -/
@[artikel "7:670" 2]
def art7_670_lid2_zesWeken (z : Ziekteverloop) (hervat : List Dag) (op : Dag) : Bool :=
  z.verloven.any fun v => v.einden.any fun e => let vanaf := z.eindeNaVerlof v e op
    decide (op ≤ vanaf + zesWekenInDagen) && hervat.any fun h => decide (vanaf < h) && decide (h ≤ op)

/-! ## Redenen waarom niet mag worden opgezegd (art. 7:670 lid 5 tot en met 9) -/

/-- Wat een werknemer met een vereniging van werknemers te maken heeft (art. 7:670 lid 5). -/
@[artikel "7:670" 5]
inductive Vakbondsreden where
  | lidmaatschap
  /-- "het verrichten van of deelnemen aan activiteiten ten behoeve van die vereniging" -/
  | activiteit (inArbeidstijd toestemming : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 5: is opzeggen om deze reden verboden? Niet bij activiteiten "in de arbeidstijd … zonder toestemming van de werkgever". -/
@[artikel "7:670" 5]
def Vakbondsreden.beschermd : Vakbondsreden → Bool
  | .lidmaatschap => true
  | .activiteit inArbeidstijd toestemming => !inArbeidstijd || toestemming

/-- Een werknemer die een vergadering bijwoont (art. 7:670 lid 6). -/
@[artikel "7:670" 6]
structure Vergaderbezoek where
  /-- De functie, de vergadertijd en het verlof volgens art. 7:643 of een afspraak. -/
  verlof : Politiekverlof
  /-- Hoeveel minuten verlof de andere wettelijke regeling van art. 7:643 lid 4 hem zelf geeft, zonder afspraak. Telt alleen voor wie tot die groep hoort. -/
  volgensAndereRegeling : Nat := 0
  /-- Hij heeft om het verlof gevraagd. -/
  gevraagd : Bool := true
  /-- Hoeveel minuten hij ervoor weg was. -/
  afwezig : Nat
  deriving DecidableEq, Repr

/-- Hoeveel minuten verlof hij op dag `op` voor de vergadering heeft; `none`: partijen zijn het oneens en de rechter heeft nog "niet … beschikt". Voor wie onder een andere wettelijke regeling valt, telt wat die geeft en wat is afgesproken, naargelang wat meer is. -/
@[artikel "7:670" 6, artikel "7:643" 2, artikel "7:643" 4]
def Vergaderbezoek.minuten (v : Vergaderbezoek) (op : Dag) : Option Nat :=
  if v.verlof.rijksvergoeding && v.verlof.andereRegelingVolgensWet then some (max v.volgensAndereRegeling (v.verlof.overeenstemming.getD 0)) else v.verlof.verlof op

/-- Art. 7:670 lid 6 met 7:643: is opzegging op dag `op` wegens het bijwonen van de vergadering verboden (lezing 13 en 14)? Hij heeft "daarvoor verlof" voor alle tijd die hij weg was, of de rechter heeft over het gevraagde verlof nog niet beschikt. Het moet een vergadering zijn "als bedoeld in artikel 643", dus voor een functie die dat artikel noemt. -/
@[artikel "7:670" 6, artikel "7:643" 1, artikel "7:643" 2]
def art7_670_lid6_beschermd (v : Vergaderbezoek) (op : Dag) : Bool := v.verlof.functie.geeftVerlof && match v.minuten op with
  | some minuten => decide (0 < minuten) && decide (v.afwezig ≤ minuten)
  | none => v.gevraagd && decide (v.afwezig ≤ v.verlof.vergadertijd)

/-- Verlof volgens de Wet arbeid en zorg. -/
@[artikel "7:670" 7]
inductive Zorgverlofrecht where
  /-- Art. 3:1a lid 1 of 4: het bevallingsverlof van een overleden moeder. -/
  | overgenomenBevallingsverlof
  /-- Art. 3:2. -/
  | adoptie
  /-- Art. 3:2 lid 5: "voor het opnemen van een pleegkind". -/
  | pleegkind
  /-- Art. 4:2. -/
  | geboorte
  /-- Art. 4:2a. -/
  | aanvullendGeboorte
  /-- Hoofdstuk 5. -/
  | kortdurendeZorg
  /-- Hoofdstuk 5. -/
  | langdurendeZorg
  /-- Hoofdstuk 6. -/
  | ouderschap
  /-- Art. 4:1: onder andere bij onvoorziene omstandigheden. -/
  | calamiteit
  /-- Art. 3:1: het eigen zwangerschaps- en bevallingsverlof. -/
  | eigenKraamverlof
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 7: noemt dit lid het verlof? -/
@[artikel "7:670" 7]
def Zorgverlofrecht.genoemd : Zorgverlofrecht → Bool
  | .overgenomenBevallingsverlof | .adoptie | .pleegkind | .geboorte | .aanvullendGeboorte | .kortdurendeZorg | .langdurendeZorg | .ouderschap => true
  | .calamiteit | .eigenKraamverlof => false

/-- Waarom een werknemer niet op zondag wil werken (art. 7:670 lid 9 met 5:6 Arbeidstijdenwet). -/
@[artikel "7:670" 9]
inductive Zondagsweigering where
  /-- Art. 5:6 lid 2, tweede zin: de bedrijfsomstandigheden maken het noodzakelijk en hij stemt "voor dat geval" niet in. -/
  | noodzakelijkWerk
  /-- Art. 5:6 lid 4, tweede zin: werk op "40 of meer zondagen" in 52 weken. -/
  | veertigZondagen
  /-- Zondagswerk dat hij volgens art. 5:6 lid 1 heeft bedongen. -/
  | bedongen
  deriving DecidableEq, Repr

vereist Arbeidstijdenwet art "5:6" lid 2 voor Zondagsweigering omdat "art. 7:670 lid 9: instemming met werk op zondag in een bijzonder geval"
vereist Arbeidstijdenwet art "5:6" lid 4 voor Zondagsweigering omdat "art. 7:670 lid 9: instemming met werk op 40 of meer zondagen"

/-- Art. 7:670 lid 9, eerste zin: is opzeggen wegens deze weigering verboden? -/
@[artikel "7:670" 9]
def Zondagsweigering.beschermd (z : Zondagsweigering) : Bool := z != .bedongen

/-- Een recht dat een werknemer inroept, met het lid waaruit het komt (art. 7:670 lid 9). -/
@[artikel "7:670" 9]
inductive Werknemersrecht where
  /-- Art. 7:611a. -/
  | scholing (lid : Nat)
  /-- Art. 7:628b: onvoorspelbare arbeidstijden. -/
  | voorspelbareTijden
  /-- Art. 7:653a: werken voor anderen. -/
  | nevenwerk (lid : Nat)
  /-- Art. 7:655: de schriftelijke opgave. -/
  | opgave
  /-- Art. 2b Wet flexibel werken. -/
  | flexibelWerken
  /-- Art. 3 Wet arbeidsvoorwaarden gedetacheerde werknemers in de Europese Unie. -/
  | detachering (lid : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 9, tweede zin: noemt dit lid het recht? -/
@[artikel "7:670" 9]
def Werknemersrecht.genoemd : Werknemersrecht → Bool
  | .scholing l => l == 2 || l == 4
  | .nevenwerk l => l == 1
  | .detachering l => l == 2 || l == 3
  | .voorspelbareTijden | .opgave | .flexibelWerken => true

/-- Een reden van een opzegging die art. 7:670 lid 5 tot en met 9 raakt. -/
@[artikel "7:670" 5, artikel "7:670" 6, artikel "7:670" 7, artikel "7:670" 8, artikel "7:670" 9]
inductive Opzegreden where
  /-- Lid 5. `behartigtBelangen`: de vereniging heeft "krachtens haar statuten ten doel … de belangen van de leden als werknemer te behartigen". -/
  | vakbond (behartigtBelangen : Bool) (r : Vakbondsreden)
  /-- Lid 6: hij woont een vergadering bij. -/
  | vergadering (v : Vergaderbezoek)
  /-- Lid 7: hij maakt zijn recht op dit verlof "geldend". -/
  | verlof (r : Zorgverlofrecht)
  /-- Lid 8. `werkzaam`: in de onderneming die overgaat. -/
  | overgang (o : Bedrijfsovergang) (opZeeschip werkzaam : Bool)
  /-- Lid 9, eerste zin. -/
  | zondag (z : Zondagsweigering)
  /-- Lid 9, tweede zin, met de manier waarop hij ervoor opkwam. -/
  | recht (r : Werknemersrecht) (wijze : Opkomwijze)
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 5 tot en met 9: welk lid verbiedt opzegging op dag `op` om deze reden? `none`: geen ervan. -/
@[artikel "7:670" 5, artikel "7:670" 6, artikel "7:670" 7, artikel "7:670" 8, artikel "7:670" 9]
def Opzegreden.verbodenDoorLid (op : Dag) : Opzegreden → Option Nat
  | .vakbond doel r => if doel && r.beschermd then some 5 else none
  | .vergadering v => if art7_670_lid6_beschermd v op then some 6 else none
  | .verlof r => if r.genoemd then some 7 else none
  | .overgang o zeeschip werkzaam => if art7_670_lid8_opzegverbod o zeeschip werkzaam true then some 8 else none
  | .zondag z => if z.beschermd then some 9 else none
  | .recht r wijze => if r.genoemd && wijze == .beroep then some 9 else none

/-- **Lid zijn van een vakbond is geen reden voor ontslag, folderen onder werktijd zonder toestemming kan dat wel zijn.** Een club die niet voor werknemers opkomt, valt er niet onder. -/
theorem art7_670_lid5_vakbond : [Vakbondsreden.lidmaatschap, .activiteit false false, .activiteit true true, .activiteit true false].map (fun r => (Opzegreden.vakbond true r).verbodenDoorLid 0) = [some 5, some 5, some 5, none] ∧
    (Opzegreden.vakbond false .lidmaatschap).verbodenDoorLid 0 = none := by decide

/-- **Een raadslid dat naar de vergadering gaat terwijl de werkgever het verlof betwist, is beschermd tot de rechter heeft beslist**, en daarna alleen zolang hij binnen zijn verlof blijft: met twee uur verlof vier uur wegblijven kan zijn baan kosten. Wie niets vroeg, is niet beschermd. Een Tweede Kamerlid is dat ook niet, zelfs niet
met verlof: zijn functie noemt art. 7:643 niet. Een raadslid voor wie een andere wettelijke regeling geldt, is beschermd als die hem verlof geeft of als hij het heeft afgesproken. Voor een ander telt zo'n regeling niet. -/
theorem art7_670_lid6_vergadering : let p : Politiekverlof := { functie := .lid .gemeenteraad, vergadertijd := 240 }; let uitspraak (n : Nat) := { p with beschikking := some { op := 10, opVerzoekVan := .werknemer, teVergen := n } }
    let v (p : Politiekverlof) (gevraagd : Bool) (afwezig : Nat) (op : Dag) := (Opzegreden.vergadering { verlof := p, gevraagd := gevraagd, afwezig := afwezig }).verbodenDoorLid op
    v { p with overeenstemming := some 240 } true 240 10 = some 6 ∧ v p true 240 10 = some 6 ∧ v p true 241 10 = none ∧ v p false 240 10 = none ∧ v (uitspraak 0) true 240 9 = some 6 ∧ v (uitspraak 0) true 0 10 = none ∧
    v (uitspraak 120) true 120 10 = some 6 ∧ v (uitspraak 120) true 121 10 = none ∧ v (uitspraak 1) true 1 10 = some 6 ∧ v { p with functie := .lid .tweedeKamer, overeenstemming := some 240 } true 240 10 = none ∧
    (let eigen := { p with rijksvergoeding := true, andereRegelingVolgensWet := true }; v { eigen with overeenstemming := some 240 } true 240 10 = some 6 ∧ v eigen true 240 10 = none ∧
      (let w (p : Politiekverlof) (regeling afwezig : Nat) := (Opzegreden.vergadering { verlof := p, volgensAndereRegeling := regeling, afwezig := afwezig }).verbodenDoorLid 10; w eigen 240 240 = some 6 ∧ w eigen 120 121 = none ∧ w eigen 0 1 = none ∧ w { eigen with overeenstemming := some 120 } 240 240 = some 6 ∧ w { eigen with andereRegelingVolgensWet := false, overeenstemming := some 60 } 240 240 = none ∧ w { eigen with functie := .lid .tweedeKamer } 240 240 = none)) := by decide

/-- **Van het verlof hierboven noemt lid 7 alleen het calamiteitenverlof en het eigen zwangerschaps- en bevallingsverlof niet.** Voor het tweede is er lid 2, dat opzegging tijdens dat verlof om welke reden dan ook verbiedt. Wie om een dag vraagt voor een sterfgeval, moet het hebben van andere regels, zoals goed werkgeverschap. -/
theorem art7_670_lid7_calamiteit (r : Zorgverlofrecht) : (Opzegreden.verlof r).verbodenDoorLid 0 = none ↔ r = .calamiteit ∨ r = .eigenKraamverlof := by cases r <;> decide

/-- **Het opzegverbod van lid 9 is smaller dan het verbod om te benadelen.** Wie zelf kosteloze scholing vraagt, is door beide beschermd. Hielp hij een collega of diende hij een klacht in, dan verbiedt art. 7:611a lid 5 wel nadeel, maar lid 9 geen opzegging. Beide noemen dezelfde leden. -/
theorem art7_670_lid9_smaller (l : Nat) (w : Opkomwijze) (r : Bool) : ((Opzegreden.recht (.scholing l) w).verbodenDoorLid 0 = some 9 ↔ art7_611a_lid5.beschermt ⟨w, l, r⟩ = true ∧ w = .beroep) ∧
    (art7_611a_lid5.beschermt ⟨.bijstand, 2, r⟩ = true ∧ (Opzegreden.recht (.scholing 2) .bijstand).verbodenDoorLid 0 = none) := by
  refine ⟨?_, rfl, rfl⟩
  cases w <;> simp [Opzegreden.verbodenDoorLid, Werknemersrecht.genoemd, art7_611a_lid5, Benadelingsverbod.beschermt]
  omega

/-- Het lid waaruit het recht komt, als het ertoe doet. -/
@[artikel "7:670" 9]
def Werknemersrecht.lid : Werknemersrecht → Nat
  | .scholing l | .nevenwerk l | .detachering l => l
  | .voorspelbareTijden | .opgave | .flexibelWerken => 1

/-- Het verbod om te benadelen dat het artikel zelf bij dit recht geeft. `none`: dat staat in een wet die niet in Lean staat. -/
@[artikel "7:670" 9, artikel "7:611a" 5, artikel "7:628b" 4, artikel "7:653a" 2, artikel "7:655" 11]
def Werknemersrecht.benadelingsverbod : Werknemersrecht → Option Benadelingsverbod
  | .scholing _ => some art7_611a_lid5
  | .voorspelbareTijden => some art7_628b_lid4
  | .nevenwerk _ => some art7_653a_lid2
  | .opgave => some (art7_655_lid11 (.arbeid .onbepaald))
  | .flexibelWerken | .detachering _ => none

/-- **Wie om zo'n recht niet mag worden opgezegd, mag er ook niet om worden benadeeld.** Dat geldt voor scholing, voorspelbare werktijden, een bijbaan en de schriftelijke opgave. Andersom niet: wie een collega helpt of klaagt, is alleen tegen benadeling beschermd. -/
theorem art7_670_lid9_binnenBenadeling (r : Werknemersrecht) (v : Benadelingsverbod) (h : r.benadelingsverbod = some v) (w : Opkomwijze) (b : Bool) (op : Dag) :
    ((Opzegreden.recht r w).verbodenDoorLid op = some 9 → v.beschermt ⟨w, r.lid, b⟩ = true) ∧ (r.genoemd = true → v.beschermt ⟨.klacht, r.lid, b⟩ = true ∧ (Opzegreden.recht r .klacht).verbodenDoorLid op = none) := by
  have o : art7_655_lid11 (.arbeid .onbepaald) = ⟨none, [.beroep, .bijstand, .klacht]⟩ := by decide
  cases r <;> simp only [Werknemersrecht.benadelingsverbod, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> cases w <;>
    simp [Opzegreden.verbodenDoorLid, Werknemersrecht.genoemd, Werknemersrecht.lid, Benadelingsverbod.beschermt, art7_611a_lid5, art7_628b_lid4, art7_653a_lid2, o]
  omega

/-- **Nee zeggen tegen extra zondagswerk mag, terugkomen op bedongen zondagswerk kan een baan kosten.** Van de andere rechten telt alleen het genoemde lid. -/
theorem art7_670_lid9_rechten : [Zondagsweigering.noodzakelijkWerk, .veertigZondagen, .bedongen].map (fun z => (Opzegreden.zondag z).verbodenDoorLid 0) = [some 9, some 9, none] ∧
    [Werknemersrecht.scholing 1, .scholing 2, .scholing 3, .scholing 4, .voorspelbareTijden, .nevenwerk 1, .nevenwerk 2, .opgave, .flexibelWerken, .detachering 1, .detachering 2, .detachering 3, .detachering 4].map (·.genoemd) =
      [false, true, false, true, true, true, false, true, true, false, true, true, false] := by decide

/-! ## Verboden in een ander wettelijk voorschrift -/

/-- Waar een melder een vermoeden van een misstand meldde (art. 17e Wet bescherming klokkenluiders). -/
@[artikel "7:670a" 2]
inductive Meldplek where
  | werkgever
  | bevoegdeAutoriteit
  /-- "een bestuursorgaan, dienst of andere bevoegde instantie als bedoeld in artikel 2j" -/
  | andereBevoegdeInstantie
  /-- Bijvoorbeeld de krant of een collega. -/
  | elders
  deriving DecidableEq, Repr

/-- Een bescherming in een andere wet die een opzegging raakt ("een naar aard en strekking vergelijkbaar opzegverbod in een ander wettelijk voorschrift"). -/
@[artikel "7:670a" 2, artikel "7:670a" 4]
inductive Eldersverbod where
  /-- Art. 21 Wet op de ondernemingsraden. -/
  | wor21 (rol : Medezeggenschapsrol) (vanwegeRol : Bool)
  /-- Art. 4 lid 1 en 7 Wet op de Europese ondernemingsraden: een werknemer in Nederland die kandidaat of lid is of was. Het recht van een andere staat mag, als de raad ter omzetting van de richtlijn is ingesteld (`Europeserol.genoemd`): zonder dat is het geen Europese ondernemingsraad. -/
  | weor4 (rol : Europeserol) (vanwegeRol : Bool)
  /-- Art. 3 lid 12 Wet medezeggenschap op scholen: wie kandidaat of lid is of was, wordt "niet uit hoofde van" dat lidmaatschap benadeeld. -/
  | wms3lid12 (uitHoofdeVanRol : Bool)
  /-- Art. 3 lid 13 van die wet: een beëindiging anders dan op eigen verzoek "mag geen verband houden met" kandidaatstelling, lidmaatschap of voormalig lidmaatschap. Enig verband is genoeg. -/
  | wms3lid13 (verbandMetRol : Bool)
  /-- Art. 13 lid 5 Arbeidsomstandighedenwet: benadeeld om een juiste taakuitoefening. -/
  | arbo13 (p : Bijstandspositie)
  /-- Art. 17e Wet bescherming klokkenluiders. `bij`: waar hij meldde; `redelijkeGronden`: hij had die "om aan te nemen dat de gemelde informatie … juist is". Openbaarmaking (art. 17ea), het vermoeden dat nadeel door de melding komt (art. 17eb) en wie een melder bijstaat (art. 17ec) zijn niet gemodelleerd. -/
  | melder17e (bij : Meldplek) (redelijkeGronden vanwegeMelding : Bool)
  /-- Een ander verbod. `gedurendeAls`: het lid van art. 7:670 lid 1 tot en met 4 of 10 waarmee het naar aard en strekking is te vergelijken (oordeel); `none`: het verbiedt opzegging wegens iets. -/
  | ander (gedurendeAls : Option Nat) (geldt : Bool)
  deriving DecidableEq, Repr

vereist WetOpDeEuropeseOndernemingsraden art "4" lid 7 voor Eldersverbod omdat "art. 7:670a lid 2 en 7:681 lid 1 onder b: geen nadeel uit hoofde van de functie"
vereist WetMedezeggenschapOpScholen art "3" lid 12 voor Eldersverbod omdat "art. 7:670a lid 2 en 7:681 lid 1 onder b: geen nadeel uit hoofde van het lidmaatschap"
vereist WetMedezeggenschapOpScholen art "3" lid 13 voor Eldersverbod omdat "art. 7:670a lid 2 en 7:681 lid 1 onder b: geen beëindiging die verband houdt met de medezeggenschapsraad"
vereist WetBeschermingKlokkenluiders art "17e" voor Eldersverbod omdat "art. 7:670a lid 2 en 7:681 lid 1 onder b: geen nadeel voor een melder"

/-- Staat het verbod aan deze opzegging in de weg? -/
@[artikel "7:670a" 2]
def Eldersverbod.geldt : Eldersverbod → Bool
  | .wor21 rol vanwege => art21_verboden rol true vanwege
  | .weor4 rol vanwege => rol.genoemd .eor && vanwege
  | .wms3lid12 uitHoofde => uitHoofde
  | .wms3lid13 verband => verband
  | .arbo13 p => p.benadeeld
  | .melder17e bij gronden vanwege => bij != .elders && gronden && vanwege
  | .ander _ geldt => geldt

/-- Het gevolg dat de andere wet zelf aan een opzegging in strijd met het verbod geeft. Art. 3 lid 13 Wet medezeggenschap op scholen: zij "is nietig". `none`: er is geen strijd, of die wet noemt geen gevolg en art. 7:681 lid 1 onder b beslist (de rechter kan vernietigen). -/
@[artikel "7:670a" 2]
def Eldersverbod.eigenGevolg (v : Eldersverbod) : Option Geldigheid := match v with
  | .wms3lid13 _ => if v.geldt then some .nietig else none
  | _ => none

/-- **Een leraar die deels om zijn werk in de medezeggenschapsraad weg moet, is niet ontslagen: de opzegging is nietig.** Lid 13 vraagt alleen enig verband; lid 12 vraagt nadeel uit hoofde van het lidmaatschap en noemt geen gevolg, net als de andere wetten hier. -/
theorem Eldersverbod.eigenGevolg_wms (v : Eldersverbod) (b : Bool) : (v.eigenGevolg = some .nietig ↔ v = .wms3lid13 true) ∧ (Eldersverbod.wms3lid12 b).eigenGevolg = none ∧ (Eldersverbod.wms3lid12 b).geldt = b ∧ (Eldersverbod.wms3lid13 b).geldt = b := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rcases v with _ | _ | _ | (_ | _) | _ | _ | _ <;> simp [Eldersverbod.eigenGevolg, Eldersverbod.geldt]

/-- Met welk "gedurende"-verbod van art. 7:670 het is te vergelijken (lezing 7). -/
@[artikel "7:670a" 2, artikel "7:670a" 4]
def Eldersverbod.gedurendeAls : Eldersverbod → Option Nat
  | .ander lid _ => lid
  | _ => none

/-! ## Alle verboden samen -/

/-- Een opzegverbod. -/
@[artikel "7:670" 1, artikel "7:670" 2, artikel "7:670" 3, artikel "7:670" 4, artikel "7:670" 5, artikel "7:670" 6, artikel "7:670" 7, artikel "7:670" 8, artikel "7:670" 9, artikel "7:670" 10]
inductive Opzegverbod where
  /-- Art. 7:670, met het nummer van het lid. -/
  | lid (nummer : Nat)
  /-- Een ander wettelijk voorschrift. -/
  | elders (v : Eldersverbod)
  deriving DecidableEq, Repr

/-- Het lid uit "artikel 670, leden 1 tot en met 4 en 10" waar dit verbod bij hoort of naar aard en strekking mee is te vergelijken; `none`: het verbiedt opzegging wegens iets. Art. 7:670a lid 2, 7:671a lid 11 en 7:671b lid 6 gaan alleen over de eerste soort. -/
@[artikel "7:670a" 2, artikel "7:670a" 3, artikel "7:670a" 4]
def Opzegverbod.gedurendeLid (v : Opzegverbod) : Option Nat :=
  (match v with | .lid n => some n | .elders e => e.gedurendeAls).bind fun n => if [1, 2, 3, 4, 10].contains n then some n else none

/-- Wat er over een werknemer bekend is, voor zover een opzegverbod ervan afhangt. -/
@[artikel "7:670" 1, artikel "7:670" 2, artikel "7:670" 3, artikel "7:670" 4, artikel "7:670" 10]
structure Opzegfeiten where
  /-- Ziekte, en ook het zwangerschaps- en bevallingsverlof. -/
  ziekte : Ziekteverloop := {}
  /-- Lid 1 onder b: de dag waarop het UWV of de commissie het verzoek om toestemming kreeg. -/
  verzoekOntvangen : Option Dag := none
  /-- Art. 7:670a lid 1. -/
  weigering : Option Herstelweigering := none
  /-- Lid 2: de tijd waarin zij zwanger is. -/
  zwanger : List Beschermingstijd := []
  /-- Lid 2: de dagen waarop zij na verlof of ziekte het werk hervatte. -/
  hervat : List Dag := []
  /-- Lid 2, slot: verlof van de partner (art. 3:1a lid 1 of 4 Wet arbeid en zorg). -/
  partnerverlof : List Beschermingstijd := []
  /-- Lid 3: de tijd waarin hij verhinderd is door "zijn militaire dienst of vervangende dienst", waarvoor hij als dienstplichtige is opgeroepen. -/
  dienstplicht : List Beschermingstijd := []
  /-- Lid 4 en lid 10 onder a en b. -/
  medezeggenschap : List Medezeggenschapsband := []
  /-- Lid 10 onder c: de functie waarin hij nu werkzaam is. -/
  arbo : Option Arbofunctie := none
  /-- Lid 5 tot en met 9: de redenen van de opzegging. -/
  redenen : List Opzegreden := []
  elders : List Eldersverbod := []
  deriving DecidableEq, Repr

/-- Geniet zij op dag `op` zwangerschaps- of bevallingsverlof "als bedoeld in artikel 3:1 van de Wet arbeid en zorg"? -/
@[artikel "7:670a" 2, artikel "7:670a" 3]
def Opzegfeiten.genietKraamverlof (f : Opzegfeiten) (op : Dag) : Bool := f.ziekte.verloven.any (·.geniet op)

/-- Art. 7:670 lid 2: kan de werkgever op dag `op` niet opzeggen? Tijdens de zwangerschap en het verlof, de zes weken na de werkhervatting, en tijdens het verlof van de partner. -/
@[artikel "7:670" 2]
def art7_670_lid2_verbod (f : Opzegfeiten) (op : Dag) : Bool :=
  f.zwanger.any (·.omvat op) || f.ziekte.verloven.any (fun v => v.geniet op && !v.genietBevallingsverlof op) || f.ziekte.verloven.any (·.genietBevallingsverlof op) ||
    art7_670_lid2_zesWeken f.ziekte f.hervat op || f.partnerverlof.any (·.omvat op)

/-- Art. 7:670: verbiedt dit lid de opzegging op dag `op`? Lid 11 tot en met 14 zijn geen eigen verbod. -/
@[artikel "7:670" 1, artikel "7:670" 2, artikel "7:670" 3, artikel "7:670" 4, artikel "7:670" 5, artikel "7:670" 6, artikel "7:670" 7, artikel "7:670" 8, artikel "7:670" 9, artikel "7:670" 10]
def Opzegfeiten.verbodenDoor (f : Opzegfeiten) (op : Dag) (lid : Nat) : Bool := match lid with
  | 1 => opzegverbodBijZiekte f.ziekte op f.verzoekOntvangen f.weigering
  | 2 => art7_670_lid2_verbod f op
  | 3 => f.dienstplicht.any (·.omvat op)
  | 4 => f.medezeggenschap.any (·.lid4 op)
  | 10 => f.medezeggenschap.any (·.lid10 op) || f.arbo.any (·.beschermd)
  | n => f.redenen.any (·.verbodenDoorLid op == some n)

/-- Art. 7:670 en 7:670a lid 1, met vergelijkbare verboden elders: alle verboden die op dag `op` gelden, voordat art. 7:670a lid 2 tot en met 4 er iets van afhaalt. -/
@[artikel "7:670" 1, artikel "7:670a" 1]
def Opzegfeiten.verboden (f : Opzegfeiten) (op : Dag) : List Opzegverbod :=
  (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].filter (f.verbodenDoor op)).map .lid) ++ (f.elders.filter (·.geldt)).map .elders

/-- **Elk lid heeft zijn eigen verbod.** Wie aan niets van dit alles voldoet, heeft geen bescherming. -/
theorem art7_670_elkLid (op : Dag) : let t : Beschermingstijd := { van := op }
    let v (f : Opzegfeiten) := f.verboden op
    v {} = [] ∧ v { dienstplicht := [t] } = [.lid 3] ∧ v { medezeggenschap := [{ plaats := .personeelsvertegenwoordiging, tijd := t }] } = [.lid 4] ∧ v { redenen := [.vakbond true .lidmaatschap] } = [.lid 5] ∧
    v { redenen := [.vergadering { verlof := { functie := .lid .gemeenteraad, vergadertijd := 240, overeenstemming := some 240 }, afwezig := 240 }] } = [.lid 6] ∧ v { redenen := [.verlof .ouderschap] } = [.lid 7] ∧ v { redenen := [.overgang { op := op } false true] } = [.lid 8] ∧ v { redenen := [.zondag .noodzakelijkWerk] } = [.lid 9] ∧
    v { arbo := some (.preventiemedewerker .eigenWerknemers) } = [.lid 10] ∧ v { medezeggenschap := [{ plaats := .raad .ondernemingsraad, als := .kandidaat, tijd := t }] } = [.lid 10] ∧ v { dienstplicht := [{ van := op + 1 }] } = [] := by
  have h : ¬ op + 1 ≤ op := Nat.not_succ_le_self op
  have z : opzegverbodBijZiekte {} op none none = false := by simp [opzegverbodBijZiekte, art7_670_lid1_verbod, Ziekteverloop.aanvang]
  have k : art7_670_lid8_opzegverbod { op := op } false true true = true := rfl
  simp [Opzegfeiten.verboden, Opzegfeiten.verbodenDoor, art7_670_lid2_verbod, art7_670_lid2_zesWeken, z, k, h, Beschermingstijd.omvat, Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, Medezeggenschapsplaats.onderLid4,
    Medezeggenschapsplaats.voorbereidend, Medezeggenschapsplaats.metKandidatenlijst, Opzegreden.verbodenDoorLid, Vakbondsreden.beschermd, art7_670_lid6_beschermd, Vergaderbezoek.minuten, Politiekverlof.verlof, Politiekefunctie.geeftVerlof, art7_643_orgaan, Zorgverlofrecht.genoemd, Zondagsweigering.beschermd, Arbofunctie.beschermd]

/-- Een werkneemster met verlof van 1 april tot en met 21 juli 2026, bevallen op 12 mei. -/
def voorbeeldBevallen : Opzegfeiten :=
  { ziekte := { verloven := [{ van := Datum.nr ⟨2026, 4, 1⟩, bevallen := some (Datum.nr ⟨2026, 5, 12⟩), totEnMet := some (Datum.nr ⟨2026, 7, 21⟩) }] }, hervat := [Datum.nr ⟨2026, 7, 22⟩] }

/-- **Van het begin van de zwangerschap tot zes weken na het verlof kan de werkgever niet opzeggen.** De zes weken gelden pas als zij na het verlof weer werkt. Was zij na het verlof nog ziek van de bevalling, dan beginnen zij na die ziekte; bij een andere ziekte niet. -/
theorem art7_670_lid2_gevallen : let v (f : Opzegfeiten) (op : Datum) := f.verbodenDoor op.nr 2; let b := voorbeeldBevallen
    let ziek (o : Ongeschiktheidsoorzaak) : Opzegfeiten := { ziekte := { b.ziekte with perioden := [{ van := Datum.nr ⟨2026, 7, 22⟩, totEnMet := some (Datum.nr ⟨2026, 8, 31⟩), oorzaak := o }] }, hervat := [Datum.nr ⟨2026, 9, 1⟩] }
    v b ⟨2026, 3, 31⟩ = false ∧ v { b with zwanger := [{ van := Datum.nr ⟨2025, 8, 20⟩ }] } ⟨2026, 3, 31⟩ = true ∧ v b ⟨2026, 4, 1⟩ = true ∧ v b ⟨2026, 7, 21⟩ = true ∧ v b ⟨2026, 9, 1⟩ = true ∧ v b ⟨2026, 9, 2⟩ = false ∧
    v { b with hervat := [] } ⟨2026, 8, 1⟩ = false ∧ v { b with hervat := [Datum.nr ⟨2026, 7, 21⟩] } ⟨2026, 8, 1⟩ = false ∧ v { b with hervat := [Datum.nr ⟨2026, 8, 10⟩] } ⟨2026, 8, 9⟩ = false ∧ v { b with hervat := [Datum.nr ⟨2026, 8, 10⟩] } ⟨2026, 8, 10⟩ = true ∧
    v (ziek (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 10, 12⟩ = true ∧ v (ziek (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 10, 13⟩ = false ∧ v (ziek .zwangerschapVoorVerlof) ⟨2026, 9, 2⟩ = false ∧ v (ziek (.ander 0)) ⟨2026, 9, 2⟩ = false ∧ v (ziek (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 8, 31⟩ = false ∧ (ziek (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))).verbodenDoor (Datum.nr ⟨2026, 8, 31⟩) 1 = true := by decide +kernel

/-- **Volgen twee ziekteperioden door de zwangerschap of de bevalling zonder onderbreking op het verlof en op elkaar, dan beginnen de zes weken pas na beide.** Zit er een dag tussen, of is het tweede een andere ziekte, dan tellen zij vanaf het einde van het eerste stuk. -/
theorem art7_670_lid2_tweeStukken : let f (van : Datum) (o : Ongeschiktheidsoorzaak) : Opzegfeiten := { ziekte := { voorbeeldBevallen.ziekte with perioden := [{ van := Datum.nr ⟨2026, 7, 22⟩, totEnMet := some (Datum.nr ⟨2026, 8, 10⟩), oorzaak := .zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩) }, { van := van.nr, totEnMet := some (Datum.nr ⟨2026, 8, 31⟩), oorzaak := o }] }, hervat := [Datum.nr ⟨2026, 9, 1⟩] }
    let v (f : Opzegfeiten) (op : Datum) := f.verbodenDoor op.nr 2
    v (f ⟨2026, 8, 11⟩ (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 10, 12⟩ = true ∧ v (f ⟨2026, 8, 11⟩ (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 10, 13⟩ = false ∧ v (f ⟨2026, 8, 12⟩ (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 9, 21⟩ = true ∧ v (f ⟨2026, 8, 12⟩ (.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩))) ⟨2026, 9, 22⟩ = false ∧ v (f ⟨2026, 8, 11⟩ (.ander 0)) ⟨2026, 9, 22⟩ = false := by decide +kernel

/-- **Werd zij pas tijdens het verlof ziek door de zwangerschap of de bevalling, dan beginnen de zes weken ook na die ziekte.** Het verlof liep van 1 april tot en met 21 juli 2026, met de bevalling op 12 mei, en zij was ziek tot en met 31 augustus. Of dat op 1 april, 2 april of 12 mei begon (`zwangerschapVoorVerlof`) of op 13 mei of 1 juni
(`zwangerschapNaVerlof`), zij is tot en met 12 oktober beschermd. -/
theorem art7_670_lid2_ziekInVerlof : let na := Ongeschiktheidsoorzaak.zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩)
    ∀ x ∈ [((⟨2026, 4, 1⟩ : Datum), Ongeschiktheidsoorzaak.zwangerschapVoorVerlof), (⟨2026, 4, 2⟩, .zwangerschapVoorVerlof), (⟨2026, 5, 12⟩, .zwangerschapVoorVerlof), (⟨2026, 5, 13⟩, na), (⟨2026, 6, 1⟩, na)],
    let f : Opzegfeiten := { ziekte := { voorbeeldBevallen.ziekte with perioden := [{ van := x.1.nr, totEnMet := some (Datum.nr ⟨2026, 8, 31⟩), oorzaak := x.2 }] }, hervat := [Datum.nr ⟨2026, 9, 1⟩] }
    f.verbodenDoor (Datum.nr ⟨2026, 10, 12⟩) 2 = true ∧ f.verbodenDoor (Datum.nr ⟨2026, 10, 13⟩) 2 = false := by decide +kernel

/-- **Klachten van een eerdere bevalling verlengen de zes weken na dit verlof niet.** Lid 2 gaat over "de bevalling of de daaraan voorafgaande zwangerschap" die bij dit verlof hoort. Was zij van 22 juli tot en met 31 augustus 2026 ziek van haar eerste bevalling, in 2024, dan zijn de zes weken na het verlof op 2 september voorbij. -/
theorem art7_670_lid2_eerdereBevalling : let f (verlofVan : Datum) : Opzegfeiten := { ziekte := { voorbeeldBevallen.ziekte with perioden := [{ van := Datum.nr ⟨2026, 7, 22⟩, totEnMet := some (Datum.nr ⟨2026, 8, 31⟩), oorzaak := .zwangerschapNaVerlof verlofVan.nr }] }, hervat := [Datum.nr ⟨2026, 9, 1⟩] }
    (f ⟨2024, 4, 1⟩).verbodenDoor (Datum.nr ⟨2026, 9, 1⟩) 2 = true ∧ (f ⟨2024, 4, 1⟩).verbodenDoor (Datum.nr ⟨2026, 9, 2⟩) 2 = false ∧ (f ⟨2026, 4, 1⟩).verbodenDoor (Datum.nr ⟨2026, 9, 2⟩) 2 = true := by decide +kernel

/-- **Een volgend verlof neemt de zes weken na het vorige niet weg.** Zij was ziek van de bevalling tot en met 31 augustus 2026 en heeft in 2028 weer verlof: ook dan is zij tot en met 12 oktober beschermd. -/
theorem art7_670_lid2_volgendVerlof : let f : Opzegfeiten := { ziekte := { perioden := [{ van := Datum.nr ⟨2026, 7, 22⟩, totEnMet := some (Datum.nr ⟨2026, 8, 31⟩), oorzaak := .zwangerschapNaVerlof (Datum.nr ⟨2026, 4, 1⟩) }], verloven := voorbeeldBevallen.ziekte.verloven ++ [{ van := Datum.nr ⟨2028, 9, 1⟩ }] }, hervat := [Datum.nr ⟨2026, 9, 1⟩] }
    f.verbodenDoor (Datum.nr ⟨2026, 10, 12⟩) 2 = true ∧ f.verbodenDoor (Datum.nr ⟨2026, 10, 13⟩) 2 = false := by decide +kernel

/-- **Een zwangere werkneemster is ook beschermd als zij het gevraagde briefje niet geeft.** De werkgever kan het verlangen "ter staving", maar het verbod hangt aan de zwangerschap zelf. -/
theorem art7_670_lid2_zonderBriefje (f : Opzegfeiten) (op : Dag) (h : f.zwanger.any (·.omvat op) = true) (v : Option Zwangerschapsverklaarder) (hv : v = none ∨ v = some .ander) :
    art7_670_lid2_gestaafd true v = false ∧ .lid 2 ∈ f.verboden op := by
  refine ⟨by rcases hv with rfl | rfl <;> rfl, ?_⟩
  have k : f.verbodenDoor op 2 = true := by simp only [Opzegfeiten.verbodenDoor, art7_670_lid2_verbod, h, Bool.true_or]
  simp [Opzegfeiten.verboden, k]

/-- **Ook na een later opgenomen deel van het bevallingsverlof lopen zes weken**, en de partner die het verlof van een overleden moeder overneemt, is tijdens dat verlof beschermd, maar niet erna. Zonder bevalling zijn er geen zes weken na het verlof. -/
theorem art7_670_lid2_delenEnPartner : let v (f : Opzegfeiten) (op : Datum) := f.verbodenDoor op.nr 2
    let verlof : Kraamverlof := { van := Datum.nr ⟨2026, 4, 1⟩, bevallen := some (Datum.nr ⟨2026, 5, 12⟩), totEnMet := some (Datum.nr ⟨2026, 6, 23⟩), later := [(Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 9, 28⟩)] }
    let b : Opzegfeiten := { ziekte := { verloven := [verlof] }, hervat := [Datum.nr ⟨2026, 6, 24⟩, Datum.nr ⟨2026, 9, 29⟩] }; let p : Opzegfeiten := { partnerverlof := [⟨Datum.nr ⟨2026, 6, 1⟩, some (Datum.nr ⟨2026, 7, 21⟩)⟩] }
    v b ⟨2026, 8, 4⟩ = true ∧ v b ⟨2026, 8, 5⟩ = false ∧ v b ⟨2026, 9, 1⟩ = true ∧ v b ⟨2026, 11, 9⟩ = true ∧ v b ⟨2026, 11, 10⟩ = false ∧ v p ⟨2026, 7, 21⟩ = true ∧ v p ⟨2026, 7, 22⟩ = false ∧
    v { ziekte := { verloven := [{ verlof with bevallen := none, later := [] }] }, hervat := [Datum.nr ⟨2026, 6, 24⟩] } ⟨2026, 6, 24⟩ = false := by decide +kernel

/-! ## Wanneer een verbod niet geldt (art. 7:670a lid 2 tot en met 4) -/

/-- Een opzegging door de werkgever, voor zover art. 7:670a ernaar kijkt. -/
@[artikel "7:670a" 2, artikel "7:670a" 3]
structure Opzeggeval where
  /-- De dag van de opzegging. -/
  op : Dag
  /-- Lid 2 onder a: er is een schriftelijke instemming die niet is herroepen (`Opzeginstemming.geldtVoor670a`). -/
  instemming : Bool := false
  /-- Lid 2 onder b: de laatste dag van de proeftijd. -/
  proeftijdTot : Option Dag := none
  /-- Lid 2 onder c: een opzegging om een dringende reden. -/
  staandeVoet : Option OpzeggingOpStaandeVoet := none
  /-- Lid 2 onder d en lid 3: de grond waarop wordt opgezegd. -/
  grond : Option Ontslagomstandigheden := none
  /-- Lid 2 onder e: een opzegging op grond van art. 7:669 lid 4. -/
  leeftijd : Option Leeftijdsontslag := none
  /-- Lid 2 onder e: de verboden waarvan de omstandigheden met deze opzegging verband houden (oordeel). -/
  verband : List Opzegverbod := []
  /-- Lid 3: sinds wanneer hij werkzaam is "op de arbeidsplaats die vervalt". -/
  arbeidsplaatsSinds : Option Dag := none
  /-- Lid 3 onder a en b: "de werkzaamheden van het onderdeel van de onderneming … worden beëindigd". -/
  onderdeelBeeindigd : Bool := false
  /-- Lid 3 onder a en b: hij is daarin "uitsluitend of in hoofdzaak werkzaam". -/
  inHoofdzaakDaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:670a lid 2: is het verbod door een van de onderdelen a tot en met e niet van toepassing? `kraamverlof`: zij geniet zwangerschaps- of bevallingsverlof. -/
@[artikel "7:670a" 2]
def art7_670a_lid2_vervalt (g : Opzeggeval) (kraamverlof : Bool) (v : Opzegverbod) : Bool := v.gedurendeLid.isSome &&
  (g.instemming || tijdensProeftijd g.proeftijdTot g.op || g.staandeVoet.any (·.terecht) || (g.grond == some (.vervallen .eindeOnderneming) && !kraamverlof) ||
    (g.leeftijd.any (·.opzegbaar g.op) && !g.verband.contains v))

/-- Art. 7:670a lid 3, aanhef: wordt opgezegd omdat arbeidsplaatsen vervallen, "anders dan wegens de beëindiging van de werkzaamheden van de onderneming", na "ten minste 26 weken" op die arbeidsplaats? -/
@[artikel "7:670a" 3]
def Opzeggeval.reorganisatie (g : Opzeggeval) : Bool := (match g.grond with
  | some (.vervallen oorzaak) => oorzaak != .eindeOnderneming && oorzaak.voldoet
  | _ => false) && g.arbeidsplaatsSinds.any fun d => decide (d + 182 ≤ g.op)

/-- Art. 7:670a lid 3 en 4: is het verbod bij een reorganisatie niet van toepassing? Het verbod bij ziekte (lid 1) blijft. -/
@[artikel "7:670a" 3, artikel "7:670a" 4]
def art7_670a_lid3_vervalt (g : Opzeggeval) (kraamverlof : Bool) (v : Opzegverbod) : Bool := g.reorganisatie && match v.gedurendeLid with
  | some 2 => g.onderdeelBeeindigd && g.inHoofdzaakDaar && !kraamverlof
  | some 3 => g.onderdeelBeeindigd && g.inHoofdzaakDaar
  | some 4 | some 10 => true
  | _ => false

/-- Art. 7:670 en 7:670a: de verboden die bij deze opzegging overblijven. Leeg: geen opzegverbod staat in de weg. -/
@[artikel "7:670" 1, artikel "7:670a" 2, artikel "7:670a" 3, artikel "7:670a" 4]
def Opzeggeval.resterend (g : Opzeggeval) (f : Opzegfeiten) : List Opzegverbod :=
  (f.verboden g.op).filter fun v => !(art7_670a_lid2_vervalt g (f.genietKraamverlof g.op) v || art7_670a_lid3_vervalt g (f.genietKraamverlof g.op) v)

/-- Elk verbod dat art. 7:670 kent, een verbod elders dat op lid 1, 2, 3, 4 of 10 lijkt, en een verbod elders wegens iets. -/
def voorbeeldVerboden : List Opzegverbod := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map .lid ++ [1, 2, 3, 4, 10].map (fun n => .elders (.ander (some n) true)) ++ [.elders (.ander none true), .elders (.wms3lid13 true)]

/-- De verboden met deze plaatsen in `voorbeeldVerboden`: art. 7:670 lid 1, 2, 3, 4 en 10 en wat elders daarop lijkt. -/
def voorbeeldGedurende (leden : List Nat) : List Opzegverbod := leden.map .lid ++ leden.map fun n => .elders (.ander (some n) true)

/-- **Met instemming, in de proeftijd, op staande voet, bij sluiting en om de leeftijd vervallen dezelfde verboden**: die van lid 1 tot en met 4 en 10, en wat elders daarop lijkt. Opzeggen wegens vakbondswerk, verlof of de verkoop van het bedrijf blijft altijd verboden. -/
theorem art7_670a_lid2_onderdelen (o : Dag) : let vervalt (g : Opzeggeval) (k : Bool) := voorbeeldVerboden.filter (art7_670a_lid2_vervalt g k); let alle := voorbeeldGedurende [1, 2, 3, 4, 10]
    let l : Leeftijdsontslag := { ingang := o, aow := o + 1 }
    vervalt { op := o } false = [] ∧ vervalt { op := o, instemming := true } true = alle ∧ vervalt { op := o, proeftijdTot := some o } true = alle ∧ vervalt { op := o + 1, proeftijdTot := some o } false = [] ∧
    vervalt { op := o, staandeVoet := some ⟨true, true, true⟩ } true = alle ∧ vervalt { op := o, staandeVoet := some ⟨true, false, true⟩ } false = [] ∧ vervalt { op := o, grond := some (.vervallen .eindeOnderneming) } false = alle ∧
    vervalt { op := o, grond := some (.vervallen .eindeOnderneming) } true = [] ∧ vervalt { op := o, leeftijd := some l } true = alle ∧ vervalt { op := o, leeftijd := some l, verband := [.lid 1] } false = [.lid 2, .lid 3, .lid 4, .lid 10] ++ [1, 2, 3, 4, 10].map (fun n => .elders (.ander (some n) true)) ∧
    vervalt { op := o, leeftijd := some { l with schriftelijkAnders := true } } false = [] := by
  have h : ¬ o + 1 ≤ o := Nat.not_succ_le_self o
  simp [voorbeeldVerboden, voorbeeldGedurende, art7_670a_lid2_vervalt, Opzegverbod.gedurendeLid, Eldersverbod.gedurendeAls, tijdensProeftijd, OpzeggingOpStaandeVoet.terecht, Leeftijdsontslag.opzegbaar, Leeftijdsontslag.grens, h, List.filter]

/-- Een reorganisatie per dag `op`, voor iemand die daar sinds `sinds` werkt. -/
def voorbeeldReorganisatie (sinds op : Dag) (onderdeel : Bool) : Opzeggeval :=
  { op := op, grond := some (.vervallen (.maatregelen true true true 26)), arbeidsplaatsSinds := some sinds, onderdeelBeeindigd := onderdeel }

/-- **Bij een reorganisatie verliest een lid van de ondernemingsraad zijn bescherming, maar een zieke werknemer niet.** Een zwangere werkneemster en een dienstplichtige verliezen haar alleen als hun hele onderdeel sluit, en tijdens het zwangerschaps- of bevallingsverlof geldt dat voor haar ook dan niet.
Wie nog geen 26 weken op die plaats werkt, houdt alles. -/
theorem art7_670a_lid3_onderdelen (o : Dag) : let vervalt (g : Opzeggeval) (k : Bool) := voorbeeldVerboden.filter (art7_670a_lid3_vervalt g k)
    vervalt (voorbeeldReorganisatie o (o + 182) false) false = voorbeeldGedurende [4, 10] ∧ vervalt (voorbeeldReorganisatie o (o + 182) true) false = voorbeeldGedurende [2, 3, 4, 10] ∧
    vervalt (voorbeeldReorganisatie o (o + 182) true) true = voorbeeldGedurende [3, 4, 10] ∧ vervalt (voorbeeldReorganisatie o (o + 181) true) false = [] ∧
    vervalt { voorbeeldReorganisatie o (o + 182) true with inHoofdzaakDaar := false } false = voorbeeldGedurende [4, 10] ∧ vervalt { voorbeeldReorganisatie o (o + 182) true with grond := some (.vervallen .eindeOnderneming) } false = [] ∧
    vervalt { voorbeeldReorganisatie o (o + 182) true with grond := some (.vervallen (.maatregelen true true true 25)) } false = [] ∧ vervalt { voorbeeldReorganisatie o (o + 182) true with grond := some (.verstoord true true) } false = [] ∧
    vervalt { voorbeeldReorganisatie o (o + 182) true with arbeidsplaatsSinds := none } false = [] := by
  have h : ¬ o + 1 ≤ o := Nat.not_succ_le_self o
  have m (n : Nat) : (Vervaloorzaak.maatregelen true true true n != .eindeOnderneming) = true := rfl
  simp [m, voorbeeldVerboden, voorbeeldGedurende, voorbeeldReorganisatie, art7_670a_lid3_vervalt, Opzeggeval.reorganisatie, Opzegverbod.gedurendeLid, Eldersverbod.gedurendeAls, Vervaloorzaak.voldoet, h, List.filter]

/-- **Zolang zij zwangerschaps- of bevallingsverlof heeft, kan geen sluiting of reorganisatie een werkneemster haar baan kosten.** Alleen als zij instemt, in de proeftijd, op staande voet of om de leeftijd kan de werkgever opzeggen. -/
theorem art7_670a_kraamverlof (g : Opzeggeval) (f : Opzegfeiten) (h : f.genietKraamverlof g.op = true) (i : g.instemming = false) (p : tijdensProeftijd g.proeftijdTot g.op = false)
    (s : g.staandeVoet.any (·.terecht) = false) (l : g.leeftijd.any (·.opzegbaar g.op) = false) : .lid 2 ∈ g.resterend f := by
  have v : f.verbodenDoor g.op 2 = true := by
    simp only [Opzegfeiten.genietKraamverlof, List.any_eq_true] at h
    obtain ⟨k, hk, hg⟩ := h
    simp only [Opzegfeiten.verbodenDoor, art7_670_lid2_verbod, Bool.or_eq_true, List.any_eq_true]
    cases hb : k.genietBevallingsverlof g.op
    · exact .inl (.inl (.inl (.inr ⟨k, hk, by simp [hg, hb]⟩)))
    · exact .inl (.inl (.inr ⟨k, hk, hb⟩))
  simp [Opzeggeval.resterend, Opzegfeiten.verboden, v, art7_670a_lid2_vervalt, art7_670a_lid3_vervalt, Opzegverbod.gedurendeLid, h, i, p, s, l]

/-- **Een partner met overgenomen bevallingsverlof is bij sluiting van het bedrijf niet beschermd, de moeder wel.** Art. 7:670a noemt alleen het verlof van art. 3:1 Wet arbeid en zorg. -/
theorem art7_670a_lid2_partner : let op := Datum.nr ⟨2026, 6, 15⟩; let g : Opzeggeval := { op := op, grond := some (.vervallen .eindeOnderneming) }; let partner : Opzegfeiten := { partnerverlof := [{ van := op }] }
    partner.verboden op = [.lid 2] ∧ g.resterend partner = [] ∧ voorbeeldBevallen.verboden op = [.lid 2] ∧ g.resterend voorbeeldBevallen = [.lid 2] := by decide +kernel

/-- **Een raadslid dat om zijn raadswerk weg moet, is ook bij een reorganisatie beschermd.** Lid 4 van art. 7:670 valt dan weg, maar art. 21 Wet op de ondernemingsraden verbiedt nadeel uit hoofde van het lidmaatschap. Gaat het echt om de reorganisatie, dan mag het. -/
theorem art7_670a_lid3_raadslid (sinds : Dag) : let op := sinds + 182; let b : Medezeggenschapsband := { plaats := .raad .ondernemingsraad, tijd := { van := sinds } }
    let f (vanwege : Bool) : Opzegfeiten := { medezeggenschap := [b], elders := [.wor21 (b.rolInWor op) vanwege] }; let g := voorbeeldReorganisatie sinds op false
    g.resterend (f false) = [] ∧ g.resterend (f true) = [.elders (.wor21 (.raadslid false) true)] ∧ (f false).verboden op = [.lid 4] := by
  have h : sinds ≤ sinds + 182 := Nat.le_add_right ..
  have z : opzegverbodBijZiekte {} (sinds + 182) none none = false := by simp [opzegverbodBijZiekte, art7_670_lid1_verbod, Ziekteverloop.aanvang]
  have m (n : Nat) : (Vervaloorzaak.maatregelen true true true n != .eindeOnderneming) = true := rfl
  have n : ¬ sinds + 182 < sinds := Nat.not_lt.2 h
  have r : Medezeggenschapsband.rolInWor { plaats := .raad .ondernemingsraad, tijd := { van := sinds } } (sinds + 182) = .raadslid false := by
    simp [Medezeggenschapsband.rolInWor, Medezeggenschapsplaats.onderWor21, Beschermingstijd.omvat, n, h]
  simp [m, r, Opzeggeval.resterend, Opzegfeiten.verboden, Opzegfeiten.verbodenDoor, voorbeeldReorganisatie, art7_670a_lid2_vervalt, art7_670a_lid3_vervalt, Opzeggeval.reorganisatie, Vervaloorzaak.voldoet, Opzegverbod.gedurendeLid,
    Eldersverbod.gedurendeAls, Eldersverbod.geldt, art21_verboden, Medezeggenschapsrol.beschermd, Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, Beschermingstijd.omvat,
    Medezeggenschapsplaats.onderLid4, Medezeggenschapsplaats.voorbereidend, art7_670_lid2_verbod, art7_670_lid2_zesWeken, tijdensProeftijd, z, h]

/-- **Andere wetten beschermen wie om zijn functie of melding wordt ontslagen**, en alleen dan: een klokkenluider moet redelijke gronden hebben gehad en bij zijn werkgever of een bevoegde instantie hebben gemeld, en een preventiemedewerker moet om goed werk zijn benadeeld. Een lid van een Europese ondernemingsraad naar buitenlands recht is ook beschermd, als die raad ter omzetting van de richtlijn is ingesteld. -/
theorem Eldersverbod.grenzen (r : Raadsrecht) : [Eldersverbod.wor21 .secretaris true, .wor21 .geen true, .wor21 .secretaris false, .wms3lid12 true, .wms3lid13 false, .melder17e .werkgever true true, .melder17e .werkgever false true, .melder17e .werkgever true false,
      .melder17e .bevoegdeAutoriteit true true, .melder17e .andereBevoegdeInstantie true true, .melder17e .elders true true,
      .arbo13 ⟨true, true, true⟩, .arbo13 ⟨true, true, false⟩, .weor4 .onderhandelaar true, .weor4 .onderhandelaar false, .weor4 .inVennootschapsorgaan true].map (·.geldt) =
      [true, false, false, true, false, true, false, false, true, true, false, true, false, true, false, false] ∧
    (Eldersverbod.weor4 (.raadslid r) true).geldt = (r != .andereLidstaat false) := by
  refine ⟨by decide, ?_⟩
  rcases r with _ | o
  · rfl
  · cases o <;> rfl

/-! ## Afwijken (art. 7:670 lid 14) -/

/-- Art. 7:670 lid 14: hoe dwingend een lid is. Van lid 3 kan "slechts worden afgeweken bij collectieve arbeidsovereenkomst of bij regeling"; van de andere leden niet ten nadele van de werknemer (lezing 12). -/
@[artikel "7:670" 14]
def art7_670_dwang (lid : Nat) : Arbeidsdwang := if lid = 3 then .tenNadeleAlleen collectieveBronnen none else .nooitTenNadele

/-- **Alleen de bescherming tijdens de dienstplicht kan een cao kleiner maken.** In het contract zelf kan dat niet, en de bescherming bij ziekte of zwangerschap kan ook een cao niet verkleinen. -/
theorem art7_670_lid14_cao (lid : Nat) (h : lid ≠ 3) (b : Afspraakbron) : (art7_670_dwang 3).beding .cao true = .geldig ∧ (art7_670_dwang 3).beding .bestuursorgaan true = .geldig ∧ (art7_670_dwang 3).beding .schriftelijk true = .vernietigbaar ∧
    (art7_670_dwang lid).beding b true = .vernietigbaar := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [art7_670_dwang, h, ite_false]
  exact (Arbeidsdwang.tenNadele [] b).2.2

end Wetgeving.BurgerlijkWetboek
