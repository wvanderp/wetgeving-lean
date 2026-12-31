import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangSchulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Pakketreis

/-!
# Burgerlijk Wetboek Boek 7, titel 7A, afdeling 3: de pakketreis overdragen, wijzigen en beëindigen (art. 7:506–7:509)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Geen regel.** Art. 7:508 lid 5, laatste zin (art. 7:511 lid 2 tot en met 9) staat in `PakketreisUitvoering.lean`, bij art. 7:511.

**Lezingen.**
1. *Dagen vóór het begin (7:506 lid 1, 7:507 lid 4 en 7:509 lid 5).* Hele kalenderdagen: zeven dagen voor een reis op de 20e is uiterlijk de 13e, op elk uur van die dag. De termijn wordt teruggerekend en schuift niet op. Andere lezing: zeven
   keer 24 uur. De 48 uur van 7:509 lid 5 onder a, 3° tellen wij wel in uren.
2. *Akte bij de overdracht (7:506 lid 1).* Het artikel maakt de medewerking van de organisator overbodig, niet de akte van art. 6:159 lid 1. Andere lezing: ook de akte is niet nodig.
3. *Te hoge overdrachtskosten (7:506 lid 2).* Wat boven de werkelijke of de redelijke kosten uitkomt, is niet verschuldigd. De tekst zegt alleen dat de kosten niet hoger "mogen" zijn.
4. *Deels toegestane prijsverhoging (7:507 lid 2).* Alleen het deel dat uit a, b of c volgt, telt, ook voor de 8%. Andere lezing: de hele verhoging vervalt.
5. *Daling (7:507 lid 5).* Het recht op verlaging ontstaat zodra de overeenkomst verhogingen mogelijk maakt, ook als het beding niet aan lid 1 voldoet. Bij onderdeel a telt ook een gedaalde brandstofprijs, al spreekt lid 2 van een "toegenomen"
   kostprijs. De administratieve kosten van lid 6 gaan alleen van deze verlaging af, niet van een verlaging op grond van 7:508, 7:510 of 7:511.
6. *Geen antwoord (7:508 lid 2 en 3).* De organisator moet zeggen wat het gevolg is als de reiziger niet op tijd antwoordt, maar de wet bepaalt dat gevolg niet. De uitkomst is dan `none`. Is de gestelde termijn niet redelijk, dan is een later
   antwoord nog goed.
7. *Geen geldige standaardvergoeding (7:509 lid 2).* Is het vaste bedrag niet redelijk of niet op de drie gronden gebaseerd, dan is er geen geldige standaardvergoeding en geldt de som van de tweede zin.
8. *Duur van de reis (7:509 lid 5 onder a).* In etmalen van 24 uur, zoals in art. 7:501. "van twee tot zes dagen" is met zes dagen erbij, omdat 1° pas geldt bij "meer dan zes dagen". Andere lezing: kalenderdagen.
9. *Minimumaantal (7:509 lid 5 onder a).* Staat er geen minimumaantal of geen termijn in de overeenkomst, dan kan de organisator deze grond niet gebruiken.
10. *Terugbetalen (7:508 lid 5 en 7:509 lid 7).* De dag van de beëindiging telt niet mee. Eindigen de veertien dagen in het weekend of op een feestdag, dan schuift het einde op (art. 1 Algemene termijnenwet).

**Reikwijdte.** Een regel zonder reis als invoer gaat ervan uit dat zijn artikel geldt; `Reiscombinatie.artikelGeldt` in `PakketreisUitvoering.lean` zegt wanneer.

**Invoer.** Open normen: "redelijke termijn", "passend", "onbeduidend", "ingrijpend", "aanzienlijke gevolgen", "onverwijld". Een mededeling telt vanaf het tijdstip waarop zij de ander bereikt (art. 3:37 lid 3).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Mededelingen en termijnen -/

/-- De dag waarop een tijdstip valt. -/
def reisdag (t : Reistijdstip) : Dag := t / reisuren 24

/-- Is dit "uiterlijk `n` dagen vóór het begin van de pakketreis" (lezing 1)? -/
@[artikel "7:506" 1, artikel "7:507" 4, artikel "7:509" 5]
def dagenVoorReis (n : Nat) (op begin : Reistijdstip) : Bool := decide (reisdag op + n ≤ reisdag begin)

/-- **Het uur van de dag telt niet, de dag wel.** Voor een reis die op dag 20 vroeg begint, is de late avond van dag 13 nog op tijd en het begin van dag 14 niet meer. -/
theorem dagenVoorReis_grens : dagenVoorReis 7 (reistijdstip 13 23 59) (reistijdstip 20 0 1) = true ∧ dagenVoorReis 7 (reistijdstip 14) (reistijdstip 20 23 59) = false ∧ reisdag (reistijdstip 20 23 59) = 20 ∧ reisdag (reistijdstip 21) = 21 := by decide

/-- Een mededeling tussen organisator en reiziger. -/
@[artikel "7:506" 1, artikel "7:507" 4, artikel "7:508" 1, artikel "7:508" 3]
structure Reismelding where
  /-- Het tijdstip waarop zij de ander bereikte. -/
  op : Reistijdstip
  drager : Reisgegevensdrager := {}
  wijze : Reisinfowijze := {}
  deriving DecidableEq, Repr

/-- "op een duidelijke, begrijpelijke en in het oog springende manier via een duurzame gegevensdrager" (art. 7:508 lid 1 onder c en lid 3). -/
@[artikel "7:508" 1, artikel "7:508" 3]
def Reismelding.opvallendEnDuurzaam (m : Reismelding) : Bool := m.drager.duurzaam && m.wijze.opvallend

/-! ## De reis aan een ander overdragen (art. 7:506) -/

/-- Een reiziger die zijn plaats aan een ander wil geven (art. 7:506 lid 1). -/
@[artikel "7:506" 1]
structure Reisoverdracht where
  begin : Reistijdstip
  /-- Wat hij de organisator meldde. -/
  melding : Option Reismelding
  /-- De voorwaarden die voor de pakketreisovereenkomst gelden, zoals een leeftijd of een duikbrevet. -/
  voorwaarden : List String := []
  /-- De voorwaarden waaraan de opvolger voldoet. -/
  vervuld : List String := []
  /-- De termijn was ook redelijk als hij korter was dan zeven dagen (oordeel). -/
  redelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:506 lid 1: is de organisator binnen een redelijke termijn vóór het begin, via een duurzame gegevensdrager, op de hoogte gesteld? Zeven dagen is "in ieder geval" redelijk. -/
@[artikel "7:506" 1]
def Reisoverdracht.opTijdGemeld (o : Reisoverdracht) : Bool :=
  o.melding.any fun m => m.drager.duurzaam && decide (m.op < o.begin) && (dagenVoorReis 7 m.op o.begin || o.redelijk)

/-- Art. 7:506 lid 1: kan de reiziger overdragen? De opvolger moet aan alle voorwaarden voldoen. -/
@[artikel "7:506" 1]
def Reisoverdracht.mogelijk (o : Reisoverdracht) : Bool := o.voorwaarden.all o.vervuld.contains && o.opTijdGemeld

/-- Art. 7:506 lid 1 met 6:159: de contractsoverneming. Een goede melding komt in de plaats van de medewerking van de organisator (lezing 2); hij kan ook gewoon meewerken. -/
@[artikel "7:506" 1, artikel "6:159" 1]
def Reisoverdracht.contractsoverneming (o : Reisoverdracht) (akteOp medewerkingOp : Option Dag) : Contractsoverneming :=
  { akteOp := akteOp, medewerkingOp := eerste (if o.mogelijk then o.melding.map (reisdag ·.op) else none) medewerkingOp }

/-- **Een week van tevoren melden is altijd op tijd, daarna alleen als het nog redelijk is, en na het begin nooit.** De opvolger moet aan elke voorwaarde voldoen, en een melding die niet is te bewaren, telt niet. -/
theorem art7_506_lid1_overdragen :
    let b := reistijdstip 100 9; let o (d : Dag) : Reisoverdracht := { begin := b, melding := some { op := reistijdstip d 20 } }
    (o 93).mogelijk = true ∧ (o 94).mogelijk = false ∧ ({ o 94 with redelijk := true } : Reisoverdracht).mogelijk = true ∧ ({ o 100 with redelijk := true } : Reisoverdracht).mogelijk = false ∧
    ({ o 94 with redelijk := true, melding := some { op := b } } : Reisoverdracht).mogelijk = false ∧ ({ o 93 with melding := none } : Reisoverdracht).mogelijk = false ∧
    ({ o 93 with melding := some { op := 0, drager := { opTeSlaan := false } } } : Reisoverdracht).mogelijk = false ∧
    ({ o 93 with voorwaarden := ["achttien jaar", "duikbrevet"], vervuld := ["achttien jaar"] } : Reisoverdracht).mogelijk = false ∧
    ({ o 93 with voorwaarden := ["achttien jaar", "duikbrevet"], vervuld := ["duikbrevet", "achttien jaar"] } : Reisoverdracht).mogelijk = true := by decide

/-- **Bij een pakketreis hoeft de wederpartij niet mee te werken.** Volgens art. 6:159 gaat een contract alleen over met medewerking. Hier is een melding op tijd genoeg, maar er blijft wel een akte nodig. Is de melding te laat, dan kan het alleen als de organisator
meewerkt. -/
theorem art7_506_lid1_zonderMedewerking :
    let o (d : Dag) : Reisoverdracht := { begin := reistijdstip 100 9, melding := some { op := reistijdstip d } }
    ({ akteOp := some 80 } : Contractsoverneming).overgegaanOp = none ∧ ((o 85).contractsoverneming (some 80) none).overgegaanOp = some 85 ∧ ((o 85).contractsoverneming none none).overgegaanOp = none ∧
    ((o 95).contractsoverneming (some 80) none).overgegaanOp = none ∧ ((o 95).contractsoverneming (some 80) (some 96)).overgegaanOp = some 96 := by decide

/-- Een bijkomende vergoeding, een toeslag of andere kosten door de overdracht (art. 7:506 lid 2 en 3). Bedragen in centen. -/
@[artikel "7:506" 2, artikel "7:506" 3]
structure Overdrachtspost where
  /-- Wat de organisator ervoor vraagt. -/
  gevraagd : Nat
  /-- Wat het hem werkelijk kost. -/
  werkelijk : Nat
  /-- Lid 3: hij gaf degene die overdraagt een bewijsstuk. -/
  bewijsstuk : Bool := true
  deriving DecidableEq, Repr

/-- Wat er na de overdracht te betalen is (art. 7:506 lid 2 en 3). -/
@[artikel "7:506" 2, artikel "7:506" 3]
structure Overdrachtskosten where
  /-- Het nog verschuldigde deel van de reissom. -/
  restant : Nat
  posten : List Overdrachtspost := []
  /-- Boven dit bedrag zijn de kosten onredelijk (oordeel); `none`: zij zijn niet onredelijk. -/
  redelijkMaximum : Option Nat := none
  /-- Wat de organisator aan degene die overdraagt opgaf als de werkelijke kosten. -/
  werkelijkGemeld : Option Nat := none
  deriving DecidableEq, Repr

/-- De werkelijke kosten van de overdracht. -/
@[artikel "7:506" 2]
def Overdrachtskosten.werkelijk (k : Overdrachtskosten) : Nat := (k.posten.map (·.werkelijk)).sum

/-- Art. 7:506 lid 2, derde zin: welke kosten zijn verschuldigd? Niet meer dan de werkelijke, en niet onredelijk veel (lezing 3). -/
@[artikel "7:506" 2]
def Overdrachtskosten.verschuldigd (k : Overdrachtskosten) : Nat :=
  let n := min (k.posten.map (·.gevraagd)).sum k.werkelijk
  k.redelijkMaximum.elim n (min n)

/-- Art. 7:506 lid 2, eerste zin: wat kan de organisator bij ieder van de twee vorderen? Zij zijn hoofdelijk aansprakelijk, voor het restant en de kosten. -/
@[artikel "7:506" 2, artikel "6:6" 2, artikel "6:7" 1]
def Overdrachtskosten.perPersoon (k : Overdrachtskosten) : Nat × Nat := (art6_6_verdeling false (some .hoofdelijk) none false).teVorderen (k.restant + k.verschuldigd) 2

/-- Art. 7:506 lid 2, tweede zin, en lid 3: gaf de organisator de werkelijke kosten op, met een bewijsstuk van elke post? -/
@[artikel "7:506" 2, artikel "7:506" 3]
def Overdrachtskosten.organisatorVoldoet (k : Overdrachtskosten) : Bool := k.werkelijkGemeld == some k.werkelijk && k.posten.all (·.bewijsstuk)

/-- **Wie zijn reis overdraagt, blijft zelf voor het hele bedrag aansprakelijk, net als de nieuwe reiziger.** De organisator mag de overdracht niet duurder maken dan zij hem kost, en moet de kosten opgeven en bewijzen. -/
theorem art7_506_lid2en3_kosten :
    let k : Overdrachtskosten := { restant := 50000, posten := [⟨7500, 2500, true⟩, ⟨1000, 1500, true⟩], werkelijkGemeld := some 4000 }
    k.verschuldigd = 4000 ∧ k.perPersoon = (54000, 1) ∧ (art6_6_verdeling false none none false).teVorderen 54000 2 = (54000, 2) ∧ ({ k with posten := [⟨2000, 2500, true⟩] } : Overdrachtskosten).verschuldigd = 2000 ∧
    ({ k with redelijkMaximum := some 3000 } : Overdrachtskosten).verschuldigd = 3000 ∧ ({ k with redelijkMaximum := some 9000 } : Overdrachtskosten).verschuldigd = 4000 ∧
    k.organisatorVoldoet = true ∧ ({ k with werkelijkGemeld := some 8500 } : Overdrachtskosten).organisatorVoldoet = false ∧ ({ k with werkelijkGemeld := none } : Overdrachtskosten).organisatorVoldoet = false ∧
    ({ k with posten := [⟨7500, 2500, true⟩, ⟨1000, 1500, false⟩] } : Overdrachtskosten).organisatorVoldoet = false := by decide

/-! ## De prijs wijzigen (art. 7:507) -/

/-- Waardoor de kosten van de reis veranderen (art. 7:507 lid 2). -/
@[artikel "7:507" 2, artikel "7:507" 5]
inductive Prijsoorzaak where
  /-- a: de prijs van personenvervoer. `doorEnergie`: toe te schrijven aan de kostprijs van brandstof of van andere energiebronnen. -/
  | vervoer (doorEnergie : Bool)
  /-- b: belastingen of vergoedingen, zoals toeristenbelasting of landingsrechten. `overReisdiensten`: over de in de overeenkomst begrepen reisdiensten; `nietBetrokkenDerde`: geheven door een derde die niet direct bij de uitvoering is betrokken. -/
  | heffing (overReisdiensten nietBetrokkenDerde : Bool)
  /-- c. -/
  | wisselkoers (vanBelang : Bool)
  /-- Iets anders, zoals hogere lonen in het hotel. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 2 onder a, b en c: is dit een van de drie oorzaken? -/
@[artikel "7:507" 2, artikel "7:507" 5]
def Prijsoorzaak.telt : Prijsoorzaak → Bool
  | .vervoer b | .wisselkoers b => b
  | .heffing a b => a && b
  | .andere => false

/-- Een deel van een prijsverhoging. -/
@[artikel "7:507" 2]
structure Prijspost where
  oorzaak : Prijsoorzaak
  bedrag : Nat
  /-- Het bedrag is een rechtstreeks gevolg van de verandering. -/
  rechtstreeks : Bool := true
  deriving DecidableEq, Repr

/-- Wat er in de overeenkomst over prijswijziging staat (art. 7:507 lid 1). -/
@[artikel "7:507" 1, artikel "7:507" 5]
structure Prijsclausule where
  /-- Zij voorziet in de mogelijkheid van prijsverhogingen, … -/
  voorziet : Bool := true
  /-- … en wel uitdrukkelijk. -/
  uitdrukkelijk : Bool := true
  /-- Zij geeft aan hoe de prijsherziening wordt berekend. -/
  berekening : Bool := true
  /-- Zij vermeldt dat de reiziger op grond van lid 5 recht heeft op een prijsverlaging. -/
  vermeldtVerlaging : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 1: laat de overeenkomst een verhoging toe? -/
@[artikel "7:507" 1]
def Prijsclausule.voldoet (c : Prijsclausule) : Bool := c.voorziet && c.uitdrukkelijk && c.berekening && c.vermeldtVerlaging

/-- De mededeling van een prijsverhoging (art. 7:507 lid 4). -/
@[artikel "7:507" 4]
structure Prijsmelding where
  melding : Reismelding
  redenen : Bool := true
  berekening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 4: uiterlijk twintig dagen vóór het begin, op een duurzame drager, duidelijk en begrijpelijk, met redenen en een berekening. "In het oog springend" staat hier niet. -/
@[artikel "7:507" 4]
def Prijsmelding.voldoet (p : Prijsmelding) (begin : Reistijdstip) : Bool :=
  dagenVoorReis 20 p.melding.op begin && p.melding.drager.duurzaam && p.melding.wijze.duidelijk && p.melding.wijze.begrijpelijk && p.redenen && p.berekening

/-- Een prijsverhoging na het sluiten (art. 7:507 lid 1 tot en met 4). Bedragen in centen. -/
@[artikel "7:507" 1, artikel "7:507" 2, artikel "7:507" 3, artikel "7:507" 4]
structure Prijsverhoging where
  /-- De prijs van de pakketreis. -/
  prijs : Nat
  posten : List Prijspost
  begin : Reistijdstip
  clausule : Prijsclausule := {}
  melding : Option Prijsmelding
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 2: het bedrag dat rechtstreeks uit a, b of c volgt (lezing 4). -/
@[artikel "7:507" 2]
def Prijsverhoging.bedrag (v : Prijsverhoging) : Nat := ((v.posten.filter fun p => p.oorzaak.telt && p.rechtstreeks).map (·.bedrag)).sum

/-- Art. 7:507 lid 1, 2 en 4: is de verhoging mogelijk? Lid 4 geldt "ongeacht de omvang". -/
@[artikel "7:507" 1, artikel "7:507" 2, artikel "7:507" 4]
def Prijsverhoging.mogelijk (v : Prijsverhoging) : Bool := v.clausule.voldoet && decide (0 < v.bedrag) && v.melding.any (·.voldoet v.begin)

/-- Art. 7:507 lid 3: is de verhoging "meer dan 8% van de prijs"? -/
@[artikel "7:507" 3]
def Prijsverhoging.bovenAcht (v : Prijsverhoging) : Bool := decide (8 * v.prijs < 100 * v.bedrag)

/-- Wat een prijsverhoging doet. -/
@[artikel "7:507" 1, artikel "7:507" 3]
inductive Prijsgevolg where
  /-- De oude prijs blijft. -/
  | blijft
  /-- De reiziger moet de nieuwe prijs betalen. -/
  | wordt (prijs : Nat)
  /-- Lid 3: het is een voorstel, en de reiziger mag kiezen (art. 7:508 lid 2 tot en met 5). -/
  | keuze (prijs : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 1 tot en met 4: het gevolg van de verhoging. -/
@[artikel "7:507" 1, artikel "7:507" 2, artikel "7:507" 3, artikel "7:507" 4]
def Prijsverhoging.gevolg (v : Prijsverhoging) : Prijsgevolg :=
  if !v.mogelijk then .blijft else if v.bovenAcht then .keuze (v.prijs + v.bedrag) else .wordt (v.prijs + v.bedrag)

/-- Een verhoging van 80 euro op een reis van 1000 euro, wegens duurdere brandstof. -/
def voorbeeldVerhoging : Prijsverhoging :=
  { prijs := 100000, posten := [⟨.vervoer true, 8000, true⟩], begin := reistijdstip 100 9, melding := some { melding := { op := reistijdstip 80 20 } } }

/-- **Alleen brandstof, heffingen en wisselkoersen mogen de reis duurder maken.** Hogere hotelprijzen tellen niet, een heffing van het hotel zelf ook niet, en alleen wat rechtstreeks uit de verandering volgt. -/
theorem art7_507_lid2_oorzaken :
    let met (p : List Prijspost) : Prijsgevolg := ({ voorbeeldVerhoging with posten := p } : Prijsverhoging).gevolg
    voorbeeldVerhoging.gevolg = .wordt 108000 ∧ met [⟨.vervoer false, 8000, true⟩] = .blijft ∧ met [⟨.heffing true true, 500, true⟩] = .wordt 100500 ∧ met [⟨.heffing false true, 500, true⟩] = .blijft ∧ met [⟨.heffing true false, 500, true⟩] = .blijft ∧
    met [⟨.wisselkoers true, 1, true⟩] = .wordt 100001 ∧ met [⟨.wisselkoers false, 500, true⟩] = .blijft ∧ met [⟨.andere, 500, true⟩] = .blijft ∧ met [⟨.vervoer true, 500, false⟩] = .blijft ∧
    met [⟨.vervoer true, 3000, true⟩, ⟨.andere, 9000, true⟩, ⟨.wisselkoers true, 1000, true⟩] = .wordt 104000 ∧ met [] = .blijft := by decide

/-- **Precies 8% moet de reiziger slikken, een cent meer niet.** Dan mag hij kiezen. Ook een kleine verhoging moet twintig dagen vooraf zijn gemeld, met redenen en een berekening, en de overeenkomst moet haar toelaten. -/
theorem art7_507_lid3en4_grenzen :
    let v := voorbeeldVerhoging; let m : Prijsmelding := { melding := { op := reistijdstip 80 20 } }
    let gemeld (p : Prijsmelding) : Prijsgevolg := ({ v with melding := some p } : Prijsverhoging).gevolg
    ({ v with posten := [⟨.vervoer true, 8001, true⟩] } : Prijsverhoging).gevolg = .keuze 108001 ∧ v.bovenAcht = false ∧ gemeld m = .wordt 108000 ∧
    gemeld { m with melding := { op := reistijdstip 81 } } = .blijft ∧ ({ v with melding := none } : Prijsverhoging).gevolg = .blijft ∧ gemeld { m with redenen := false } = .blijft ∧ gemeld { m with berekening := false } = .blijft ∧
    gemeld { melding := { m.melding with drager := { ongewijzigd := false } } } = .blijft ∧ gemeld { melding := { m.melding with wijze := { duidelijk := false } } } = .blijft ∧ gemeld { melding := { m.melding with wijze := { begrijpelijk := false } } } = .blijft ∧
    gemeld { melding := { m.melding with wijze := { inHetOogSpringend := false } } } = .wordt 108000 ∧
    (∀ c ∈ [({ voorziet := false } : Prijsclausule), { uitdrukkelijk := false }, { berekening := false }, { vermeldtVerlaging := false }], ({ v with clausule := c } : Prijsverhoging).gevolg = .blijft) := by decide

/-- Een daling van kosten na het sluiten (art. 7:507 lid 5). -/
@[artikel "7:507" 5]
structure Kostendaling where
  oorzaak : Prijsoorzaak
  bedrag : Nat
  op : Reistijdstip
  deriving DecidableEq, Repr

/-- Art. 7:507 lid 5: op welke prijsverlaging heeft de reiziger recht? Elke daling telt, zonder drempel, als zij na het sluiten en vóór het begin valt (lezing 5). -/
@[artikel "7:507" 5]
def art7_507_lid5_verlaging (c : Prijsclausule) (gesloten begin : Reistijdstip) (dalingen : List Kostendaling) : Nat :=
  if c.voorziet then ((dalingen.filter fun d => d.oorzaak.telt && decide (gesloten < d.op) && decide (d.op < begin)).map (·.bedrag)).sum else 0

/-- Art. 7:507 lid 6: wat krijgt de reiziger terug na een verlaging? Wat hij boven de nieuwe prijs betaalde, min de werkelijk gemaakte administratieve kosten. `bewezen`: het bedrag dat de organisator bewees nadat de reiziger daarom vroeg; `none`: hij vroeg er niet om. -/
@[artikel "7:507" 6]
def art7_507_lid6_terug (prijs betaald verlaging kosten : Nat) (bewezen : Option Nat := none) : Nat := betaald - (prijs - verlaging) - bewezen.elim kosten (min kosten)

/-- **Wie de prijs mag verhogen, moet haar ook verlagen.** Voor de reiziger geldt geen drempel van 8% en geen termijn van twintig dagen, en een slordig beding helpt de organisator niet. Zonder zo'n beding verandert er niets. -/
theorem art7_507_lid5_wederkerig :
    let d (o : Prijsoorzaak) (t : Reistijdstip) : List Kostendaling := [⟨o, 700, t⟩, ⟨.wisselkoers true, 5, 30⟩]
    art7_507_lid5_verlaging {} 10 50 (d (.vervoer true) 20) = 705 ∧ art7_507_lid5_verlaging {} 10 50 (d .andere 20) = 5 ∧ art7_507_lid5_verlaging {} 10 50 (d (.vervoer true) 10) = 5 ∧ art7_507_lid5_verlaging {} 10 50 (d (.vervoer true) 50) = 5 ∧
    art7_507_lid5_verlaging {} 10 50 (d (.vervoer true) 11) = 705 ∧ art7_507_lid5_verlaging {} 10 50 (d (.vervoer true) 49) = 705 ∧
    art7_507_lid5_verlaging { berekening := false, vermeldtVerlaging := false } 10 50 (d (.vervoer true) 20) = 705 ∧ art7_507_lid5_verlaging { voorziet := false } 10 50 (d (.vervoer true) 20) = 0 := by decide

/-- **Van de verlaging gaan alleen echte administratiekosten af.** Vraagt de reiziger om bewijs, dan telt alleen wat de organisator bewijst. Wie nog niets te veel betaalde, krijgt niets terug. -/
theorem art7_507_lid6_administratie :
    art7_507_lid6_terug 100000 100000 7000 1500 = 5500 ∧ art7_507_lid6_terug 100000 100000 7000 1500 (some 0) = 7000 ∧ art7_507_lid6_terug 100000 100000 7000 1500 (some 1000) = 6000 ∧ art7_507_lid6_terug 100000 100000 7000 1500 (some 9000) = 5500 ∧
    art7_507_lid6_terug 100000 20000 7000 1500 = 0 ∧ art7_507_lid6_terug 100000 100000 700 1500 = 0 := by decide

/-! ## Andere wijzigingen (art. 7:508) -/

/-- Een wijziging van iets anders dan de prijs, vóór het begin (art. 7:508 lid 1). -/
@[artikel "7:508" 1]
structure Reiswijziging where
  /-- a: de organisator behield zich dit recht in de overeenkomst voor. -/
  voorbehouden : Bool := true
  /-- b (oordeel). -/
  onbeduidend : Bool := true
  /-- c. -/
  melding : Option Reismelding
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 1: mag de organisator eenzijdig wijzigen? Alleen als a, b en c alle drie zijn vervuld. -/
@[artikel "7:508" 1]
def Reiswijziging.magEenzijdig (w : Reiswijziging) : Bool := w.voorbehouden && w.onbeduidend && w.melding.any (·.opvallendEnDuurzaam)

/-- **Een kleine wijziging mag alleen als dat in de overeenkomst staat en de reiziger het goed te horen krijgt.** Een grote wijziging mag nooit eenzijdig, ook niet als de organisator zich dat voorbehield. -/
theorem art7_508_lid1_klein (m : Option Reismelding) (b : Bool) :
    ({ melding := some { op := 5 } } : Reiswijziging).magEenzijdig = true ∧ ({ onbeduidend := false, voorbehouden := b, melding := m } : Reiswijziging).magEenzijdig = false ∧ ({ voorbehouden := false, onbeduidend := b, melding := m } : Reiswijziging).magEenzijdig = false ∧
    ({ melding := none } : Reiswijziging).magEenzijdig = false ∧ ({ melding := some { op := 5, drager := { persoonlijkGericht := false } } } : Reiswijziging).magEenzijdig = false ∧
    ({ melding := some { op := 5, wijze := { inHetOogSpringend := false } } } : Reiswijziging).magEenzijdig = false := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Waarom de reiziger mag kiezen (art. 7:508 lid 2). -/
@[artikel "7:508" 2]
inductive Wijzigingsgrond where
  /-- De organisator wijzigt een van de voornaamste kenmerken van de reisdiensten. `genoodzaakt`: hij ziet zich daartoe genoodzaakt. -/
  | kenmerk (i : Reisinformatie) (genoodzaakt ingrijpend : Bool)
  /-- Een bijzondere wens. `ingewilligd`: de organisator was erop ingegaan (art. 7:504 lid 3 onder a); `lukt`: hij kan eraan tegemoetkomen. -/
  | wens (ingewilligd lukt : Bool)
  | prijs (v : Prijsverhoging)
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 2, aanhef: mag de reiziger kiezen? De kenmerken zijn die van art. 7:502 lid 1 onder a. -/
@[artikel "7:508" 2, artikel "7:507" 3]
def Wijzigingsgrond.geeftKeuze : Wijzigingsgrond → Bool
  | .kenmerk i g s => i.onderdeel == 'a' && g && s
  | .wens i l => i && !l
  | .prijs v => v.mogelijk && v.bovenAcht

/-- Wat de organisator de reiziger vertelt (art. 7:508 lid 3 onder a tot en met d). -/
@[artikel "7:508" 3]
inductive Voorstelpunt where
  /-- a: de voorgestelde wijzigingen. -/ | wijzigingen
  /-- a: "in voorkomend geval", het effect op de prijs. -/ | prijseffect
  /-- b: de termijn voor het antwoord. -/ | termijn
  /-- c: de gevolgen als de reiziger niet op tijd antwoordt. -/ | gevolgStilte
  /-- d: "in voorkomend geval", de vervangende pakketreis. -/ | vervangendeReis
  /-- d: en haar prijs. -/ | prijsVervangendeReis
  deriving DecidableEq, Repr

/-- Alle punten van art. 7:508 lid 3. -/
@[artikel "7:508" 3]
def Voorstelpunt.alle : List Voorstelpunt := [.wijzigingen, .prijseffect, .termijn, .gevolgStilte, .vervangendeReis, .prijsVervangendeReis]

/-- Een voorstel van de organisator om de reis te wijzigen (art. 7:508 lid 2 en 3). -/
@[artikel "7:508" 2, artikel "7:508" 3]
structure Wijzigingsvoorstel where
  grond : Wijzigingsgrond
  begin : Reistijdstip
  melding : Reismelding
  onverwijld : Bool := true
  vermeld : List Voorstelpunt := Voorstelpunt.alle
  /-- De wijziging heeft effect op de prijs. -/
  raaktPrijs : Bool := false
  /-- De organisator biedt een vervangende pakketreis aan. -/
  biedtVervanging : Bool := false
  /-- Het einde van de termijn die hij stelde. -/
  termijnTot : Reistijdstip
  /-- Die termijn is redelijk (oordeel). -/
  termijnRedelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 3: moet de organisator dit vertellen? -/
@[artikel "7:508" 3]
def Wijzigingsvoorstel.nodig (v : Wijzigingsvoorstel) : Voorstelpunt → Bool
  | .prijseffect => v.raaktPrijs
  | .vervangendeReis | .prijsVervangendeReis => v.biedtVervanging
  | .wijzigingen | .termijn | .gevolgStilte => true

/-- Art. 7:508 lid 3: lichtte de organisator de reiziger goed in: onverwijld, opvallend, op een duurzame drager, volledig en met een redelijke termijn? -/
@[artikel "7:508" 3]
def Wijzigingsvoorstel.meldingVoldoet (v : Wijzigingsvoorstel) : Bool :=
  v.onverwijld && v.melding.opvallendEnDuurzaam && v.termijnRedelijk && Voorstelpunt.alle.all fun p => !v.nodig p || v.vermeld.contains p

/-- De keuze van de reiziger (art. 7:508 lid 2 onder a en b). -/
@[artikel "7:508" 2]
inductive Wijzigingskeuze where
  | aanvaarden
  /-- Beëindigen "zonder betaling van een beëindigingsvergoeding". -/
  | beeindigen
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 2: wat gebeurt er na het antwoord van de reiziger? `none`: er is geen (tijdig) antwoord, of het is geen geval van lid 2 (lezing 6). -/
@[artikel "7:508" 2]
def Wijzigingsvoorstel.uitkomst (v : Wijzigingsvoorstel) (antwoord : Option (Wijzigingskeuze × Reistijdstip)) : Option Wijzigingskeuze :=
  if v.grond.geeftKeuze && decide (v.melding.op < v.begin) then (antwoord.filter fun a => decide (a.2 ≤ v.termijnTot) || !v.termijnRedelijk).map (·.1) else none

/-- Een voorstel om naar een ander hotel te gaan. -/
def voorbeeldVoorstel : Wijzigingsvoorstel :=
  { grond := .kenmerk .accommodatie true true, begin := reistijdstip 100, melding := { op := reistijdstip 50 }, termijnTot := reistijdstip 60 }

/-- **Een ander hotel, een niet te vervullen wens of meer dan 8% erbij: dan mag de reiziger kiezen.** Bij een kleine wijziging, een wens waar de organisator nooit ja op zei, een ander kenmerk dan die van art. 7:502 lid 1 onder a of een verhoging van precies 8% niet. -/
theorem art7_508_lid2_wanneer :
    let duur : Prijsverhoging := { voorbeeldVerhoging with posten := [⟨.vervoer true, 9000, true⟩] }
    (Wijzigingsgrond.kenmerk .accommodatie true true).geeftKeuze = true ∧ (Wijzigingsgrond.kenmerk .accommodatie true false).geeftKeuze = false ∧ (Wijzigingsgrond.kenmerk .accommodatie false true).geeftKeuze = false ∧
    (Wijzigingsgrond.kenmerk .verzekering true true).geeftKeuze = false ∧ (Wijzigingsgrond.wens true false).geeftKeuze = true ∧ (Wijzigingsgrond.wens true true).geeftKeuze = false ∧ (Wijzigingsgrond.wens false false).geeftKeuze = false ∧
    (Wijzigingsgrond.prijs duur).geeftKeuze = true ∧ (Wijzigingsgrond.prijs voorbeeldVerhoging).geeftKeuze = false ∧ (Wijzigingsgrond.prijs { duur with melding := none }).geeftKeuze = false := by decide

/-- **Lid 3 van art. 7:507 en lid 2 van art. 7:508 gaan over dezelfde verhogingen.** De reiziger mag precies dan kiezen als de verhoging een voorstel is. -/
theorem art7_507_508_zelfdeGrens (v : Prijsverhoging) : (Wijzigingsgrond.prijs v).geeftKeuze = true ↔ v.gevolg = .keuze (v.prijs + v.bedrag) := by
  simp only [Wijzigingsgrond.geeftKeuze, Prijsverhoging.gevolg]
  cases v.mogelijk <;> cases v.bovenAcht <;> simp

/-- **Antwoordt de reiziger niet of te laat, dan zegt de wet niet wat er gebeurt.** Op het laatste moment van de termijn is zijn antwoord nog goed. Was de termijn te kort, dan telt ook een later antwoord. -/
theorem art7_508_lid2_antwoord (k : Wijzigingskeuze) :
    let v := voorbeeldVoorstel
    v.uitkomst (some (k, reistijdstip 60)) = some k ∧ v.uitkomst (some (k, reistijdstip 60 0 1)) = none ∧ v.uitkomst none = none ∧ ({ v with termijnRedelijk := false } : Wijzigingsvoorstel).uitkomst (some (k, reistijdstip 61)) = some k ∧
    ({ v with grond := .kenmerk .accommodatie true false } : Wijzigingsvoorstel).uitkomst (some (k, reistijdstip 55)) = none ∧ ({ v with melding := { op := reistijdstip 100 } } : Wijzigingsvoorstel).uitkomst (some (k, reistijdstip 55)) = none := by cases k <;> decide

/-- **De organisator vertelt ook wat er gebeurt als de reiziger zwijgt.** Het effect op de prijs en een vervangende reis noemt hij alleen als die er zijn. -/
theorem art7_508_lid3_inhoud :
    let v := voorbeeldVoorstel
    v.meldingVoldoet = true ∧ Voorstelpunt.alle.filter v.nodig = [.wijzigingen, .termijn, .gevolgStilte] ∧ Voorstelpunt.alle.filter ({ v with raaktPrijs := true, biedtVervanging := true } : Wijzigingsvoorstel).nodig = Voorstelpunt.alle ∧
    (∀ w ∈ [{ v with onverwijld := false }, { v with termijnRedelijk := false }, { v with vermeld := [.wijzigingen, .termijn] }, { v with biedtVervanging := true, vermeld := Voorstelpunt.alle.erase .prijsVervangendeReis },
      { v with melding := { op := 0, wijze := { duidelijk := false } } }, { v with melding := { op := 0, drager := { toegankelijk := false } } }], w.meldingVoldoet = false) ∧
    ({ v with vermeld := [.wijzigingen, .termijn, .gevolgStilte] } : Wijzigingsvoorstel).meldingVoldoet = true := by decide

/-- Art. 7:508 lid 4: op welke prijsverlaging heeft de reiziger recht als de wijziging of de vervangende pakketreis de kwaliteit "of" de kosten vermindert? `passend`: het passende bedrag (oordeel). -/
@[artikel "7:508" 4]
def art7_508_lid4_verlaging (kwaliteitMinder kostenMinder : Bool) (passend : Nat) : Nat := if kwaliteitMinder || kostenMinder then passend else 0

/-- **Ook als het nieuwe hotel even goed maar goedkoper is, gaat de prijs omlaag.** -/
theorem art7_508_lid4_ofKosten (p : Nat) : art7_508_lid4_verlaging false true p = p ∧ art7_508_lid4_verlaging true false p = p ∧ art7_508_lid4_verlaging false false p = 0 := ⟨rfl, rfl, rfl⟩

/-! ## Terugbetalen (art. 7:508 lid 5 en 7:509 lid 6 en 7) -/

/-- Wie voor de reis betaalde. -/
@[artikel "7:508" 5, artikel "7:509" 6]
inductive Reisbetaler where
  | reiziger
  /-- Een ander, namens de reiziger. -/
  | namensReiziger
  /-- Een ander, voor zichzelf. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 5 en 7:509 lid 6: "alle door of namens de reiziger betaalde bedragen". -/
@[artikel "7:508" 5, artikel "7:509" 6]
def voorReisBetaald (betalingen : List (Reisbetaler × Nat)) : Nat := ((betalingen.filter (·.1 != .ander)).map (·.2)).sum

/-- Art. 7:508 lid 5 en 7:509 lid 7: de laatste dag om terug te betalen: veertien dagen na de beëindiging (lezing 10). -/
@[artikel "7:508" 5, artikel "7:509" 7]
def reisTerugUiterlijk (beeindigd : Dag) : Dag := AlgemeneTermijnenwet.verschuif (beeindigd + 14)

/-- Een terugbetaling door de organisator. -/
@[artikel "7:508" 5, artikel "7:509" 7]
structure Reisterugbetaling where
  verschuldigd : Nat
  /-- De dag waarop de overeenkomst is beëindigd. -/
  beeindigd : Dag
  terugbetaald : Nat
  op : Dag
  /-- Zij is onverwijld gedaan (oordeel). -/
  onverwijld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:508 lid 5 en 7:509 lid 7: is volledig, onverwijld en in elk geval binnen veertien dagen terugbetaald? -/
@[artikel "7:508" 5, artikel "7:509" 7]
def Reisterugbetaling.voldoet (t : Reisterugbetaling) : Bool := t.verschuldigd == 0 || (decide (t.verschuldigd ≤ t.terugbetaald) && t.onverwijld && decide (t.op ≤ reisTerugUiterlijk t.beeindigd))

/-- **Het geld is binnen veertien dagen terug.** Na een beëindiging op maandag 1 juni 2026 uiterlijk op maandag 15 juni. Eindigt de termijn op zaterdag, dan mag het nog op maandag. Wie het geld al had kunnen terugstorten, mag die dagen niet volmaken. -/
theorem art7_509_lid7_termijn :
    let d := Datum.nr ⟨2026, 6, 1⟩; let t : Reisterugbetaling := { verschuldigd := 500, beeindigd := d, terugbetaald := 500, op := d + 14 }
    reisTerugUiterlijk d = Datum.nr ⟨2026, 6, 15⟩ ∧ reisTerugUiterlijk (Datum.nr ⟨2026, 6, 6⟩) = Datum.nr ⟨2026, 6, 22⟩ ∧ t.voldoet = true ∧ ({ t with op := d + 15 } : Reisterugbetaling).voldoet = false ∧ ({ t with onverwijld := false } : Reisterugbetaling).voldoet = false ∧
    ({ t with terugbetaald := 499 } : Reisterugbetaling).voldoet = false ∧ ({ t with verschuldigd := 0, terugbetaald := 0, op := d + 90 } : Reisterugbetaling).voldoet = true := by decide +kernel

/-- Art. 7:508 lid 5: wat krijgt de reiziger terug als hij beëindigt, en uiterlijk op welke dag? Alles, tenzij hij een vervangende pakketreis aanvaardt. `none`: hij beëindigde niet op grond van lid 2 onder b. -/
@[artikel "7:508" 5]
def Wijzigingsvoorstel.terug (v : Wijzigingsvoorstel) (keuze : Wijzigingskeuze) (op : Reistijdstip) (vervangingAanvaard : Bool) (betalingen : List (Reisbetaler × Nat)) : Option (Nat × Dag) :=
  if v.uitkomst (some (keuze, op)) == some .beeindigen && !vervangingAanvaard then some (voorReisBetaald betalingen, reisTerugUiterlijk (reisdag op)) else none

/-- **Wie de wijziging niet wil, krijgt alles terug, ook wat zijn ouders voor hem betaalden.** Neemt hij de vervangende reis, dan niet. -/
theorem art7_508_lid5_allesTerug :
    let d := Datum.nr ⟨2026, 6, 1⟩; let b : List (Reisbetaler × Nat) := [(.reiziger, 30000), (.namensReiziger, 20000), (.ander, 700)]
    let v : Wijzigingsvoorstel := { voorbeeldVoorstel with begin := reistijdstip (d + 60), melding := { op := reistijdstip (d - 3) }, termijnTot := reistijdstip (d + 7) }
    v.terug .beeindigen (reistijdstip d 15) false b = some (50000, d + 14) ∧ v.terug .beeindigen (reistijdstip d 15) true b = none ∧ v.terug .aanvaarden (reistijdstip d 15) false b = none ∧ v.terug .beeindigen (reistijdstip (d + 8)) false b = none := by decide +kernel

/-! ## De reiziger beëindigt (art. 7:509 lid 1 tot en met 4) -/

/-- Een gestandaardiseerde beëindigingsvergoeding uit de overeenkomst (art. 7:509 lid 2). -/
@[artikel "7:509" 2]
structure Standaardvergoeding where
  /-- Het bedrag bij dit tijdstip van beëindiging. -/
  bedrag : Nat
  redelijk : Bool := true
  /-- Zij is gebaseerd op het tijdstip van de beëindiging vóór het begin, … -/
  naarTijdstip : Bool := true
  /-- … op de verwachte kostenbesparingen … -/
  naarBesparing : Bool := true
  /-- … en op de verwachte inkomsten uit alternatief gebruik van de reisdiensten. -/
  naarAnderGebruik : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:509 lid 2, eerste zin: mag deze vergoeding in de overeenkomst staan? -/
@[artikel "7:509" 2]
def Standaardvergoeding.geldig (s : Standaardvergoeding) : Bool := s.redelijk && s.naarTijdstip && s.naarBesparing && s.naarAnderGebruik

/-- Waar iets gebeurt (art. 7:509 lid 3). -/
@[artikel "7:509" 3]
inductive Rampplaats where
  | bestemming
  /-- In de onmiddellijke omgeving daarvan. -/
  | omgeving
  | elders
  deriving DecidableEq, Repr

/-- Iets dat de reis raakt, zoals een orkaan of een epidemie (art. 7:509 lid 3). -/
@[artikel "7:509" 3]
structure Bestemmingsramp where
  omstandigheid : Reisomstandigheid := {}
  plaats : Rampplaats := .bestemming
  /-- Aanzienlijke gevolgen voor de uitvoering van de pakketreis (oordeel). -/
  raaktUitvoering : Bool := false
  /-- Aanzienlijke gevolgen voor het personenvervoer naar de bestemming (oordeel). -/
  raaktVervoer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:509 lid 3: geeft dit recht om kosteloos te beëindigen? -/
@[artikel "7:509" 3]
def Bestemmingsramp.telt (b : Bestemmingsramp) : Bool := b.omstandigheid.onvermijdbaarEnBuitengewoon && b.plaats != .elders && (b.raaktUitvoering || b.raaktVervoer)

/-- Een reiziger die niet meer wil gaan (art. 7:509 lid 1 tot en met 4). Bedragen in centen. -/
@[artikel "7:509" 1, artikel "7:509" 2, artikel "7:509" 3, artikel "7:509" 4]
structure Reisannulering where
  op : Reistijdstip
  begin : Reistijdstip
  prijs : Nat
  betalingen : List (Reisbetaler × Nat) := []
  /-- De organisator verlangt een beëindigingsvergoeding (lid 1: de reiziger "kan … worden verplicht"). -/
  verlangd : Bool := true
  standaard : Option Standaardvergoeding := none
  /-- Wat de organisator door de beëindiging aan kosten bespaart. -/
  besparing : Nat := 0
  /-- Zijn inkomsten uit alternatief gebruik van de reisdiensten. -/
  anderGebruik : Nat := 0
  ramp : Option Bestemmingsramp := none
  deriving DecidableEq, Repr

/-- Art. 7:509 lid 1 en 3: kan de reiziger nog beëindigen? "te allen tijde … vóór het begin". -/
@[artikel "7:509" 1, artikel "7:509" 3]
def Reisannulering.kan (a : Reisannulering) : Bool := decide (a.op < a.begin)

/-- Art. 7:509 lid 3: is het een kosteloze beëindiging? -/
@[artikel "7:509" 3]
def Reisannulering.kosteloos (a : Reisannulering) : Bool := a.ramp.any (·.telt)

/-- Art. 7:509 lid 1, 2 en 3: de beëindigingsvergoeding: het vaste bedrag, of anders de prijs min de besparingen en de inkomsten uit ander gebruik (lezing 7). -/
@[artikel "7:509" 1, artikel "7:509" 2, artikel "7:509" 3]
def Reisannulering.vergoeding (a : Reisannulering) : Nat :=
  if !a.verlangd || a.kosteloos then 0 else (a.standaard.filter (·.geldig)).elim (a.prijs - (a.besparing + a.anderGebruik)) (·.bedrag)

/-- De uitkomst als de reiziger of de organisator beëindigt. -/
@[artikel "7:509" 4, artikel "7:509" 5, artikel "7:509" 6, artikel "7:509" 7]
structure Reisafrekening where
  /-- Wat de organisator terugbetaalt. -/
  terug : Nat
  /-- Wat de reiziger nog moet betalen. -/
  bij : Nat := 0
  /-- De laatste dag voor de terugbetaling. -/
  uiterlijk : Dag
  /-- Deze bepaling sluit een schadevergoeding voor de reiziger uit (lid 4 en 5). -/
  geenSchadevergoeding : Bool
  deriving DecidableEq, Repr

/-- Art. 7:509 lid 1 tot en met 4, 6 en 7: hoe wordt er afgerekend? `none`: beëindigen kan niet meer. -/
@[artikel "7:509" 1, artikel "7:509" 4, artikel "7:509" 6, artikel "7:509" 7]
def Reisannulering.afrekening (a : Reisannulering) : Option Reisafrekening :=
  if a.kan then
    let b := voorReisBetaald a.betalingen
    some { terug := b - a.vergoeding, bij := a.vergoeding - b, uiterlijk := reisTerugUiterlijk (reisdag a.op), geenSchadevergoeding := a.kosteloos }
  else none

/-- Art. 7:509 lid 2, derde zin: verantwoordde de organisator het bedrag als de reiziger daarom vroeg? -/
@[artikel "7:509" 2]
def art7_509_lid2_verantwoord (gevraagd verantwoord : Bool) : Bool := !gevraagd || verantwoord

/-- Een reis van 1000 euro waarvan 600 euro is betaald. -/
def voorbeeldAnnulering : Reisannulering :=
  { op := reistijdstip (Datum.nr ⟨2026, 6, 1⟩) 12, begin := reistijdstip (Datum.nr ⟨2026, 7, 1⟩) 8, prijs := 100000, betalingen := [(.reiziger, 60000)], besparing := 45000, anderGebruik := 15000 }

/-- **Tot het laatste moment kan de reiziger ervan af, maar gratis is dat niet.** Hij betaalt het redelijke vaste bedrag uit het contract, of anders wat de organisator werkelijk misloopt. Een vast bedrag dat niet op alle drie de gronden rust, telt niet. -/
theorem art7_509_lid1en2_vergoeding :
    let a := voorbeeldAnnulering; let met (s : Standaardvergoeding) : Nat := ({ a with standaard := some s } : Reisannulering).vergoeding
    a.vergoeding = 40000 ∧ a.afrekening = some ⟨20000, 0, Datum.nr ⟨2026, 6, 15⟩, false⟩ ∧ met { bedrag := 25000 } = 25000 ∧
    (∀ s ∈ [({ bedrag := 90000, redelijk := false } : Standaardvergoeding), { bedrag := 90000, naarTijdstip := false }, { bedrag := 90000, naarBesparing := false }, { bedrag := 90000, naarAnderGebruik := false }], met s = 40000) ∧
    ({ a with verlangd := false } : Reisannulering).vergoeding = 0 ∧ ({ a with betalingen := [(.namensReiziger, 10000)] } : Reisannulering).afrekening = some ⟨0, 30000, Datum.nr ⟨2026, 6, 15⟩, false⟩ ∧
    ({ a with op := a.begin } : Reisannulering).afrekening = none ∧ ({ a with op := a.begin - 1 } : Reisannulering).kan = true ∧
    art7_509_lid2_verantwoord true false = false ∧ art7_509_lid2_verantwoord true true = true ∧ art7_509_lid2_verantwoord false false = true := by decide +kernel

/-- **Bij een ramp op de bestemming gaat het hele bedrag terug, maar schadevergoeding is er niet.** Ook als alleen de vlucht erheen is geraakt, of als het vlak bij de bestemming is. Een ramp elders, een klein gevolg of iets dat te vermijden was, is niet genoeg. -/
theorem art7_509_lid3en4_ramp :
    let a := voorbeeldAnnulering; let met (r : Bestemmingsramp) : Option Reisafrekening := ({ a with ramp := some r, standaard := some { bedrag := 90000 } } : Reisannulering).afrekening
    let alles : Option Reisafrekening := some ⟨60000, 0, Datum.nr ⟨2026, 6, 15⟩, true⟩
    met { raaktUitvoering := true } = alles ∧ met { raaktVervoer := true } = alles ∧ met { raaktUitvoering := true, plaats := .omgeving } = alles ∧
    (∀ r ∈ [({} : Bestemmingsramp), { raaktUitvoering := true, plaats := .elders }, { raaktUitvoering := true, omstandigheid := { nietTeVermijden := false } }, { raaktVervoer := true, omstandigheid := { onafhankelijkVanWil := false } }],
      met r = some ⟨0, 30000, Datum.nr ⟨2026, 6, 15⟩, false⟩) ∧ ({ a with ramp := some { raaktUitvoering := true }, op := a.begin } : Reisannulering).afrekening = none := by decide +kernel

/-- **Een pakketreis kent geen bedenktijd, maar wel een recht om altijd te beëindigen.** Art. 6:230o geldt niet voor een pakketreis. Art. 7:509 geeft daarvoor iets anders: het kan tot het begin, maar tegen een vergoeding. De organisator moet dat vooraf vertellen (art. 7:502
lid 1 onder g). -/
theorem art7_509_lid1_geenBedenktijd (r : Reiscombinatie) (h : r.isPakketreis = true) :
    (r.bijzonderContract.any fun b => !b.regelGeldt ("o", 1)) = true ∧ voorbeeldAnnulering.kan = true ∧ 0 < voorbeeldAnnulering.vergoeding ∧ ({ reis := r } : Reisgegevens).nodig .beeindigen = true := by
  refine ⟨?_, by decide, by decide, rfl⟩
  simp only [Reiscombinatie.bijzonderContract, h]; decide

/-! ## De organisator beëindigt (art. 7:509 lid 5 tot en met 7) -/

/-- Art. 7:509 lid 5 onder a, 1° tot en met 3°: hoorde de reiziger het op tijd? `duur` in minuten: meer dan zes dagen, twee tot en met zes dagen, of minder dan twee dagen (lezing 8). -/
@[artikel "7:509" 5]
def art7_509_lid5_opTijd (duur : Nat) (gemeld begin : Reistijdstip) : Bool :=
  if reisuren (6 * 24) < duur then dagenVoorReis 20 gemeld begin else if reisuren (2 * 24) ≤ duur then dagenVoorReis 7 gemeld begin else decide (gemeld + reisuren 48 ≤ begin)

/-- Waarom de organisator beëindigt (art. 7:509 lid 5). -/
@[artikel "7:509" 5]
inductive Organisatorgrond where
  /-- a: te weinig inschrijvingen. `minimum` en `termijn`: wat de overeenkomst daarover zegt; `none`: niets (lezing 9). -/
  | teWeinig (ingeschreven : Nat) (minimum : Option Nat) (termijn : Option Reistijdstip)
  /-- b: hij kan niet uitvoeren. `daardoor`: dat is het gevolg van de omstandigheid; `onverwijld`: hij meldde het onverwijld. -/
  | nietUitvoerbaar (o : Reisomstandigheid) (daardoor onverwijld : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:509 lid 5 onder a en b: geldt deze grond, als de reiziger op `gemeld` hoorde dat de overeenkomst wordt beëindigd? -/
@[artikel "7:509" 5]
def Organisatorgrond.geldt (g : Organisatorgrond) (duur : Nat) (gemeld begin : Reistijdstip) : Bool := match g with
  | .teWeinig n m t => m.any (n < ·) && t.any (gemeld ≤ ·) && art7_509_lid5_opTijd duur gemeld begin
  | .nietUitvoerbaar o d v => o.onvermijdbaarEnBuitengewoon && d && v && decide (gemeld < begin)

/-- Art. 7:509 lid 5 tot en met 7: hoe rekent de organisator af als hij beëindigt? Alles terug, zonder schadevergoeding. `none`: hij heeft dit recht niet, of het is geen pakketreis onder de titel. -/
@[artikel "7:509" 5, artikel "7:509" 6, artikel "7:509" 7]
def Organisatorgrond.afrekening (g : Organisatorgrond) (r : Reiscombinatie) (gemeld : Reistijdstip) (betalingen : List (Reisbetaler × Nat)) : Option Reisafrekening :=
  if r.pakketOnderTitel && r.begin.any (g.geldt r.duur gemeld) then some { terug := voorReisBetaald betalingen, uiterlijk := reisTerugUiterlijk (reisdag gemeld), geenSchadevergoeding := true } else none

/-- **Hoe korter de reis, hoe later de organisator nog mag afzeggen.** Meer dan zes dagen: twintig dagen vooraf. Twee tot en met zes dagen: zeven dagen. Minder dan twee dagen: 48 uur. -/
theorem art7_509_lid5_termijnen :
    let b := reistijdstip 100 9; let op (duur : Nat) (t : Reistijdstip) : Bool := art7_509_lid5_opTijd duur t b
    op 8641 (reistijdstip 80 23) = true ∧ op 8641 (reistijdstip 81) = false ∧ op 8640 (reistijdstip 81) = true ∧ op 8640 (reistijdstip 93 23) = true ∧ op 8640 (reistijdstip 94) = false ∧
    op 2880 (reistijdstip 93 23) = true ∧ op 2880 (reistijdstip 94) = false ∧ op 2879 (reistijdstip 94) = true ∧ op 2879 (reistijdstip 98 9) = true ∧ op 2879 (reistijdstip 98 9 1) = false := by decide

/-- **De organisator mag alleen afzeggen bij te weinig deelnemers of overmacht.** Precies genoeg deelnemers is genoeg. De termijn uit de overeenkomst geldt ook als zij vroeger valt dan die van de wet, en een latere termijn helpt hem niet. -/
theorem art7_509_lid5_gronden :
    let b := reistijdstip 100 9; let laat := reistijdstip 99; let w (n : Nat) (m : Option Nat) (t : Option Reistijdstip) (op : Reistijdstip) : Bool := (Organisatorgrond.teWeinig n m t).geldt 10000 op b
    w 9 (some 10) (some (reistijdstip 75)) (reistijdstip 75) = true ∧ w 9 (some 10) (some (reistijdstip 75)) (reistijdstip 75 0 1) = false ∧ w 9 (some 10) (some (reistijdstip 90)) (reistijdstip 85) = false ∧ w 10 (some 10) (some (reistijdstip 75)) (reistijdstip 70) = false ∧
    w 9 none (some (reistijdstip 75)) (reistijdstip 70) = false ∧ w 9 (some 10) none (reistijdstip 70) = false ∧
    (Organisatorgrond.nietUitvoerbaar {} true true).geldt 10000 laat b = true ∧ (Organisatorgrond.nietUitvoerbaar {} true true).geldt 10000 b b = false ∧ (Organisatorgrond.nietUitvoerbaar {} false true).geldt 10000 laat b = false ∧
    (Organisatorgrond.nietUitvoerbaar {} true false).geldt 10000 laat b = false ∧ (Organisatorgrond.nietUitvoerbaar { nietTeVermijden := false } true true).geldt 10000 laat b = false := by decide

/-- **Zegt de organisator rechtmatig af, dan krijgt de reiziger alles terug en verder niets.** -/
theorem art7_509_lid5_afrekening :
    let d := Datum.nr ⟨2026, 6, 1⟩
    let r : Reiscombinatie := { diensten := [{ inhoud := .personenvervoer, begint := reistijdstip (d + 25), eindigt := reistijdstip (d + 25) 4 }, { inhoud := .accommodatie false false, begint := reistijdstip (d + 25) 6, eindigt := reistijdstip (d + 35) }], gronden := [.term true true], overnachting := true }
    let g : Organisatorgrond := .teWeinig 5 (some 10) (some (reistijdstip (d + 24))); let b : List (Reisbetaler × Nat) := [(.reiziger, 60000), (.namensReiziger, 100), (.ander, 7)]
    g.afrekening r (reistijdstip d) b = some ⟨60100, 0, d + 14, true⟩ ∧ g.afrekening r (reistijdstip (d + 6)) b = none ∧ g.afrekening { r with gronden := [] } (reistijdstip d) b = none := by decide +kernel

/-- **Wat de reiziger vooraf over het minimumaantal hoort, is precies wat de organisator later nodig heeft.** Bij een minimumaantal moet de termijn van art. 7:509 lid 5 onder a worden verstrekt (art. 7:502 lid 1 onder e), en die termijn is deel van de overeenkomst (art. 7:503).
Zonder termijn in de overeenkomst kan de organisator niet wegens te weinig inschrijvingen beëindigen. -/
theorem art7_502_509_minimumaantal (r : Reiscombinatie) (n duur gemeld begin : Nat) (m : Option Nat) :
    ({ reis := r, heeftMinimum := true } : Reisgegevens).nodig .termijnMinimumaantal = true ∧ Reisinformatie.termijnMinimumaantal.onderdeelOvereenkomst = true ∧ Reisinformatie.termijnMinimumaantal.onderdeel = 'e' ∧
    (Organisatorgrond.teWeinig n m none).geldt duur gemeld begin = false := ⟨rfl, by decide, rfl, by simp [Organisatorgrond.geldt]⟩

/-- **In elk contract staat dat de reis is over te dragen, en dat recht hangt niet van het contract af.** Art. 7:504 lid 3 onder h eist de vermelding; `Reisoverdracht.mogelijk` vraagt niet of zij er staat. Wie een week van tevoren meldt en geen voorwaarden hoeft te vervullen,
kan altijd overdragen. -/
theorem art7_504_506_overdracht (c : Reiscontractfeiten) (o : Reisoverdracht) (m : Reismelding) (hm : o.melding = some m) (hd : m.drager.duurzaam = true) (ho : m.op < o.begin) (h7 : dagenVoorReis 7 m.op o.begin = true) (hv : o.voorwaarden = []) :
    c.nodig .overdracht = true ∧ o.mogelijk = true := by
  refine ⟨rfl, ?_⟩
  simp [Reisoverdracht.mogelijk, Reisoverdracht.opTijdGemeld, hm, hd, ho, h7, hv]

end Wetgeving.BurgerlijkWetboek
