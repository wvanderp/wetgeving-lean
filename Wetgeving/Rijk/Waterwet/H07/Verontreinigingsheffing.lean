import Wetgeving.Rijk.Waterschapswet.H17b.Zuiveringsheffing

/-!
# Waterwet, art. 7.1–7.5: de verontreinigingsheffing, wie betaalt en waarover

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

Wie afvalwater rechtstreeks op een sloot, rivier of plas loost, betaalt deze heffing; wie het riool gebruikt, betaalt de zuiveringsheffing van de Waterschapswet. Eenheden zijn duizendsten van een vervuilingseenheid en gewichten zijn in gram, zoals daar.
-/

namespace Wetgeving.Waterwet

open Waterschapswet (Afvoersituatie Meting Waterinname Taak Stof Stofregel)

/-- Wie een oppervlaktewaterlichaam beheert. Waterschappen krijgen een nummer. -/
@[artikel "7.2" 1, artikel "7.2" 2]
inductive Beheerder where
  | rijk
  | waterschap (nr : Nat)
  deriving DecidableEq, Repr

vereist Omgevingswet art "2.19" lid 2 voor Beheerder omdat "onder a: het beheer van rijkswateren"

/-- Waarop iemand loost (art. 7.1). -/
@[artikel "7.1" 1, artikel "7.1" 2]
inductive Bestemming where
  | oppervlaktewater (beheerder : Beheerder)
  /-- Lid 2: de exclusieve economische zone, het deel van de Noordzee buiten twaalf mijl. -/
  | exclusieveEconomischeZone
  /-- Riool of een ander systeem: dat is geen lozen in de zin van deze wet. -/
  | geenOppervlaktewater
  deriving DecidableEq, Repr

/-- Art. 7.1 lid 1 en 2 en 7.2 lid 1 en 2: wie de heffing kan opleggen; `none`: er is geen heffing. Het Rijk heft altijd, een waterschap alleen als zijn algemeen bestuur de heffing heeft ingesteld. -/
@[artikel "7.1" 1, artikel "7.1" 2, artikel "7.2" 1, artikel "7.2" 2]
def Bestemming.heffer (ingesteld : Nat → Bool) : Bestemming → Option Beheerder
  | .oppervlaktewater .rijk => some .rijk
  | .oppervlaktewater (.waterschap w) => if ingesteld w then some (.waterschap w) else none
  | .exclusieveEconomischeZone | .geenOppervlaktewater => none

/-- **Op rijkswater betaalt iedere lozer, op een sloot van het waterschap alleen als het waterschap dat wil.** Ver op zee is er geen heffing. -/
theorem heffer_grenzen (i : Nat → Bool) (w : Nat) : (Bestemming.oppervlaktewater .rijk).heffer i = some .rijk ∧ ((Bestemming.oppervlaktewater (.waterschap w)).heffer i = some (.waterschap w) ↔ i w = true) ∧ Bestemming.exclusieveEconomischeZone.heffer i = none ∧
    Bestemming.geenOppervlaktewater.heffer i = none := by refine ⟨rfl, ?_, rfl, rfl⟩; simp [Bestemming.heffer]

/-! ## Art. 7.2 lid 3–5: wie betaalt, en waarvoor -/

/-- Hoe er wordt geloosd, voor de vraag wie betaalt (art. 7.2 lid 3). `P`: personen. -/
@[artikel "7.2" 3]
inductive Lozingssituatie (P : Type) where
  /-- a en c: vanuit een woon- of bedrijfsruimte, of zonder ruimte. -/
  | gebruik (s : Afvoersituatie P)
  /-- b: met een riolering of een zuiveringtechnisch werk. -/
  | werk (beheerder : P)
  deriving DecidableEq, Repr

/-- Art. 7.2 lid 3 en 4: aan wie de heffing wordt opgelegd. De regels voor een verhuurde of in gebruik gegeven ruimte (lid 4) gelden alleen bij een waterschap; bij het Rijk betaalt de gebruiker zelf. -/
@[artikel "7.2" 3, artikel "7.2" 4]
def Lozingssituatie.heffingplichtige {P : Type} (heffer : Beheerder) : Lozingssituatie P → P
  | .werk beheerder => beheerder
  | .gebruik s =>
    match heffer, s with
    | .waterschap _, s => s.heffingplichtige
    | .rijk, .deelInGebruikGegeven _ nemer => nemer
    | .rijk, .volgtijdig _ gebruiker => gebruiker
    | .rijk, .gebruiker p | .rijk, .huishouden p | .rijk, .anders p => p

/-- **Een vakantiehuis met een eigen lozing: bij het waterschap betaalt de verhuurder, bij het Rijk de gast.** Alleen het waterschap heeft de regel van lid 4, en de verhuurder kan de heffing daar op de gast verhalen. In andere gevallen maakt het niet uit wie heft. -/
theorem heffingplichtige_rijkOfWaterschap (a b w : Nat) : (Lozingssituatie.gebruik (.volgtijdig a b)).heffingplichtige (.waterschap w) = a ∧ (Lozingssituatie.gebruik (.volgtijdig a b)).heffingplichtige .rijk = b ∧ (Afvoersituatie.volgtijdig a b).verhaalOp = some b ∧
    (Lozingssituatie.gebruik (.deelInGebruikGegeven a b)).heffingplichtige (.waterschap w) = a ∧ (Lozingssituatie.gebruik (.deelInGebruikGegeven a b)).heffingplichtige .rijk = b ∧
    (∀ h, (Lozingssituatie.gebruik (.gebruiker a)).heffingplichtige h = a ∧ (Lozingssituatie.gebruik (.huishouden a)).heffingplichtige h = a ∧ (Lozingssituatie.gebruik (.anders a)).heffingplichtige h = a ∧ (Lozingssituatie.werk a).heffingplichtige h = a) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 7.1 lid 1 en 7.2 lid 4 onder a: de letter van art. 123 lid 3 Waterschapswet van de ambtenaar die het lid van een huishouden aanwijst: de heffingsambtenaar, onder b. -/
@[artikel "7.1" 1, artikel "7.2" 4]
def huishoudenAangewezenDoor : Char := 'b'

/-- **Bij de verontreinigingsheffing wijst de heffingsambtenaar de betaler aan, bij de zuiveringsheffing een andere ambtenaar.** De twee heffingen zijn verder bijna gelijk; de Waterschapswet wijst op dit punt af. -/
theorem huishouden_andereAmbtenaar : Waterschapswet.huishoudenAangewezenDoor .watersysteemheffing = some huishoudenAangewezenDoor ∧ Waterschapswet.huishoudenAangewezenDoor .zuiveringsheffing ≠ some huishoudenAangewezenDoor := by decide

/-- Art. 7.2 lid 5: mag een waterschap de opbrengst voor deze taak gebruiken? Alleen voor het beheer van het watersysteem. -/
@[artikel "7.2" 5]
def art7_2_lid5_besteding (t : Taak) : Bool := t.volgensOmgevingswet == some (.watersystemen true)

/-- **Geld van lozers gaat naar schone sloten en dijken, niet naar de zuivering.** Het vult dus dezelfde taken als de watersysteemheffing. -/
theorem besteding_alsWatersysteemheffing (t : Taak) : art7_2_lid5_besteding t = (t.heffing == some .watersysteemheffing) := by cases t <;> decide

/-! ## Art. 7.3 en 7.5: hoeveel eenheden -/

/-- Art. 7.3 lid 2: telt de stof mee? Sinds 1 juli 2014 alleen nog het zuurstofverbruik. -/
@[artikel "7.3" 2]
def telt (s : Stof) : Bool := s == .zuurstof

/-- Art. 7.3 lid 2: het zuurstofverbruik in gram dat per jaar één vervuilingseenheid is: 54,8 kilogram. -/
@[artikel "7.3" 2]
def gramPerEenheid : Nat := 54800

/-- Art. 7.3: het aantal eenheden van een stof die in een kalenderjaar is geloosd, naar beneden afgerond op duizendsten. -/
@[artikel "7.3" 1, artikel "7.3" 2]
def stofEenheden (s : Stof) (gram : Nat) : Nat := if telt s then gram * 1000 / gramPerEenheid else 0

/-- **Wie kwik op de rivier loost, betaalt er geen heffing over; wie het in het riool brengt wel.** Voor zuurstofverbruik rekenen beide wetten gelijk. -/
theorem stof_naastZuiveringsheffing (g : Nat) : stofEenheden .zuurstof g = Stofregel.eenheden {} .zuurstof g ∧ stofEenheden .giftigeMetalen g = 0 ∧ stofEenheden .fosfor g = 0 ∧ Stofregel.eenheden {} .giftigeMetalen 100 = 1000 ∧
    ([Stof.zuurstof, .zwareMetalen, .giftigeMetalen, .chloride, .sulfaat, .fosfor].map telt) = [true, false, false, false, false, false] ∧ gramPerEenheid = Stof.zuurstof.gramPerEenheid := by
  refine ⟨?_, rfl, rfl, by decide, by decide, rfl⟩
  simp only [stofEenheden, telt, Stofregel.eenheden, gramPerEenheid, Stof.gramPerEenheid]
  simp

/-- Hoe het aantal eenheden wordt bepaald (art. 7.5). -/
@[artikel "7.5" 1, artikel "7.5" 6]
inductive Bepaling where
  /-- Lid 1–4: meten. `afronding`: een bedrijfsruimte of een zuiveringtechnisch werk, waarvoor lid 6 de regel voor kleine lozers geeft (art. 122i lid 1 Waterschapswet). -/
  | meting (m : Meting) (afronding : Bool)
  /-- Lid 6: een woonruimte (art. 122h lid 1 en 6). -/
  | woonruimte (bewoners dagen : Nat)
  /-- Lid 6: een kas (art. 122i lid 2–4). Oppervlak in vierkante meter. -/
  | glastuinbouw (m2 dagen : Nat)
  /-- Lid 6: een bedrijf, naar het ingenomen water (art. 122k). -/
  | ingenomenWater (w : Waterinname)
  deriving DecidableEq, Repr

/-- Art. 7.5: het aantal eenheden in duizendsten. De regels voor meten (lid 3 en 4) zijn woordelijk die van art. 122g Waterschapswet en worden daar uitgerekend. -/
@[artikel "7.5" 1, artikel "7.5" 3, artikel "7.5" 4, artikel "7.5" 6]
def Bepaling.eenheden (jaar : Nat) : Bepaling → Nat
  | .meting m afronding => (if afronding then Waterschapswet.kleineLozer else id) (stofEenheden .zuurstof m.zuurstofverbruik)
  | .woonruimte bewoners dagen => Waterschapswet.woonruimteEenheden bewoners dagen jaar
  | .glastuinbouw m2 dagen => Waterschapswet.glastuinbouwEenheden m2 dagen jaar
  | .ingenomenWater w => w.eenheden

/-- Eén kilo organische koolstof telt als drie kilo zuurstof, het zuurstofverbruik door stikstof telt erbij op. Een woonboot met een gezin is drie eenheden, een kas van vier hectare twaalf. Een zuivering of bedrijf dat bijna niets loost, telt voor één eenheid; een andere lozer betaalt het echte
aantal. -/
theorem bepaling_voorbeelden : (Bepaling.meting ⟨1000000, 288000, none⟩ true).eenheden 2026 = 60000 ∧ (Bepaling.meting ⟨1000000, 0, none⟩ false).eenheden 2026 = 54744 ∧ (Bepaling.meting ⟨100, 0, none⟩ true).eenheden 2026 = 1000 ∧ (Bepaling.meting ⟨100, 0, none⟩ false).eenheden 2026 = 5 ∧
    (Bepaling.woonruimte 4 365).eenheden 2026 = 3000 ∧ (Bepaling.woonruimte 1 365).eenheden 2026 = 1000 ∧ (Bepaling.glastuinbouw 40000 365).eenheden 2026 = 12000 ∧ (Bepaling.ingenomenWater ⟨1000, none, 23000, true, false, false⟩).eenheden 2026 = 23000 := by decide

/-- Art. 7.5 lid 1 en 2: op hoeveel dagen moet worden gemeten: elk etmaal, tenzij de heffingsambtenaar op aanvraag minder toestaat omdat dat volstaat. -/
@[artikel "7.5" 1, artikel "7.5" 2]
def meetdagen (jaar : Nat) (aanvraag aannemelijkDatMinderVolstaat : Bool) (toegestaan : Nat) : Nat :=
  if aanvraag && aannemelijkDatMinderVolstaat then min toegestaan (Kalender.jaarLengte jaar) else Kalender.jaarLengte jaar

/-- Zonder aanvraag moet een bedrijf 365 dagen per jaar meten; met toestemming zijn het er net zoveel als bij de zuiveringsheffing. -/
theorem meetdagen_alsZuiveringsheffing (j n : Nat) (b : Bool) : meetdagen j true true n = Waterschapswet.meetdagen j (some n) ∧ meetdagen j false b n = Waterschapswet.meetdagen j none ∧ meetdagen j b false n = Waterschapswet.meetdagen j none ∧ meetdagen 2026 false b n = 365 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [meetdagen, Waterschapswet.meetdagen, Nat.min_comm]
  · simp [meetdagen, Waterschapswet.meetdagen]
  · simp [meetdagen, Waterschapswet.meetdagen]
  · simp [meetdagen]; decide

/-- Wie een afwijkende verhouding tussen zuurstofverbruik en koolstof aantoont, en op wiens kosten (art. 7.5 lid 4). -/
@[artikel "7.5" 4]
inductive Bewijsvoerder where
  | heffingplichtige
  /-- Op kosten van de beheerder. -/
  | heffingsambtenaar
  deriving DecidableEq, Repr

/-- Art. 7.5 lid 4: kan deze partij met deze verhouding (in honderdsten) de factor drie veranderen? De heffingplichtige alleen omlaag, onder 2,5; de ambtenaar alleen omhoog, boven 3,5. -/
@[artikel "7.5" 4]
def Bewijsvoerder.kanWijzigen (b : Bewijsvoerder) (verhouding : Nat) : Bool :=
  match b with
  | .heffingplichtige => decide (verhouding < 250)
  | .heffingsambtenaar => decide (350 < verhouding)

/-- **Elk bewijst wat in zijn voordeel is**, en samen dekken zij precies de gevallen waarin de zuiveringsheffing een andere verhouding laat tellen. -/
theorem bewijsvoerder_samen (v : Nat) : (Bewijsvoerder.heffingplichtige.kanWijzigen v || Bewijsvoerder.heffingsambtenaar.kanWijzigen v) = Waterschapswet.verhoudingTelt v ∧ (Bewijsvoerder.heffingplichtige.kanWijzigen v = true → Bewijsvoerder.heffingsambtenaar.kanWijzigen v = false) := by
  refine ⟨rfl, fun h => ?_⟩
  simp only [Bewijsvoerder.kanWijzigen, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega

/-- Art. 7.5 lid 5: wordt de uitkomst gecorrigeerd? Als stoffen die niet biologisch afbreken haar in belangrijke mate beïnvloeden. -/
@[artikel "7.5" 5]
def art7_5_lid5_correctie (belangrijkeInvloedNietAfbreekbaar : Bool) : Bool := Waterschapswet.art122g_lid5_correctie belangrijkeInvloedNietAfbreekbaar

/-- Art. 7.5 lid 6: mag het aantal worden geschat? Op de gronden van art. 122j Waterschapswet. -/
@[artikel "7.5" 6]
def art7_5_lid6_schatting (s : Waterschapswet.Schattingsgrond) : Bool := s.mag

/-- Art. 7.5 lid 6: geldt voor een bedrijf nog de oude vervuilingswaarde? Volgens het overgangsrecht van art. 166 Waterschapswet, tot uiterlijk 2036. -/
@[artikel "7.5" 6]
def art7_5_lid6_oudRecht (b : Waterschapswet.Overgangsbedrijf) (dag : Dag) : Bool := b.oudRecht dag

/-- **Ook een lozer op de rivier houdt zijn oude klasse hooguit tot 2036.** Wie niet goed meet, wordt geschat, en slecht afbreekbare stoffen leiden tot een correctie. -/
theorem overgenomenRegels (a : Bool) : art7_5_lid6_oudRecht ⟨true, 5, none, none⟩ (Datum.nr ⟨2035, 12, 31⟩) = true ∧ art7_5_lid6_oudRecht ⟨true, 5, none, none⟩ (Datum.nr ⟨2036, 1, 1⟩) = false ∧ art7_5_lid6_oudRecht ⟨true, 8, none, none⟩ (Datum.nr ⟨2026, 12, 27⟩) = false ∧
    art7_5_lid6_schatting ⟨a, false, false⟩ = a ∧ art7_5_lid5_correctie a = a := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by cases a <;> rfl, rfl⟩

end Wetgeving.Waterwet
