import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 332–340 en 398–402: hoger beroep en cassatie

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>

De Algemene termijnenwet verschuift een einddag in het weekend of op een feestdag.
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

open AlgemeneTermijnenwet (Termijnduur einddag)

/-- Het beloop van de vordering in eerste aanleg. -/
@[artikel "332" 1]
inductive Beloop where
  | bepaald (centen : Nat)
  /-- Een vordering van onbepaalde waarde, zoals een gebod; met of zonder duidelijke aanwijzingen dat zij
  hooguit € 1750 waard is. -/
  | onbepaald (duidelijkHoogstens1750 : Bool)
  deriving DecidableEq, Repr

/-- Art. 332 lid 1: hoger beroep staat open. -/
@[artikel "332" 1]
def art332_lid1_appellabel : Beloop → Bool
  | .bepaald c => decide (175000 < c)
  | .onbepaald laag => !laag

/-- Art. 339 lid 1 en 2: drie maanden, bij een vonnis in kort geding vier weken. -/
@[artikel "339"]
def art339_termijn (kortGeding : Bool) : Termijnduur := if kortGeding then .weken 4 else .maanden 3

/-- Art. 339: het hoger beroep is op tijd ingesteld. -/
@[artikel "339"]
def art339_opTijd (kortGeding : Bool) (vonnis ingesteld : Dag) : Bool :=
  (einddag vonnis (art339_termijn kortGeding)).any fun e => decide (ingesteld ≤ e)

/-- Art. 402 lid 1 en 2: drie maanden, of het dubbele van een kortere termijn voor hoger beroep. -/
@[artikel "402"]
def art402_termijn (kortGeding : Bool) : Termijnduur := if kortGeding then .weken 8 else .maanden 3

/-- De cassatietermijn in kort geding is het dubbele van de beroepstermijn (art. 402 lid 2). -/
theorem art402_dubbel : ∃ n, art339_termijn true = .weken n ∧ art402_termijn true = .weken (2 * n) := ⟨4, rfl, rfl⟩

/-! ## Meer vorderingen (art. 332 lid 2 en 3) -/

/-- Art. 332 lid 2 en 3: het beloop dat telt, in eurocent. Vorderingen tussen dezelfde partijen worden opgeteld, ook die in reconventie, tenzij de
zaken zijn gesplitst en er afzonderlijk is beslist. -/
@[artikel "332" 2, artikel "332" 3]
def art332_beloop (conventie reconventie : List Nat) (gesplitst : Bool) : Beloop :=
  .bepaald (conventie.sum + if gesplitst then 0 else reconventie.sum)

/-- **Splitsen kan hoger beroep alleen kosten, nooit opleveren.** -/
theorem art332_splitsen (c r : List Nat) (h : art332_lid1_appellabel (art332_beloop c r true) = true) :
    art332_lid1_appellabel (art332_beloop c r false) = true := by
  simp [art332_lid1_appellabel, art332_beloop] at *; omega

/-- **Twee kleine vorderingen openen samen hoger beroep.** Eis en tegeneis van elk € 1000 zijn samen genoeg, gesplitst niet. -/
theorem art332_samen : art332_lid1_appellabel (art332_beloop [100000] [100000] false) = true ∧
    art332_lid1_appellabel (art332_beloop [100000] [100000] true) = false ∧
    art332_lid1_appellabel (art332_beloop [100000, 100000] [] true) = true := by decide

/-! ## Wie in hoger beroep kan (art. 333–335, 337 en 339 lid 3) -/

/-- Wat voor vonnis het is (art. 337). -/
@[artikel "337" 1, artikel "337" 2]
inductive Vonnissoort where
  | eindvonnis
  /-- Lid 1: een voorlopige voorziening is getroffen of geweigerd. -/
  | voorlopigeVoorziening
  /-- Lid 2: een ander tussenvonnis; `opengesteld`: de rechter stond tussentijds beroep toe. -/
  | tussenvonnis (opengesteld : Bool)
  deriving DecidableEq, Repr

/-- Art. 337: kan hoger beroep nu al, zonder op het eindvonnis te wachten? -/
@[artikel "337" 1, artikel "337" 2]
def Vonnissoort.nu : Vonnissoort → Bool
  | .eindvonnis | .voorlopigeVoorziening => true
  | .tussenvonnis o => o

/-- Een partij die in hoger beroep wil. -/
@[artikel "333", artikel "334", artikel "335" 1, artikel "335" 2]
structure Appel where
  beloop : Beloop
  vonnis : Vonnissoort := .eindvonnis
  /-- Art. 333: partijen zagen af van hoger beroep, in een zaak die ter vrije bepaling van partijen staat. -/
  afgezien : Bool := false
  /-- Art. 334: hij heeft in het vonnis berust. -/
  berust : Bool := false
  /-- Art. 335 lid 1: hij is bij verstek veroordeeld. -/
  verstekGedaagde : Bool := false
  /-- Art. 335 lid 2: het vonnis van art. 140 lid 3, omdat een medegedaagde wel verscheen, en hij voldoet er vooraf aan tegen zekerheid. -/
  art140MetZekerheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 332–335 en 337: staat hoger beroep voor hem open? -/
@[artikel "332" 1, artikel "333", artikel "334", artikel "335" 1, artikel "335" 2, artikel "337" 2]
def Appel.staatOpen (a : Appel) : Bool :=
  art332_lid1_appellabel a.beloop && a.vonnis.nu && !a.afgezien && !a.berust && (!a.verstekGedaagde || a.art140MetZekerheid)

/-- **Tegen een gewoon tussenvonnis moet je wachten op het eindvonnis**, tenzij de rechter het openstelt. Bij een voorlopige voorziening hoeft dat niet. -/
theorem art337_wachten (a : Appel) (o : Bool) (h : a.vonnis = .tussenvonnis o) (ha : a.staatOpen = true) : o = true := by
  simp_all [Appel.staatOpen, Vonnissoort.nu]

theorem art337_voorziening (b : Beloop) :
    Appel.staatOpen { beloop := b, vonnis := .voorlopigeVoorziening } = Appel.staatOpen { beloop := b } := rfl

/-- **Afgesproken is afgesproken**: wie van hoger beroep afzag, heeft het niet, hoe groot de zaak ook is. -/
theorem art333_afgezien (a : Appel) (h : a.afgezien = true) : a.staatOpen = false := by simp [Appel.staatOpen, h]

/-- Art. 339 lid 3: de verweerder in hoger beroep kan incidenteel beroep instellen bij de conclusie van antwoord, en later niet meer. Een verstreken
termijn of berusting staat daaraan niet in de weg. -/
@[artikel "339" 3]
def Appel.incidenteel (_a : Appel) (_termijnVerstreken bijConclusieVanAntwoord : Bool) : Bool := bijConclusieVanAntwoord

/-- **Wie de ander met rust wil laten, verliest niets als de ander toch doorgaat.** Zelf beginnen kan na berusting niet meer, terugslaan wel. -/
theorem art339_lid3_naBerusting (a : Appel) (h : a.berust = true) (t : Bool) : a.staatOpen = false ∧ a.incidenteel t true = true := by
  simp [Appel.staatOpen, Appel.incidenteel, h]

/-- Art. 340: de nieuwe beroepstermijn als iemand eerst in cassatie ging en dat niet kon. Alleen als de cassatie binnen de gewone beroepstermijn was
ingesteld. -/
@[artikel "340"]
def art340_nieuweEinddag (kortGeding : Bool) (vonnis cassatieIngesteld uitspraakHogeRaad : Dag) : Option Dag :=
  if art339_opTijd kortGeding vonnis cassatieIngesteld then einddag uitspraakHogeRaad (art339_termijn kortGeding) else none

/-- **Wie de verkeerde rechter kiest, moet dat snel doen.** In kort geding kan cassatie tot acht weken, maar wie er in de zesde week ten onrechte mee
komt, kan daarna niet meer in hoger beroep. -/
theorem art340_teLaat : (einddag (Datum.nr ⟨2026, 9, 1⟩) (art402_termijn true)).any (Datum.nr ⟨2026, 10, 6⟩ ≤ ·) = true ∧
    art340_nieuweEinddag true (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2026, 10, 6⟩) (Datum.nr ⟨2027, 3, 5⟩) = none ∧
    (art340_nieuweEinddag true (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2026, 9, 22⟩) (Datum.nr ⟨2027, 3, 5⟩)).isSome = true := by decide +kernel

/-! ## Cassatie (art. 398–401b) -/

/-- Een partij die in cassatie wil. -/
@[artikel "398", artikel "399", artikel "400", artikel "401b" 1]
structure Cassatieberoep where
  /-- Art. 398 onder 1°: gewezen in eerste en hoogste ressort, of in hoger beroep. -/
  hoogsteRessort : Bool
  /-- Art. 398 onder 2°: partijen kwamen na een vonnis op tegenspraak overeen het hoger beroep over te slaan. -/
  sprong : Bool := false
  /-- Art. 399: dezelfde rechter kan het bezwaar herstellen. -/
  zelfdeRechterKanHerstellen : Bool := false
  berust : Bool := false
  /-- Art. 401b lid 1: tegen hem is verstek verleend. -/
  nietVerschenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 398–400 en 401b lid 1: staat cassatie voor hem open? -/
@[artikel "398", artikel "399", artikel "400", artikel "401b" 1]
def Cassatieberoep.staatOpen (c : Cassatieberoep) : Bool :=
  (c.hoogsteRessort || c.sprong) && !c.zelfdeRechterKanHerstellen && !c.berust && !c.nietVerschenen

/-- **Cassatie is het laatste middel**: wie bij dezelfde rechter terechtkan of in de uitspraak berustte, wordt niet gehoord. -/
theorem art399_400 (c : Cassatieberoep) (h : c.zelfdeRechterKanHerstellen = true ∨ c.berust = true) : c.staatOpen = false := by
  rcases h with h | h <;> simp [Cassatieberoep.staatOpen, h]

/-- **Er is altijd een volgende rechter.** Is de vordering te klein voor hoger beroep, dan oordeelde de rechtbank in hoogste ressort en kan de zaak
meteen naar de Hoge Raad; anders eerst naar het hof. -/
theorem art398_altijdEen (b : Beloop) :
    Appel.staatOpen { beloop := b } = !Cassatieberoep.staatOpen { hoogsteRessort := !art332_lid1_appellabel b } := by
  simp [Appel.staatOpen, Vonnissoort.nu, Cassatieberoep.staatOpen]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
