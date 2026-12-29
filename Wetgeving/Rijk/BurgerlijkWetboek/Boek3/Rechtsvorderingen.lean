import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 3, titel 11: rechtsvorderingen (art. 3:296–3:305)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De collectieve actie (art. 3:305a–3:305e) staat in `CollectieveActie.lean`, de verjaring in `Verjaring.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Veroordeling tot nakoming (art. 3:296 en 3:297) -/

/-- De feiten van art. 3:296 lid 1. -/
@[artikel "3:296" 1]
structure Nakomingsvordering where
  /-- "hij die jegens een ander verplicht is iets te geven, te doen of na te laten" -/
  verplicht : Bool
  /-- "op vordering van de gerechtigde" -/
  gevorderdDoorGerechtigde : Bool
  /-- "Tenzij uit de wet, uit de aard der verplichting of uit een rechtshandeling anders volgt" -/
  andersVolgt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:296 lid 1: de rechter veroordeelt tot nakoming. De wet zegt "wordt … veroordeeld": is aan de
eisen voldaan, dan heeft de rechter hier geen keuze. -/
@[artikel "3:296" 1]
def art3_296_lid1_veroordeling (v : Nakomingsvordering) : Bool :=
  v.verplicht && v.gevorderdDoorGerechtigde && !v.andersVolgt

/-- Zonder verplichting geen veroordeling, hoe groot het belang van de eiser ook is. -/
theorem art3_296_geenVerplichting (v : Nakomingsvordering) (h : v.verplicht = false) :
    art3_296_lid1_veroordeling v = false := by
  simp [art3_296_lid1_veroordeling, h]

/-- Hoe de veroordeling luidt (art. 3:296 lid 2). -/
@[artikel "3:296" 2]
inductive Veroordeling where
  | onvoorwaardelijk
  /-- Onder dezelfde voorwaarde of tijdsbepaling als de verplichting. -/
  | onderVoorwaardeOfTijdsbepaling
  deriving DecidableEq, Repr

/-- Art. 3:296 lid 2: wie pas later of onder voorwaarde iets moet, *kan* onder die voorwaarde of tijdsbepaling worden veroordeeld; dat mag de rechter dus ook laten. -/
@[artikel "3:296" 2]
def Veroordeling.mogelijk (verplichtingVoorwaardelijkOfLater : Bool) : Veroordeling → Bool
  | .onvoorwaardelijk => !verplichtingVoorwaardelijkOfLater
  | .onderVoorwaardeOfTijdsbepaling => verplichtingVoorwaardelijkOfLater

/-- Voor een nog niet opeisbare verplichting mag de rechter alleen veroordelen
onder dezelfde tijdsbepaling of voorwaarde. -/
theorem art3_296_lid2_voorwaardelijk :
    Veroordeling.mogelijk true .onderVoorwaardeOfTijdsbepaling = true ∧
    Veroordeling.mogelijk true .onvoorwaardelijk = false ∧
    Veroordeling.mogelijk false .onvoorwaardelijk = true := by decide

/-- Art. 3:297: wat met een executoriale titel is afgedwongen, heeft dezelfde rechtsgevolgen als vrijwillige nakoming. -/
@[artikel "3:297"]
def art3_297_alsNakoming (vrijwillig afgedwongenMetTitel : Bool) : Bool := vrijwillig || afgedwongenMetTitel

/-! ## Botsende rechten op levering (art. 3:298) -/

/-- Een recht op levering van één goed. -/
structure Leveringsrecht where
  schuldeiser : String
  ontstaan : Dag
  deriving DecidableEq, Repr

/-- Art. 3:298: van twee schuldeisers die hetzelfde goed opeisen, gaat het oudste recht op levering voor, tenzij iets anders volgt uit de wet, de aard van hun rechten of redelijkheid en billijkheid (`anders`). `none`: even oud; de tekst beslist dat niet. -/
@[artikel "3:298"]
def art3_298_voorrang (a b : Leveringsrecht) (anders : Option Leveringsrecht := none) : Option Leveringsrecht :=
  anders.or (if a.ontstaan < b.ontstaan then some a else if b.ontstaan < a.ontstaan then some b else none)

/-- **Wie het eerst kocht gaat voor, zolang nog aan niemand is geleverd.** Heeft de tweede koper het huis al op naam, dan geldt dit artikel niet: er zijn dan geen twee rechten op levering meer. -/
theorem art3_298_dubbeleVerkoop (a b : Leveringsrecht) (h : a.ontstaan < b.ontstaan) : art3_298_voorrang a b = some a ∧ art3_298_voorrang b a = some a := by
  simp [art3_298_voorrang, h, Nat.lt_asymm h]

/-! ## De rechter helpt een handje (art. 3:299–3:301) -/

/-- Wat iemand weigert te doen of te laten (art. 3:299 en 3:300). -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
inductive Weigering where
  /-- Art. 3:299 lid 1. -/
  | feitelijkeHandeling
  /-- Art. 3:299 lid 2: iets gedaan wat verboden was. -/
  | nalatenGeschonden
  /-- Art. 3:300 lid 1: een rechtshandeling, zoals toestemming; `aardVerzet`: haar aard staat vervanging in de weg. -/
  | rechtshandeling (aardVerzet : Bool)
  /-- Art. 3:300 lid 2: samen met de eiser een akte opmaken. -/
  | gezamenlijkeAkte
  deriving DecidableEq, Repr

/-- Wat de rechter op vordering van de gerechtigde kan doen. -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
inductive Vervangingsmiddel where
  /-- De eiser mag het zelf (laten) doen. -/
  | machtigingZelfUitvoeren
  /-- De eiser mag het verbodene ongedaan maken. -/
  | machtigingTenietdoen
  /-- De uitspraak heeft de kracht van de akte. -/
  | uitspraakAlsAkte
  /-- Een vertegenwoordiger verricht de handeling, zo nodig met goedkeuring van de rechter. -/
  | vertegenwoordiger
  deriving DecidableEq, Repr

@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
def Weigering.middelen : Weigering → List Vervangingsmiddel
  | .feitelijkeHandeling => [.machtigingZelfUitvoeren]
  | .nalatenGeschonden => [.machtigingTenietdoen]
  | .rechtshandeling verzet => if verzet then [] else [.uitspraakAlsAkte, .vertegenwoordiger]
  | .gezamenlijkeAkte => [.uitspraakAlsAkte]

/-- Art. 3:299 lid 3: de noodzakelijke kosten van de machtiging komen voor wie niet nakwam. -/
@[artikel "3:299" 3]
def art3_299_kosten (gemaakt noodzakelijk : Nat) : Nat := min gemaakt noodzakelijk

/-- **Een verkoper die niet naar de notaris komt, houdt de levering niet tegen**: de uitspraak treedt in de plaats van zijn handtekening. -/
theorem art3_300_notaris : Weigering.gezamenlijkeAkte.middelen = [.uitspraakAlsAkte] := rfl

/-- Een uitspraak in plaats van een leveringsakte voor een registergoed (art. 3:301 lid 1). -/
@[artikel "3:301" 1, artikel "3:301" 3]
structure VervangendeUitspraak where
  /-- De dag van betekening aan de veroordeelde. -/
  betekend : Option Dag
  /-- a -/
  inKrachtVanGewijsde : Bool := false
  /-- b: uitvoerbaar bij voorraad. -/
  uitvoerbaarBijVoorraad : Bool := false
  /-- b: een kortere of langere termijn dan veertien dagen, in de uitspraak bepaald. -/
  termijnDagen : Nat := 14
  /-- Lid 3: de uitspraak is voorwaardelijk; bij de aanbieding zit een notariële verklaring dat de voorwaarde is vervuld. -/
  voorwaardeMetVerklaring : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 3:301 lid 1 en 3: kan de bewaarder de uitspraak op dag `op` inschrijven? -/
@[artikel "3:301" 1, artikel "3:301" 3]
def VervangendeUitspraak.inschrijfbaar (u : VervangendeUitspraak) (op : Dag) : Bool := u.voorwaardeMetVerklaring.getD true && u.betekend.any fun b =>
  decide (b ≤ op) && (u.inKrachtVanGewijsde || (u.uitvoerbaarBijVoorraad && (AlgemeneTermijnenwet.einddag b (.dagen u.termijnDagen)).any (· < op)))

/-- **Zonder betekening geen inschrijving, ook niet van een vonnis dat vaststaat.** -/
theorem art3_301_betekening (u : VervangendeUitspraak) (h : u.betekend = none) (op : Dag) : u.inschrijfbaar op = false := by simp [VervangendeUitspraak.inschrijfbaar, h]

/-! ## Belang en verklaring voor recht (art. 3:302–3:305) -/

/-- Art. 3:302 en 3:303: een verklaring voor recht is voor wie onmiddellijk bij de rechtsverhouding is betrokken; zonder voldoende belang heeft niemand een vordering. -/
@[artikel "3:302", artikel "3:303"]
def art3_302_verklaringVoorRecht (onmiddellijkBetrokken voldoendeBelang : Bool) : Bool := onmiddellijkBetrokken && voldoendeBelang

/-- Art. 3:304: de vordering kan niet los van het recht worden overgedragen dat zij beschermt. -/
@[artikel "3:304"]
def art3_304_overdrachtMogelijk (rechtGaatMee : Bool) : Bool := rechtGaatMee

/-- Art. 3:305: arbiters hebben de bevoegdheden van art. 3:296–3:304 ook, tenzij partijen anders afspraken. -/
@[artikel "3:305"]
def art3_305_arbiterBevoegd (andersOvereengekomen : Bool) : Bool := !andersOvereengekomen

end Wetgeving.BurgerlijkWetboek
