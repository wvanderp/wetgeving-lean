import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding

/-!
# Burgerlijk Wetboek Boek 6: zaakwaarneming (art. 6:198–6:202)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Iemand bemoeit zich met de belangen van een ander (art. 6:198). -/
@[artikel "6:198"]
structure Belangenbehartiging where
  /-- Hij doet dat willens en wetens; wie denkt dat het zijn eigen zaak is, niet. -/
  willensEnWetens : Bool := true
  /-- Er is een redelijke grond, bijvoorbeeld dat de ander er niet is. -/
  redelijkeGrond : Bool := true
  /-- De bevoegdheid volgt al uit een rechtshandeling, zoals een opdracht, of uit een elders in de wet geregelde verhouding, zoals ouderlijk gezag. -/
  alBevoegd : Bool := false
  /-- Het belang is naar behoren behartigd. -/
  naarBehoren : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:198: is dit zaakwaarneming? -/
@[artikel "6:198"]
def Belangenbehartiging.zaakwaarneming (b : Belangenbehartiging) : Bool := b.willensEnWetens && b.redelijkeGrond && !b.alBevoegd

/-- **De buurman die een gesprongen leiding laat maken terwijl je op vakantie bent, is zaakwaarnemer; de loodgieter die je zelf belde niet.** Wie zich zonder reden met je zaken bemoeit ook niet. -/
theorem art6_198_buurman : ({} : Belangenbehartiging).zaakwaarneming = true ∧ ({ alBevoegd := true } : Belangenbehartiging).zaakwaarneming = false ∧ ({ redelijkeGrond := false } : Belangenbehartiging).zaakwaarneming = false := by decide

/-- De plichten van de zaakwaarnemer (art. 6:199). -/
@[artikel "6:199" 1, artikel "6:199" 2]
inductive Waarnemersplicht where
  /-- Lid 1: de nodige zorg. -/
  | zorg
  /-- Lid 1: de begonnen waarneming voortzetten. `teVergen`: voor zover dat redelijkerwijs van hem kan worden verlangd. -/
  | voortzetten (teVergen : Bool)
  /-- Lid 2: verantwoording doen. `redelijkerwijsMogelijk`: zodra het kan. -/
  | verantwoording (redelijkerwijsMogelijk : Bool)
  /-- Lid 2: rekening doen als hij geld uitgaf of ontving. -/
  | rekening (geldUitgegevenOfOntvangen redelijkerwijsMogelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:199: heeft de zaakwaarnemer deze plicht nu? -/
@[artikel "6:199" 1, artikel "6:199" 2]
def Belangenbehartiging.plicht (b : Belangenbehartiging) (p : Waarnemersplicht) : Bool := b.zaakwaarneming && match p with
  | .zorg => true
  | .voortzetten t => t
  | .verantwoording m => m
  | .rekening g m => g && m

/-- **Wie begint, kan niet zomaar ophouden.** Een voorbijganger die niets deed, heeft deze plichten niet. -/
theorem art6_199_begonnen : ({} : Belangenbehartiging).plicht (.voortzetten true) = true ∧ ({ willensEnWetens := false } : Belangenbehartiging).plicht (.voortzetten true) = false ∧ ({} : Belangenbehartiging).plicht (.rekening false true) = false := by decide

/-- **Zorgvuldig zijn moet altijd; verantwoording en rekening pas zodra het redelijkerwijs kan**, en rekening alleen als er geld is uitgegeven of ontvangen. Voortzetten hoeft niet als dat niet van hem te vergen is. -/
theorem art6_199_plichten : let b : Belangenbehartiging := {}
    b.plicht .zorg = true ∧ b.plicht (.voortzetten false) = false ∧ b.plicht (.verantwoording true) = true ∧ b.plicht (.verantwoording false) = false ∧
    b.plicht (.rekening true true) = true ∧ b.plicht (.rekening true false) = false ∧ ({ alBevoegd := true } : Belangenbehartiging).plicht .zorg = false := by decide

/-- Art. 6:200: wat de belanghebbende betaalt: de schade van de zaakwaarnemer, en als die in beroep of bedrijf handelde ook een vergoeding voor zijn werk, voor zover redelijk en naar de toen gebruikelijke prijzen. Alleen als het belang naar behoren is
behartigd; "voor zover" is hier per waarneming gelezen. -/
@[artikel "6:200" 1, artikel "6:200" 2]
def Belangenbehartiging.vergoeding (b : Belangenbehartiging) (schade : Nat) (inBeroepOfBedrijf : Bool) (redelijkLoon gebruikelijkePrijs : Nat) : Nat :=
  if b.zaakwaarneming && b.naarBehoren then schade + (if inBeroepOfBedrijf then min redelijkLoon gebruikelijkePrijs else 0) else 0

/-- **Een vriend krijgt zijn onkosten terug maar geen uurloon, een dierenarts die een aangereden hond helpt wel.** Of het hielp, maakt niet uit; of het goed is gedaan wel. -/
theorem art6_200_dierenarts (s l p : Nat) : ({} : Belangenbehartiging).vergoeding s false l p = s ∧ ({} : Belangenbehartiging).vergoeding s true l p = s + min l p ∧ ({ naarBehoren := false } : Belangenbehartiging).vergoeding s true l p = 0 := by
  simp [Belangenbehartiging.vergoeding, Belangenbehartiging.zaakwaarneming]

/-- **De afdracht van winst geldt hier niet**: de zaakwaarnemer vraagt schade op grond van art. 6:200, niet wegens een onrechtmatige daad of tekortkoming (art. 6:104). -/
theorem art6_200_geenWinst (g : Bool) (w d : Nat) : art6_104_winst .anders g w d = none := by simp [art6_104_winst]

/-- Art. 6:201: bindt een rechtshandeling die hij in naam van de belanghebbende verricht deze laatste? Hij is bevoegd voor zover diens belang daardoor naar behoren wordt behartigd; verder gelden de regels voor vertegenwoordiging uit anderen hoofde dan volmacht (art. 3:78). -/
@[artikel "6:201"]
def Belangenbehartiging.bindt (b : Belangenbehartiging) (bekrachtigd : Option Bekrachtiging := none) : Bool := Vertegenwoordiging.gebonden { grondslag := .anders [], toereikend := b.zaakwaarneming && b.naarBehoren, bekrachtigd := bekrachtigd }

/-- Art. 6:202: kan de belanghebbende hem nog tegenwerpen dat de redelijke grond ontbrak of dat het belang niet goed is behartigd? Niet na goedkeuring. De termijn van de tweede zin staat bij `Belangenbehartiging.gebrekInroepbaarOp`. -/
@[artikel "6:202"]
def Belangenbehartiging.gebrekInroepbaar (b : Belangenbehartiging) (goedgekeurd : Bool) : Bool := (!b.redelijkeGrond || !b.naarBehoren) && !goedgekeurd

/-- Een termijn voor de goedkeuring (art. 6:202, tweede zin). -/
@[artikel "6:202"]
structure Goedkeuringstermijn where
  gesteldOp : Dag
  /-- De laatste dag. -/
  tot : Dag
  /-- Gesteld door degene die het belang behartigde. -/
  doorBelangenbehartiger : Bool := true
  redelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:202: kan de belanghebbende het gebrek op dag `d` nog inroepen, ook als hem een termijn is gesteld? Leeskeuze: wat er gebeurt als de termijn voorbijgaat, zegt het artikel niet, en dus blijft de bevoegdheid bestaan en kan hij ook daarna nog
goedkeuren. Andere lezing: de bevoegdheid vervalt, zoals bij art. 3:55 lid 2. -/
@[artikel "6:202"]
def Belangenbehartiging.gebrekInroepbaarOp (b : Belangenbehartiging) (goedgekeurdOp : Option Dag) (_termijn : Option Goedkeuringstermijn) (d : Dag) : Bool := b.gebrekInroepbaar (goedgekeurdOp.any (· ≤ d))

/-- **Wie zwijgt op de vraag om goedkeuring, verliest niets; wie zwijgt op de vraag om een koop te bevestigen, kan niet meer vernietigen** (art. 3:55 lid 2). Ook een goedkeuring na de termijn telt nog. -/
theorem art6_202_zwijgen : let b : Belangenbehartiging := { redelijkeGrond := false }; let t : Goedkeuringstermijn := { gesteldOp := 10, tot := 20 }
    b.gebrekInroepbaarOp none (some t) 21 = true ∧ b.gebrekInroepbaarOp (some 15) (some t) 14 = true ∧ b.gebrekInroepbaarOp (some 15) (some t) 15 = false ∧ b.gebrekInroepbaarOp (some 25) (some t) 25 = false ∧
    let vernietigd (op : Dag) : Bool := Vernietigingspoging.slaagt { weg := .verweer, grond := .bedrogDwalingOfBenadeling (some 5), op := op, keuzetermijn := some { gesteldOp := t.gesteldOp, tot := t.tot } }
    vernietigd 20 = true ∧ vernietigd 21 = false := by decide

/-- **Goedkeuren is iets anders dan bekrachtigen.** Na goedkeuring kan de eigenaar de buurman niets meer verwijten, maar tegenover de aannemer die deze zonder reden inschakelde, is hij daarmee nog niet gebonden. Daarvoor is een bekrachtiging nodig
(art. 3:69). -/
theorem art6_202_goedkeuring : let b : Belangenbehartiging := { redelijkeGrond := false }
    b.gebrekInroepbaar false = true ∧ b.gebrekInroepbaar true = false ∧ b.bindt = false ∧ ({} : Belangenbehartiging).bindt = true := by decide

/-- **Wie het goed deed en een reden had, valt niets te verwijten**, ook zonder goedkeuring; wie het slecht deed wel. -/
theorem art6_202_nietsTeVerwijten : ({} : Belangenbehartiging).gebrekInroepbaar false = false ∧ ({ naarBehoren := false } : Belangenbehartiging).gebrekInroepbaar false = true := by decide

end Wetgeving.BurgerlijkWetboek
