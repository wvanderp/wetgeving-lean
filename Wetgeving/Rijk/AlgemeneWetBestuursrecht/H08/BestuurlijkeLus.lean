import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Kamers

/-!
# Awb, afdelingen 8.2.2a en 8.2.7: bestuurlijke lus en tussenuitspraak

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:51a–8:51d, 8:80a en 8:80b.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Hoe de rechter het bestuursorgaan een gebrek laat herstellen. -/
@[artikel "8:51a", artikel "8:51d"]
inductive Lussoort where
  /-- Art. 8:51a: gelegenheid; het bestuursorgaan mag weigeren. -/
  | gelegenheid
  /-- Art. 8:51d: opdracht. -/
  | opdracht
  deriving DecidableEq, Repr

/-- Art. 8:51a lid 1 en 8:51d: kan de rechter deze lus toepassen? Een opdracht kan alleen in hoogste aanleg. De lus kan
niet als belanghebbenden buiten het geding daardoor onevenredig kunnen worden benadeeld. -/
@[artikel "8:51a" 1, artikel "8:51d"]
def Lussoort.mogelijk (l : Lussoort) (gebrek derdenOnevenredigBenadeeld hoogsteAanleg : Bool) : Bool :=
  gebrek && !derdenOnevenredigBenadeeld && (l == .gelegenheid || hoogsteAanleg)

/-- Art. 8:51a lid 2: het einde van de hersteltermijn: de laatste verlenging, of anders wat de rechter bepaalde. -/
@[artikel "8:51a" 2]
def hersteltermijn (bepaald : Dag) (verlengingen : List Dag) : Dag := verlengingen.getLast?.getD bepaald

/-- Art. 8:51b lid 1 en 2: wat het bestuursorgaan zo spoedig mogelijk moet melden. -/
@[artikel "8:51b" 1, artikel "8:51b" 2]
structure Herstelmelding where
  /-- Lid 1: of het van de gelegenheid gebruikmaakt. -/
  gebruikGemeld : Bool
  hersteld : Bool
  /-- Lid 2: schriftelijk hoe het gebrek is hersteld. -/
  wijzeSchriftelijkGemeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:51b lid 1 en 2 met 8:51d: lid 1 geldt niet bij een opdracht, want dan valt er niets te kiezen. -/
@[artikel "8:51b" 1, artikel "8:51b" 2, artikel "8:51d"]
def Herstelmelding.inOrde (l : Lussoort) (m : Herstelmelding) : Bool :=
  (l == .opdracht || m.gebruikGemeld) && (!m.hersteld || m.wijzeSchriftelijkGemeld)

/-- Hoe de lus eindigt, met de dag daarvan (art. 8:51c). -/
@[artikel "8:51c"]
inductive Luseinde where
  /-- a: ontvangst van de mededeling dat het bestuursorgaan geen gebruik maakt van de gelegenheid. -/
  | geenGebruik (dag : Dag)
  /-- b: de hersteltermijn is ongebruikt verstreken. -/
  | hersteltermijnVerstreken (dag : Dag)
  /-- c: ontvangst van de zienswijzen. -/
  | zienswijzenOntvangen (dag : Dag)
  /-- d: de termijn voor zienswijzen is ongebruikt verstreken. -/
  | zienswijzetermijnVerstreken (dag : Dag)
  deriving DecidableEq, Repr

def Luseinde.dag : Luseinde → Dag
  | .geenGebruik d | .hersteltermijnVerstreken d | .zienswijzenOntvangen d | .zienswijzetermijnVerstreken d => d

/-- Art. 8:51d: na een opdracht vervalt alleen onderdeel a. -/
@[artikel "8:51c", artikel "8:51d"]
def Luseinde.mogelijkBij : Lussoort → Luseinde → Bool
  | .opdracht, .geenGebruik _ => false
  | _, _ => true

/-- Art. 8:51c: uiterlijk vier weken daarna laat de rechter weten hoe het beroep verder wordt behandeld. -/
@[artikel "8:51c"]
def Luseinde.uitersteMededeling (e : Luseinde) : Option Dag := AlgemeneTermijnenwet.einddag e.dag (.weken 4)

/-! ## De tussenuitspraak -/

/-- Een tussenuitspraak (art. 8:80a en 8:80b). -/
@[artikel "8:80a", artikel "8:80b"]
structure Tussenuitspraak where
  /-- Art. 8:80b lid 1: gedaan voordat partijen voor een zitting waren uitgenodigd; dat mag. -/
  voorUitnodigingZitting : Bool := false
  /-- Art. 8:80b lid 2: mondeling gedaan; dat mag ook. -/
  mondeling : Bool := false
  /-- Art. 8:80a lid 2: aanwijzen hoe het gebrek kan worden hersteld, is mogelijk. -/
  herstelwijzeMogelijk : Bool
  herstelwijzeVermeld : Bool
  deriving DecidableEq, Repr

/-- Art. 8:80a lid 1 en 2 en 8:80b lid 1 en 2: bij een bestuurlijke lus hoort een tussenuitspraak, die zoveel mogelijk
zegt hoe het gebrek kan worden hersteld. Art. 8:80a lid 1 noemt alleen art. 8:51a, niet de opdracht van art. 8:51d; hier
geldt de eis voor beide, omdat art. 8:51d de regels van art. 8:51a overneemt. -/
@[artikel "8:80a" 1, artikel "8:80a" 2, artikel "8:80b" 1, artikel "8:80b" 2]
def lusInOrde (_l : Lussoort) (t : Option Tussenuitspraak) : Bool :=
  t.any fun u => !u.herstelwijzeMogelijk || u.herstelwijzeVermeld

/-- Wat van de regels over de uitspraak ook voor een tussenuitspraak geldt (art. 8:80a lid 3). -/
@[artikel "8:80a" 3]
def tussenuitspraakBepalingen : List String := ["8:72 lid 4, tweede zin, onder a", "8:77", "8:78", "8:79", "8:119"]

/-- Een voorlopige voorziening bij een tussenuitspraak (art. 8:80b lid 3 en 4). -/
@[artikel "8:80b" 3, artikel "8:80b" 4]
structure Tussenvoorziening where
  /-- Lid 3: het bepaalde tijdstip van verval. -/
  bepaald : Dag
  /-- Lid 4 onder a: de dag waarop het beroep is ingetrokken. -/
  ingetrokken : Option Dag := none
  /-- Lid 4 onder b: de dag van de einduitspraak. -/
  einduitspraak : Option Dag := none
  /-- Lid 4 onder b: het tijdstip dat die uitspraak zelf bepaalt. -/
  bepaaldBijUitspraak : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 8:80b lid 3 en 4: de voorziening geldt nog op deze dag. Een ander tijdstip bij de einduitspraak gaat voor op
het eerder bepaalde. -/
@[artikel "8:80b" 3, artikel "8:80b" 4]
def Tussenvoorziening.geldt (v : Tussenvoorziening) (dag : Dag) : Bool :=
  v.ingetrokken.all (fun d => decide (dag < d)) &&
    match v.einduitspraak, v.bepaaldBijUitspraak with
    | some u, some b => if dag < u then decide (dag < v.bepaald) else decide (dag < b)
    | some u, none => decide (dag < u) && decide (dag < v.bepaald)
    | none, _ => decide (dag < v.bepaald)

end Wetgeving.Awb
