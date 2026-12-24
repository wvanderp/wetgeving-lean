import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 2: vernietiging van een rechtshandeling (art. 3:49–3:56)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

`Vernietigingspoging.slaagt` zet de wegen naast elkaar: een verklaring (art. 3:50), een vordering of een verweer (art. 3:51), elk met de termijn van art. 3:52 en het verval door bevestiging (art. 3:55). Boek 1, 6 en 7 gebruiken dezelfde regels voor
hun eigen vernietigingsgronden.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## De termijn (art. 3:52) -/

/-- De gronden waarnaar art. 3:52 lid 1 de termijn verdeelt, met de dag waarop zij begint. `none`: de termijn loopt nog niet. -/
@[artikel "3:52" 1]
inductive Vernietigingsgrond where
  /-- a: `geeindigd`: het einde van de onbekwaamheid. `kennisVertegenwoordiger`: bij een onbekwame met een wettelijke vertegenwoordiger de dag waarop die van de handeling hoorde. -/
  | onbekwaamheid (geeindigd : Option Dag) (heeftVertegenwoordiger : Bool) (kennisVertegenwoordiger : Option Dag)
  /-- b: bedreiging of misbruik van omstandigheden; de dag waarop de invloed ophield. -/
  | bedreigingOfMisbruik (invloedGeeindigd : Option Dag)
  /-- c: bedrog, dwaling of benadeling; de dag van de ontdekking. -/
  | bedrogDwalingOfBenadeling (ontdekt : Option Dag)
  /-- d: elke andere grond; de dag waarop de bevoegdheid om te vernietigen ten dienste kwam. -/
  | andere (tenDienste : Option Dag)
  deriving DecidableEq, Repr

/-- De dag waarop de drie jaar beginnen. Leeskeuze bij a: hoorde de vertegenwoordiger nooit van de handeling, dan telt alsnog het einde van de onbekwaamheid. Andere lezing: dan begint de termijn nooit. -/
@[artikel "3:52" 1]
def Vernietigingsgrond.begint : Vernietigingsgrond → Option Dag
  | .onbekwaamheid geeindigd heeft kennis => if heeft then kennis.or geeindigd else geeindigd
  | .bedreigingOfMisbruik d | .bedrogDwalingOfBenadeling d | .andere d => d

/-- Art. 3:52 lid 1: de laatste dag van de vordering tot vernietiging, zonder stuiting; met stuiting: `verjaringMet` met duur 3. -/
@[artikel "3:52" 1]
def Vernietigingsgrond.laatsteDag (g : Vernietigingsgrond) : Option Dag := g.begint.map (jarenLater · 3)

/-- Onder welke letter een gebrek valt. Een geestelijke stoornis (art. 3:34) is geen onbekwaamheid en valt dus onder d. `none`: dit gebrek maakt nietig, niet vernietigbaar. -/
@[artikel "3:52" 1]
def Gebrek.vernietigingsgrond (g : Gebrek) (z : Zijdigheid) (dag : Option Dag) : Option Vernietigingsgrond := if g.gevolg z != .vernietigbaar then none else match g with
  | .onbekwaamheid => some (.onbekwaamheid dag false none)
  | .bedreiging | .misbruikVanOmstandigheden => some (.bedreigingOfMisbruik dag)
  | .bedrog | .benadeling | .dwaling => some (.bedrogDwalingOfBenadeling dag)
  | _ => some (.andere dag)

/-- **Zolang het slachtoffer onder druk staat, loopt er geen termijn.** Art. 3:52 kent geen uiterste termijn, anders dan bijvoorbeeld art. 3:310. -/
theorem art3_52_geenUiterste : (Vernietigingsgrond.bedreigingOfMisbruik none).laatsteDag = none ∧ (Vernietigingsgrond.bedrogDwalingOfBenadeling none).laatsteDag = none := ⟨rfl, rfl⟩

/-- **Weet de ouder ervan, dan loopt de termijn al tijdens de minderjarigheid.** Een aankoop op zijn dertiende die zijn ouders toen zagen, kan een jongere met achttien niet meer vernietigen. -/
theorem art3_52_ouderWistHet (achttien : Dag) :
    (Vernietigingsgrond.onbekwaamheid (some achttien) true (some (Datum.nr ⟨2019, 2, 1⟩))).laatsteDag = some (Datum.nr ⟨2022, 2, 1⟩) := by
  show some (jarenLater (Datum.nr ⟨2019, 2, 1⟩) 3) = _
  decide +kernel

/-! ## De wegen naar vernietiging (art. 3:49–3:51 en 3:54–3:56) -/

/-- Hoe iemand vernietigt (art. 3:49). -/
@[artikel "3:49", artikel "3:50" 1, artikel "3:51" 1, artikel "3:51" 2, artikel "3:51" 3]
inductive Vernietigingsweg where
  /-- Art. 3:50: een verklaring aan alle partijen, buiten de rechter om. -/
  | verklaring (aanAllePartijen : Bool)
  /-- Art. 3:51 lid 2: een vordering tegen alle partijen. -/
  | vordering (tegenAllePartijen : Bool)
  /-- Art. 3:51 lid 3: een beroep op de grond als verweer tegen een vordering of andere maatregel uit de handeling. Wie dit doet, deelt het zo spoedig mogelijk mee aan partijen die niet zijn verschenen. -/
  | verweer
  deriving DecidableEq, Repr

/-- Een poging tot vernietiging, met alles wat haar kan laten mislukken. -/
@[artikel "3:50" 1, artikel "3:50" 2, artikel "3:52" 2, artikel "3:55" 1, artikel "3:55" 2]
structure Vernietigingspoging where
  weg : Vernietigingsweg
  grond : Vernietigingsgrond
  op : Dag
  /-- Art. 3:50 lid 1: het gaat om de persoon in wiens belang de grond bestaat. -/
  doorBeschermde : Bool := true
  /-- Art. 3:50 lid 2: de handeling over een registergoed leidde tot een inschrijving of een leveringsakte. -/
  registergoedMetAkteOfInschrijving : Bool := false
  /-- Art. 3:50 lid 2: alle partijen berusten in de vernietiging. -/
  allenBerusten : Bool := false
  /-- Art. 3:55 lid 1: de dag waarop de beschermde de handeling heeft bevestigd. -/
  bevestigdOp : Option Dag := none
  /-- Art. 3:55 lid 2: een belanghebbende stelde een redelijke termijn om te kiezen: de dag van het stellen en de laatste dag. -/
  keuzetermijn : Option (Dag × Dag) := none
  /-- Art. 3:54 lid 1: bij misbruik van omstandigheden stelde de wederpartij tijdig een wijziging voor die het nadeel afdoende opheft. -/
  nadeelOpgeheven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:54 lid 1 en 3:55: is de bevoegdheid vervallen? Bevestigen en een keuzetermijn stellen tellen pas als de termijn van art. 3:52 loopt. -/
@[artikel "3:54" 1, artikel "3:55" 1, artikel "3:55" 2]
def Vernietigingspoging.vervallen (v : Vernietigingspoging) : Bool :=
  (v.grond.begint.any fun b => v.bevestigdOp.any (fun d => decide (b < d) && decide (d ≤ v.op)) || v.keuzetermijn.any fun (g, t) => decide (b < g) && decide (t < v.op)) ||
    (match v.grond with | .bedreigingOfMisbruik _ => v.nadeelOpgeheven | _ => false)

/-- Slaagt de poging? Een verklaring en een vordering zijn aan de drie jaar gebonden (art. 3:52 lid 1 en 2), een verweer kan altijd (art. 3:51 lid 3). Een verklaring over een ingeschreven registergoed werkt alleen als allen berusten (art. 3:50 lid 2). -/
@[artikel "3:49", artikel "3:50" 1, artikel "3:50" 2, artikel "3:51" 1, artikel "3:51" 2, artikel "3:51" 3, artikel "3:52" 2]
def Vernietigingspoging.slaagt (v : Vernietigingspoging) : Bool :=
  let opTijd := !isVerjaard v.grond.laatsteDag v.op
  v.doorBeschermde && !v.vervallen && match v.weg with
    | .verklaring allen => allen && opTijd && (!v.registergoedMetAkteOfInschrijving || v.allenBerusten)
    | .vordering allen => allen && opTijd
    | .verweer => true

/-- **Een vernietigingsgrond verjaart als zwaard, niet als schild.** Wie na zes jaar niet meer kan vernietigen, hoeft een contract dat nooit is uitgevoerd nog steeds niet na te komen; wie al betaalde, krijgt zijn geld niet terug. -/
theorem art3_51_schild (g : Vernietigingsgrond) (op l : Dag) (hl : g.laatsteDag = some l) (h : l < op) (ha : ∀ d, g ≠ .bedreigingOfMisbruik d) :
    Vernietigingspoging.slaagt { weg := .vordering true, grond := g, op := op } = false ∧ Vernietigingspoging.slaagt { weg := .verklaring true, grond := g, op := op } = false ∧
      Vernietigingspoging.slaagt { weg := .verweer, grond := g, op := op } = true := by
  refine ⟨by simp [Vernietigingspoging.slaagt, isVerjaard, hl, h], by simp [Vernietigingspoging.slaagt, isVerjaard, hl, h], ?_⟩
  cases g <;> simp_all [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen]

/-- **De koop van een huis vernietig je niet met een brief**, tenzij de verkoper meewerkt; dan is een vordering nodig. -/
theorem art3_50_huis (g : Vernietigingsgrond) (op : Dag) : Vernietigingspoging.slaagt { weg := .verklaring true, grond := g, op := op, registergoedMetAkteOfInschrijving := true } = false := by
  simp [Vernietigingspoging.slaagt]

/-- **Bevestigen onder druk telt niet.** Zolang de bedreiging duurt, loopt de termijn niet en kan de bedreigde zijn recht niet verliezen, ook niet door te zeggen dat hij het ermee eens is. -/
theorem art3_55_onderDruk (d t op : Dag) (w : Vernietigingsweg) :
    Vernietigingspoging.vervallen { weg := w, grond := .bedreigingOfMisbruik none, op := op, bevestigdOp := some d, keuzetermijn := some (d, t) } = false := rfl

/-- Wie voor de vernietiging mede als partij geldt bij een eenzijdige handeling (art. 3:56). -/
@[artikel "3:56"]
inductive MedePartij where
  /-- Alleen de echte partijen. -/
  | partijen
  /-- a: degenen tot wie de handeling was gericht. -/
  | geadresseerden
  /-- b: de onmiddellijk belanghebbenden bij het in stand blijven, zoals erfgenamen bij een testament. -/
  | belanghebbenden
  deriving DecidableEq, Repr

@[artikel "3:56"]
def Zijdigheid.medePartij : Zijdigheid → MedePartij
  | .meerzijdig => .partijen
  | .eenzijdigGericht => .geadresseerden
  | .eenzijdigOngericht => .belanghebbenden

/-! ## Het gevolg (art. 3:53 en 3:54 lid 2) -/

/-- Hoe het geding over de vernietiging uitpakt. -/
@[artikel "3:53" 1, artikel "3:53" 2, artikel "3:54" 2]
inductive Vernietigingsgevolg where
  /-- Art. 3:53 lid 1: terug tot het moment van de handeling. -/
  | terugwerkend
  /-- Art. 3:53 lid 2: de rechter ontzegt haar (deels) werking omdat de gevolgen bezwaarlijk ongedaan kunnen worden gemaakt; hij kan een uitkering opleggen. -/
  | werkingOntzegd
  /-- Art. 3:54 lid 2: bij misbruik van omstandigheden wijzigt de rechter op verlangen van een partij de gevolgen. -/
  | gewijzigd
  deriving DecidableEq, Repr

/-- Welk gevolg mogelijk is. -/
@[artikel "3:53" 1, artikel "3:53" 2, artikel "3:54" 2]
def Vernietigingsgevolg.mogelijk (misbruikVanOmstandigheden verzocht bezwaarlijkOngedaanTeMaken : Bool) : Vernietigingsgevolg → Bool
  | .terugwerkend => true
  | .werkingOntzegd => verzocht && bezwaarlijkOngedaanTeMaken
  | .gewijzigd => verzocht && misbruikVanOmstandigheden

/-- Art. 3:53 lid 1: gold de handeling op dag `op`? Na een volledige vernietiging heeft zij nooit gegolden; de vervulling van een ontbindende voorwaarde (art. 3:38 lid 2) laat het verleden staan. -/
@[artikel "3:53" 1]
def art3_53_goldOp (verricht : Dag) (vernietigdOp : Option Dag) (op : Dag) : Bool := decide (verricht ≤ op) && vernietigdOp.isNone

/-- **Vernietigd betekent: nooit eigenaar geweest. Ontbonden door een voorwaarde betekent: eigenaar tot die dag.** Op een dag tussen de handeling en het einde geven zij een verschillend antwoord. -/
theorem art3_53_verschil (v e op : Dag) (h2 : op < e) : art3_53_goldOp v (some e) op = false ∧ Voorwaarde.ontbindend.werkt (some e) op = true := by
  simp [art3_53_goldOp, Voorwaarde.werkt, Nat.not_le.2 h2]

end Wetgeving.BurgerlijkWetboek
