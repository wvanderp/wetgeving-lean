import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 2: vernietiging van een rechtshandeling (art. 3:49–3:56)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Vernietigingspoging.slaagt` zet de wegen naast elkaar: een verklaring (art. 3:50), een vordering of een verweer (art. 3:51), elk met de termijn van art. 3:52 en het verval door opheffing van het nadeel (art. 3:54) of bevestiging (art. 3:55). Wie als partij telt, zegt art. 3:56 (`Partijkring`). Boek 1, 6 en 7 gebruiken dezelfde regels voor
hun eigen vernietigingsgronden.
-/

namespace Wetgeving.BurgerlijkWetboek


/-! ## De termijn (art. 3:52) -/

/-- De gronden waarnaar art. 3:52 lid 1 de termijn verdeelt, met de dag waarop zij begint. `none`: de termijn loopt nog niet. -/
@[artikel "3:52" 1]
inductive Vernietigingsgrond where
  /-- a: `geeindigd`: het einde van de onbekwaamheid. `kennisVertegenwoordiger`: bij een onbekwame met een wettelijke vertegenwoordiger de dag waarop die van de handeling hoorde. -/
  | onbekwaamheid (geeindigd : Option Dag) (heeftVertegenwoordiger : Bool) (kennisVertegenwoordiger : Option Dag)
  /-- b: bedreiging; de dag waarop de invloed ophield. -/
  | bedreiging (invloedGeeindigd : Option Dag)
  /-- b: misbruik van omstandigheden; de dag waarop de invloed ophield. Alleen hierbij geldt art. 3:54. -/
  | misbruikVanOmstandigheden (invloedGeeindigd : Option Dag)
  /-- c: bedrog, dwaling of benadeling; de dag van de ontdekking. -/
  | bedrogDwalingOfBenadeling (ontdekt : Option Dag)
  /-- d: elke andere grond; de dag waarop de bevoegdheid om te vernietigen ten dienste kwam. -/
  | andere (tenDienste : Option Dag)
  /-- d, waar de wet de termijn zelf laat beginnen "met de aanvang van de dag volgende op die waarop een beroep op het beding is gedaan" (art. 6:235 lid 4 en 7:614); de dag van dat beroep. -/
  | andereNaBeroep (beroepOpBeding : Option Dag)
  deriving DecidableEq, Repr

/-- De dag waarop de drie jaar beginnen. Leeskeuze bij a: hoort de vertegenwoordiger pas na het einde van de onbekwaamheid van de handeling, of nooit, dan telt dat einde; de onbekwame heeft dan geen vertegenwoordiger meer. Andere lezing: dan telt alsnog die latere kennis. -/
@[artikel "3:52" 1]
def Vernietigingsgrond.begint : Vernietigingsgrond → Option Dag
  | .onbekwaamheid geeindigd heeft kennis => if heeft then eerste kennis geeindigd else geeindigd
  | .bedreiging d | .misbruikVanOmstandigheden d | .bedrogDwalingOfBenadeling d | .andere d => d
  | .andereNaBeroep d => d.map (· + 1)

/-- Art. 3:52 lid 1: de laatste dag van de vordering tot vernietiging, zonder stuiting of verlenging, geteld zoals in titel 11 (`termijnEinde`); daarmee: `Vernietigingspoging.laatsteDag`. -/
@[artikel "3:52" 1]
def Vernietigingsgrond.laatsteDag (g : Vernietigingsgrond) : Option Dag := match g with
  | .andereNaBeroep d => d.map (termijnEinde · 3)
  | g => g.begint.map (termijnEinde · 3)

/-- Onder welke letter een gebrek valt. Een geestelijke stoornis (art. 3:34) is geen onbekwaamheid en valt dus onder d. `dag`: het einde van de onbekwaamheid of invloed, de ontdekking, of de dag waarop de bevoegdheid ten dienste kwam.
`heeftVertegenwoordiger` en `kennisVertegenwoordiger` tellen alleen bij onbekwaamheid. `none`: dit gebrek maakt nietig of heeft geen gevolg, en is dus niet vernietigbaar. -/
@[artikel "3:52" 1]
def Gebrek.vernietigingsgrond (g : Gebrek) (z : Zijdigheid) (dag : Option Dag) (heeftVertegenwoordiger : Bool) (kennisVertegenwoordiger : Option Dag) : Option Vernietigingsgrond := if g.gevolg z != .vernietigbaar then none else match g with
  | .onbekwaamheid => some (.onbekwaamheid dag heeftVertegenwoordiger kennisVertegenwoordiger)
  | .bedreiging => some (.bedreiging dag)
  | .misbruikVanOmstandigheden => some (.misbruikVanOmstandigheden dag)
  | .bedrog | .benadeling | .dwaling => some (.bedrogDwalingOfBenadeling dag)
  | _ => some (.andere dag)

/-- **Zolang het slachtoffer onder druk staat of niets weet, loopt er geen termijn.** Art. 3:52 kent geen uiterste termijn, anders dan bijvoorbeeld art. 3:310. -/
theorem art3_52_geenUiterste : (Vernietigingsgrond.bedreiging none).laatsteDag = none ∧ (Vernietigingsgrond.misbruikVanOmstandigheden none).laatsteDag = none ∧ (Vernietigingsgrond.bedrogDwalingOfBenadeling none).laatsteDag = none := ⟨rfl, rfl, rfl⟩

/-- **Weet de ouder ervan, dan loopt de termijn al tijdens de minderjarigheid.** Een aankoop op zijn dertiende die zijn ouders toen zagen, kan een jongere met achttien niet meer vernietigen. -/
theorem art3_52_ouderWistHet (achttien : Dag) (h : Datum.nr ⟨2019, 2, 1⟩ ≤ achttien) :
    (Vernietigingsgrond.onbekwaamheid (some achttien) true (some (Datum.nr ⟨2019, 2, 1⟩))).laatsteDag = some (Datum.nr ⟨2022, 2, 1⟩) ∧
      (Gebrek.onbekwaamheid.vernietigingsgrond .meerzijdig none true (some (Datum.nr ⟨2019, 2, 1⟩))).bind (·.laatsteDag) = some (Datum.nr ⟨2022, 2, 1⟩) := by
  refine ⟨?_, by decide +kernel⟩
  simp only [Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, eerste, ite_true, Nat.min_eq_left h]
  decide +kernel

/-- **Hoort de ouder het pas als het kind al volwassen is, dan loopt de termijn toch vanaf de achttiende verjaardag**: drie jaar daarna is het te laat. Zo ook als de ouder het nooit hoort. Zonder vertegenwoordiger telt alleen het einde van de onbekwaamheid. -/
theorem art3_52_ouderLater : let achttien := some (Datum.nr ⟨2020, 1, 1⟩); let later := some (Datum.nr ⟨2024, 1, 1⟩); let eerder := some (Datum.nr ⟨2019, 1, 1⟩)
    (Vernietigingsgrond.onbekwaamheid achttien true later).laatsteDag = some (Datum.nr ⟨2023, 1, 1⟩) ∧ (Vernietigingsgrond.onbekwaamheid achttien true none).laatsteDag = some (Datum.nr ⟨2023, 1, 1⟩) ∧
    (Vernietigingsgrond.onbekwaamheid achttien false eerder).laatsteDag = some (Datum.nr ⟨2023, 1, 1⟩) ∧ (Vernietigingsgrond.onbekwaamheid none true none).laatsteDag = none := by decide +kernel

/-- **Welk gebrek onder welke letter valt.** Een testament onder een stoornis is nietig, en dan valt er niets te vernietigen; een koop onder een stoornis valt onder d. -/
theorem Gebrek.vernietigingsgrond_letters (z : Zijdigheid) (d k : Option Dag) (h : Bool) :
    Gebrek.onbekwaamheid.vernietigingsgrond .meerzijdig d h k = some (.onbekwaamheid d h k) ∧ Gebrek.onbekwaamheid.vernietigingsgrond .eenzijdigOngericht d h k = none ∧
    Gebrek.bedreiging.vernietigingsgrond z d h k = some (.bedreiging d) ∧ Gebrek.misbruikVanOmstandigheden.vernietigingsgrond z d h k = some (.misbruikVanOmstandigheden d) ∧
    [Gebrek.bedrog, .benadeling, .dwaling].map (·.vernietigingsgrond z d h k) = List.replicate 3 (some (.bedrogDwalingOfBenadeling d)) ∧
    Gebrek.geestelijkeStoornis.vernietigingsgrond .meerzijdig d h k = some (.andere d) ∧ Gebrek.geestelijkeStoornis.vernietigingsgrond .eenzijdigOngericht d h k = none ∧
    Gebrek.goedeZedenOfOpenbareOrde.vernietigingsgrond z d h k = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Wie als partij telt (art. 3:56) -/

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

/-- Wie een verklaring of vordering bereikt, of wie in de vernietiging berust. Een veld is waar als het voor allen in die groep geldt; zijn er buiten wie vernietigt geen partijen, dan is `partijen` waar. -/
@[artikel "3:50" 1, artikel "3:50" 2, artikel "3:51" 2, artikel "3:56"]
structure Partijkring where
  /-- Alle anderen die partij zijn bij de handeling. -/
  partijen : Bool := false
  /-- Alle personen tot wie een eenzijdige handeling was gericht. -/
  geadresseerden : Bool := false
  /-- Alle onmiddellijk belanghebbenden bij het in stand blijven van een andere eenzijdige handeling. -/
  belanghebbenden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:50, 3:51 lid 2 en 3:56: omvat de kring alle partijen, ook wie volgens art. 3:56 mede als partij geldt? -/
@[artikel "3:50" 1, artikel "3:50" 2, artikel "3:51" 2, artikel "3:56"]
def Partijkring.volledig (k : Partijkring) (z : Zijdigheid) : Bool := k.partijen && match z.medePartij with
  | .partijen => true
  | .geadresseerden => k.geadresseerden
  | .belanghebbenden => k.belanghebbenden

/-- **Wie een opzegging vernietigt, moet degene aan wie was opgezegd bereiken; bij een testament of verwerping zijn het de belanghebbenden.** Bij een overeenkomst volstaan de partijen, en zonder hen is het nooit genoeg. -/
theorem art3_56_kring (a b : Bool) (z : Zijdigheid) : Partijkring.volledig ⟨true, a, b⟩ .meerzijdig = true ∧ Partijkring.volledig ⟨true, a, b⟩ .eenzijdigGericht = a ∧
    Partijkring.volledig ⟨true, a, b⟩ .eenzijdigOngericht = b ∧ Partijkring.volledig ⟨false, a, b⟩ z = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## De wegen naar vernietiging (art. 3:49–3:51 en 3:54–3:55) -/

/-- Hoe iemand vernietigt (art. 3:49). -/
@[artikel "3:49", artikel "3:50" 1, artikel "3:51" 1, artikel "3:51" 2, artikel "3:51" 3]
inductive Vernietigingsweg where
  /-- Art. 3:50: een verklaring aan alle partijen, buiten de rechter om. -/
  | verklaring (aan : Partijkring)
  /-- Art. 3:51 lid 2: een vordering tegen alle partijen. -/
  | vordering (tegen : Partijkring)
  /-- Art. 3:51 lid 3: een beroep op de grond als verweer tegen een vordering of andere maatregel uit de handeling. De plicht om dat mee te delen: `Vernietigingsweg.mededelingGedaan`. -/
  | verweer
  deriving DecidableEq, Repr

/-- Iemand die partij is bij de rechtshandeling, ook volgens art. 3:56, in het geding waarin het verweer is gevoerd (art. 3:51 lid 3, tweede zin). -/
@[artikel "3:51" 3]
structure Verweerpartij where
  /-- Is in het geding verschenen. -/
  verschenen : Bool
  /-- Het beroep op de vernietigingsgrond is haar zo spoedig mogelijk meegedeeld. -/
  zoSpoedigMogelijkMeegedeeld : Bool
  deriving DecidableEq, Repr

/-- Art. 3:51 lid 3, tweede zin: is aan de mededelingsplicht voldaan? Zij geldt alleen voor wie zich als verweer op de grond beroept, tegenover elke partij die niet is verschenen. De tekst verbindt geen gevolg aan verzuim, dus het verweer zelf blijft staan. -/
@[artikel "3:51" 3]
def Vernietigingsweg.mededelingGedaan (w : Vernietigingsweg) (partijen : List Verweerpartij) : Bool := w != .verweer || partijen.all fun p => p.verschenen || p.zoSpoedigMogelijkMeegedeeld

/-- **Wie zich tegen de bank verweert, licht ook de medecontractant in die niet in het geding zit.** Eén vergeten partij is genoeg om de plicht te schenden; bij een vordering geldt zij niet, want die is al tegen alle partijen gericht. -/
theorem art3_51_mededeling (k : Partijkring) (ps : List Verweerpartij) : Vernietigingsweg.verweer.mededelingGedaan [⟨true, false⟩, ⟨false, true⟩] = true ∧
    Vernietigingsweg.verweer.mededelingGedaan [⟨true, false⟩, ⟨false, false⟩] = false ∧ (Vernietigingsweg.vordering k).mededelingGedaan ps = true := ⟨rfl, rfl, rfl⟩

/-- Waarvoor de beschermde kiest (art. 3:55 lid 2). -/
@[artikel "3:55" 2]
inductive Keuzesoort where
  | bevestiging
  | vernietiging
  deriving DecidableEq, Repr

/-- De keuze die de beschermde deed, en wanneer (art. 3:55 lid 2). -/
@[artikel "3:55" 2]
structure Bevestigingskeuze where
  soort : Keuzesoort
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 3:55 lid 2: een termijn om te kiezen tussen bevestiging en vernietiging. -/
@[artikel "3:55" 2]
structure Bevestigingstermijn where
  gesteldOp : Dag
  /-- De laatste dag van de termijn. -/
  tot : Dag
  doorOnmiddellijkBelanghebbende : Bool := true
  redelijk : Bool := true
  /-- Wat de beschermde koos. Een keuze voor bevestiging is ook een bevestiging volgens lid 1 (`Vernietigingspoging.bevestigingen`). -/
  keuze : Option Bevestigingskeuze := none
  deriving DecidableEq, Repr

/-- Art. 3:55 lid 2: is de termijn op dag `op` voorbij zonder dat er binnen de termijn is gekozen? `begin`: de aanvang van de verjaringstermijn. Leeskeuze: "na de aanvang" kan ook later op diezelfde dag zijn. -/
@[artikel "3:55" 2]
def Bevestigingstermijn.zonderKeuzeVerlopen (t : Bevestigingstermijn) (begin op : Dag) : Bool :=
  t.doorOnmiddellijkBelanghebbende && t.redelijk && decide (begin ≤ t.gesteldOp) && decide (t.tot < op) && !t.keuze.any fun k => decide (t.gesteldOp ≤ k.op) && decide (k.op ≤ t.tot)

/-- Art. 3:54 lid 1: een voorstel van de wederpartij om de gevolgen te wijzigen. -/
@[artikel "3:54" 1]
structure Nadeelopheffing where
  tijdig : Bool
  /-- Heft het nadeel op afdoende wijze op. -/
  afdoende : Bool
  deriving DecidableEq, Repr

/-- Art. 3:54 lid 1: is het voorstel op tijd gedaan en heft het het nadeel afdoende op? -/
@[artikel "3:54" 1]
def Nadeelopheffing.heftOp (n : Nadeelopheffing) : Bool := n.tijdig && n.afdoende

/-- Een poging tot vernietiging, met alles wat haar kan laten mislukken. -/
@[artikel "3:50" 1, artikel "3:50" 2, artikel "3:52" 2, artikel "3:54" 1, artikel "3:55" 1, artikel "3:55" 2, artikel "3:56"]
structure Vernietigingspoging where
  weg : Vernietigingsweg
  grond : Vernietigingsgrond
  op : Dag
  /-- De soort handeling die wordt vernietigd; standaard een overeenkomst. -/
  zijdigheid : Zijdigheid := .meerzijdig
  /-- Art. 3:50 lid 1: het gaat om de persoon in wiens belang de grond bestaat. -/
  doorBeschermde : Bool := true
  /-- Art. 3:50 lid 2: de handeling over een registergoed leidde tot een inschrijving of een leveringsakte. -/
  registergoedMetAkteOfInschrijving : Bool := false
  /-- Art. 3:50 lid 2: wie in de vernietiging berust. -/
  berusting : Partijkring := {}
  /-- Stuitingen van de verjaring, op volgorde (art. 3:316–3:319). -/
  stuitingen : List Stuiting := []
  /-- Gronden die de verjaring verlengen (art. 3:320 en 3:321). -/
  verlengingen : List Verlenging := []
  /-- Art. 3:55 lid 1: de dag waarop de beschermde de handeling heeft bevestigd. -/
  bevestigdOp : Option Dag := none
  /-- Art. 3:55 lid 2: een gestelde termijn om te kiezen. -/
  keuzetermijn : Option Bevestigingstermijn := none
  /-- De dag waarop een eerdere poging slaagde (`Vernietigingspoging.slaagt`). Vanaf dan is er niets meer te bevestigen of te kiezen. -/
  eerderVernietigdOp : Option Dag := none
  /-- Art. 3:54 lid 1: het wijzigingsvoorstel van de wederpartij. -/
  voorstel : Option Nadeelopheffing := none
  deriving DecidableEq, Repr

/-- Art. 3:52 met 3:316–3:321: de laatste dag, met stuiting en verlenging. -/
@[artikel "3:52" 1, artikel "3:52" 2]
def Vernietigingspoging.laatsteDag (v : Vernietigingspoging) : Option Dag := v.grond.laatsteDag.bind (verjaringMet · 3 v.stuitingen v.verlengingen)

/-- Art. 3:54 lid 1: vervalt het beroep door het voorstel? Alleen bij misbruik van omstandigheden, dus niet bij bedreiging, en alleen bij een meerzijdige handeling. -/
@[artikel "3:54" 1]
def Vernietigingspoging.nadeelOpgeheven (v : Vernietigingspoging) : Bool := v.zijdigheid == .meerzijdig && (match v.grond with
  | .misbruikVanOmstandigheden _ => v.voorstel.any (·.heftOp)
  | _ => false)

/-- Art. 3:55 lid 1 en 2: de dagen waarop de beschermde bevestigde, ook door binnen of buiten een gestelde termijn voor bevestiging te kiezen. -/
@[artikel "3:55" 1, artikel "3:55" 2]
def Vernietigingspoging.bevestigingen (v : Vernietigingspoging) : List Dag :=
  v.bevestigdOp.toList ++ ((v.keuzetermijn.bind (·.keuze)).filter (·.soort == .bevestiging)).toList.map (·.op)

/-- Art. 3:54 lid 1 en 3:55: is de bevoegdheid vervallen? Een eerdere vernietiging blijft staan: daarna bevestigen, of een termijn laten verlopen die toen nog liep of pas later is gesteld, verandert niets. Bevestigen en een keuzetermijn stellen tellen pas als de termijn van art. 3:52 loopt. Leeskeuze: "nadat de verjaringstermijn een aanvang heeft genomen" is ook later op de dag van bijvoorbeeld de ontdekking. Andere lezing: pas de dag erna. -/
@[artikel "3:54" 1, artikel "3:55" 1, artikel "3:55" 2]
def Vernietigingspoging.vervallen (v : Vernietigingspoging) : Bool :=
  let nogTeKiezen (d : Dag) : Bool := v.eerderVernietigdOp.all (d ≤ ·)
  (v.grond.begint.any fun b => v.bevestigingen.any (fun d => decide (b ≤ d) && decide (d ≤ v.op) && nogTeKiezen d) || v.keuzetermijn.any fun t => t.zonderKeuzeVerlopen b v.op && nogTeKiezen (t.tot + 1)) || v.nadeelOpgeheven

/-- Slaagt de poging? Een verklaring en een vordering zijn aan de drie jaar gebonden (art. 3:52 lid 1 en 2), een verweer kan altijd (art. 3:51 lid 3). Een verklaring over een registergoed werkt na de akte of inschrijving alleen als alle partijen berusten (art. 3:50 lid 2). -/
@[artikel "3:49", artikel "3:50" 1, artikel "3:50" 2, artikel "3:51" 1, artikel "3:51" 2, artikel "3:51" 3, artikel "3:52" 2]
def Vernietigingspoging.slaagt (v : Vernietigingspoging) : Bool :=
  let opTijd := !isVerjaard v.laatsteDag v.op
  v.doorBeschermde && !v.vervallen && match v.weg with
    | .verklaring aan => aan.volledig v.zijdigheid && opTijd && (!v.registergoedMetAkteOfInschrijving || v.berusting.volledig v.zijdigheid)
    | .vordering tegen => tegen.volledig v.zijdigheid && opTijd
    | .verweer => true

/-- Zonder stuiting of verlenging geldt de termijn van art. 3:52 zelf. -/
theorem Vernietigingspoging.laatsteDag_gewoon (v : Vernietigingspoging) (hs : v.stuitingen = []) (hv : v.verlengingen = []) : v.laatsteDag = v.grond.laatsteDag := by
  simp only [Vernietigingspoging.laatsteDag, hs, hv]
  cases v.grond.laatsteDag <;> rfl

/-- **Een vernietigingsgrond verjaart als zwaard, niet als schild**, welke grond het ook is. Wie na zes jaar niet meer kan vernietigen, hoeft een contract dat nooit is uitgevoerd nog steeds niet na te komen; wie al betaalde, krijgt zijn geld niet terug. -/
theorem art3_51_schild (g : Vernietigingsgrond) (op l : Dag) (hl : g.laatsteDag = some l) (h : l < op) :
    Vernietigingspoging.slaagt { weg := .vordering { partijen := true }, grond := g, op := op } = false ∧ Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := g, op := op } = false ∧
      Vernietigingspoging.slaagt { weg := .verweer, grond := g, op := op } = true := by
  have hd (w : Vernietigingsweg) : Vernietigingspoging.laatsteDag { weg := w, grond := g, op := op } = some l := by rw [Vernietigingspoging.laatsteDag_gewoon _ rfl rfl]; exact hl
  refine ⟨by simp [Vernietigingspoging.slaagt, isVerjaard, hd, h], by simp [Vernietigingspoging.slaagt, isVerjaard, hd, h], ?_⟩
  cases g <;> simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven]

/-- **Alleen verval houdt een verweer tegen**, geen verjaring en geen inschrijving; wel moet de grond in het belang van wie zich verweert bestaan. -/
theorem art3_51_alleenVerval (v : Vernietigingspoging) (h : v.weg = .verweer) : v.slaagt = (v.doorBeschermde && !v.vervallen) := by simp [Vernietigingspoging.slaagt, h]

/-- **Een koopcontract over een huis vernietig je met een brief tot de leveringsakte er is.** Daarna alleen nog als alle partijen erin berusten; anders is een vordering nodig. -/
theorem art3_50_huis (g : Vernietigingsgrond) (op : Dag) : Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := g, op := op, registergoedMetAkteOfInschrijving := true } = false ∧
    (let v : Vernietigingspoging := { weg := .verklaring { partijen := true }, grond := .bedrogDwalingOfBenadeling none, op := op }
     v.slaagt = true ∧ { v with registergoedMetAkteOfInschrijving := true, berusting := { partijen := true } }.slaagt = true ∧
     { v with registergoedMetAkteOfInschrijving := true, weg := .vordering { partijen := true } }.slaagt = true) := by
  refine ⟨by simp [Vernietigingspoging.slaagt, Partijkring.volledig, Zijdigheid.medePartij], rfl, rfl, rfl⟩

/-- **Een brief aan de verkeerde werkt niet.** Wie een opzegging vernietigt, moet degene bereiken aan wie was opgezegd, met een brief en ook met een vordering (art. 3:56 onder a). En alleen wie de grond beschermt, kan haar inroepen: de bedrieger niet. -/
theorem art3_50_aanWie (op : Dag) : let v : Vernietigingspoging := { weg := .verklaring { partijen := true, geadresseerden := true }, grond := .andere none, op := op, zijdigheid := .eenzijdigGericht }
    v.slaagt = true ∧ { v with weg := .verklaring { partijen := true } }.slaagt = false ∧ { v with weg := .vordering { partijen := true } }.slaagt = false ∧ { v with weg := .vordering { partijen := true, geadresseerden := true } }.slaagt = true ∧
    { v with registergoedMetAkteOfInschrijving := true, berusting := { partijen := true } }.slaagt = false ∧ { v with doorBeschermde := false }.slaagt = false ∧ { v with doorBeschermde := false, weg := .verweer }.slaagt = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De laatste dag telt nog mee, en stuiten helpt.** Bedrog ontdekt op 1 februari 2020: vernietigen kan tot en met 1 februari 2023. Een daad van rechtsvervolging op 1 juni 2022 geeft weer drie jaar; een brief alleen niet, want het gaat niet om nakoming (art. 3:317 lid 2). Tussen echtgenoten loopt de termijn niet af (art. 3:321). -/
theorem art3_52_stuiten : let v (op : Datum) : Vernietigingspoging := { weg := .vordering { partijen := true }, grond := .bedrogDwalingOfBenadeling (some (Datum.nr ⟨2020, 2, 1⟩)), op := op.nr }
    let stuit (h : Stuitingshandeling) : List Stuiting := [⟨Datum.nr ⟨2022, 6, 1⟩, h.gevolg false (Datum.nr ⟨2022, 6, 1⟩)⟩]
    (v ⟨2023, 2, 1⟩).slaagt = true ∧ (v ⟨2023, 2, 2⟩).slaagt = false ∧ { v ⟨2023, 2, 2⟩ with weg := .verklaring { partijen := true } }.slaagt = false ∧
    { v ⟨2025, 6, 1⟩ with stuitingen := stuit (.rechtsvervolging true false) }.slaagt = true ∧ { v ⟨2025, 6, 2⟩ with stuitingen := stuit (.rechtsvervolging true false) }.slaagt = false ∧
    { v ⟨2023, 2, 2⟩ with stuitingen := stuit (.aanmaning true none) }.slaagt = false ∧
    { v ⟨2030, 1, 1⟩ with verlengingen := [{ grond := .echtgenotenOfPartners, van := Datum.nr ⟨2015, 1, 1⟩ }] }.slaagt = true := by decide +kernel

/-- **Wie misbruik maakte, kan het contract redden door het nadeel weg te nemen; wie bedreigde niet.** Het voorstel moet op tijd komen en afdoende zijn. Bij een eenzijdige handeling helpt het niet. Is het beroep vervallen, dan ook als verweer. -/
theorem art3_54_redden (d : Option Dag) (op : Dag) (w : Vernietigingsweg) (t a : Bool) : let v (z : Zijdigheid) (g : Vernietigingsgrond) (n : Nadeelopheffing) : Vernietigingspoging := { weg := w, grond := g, op := op, zijdigheid := z, voorstel := some n }
    (v .meerzijdig (.misbruikVanOmstandigheden d) ⟨t, a⟩).vervallen = (t && a) ∧ (v .meerzijdig (.misbruikVanOmstandigheden d) ⟨true, true⟩).slaagt = false ∧
    (v .meerzijdig (.bedreiging d) ⟨true, true⟩).vervallen = false ∧ (v .eenzijdigGericht (.misbruikVanOmstandigheden d) ⟨true, true⟩).vervallen = false := by
  cases d <;> cases t <;> cases a <;> simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Nadeelopheffing.heftOp, Vernietigingsgrond.begint]

/-- **Bevestigen onder druk telt niet.** Zolang de bedreiging duurt, loopt de termijn niet en kan de bedreigde zijn recht niet verliezen, ook niet door te zeggen dat hij het ermee eens is of door een termijn te laten verlopen. -/
theorem art3_55_onderDruk (d t op : Dag) (w : Vernietigingsweg) (k : Option Bevestigingskeuze) :
    Vernietigingspoging.vervallen { weg := w, grond := .bedreiging none, op := op, bevestigdOp := some d, keuzetermijn := some { gesteldOp := d, tot := t, keuze := k } } = false := rfl

/-- **Wie het bedrog ontdekt en daarna bevestigt, zit eraan vast**, ook als dat op dezelfde dag gebeurt. Een bevestiging van ervoor telt niet, en een latere bevestiging neemt een eerdere vernietiging niet weg. -/
theorem art3_55_bevestigd : let v (bevestigd op : Dag) : Bool := Vernietigingspoging.vervallen { weg := .verweer, grond := .bedrogDwalingOfBenadeling (some 10), op := op, bevestigdOp := some bevestigd }
    v 10 15 = true ∧ v 9 15 = false ∧ v 15 15 = true ∧ v 16 15 = false := by decide

/-- **Zwijgen kost de bevoegdheid, kiezen voor vernietiging niet.** Ontdekt op dag 10, een termijn tot en met dag 20. Wie binnen de termijn per brief voor vernietiging kiest, kan daarna nog dagvaarden; een keuze na de termijn is te laat. Een te korte termijn, een termijn van een buitenstaander of een termijn van voor de ontdekking telt niet. -/
theorem art3_55_keuzetermijn : let v (t : Bevestigingstermijn) (op : Dag) : Bool := Vernietigingspoging.vervallen { weg := .vordering { partijen := true }, grond := .bedrogDwalingOfBenadeling (some 10), op := op, keuzetermijn := some t }
    let t : Bevestigingstermijn := { gesteldOp := 10, tot := 20 }
    v t 21 = true ∧ v t 20 = false ∧ v { t with keuze := some ⟨.vernietiging, 20⟩ } 27 = false ∧ v { t with keuze := some ⟨.vernietiging, 10⟩ } 27 = false ∧ v { t with keuze := some ⟨.vernietiging, 21⟩ } 27 = true ∧
    v { t with gesteldOp := 9 } 27 = false ∧ v { t with redelijk := false } 27 = false ∧ v { t with doorOnmiddellijkBelanghebbende := false } 27 = false := by decide

/-- **Wie binnen de termijn voor bevestiging kiest, heeft bevestigd en kan niet meer terug**, ook niet als verweer. Dat geldt vanaf de dag van de keuze, dus niet pas als de termijn om is, en ook als de termijn zelf te kort was: bevestigen kan altijd (lid 1). Voor de ontdekking telt het niet. -/
theorem art3_55_kiestBevestiging : let v (k : Dag) (redelijk : Bool) (op : Dag) : Vernietigingspoging := { weg := .verweer, grond := .bedrogDwalingOfBenadeling (some 10), op := op, keuzetermijn := some { gesteldOp := 10, tot := 20, redelijk := redelijk, keuze := some ⟨.bevestiging, k⟩ } }
    (v 15 true 27).vervallen = true ∧ (v 15 true 27).slaagt = false ∧ (v 15 true 15).vervallen = true ∧ (v 15 true 14).vervallen = false ∧ (v 15 false 27).vervallen = true ∧ (v 9 false 27).vervallen = false := by decide

/-- **Wie al vernietigde, hoeft niet nog eens te kiezen.** Een brief op dag 10 vernietigt de koop. Een termijn van dag 11 tot en met 20 mag hij daarna laten verlopen, en ook een latere bevestiging maakt de koop niet weer geldig. Bereikte de brief de wederpartij niet, dan is er niets vernietigd en kost zwijgen
de bevoegdheid wel. Een bevestiging van vóór de vernietiging telt gewoon. -/
theorem art3_55_eerderVernietigd : let brief (aan : Bool) : Vernietigingspoging := { weg := .verklaring { partijen := aan }, grond := .bedrogDwalingOfBenadeling (some 10), op := 10 }
    let later (aan : Bool) : Vernietigingspoging := { brief aan with weg := .verweer, op := 27, eerderVernietigdOp := if (brief aan).slaagt then some 10 else none }
    let termijn : Option Bevestigingstermijn := some { gesteldOp := 11, tot := 20 }
    { later true with keuzetermijn := termijn }.slaagt = true ∧ { later true with bevestigdOp := some 12 }.slaagt = true ∧ { later false with keuzetermijn := termijn }.slaagt = false ∧ { later false with bevestigdOp := some 12 }.slaagt = false ∧
    { later true with bevestigdOp := some 12, eerderVernietigdOp := some 13 }.slaagt = false := by decide +kernel

/-- **Wie na afloop van de keuzetermijn alsnog vernietigt, is te laat, op de laatste dag ervan niet.** Bevestigen en vernietigen op dezelfde dag: hier telt de bevestiging als eerste; andere lezing: de werkelijke volgorde beslist. -/
theorem art3_55_grensdagen : let v (vernietigd : Dag) : Vernietigingspoging := { weg := .verweer, grond := .bedrogDwalingOfBenadeling (some 10), op := 27, eerderVernietigdOp := some vernietigd }
    let t : Option Bevestigingstermijn := some { gesteldOp := 11, tot := 20 }
    { v 20 with keuzetermijn := t }.vervallen = false ∧ { v 21 with keuzetermijn := t }.vervallen = true ∧
    { v 12 with bevestigdOp := some 12 }.vervallen = true ∧ { v 12 with bevestigdOp := some 13 }.vervallen = false := by decide +kernel

/-! ## Het gevolg (art. 3:53 en 3:54 lid 2) -/

/-- Hoe het geding over de vernietiging uitpakt. -/
@[artikel "3:53" 1, artikel "3:53" 2, artikel "3:54" 2]
inductive Vernietigingsgevolg where
  /-- Art. 3:53 lid 1: terug tot het moment van de handeling. -/
  | terugwerkend
  /-- Art. 3:53 lid 2: de rechter ontzegt haar geheel of ten dele werking. -/
  | werkingOntzegd
  /-- Art. 3:54 lid 2: bij misbruik van omstandigheden wijzigt de rechter op verlangen van een partij de gevolgen. -/
  | gewijzigd
  deriving DecidableEq, Repr

/-- Wat er in het geding speelt. De verzoeken van art. 3:53 lid 2 en 3:54 lid 2 zijn verschillende verzoeken. -/
@[artikel "3:53" 2, artikel "3:54" 2]
structure Vernietigingsverzoek where
  /-- Art. 3:53 lid 2: iemand vraagt de rechter de vernietiging werking te ontzeggen. -/
  ontzeggingGevraagd : Bool := false
  /-- Art. 3:53 lid 2: de ingetreden gevolgen kunnen bezwaarlijk ongedaan worden gemaakt. -/
  bezwaarlijkOngedaanTeMaken : Bool := false
  /-- Art. 3:54 lid 2: een van de partijen verlangt dat de rechter de gevolgen wijzigt om het nadeel op te heffen. -/
  wijzigingVerlangd : Bool := false
  /-- De grond is misbruik van omstandigheden. -/
  misbruikVanOmstandigheden : Bool := false
  deriving DecidableEq, Repr

/-- Welk gevolg mogelijk is. -/
@[artikel "3:53" 1, artikel "3:53" 2, artikel "3:54" 2]
def Vernietigingsgevolg.mogelijk (v : Vernietigingsverzoek) : Vernietigingsgevolg → Bool
  | .terugwerkend => true
  | .werkingOntzegd => v.ontzeggingGevraagd && v.bezwaarlijkOngedaanTeMaken
  | .gewijzigd => v.wijzigingVerlangd && v.misbruikVanOmstandigheden

/-- **De rechter geeft niet iets anders dan is gevraagd.** Wie alleen vraagt de vernietiging werking te ontzeggen, krijgt geen gewijzigd contract, en omgekeerd. Wijzigen kan alleen bij misbruik van omstandigheden, ontzeggen alleen als terugdraaien bezwaarlijk is. -/
theorem art3_54_anderVerzoek (v : Vernietigingsverzoek) : Vernietigingsgevolg.terugwerkend.mogelijk v = true ∧
    [Vernietigingsgevolg.werkingOntzegd, .gewijzigd].map (·.mogelijk ⟨true, true, false, true⟩) = [true, false] ∧ [Vernietigingsgevolg.werkingOntzegd, .gewijzigd].map (·.mogelijk ⟨false, true, true, true⟩) = [false, true] ∧
    Vernietigingsgevolg.werkingOntzegd.mogelijk ⟨true, false, true, true⟩ = false ∧ Vernietigingsgevolg.gewijzigd.mogelijk ⟨true, true, true, false⟩ = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:53 lid 2, tweede zin: kan de rechter een partij een uitkering in geld opleggen? Alleen als hij de vernietiging werking ontzegt, ten laste van wie daardoor onbillijk wordt bevoordeeld en ten gunste van wie wordt benadeeld. -/
@[artikel "3:53" 2]
def Vernietigingsgevolg.uitkeringMogelijk (g : Vernietigingsgevolg) (betalerOnbillijkBevoordeeld ontvangerBenadeeld : Bool) : Bool := g == .werkingOntzegd && betalerOnbillijkBevoordeeld && ontvangerBenadeeld

/-- **Blijft een bedrijfsovername in stand hoewel de koop is vernietigd, dan kan wie daar onbillijk van profiteert moeten betalen aan wie erdoor verliest**; bij een gewone vernietiging of een wijziging niet. -/
theorem art3_53_uitkering (b o : Bool) : Vernietigingsgevolg.werkingOntzegd.uitkeringMogelijk b o = (b && o) ∧ Vernietigingsgevolg.terugwerkend.uitkeringMogelijk b o = false ∧ Vernietigingsgevolg.gewijzigd.uitkeringMogelijk b o = false := by
  cases b <;> cases o <;> decide

/-- Art. 3:53 lid 1: gold de handeling op dag `op`? Na een volledige vernietiging heeft zij nooit gegolden; de vervulling van een ontbindende voorwaarde (art. 3:38 lid 2) laat het verleden staan. -/
@[artikel "3:53" 1]
def art3_53_goldOp (verricht : Dag) (vernietigdOp : Option Dag) (op : Dag) : Bool := decide (verricht ≤ op) && vernietigdOp.isNone

/-- **Vernietigd betekent: nooit eigenaar geweest. Ontbonden door een voorwaarde betekent: eigenaar tot die dag.** Op een dag tussen de handeling en het einde geven zij een verschillend antwoord. -/
theorem art3_53_verschil (v e op : Dag) (h2 : op < e) : art3_53_goldOp v (some e) op = false ∧ Voorwaarde.ontbindend.werkt (some e) op = true := by
  simp [art3_53_goldOp, Voorwaarde.werkt, Nat.not_le.2 h2]

/-- Een handeling die niet is vernietigd, geldt vanaf de dag waarop zij is verricht, en niet eerder. -/
theorem art3_53_vanaf (v op : Dag) : art3_53_goldOp v none v = true ∧ (op < v → art3_53_goldOp v none op = false) := by
  simp [art3_53_goldOp]

end Wetgeving.BurgerlijkWetboek
