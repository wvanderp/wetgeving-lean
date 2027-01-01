import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 6: het getuigschrift en vacatures (art. 7:656 en 7:657)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Lezingen.**
1. *Bij het einde (lid 1).* De plicht bestaat vanaf de laatste dag van de overeenkomst, zodra de werknemer erom heeft gevraagd, ook als hij dat later doet. De wet noemt geen uiterste dag voor het verzoek. Andere lezing: alleen wie rond het einde vraagt, heeft er recht op.
   Ook aan een verzoek van lid 3 moet de werkgever voldoen vanaf de dag waarop het is gedaan, maar niet voordat hij het getuigschrift verschuldigd is. Reikt hij dan helemaal niets uit, dan negeert hij ook dat verzoek, zelfs als hij niet weigert. Andere lezing: hij heeft er een redelijke tijd voor.
   Het verzoek van lid 3 is iets anders dan dat van lid 1: wie alleen zegt wat erin moet, vroeg nog niet om het getuigschrift. Wie om een getuigschrift met een oordeel vraagt, doet beide verzoeken op dezelfde dag. Andere lezing: een verzoek van lid 3 is altijd ook een verzoek om het getuigschrift zelf.
2. *Slechts op verzoek (lid 3).* Zonder verzoek mag de werkgever c, d en e niet vermelden. Andere lezing: hij hoeft het dan alleen niet.
   Vraagt een werknemer die zelf opzegde om de reden, dan hoeft de werkgever die niet te vermelden (lid 2 onder e), maar mag hij het wel: het verzoek neemt het bezwaar van lid 3 weg. Andere lezing: onderdeel e laat de reden alleen toe als de werkgever opzegde.
3. *De vergoeding (lid 4).* Zij mag erin zonder verzoek, maar alleen als de werknemer zelf opzegde en in verband daarmee iets verschuldigd is. Andere lezing: lid 4 zegt niets over andere gevallen, en dan beslist art. 7:611.
4. *Kenmerk of inrichting (lid 5).* Bij allebei hoort het doel om iets te zeggen wat niet in de woorden staat. Andere lezing: elk kenmerk is verboden.
5. *Geen aansprakelijkheid volgens lid 5.* Ontbreekt iets van onderdeel a of b, of staat er iets in waar niet om is gevraagd, dan noemt lid 5 dat niet; voor die schade blijft art. 6:74. Andere lezing: een onvolledig getuigschrift is niet "het gevraagde getuigschrift", dus wie het zo geeft, weigert.
6. *Opzet of schuld (lid 5).* Dit hoort alleen bij de onjuiste mededelingen. Andere lezing: ook bij wat erna komt.

Of van art. 7:657 mag worden afgeweken, zegt de wet niet; daarover staat hier niets.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De inhoud (art. 7:656 lid 1 tot en met 4) -/

/-- Wat er in een getuigschrift kan staan. -/
@[artikel "7:656" 2, artikel "7:656" 4]
inductive Getuigschriftgegeven where
  /-- a -/
  | aardArbeid | arbeidsduur
  /-- b -/
  | begindatum | einddatum
  /-- c: hoe hij aan zijn verplichtingen voldeed. -/
  | functioneren
  /-- d -/
  | wijzeVanEindigen
  /-- e -/
  | redenOpzegging
  /-- Lid 4: dat de werknemer een vergoeding verschuldigd is. -/
  | vergoeding
  deriving DecidableEq, Repr

/-- Art. 7:656 lid 3: de gegevens van de onderdelen c, d en e, die er "slechts op verzoek van de werknemer" in komen. -/
@[artikel "7:656" 3]
def Getuigschriftgegeven.opVerzoek : Getuigschriftgegeven → Bool
  | .functioneren | .wijzeVanEindigen | .redenOpzegging => true
  | _ => false

/-- Het einde van een arbeidsovereenkomst en wat de werknemer vroeg. -/
@[artikel "7:656" 1, artikel "7:656" 2, artikel "7:656" 3, artikel "7:656" 4]
structure Getuigschriftzaak where
  /-- De laatste dag van de arbeidsovereenkomst. -/
  einde : Option Dag
  /-- Wie opzegde; `none`: zij eindigde anders, bijvoorbeeld vanzelf. -/
  opgezegdDoor : Option Arbeidspartij := none
  /-- De dag waarop de werknemer om een getuigschrift vroeg. -/
  verzocht : Option Dag
  /-- De gegevens die hij er volgens lid 3 in wil, elk met de dag van dat verzoek. -/
  gevraagd : List (Getuigschriftgegeven × Dag) := []
  /-- Lid 4: hij is "in verband daarmee", dus met zijn opzegging, een vergoeding verschuldigd. -/
  vergoedingDoorOpzegging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:656 lid 1: moet de werkgever op dag `op` een getuigschrift uitreiken (lezing 1)? -/
@[artikel "7:656" 1]
def Getuigschriftzaak.verplicht (z : Getuigschriftzaak) (op : Dag) : Bool := z.einde.any (· ≤ op) && z.verzocht.any (· ≤ op)

/-- Art. 7:656 lid 3: heeft de werknemer op dag `op` om dit gegeven gevraagd? -/
@[artikel "7:656" 3]
def Getuigschriftzaak.gevraagdOp (z : Getuigschriftzaak) (op : Dag) (x : Getuigschriftgegeven) : Bool := z.gevraagd.any fun (y, dag) => y == x && decide (dag ≤ op)

/-- Art. 7:656 lid 2 en 3: moet dit gegeven erin staan, bezien op dag `op`? De reden van de opzegging alleen als de werkgever opzegde. -/
@[artikel "7:656" 2, artikel "7:656" 3]
def Getuigschriftzaak.moetErin (z : Getuigschriftzaak) (op : Dag) (x : Getuigschriftgegeven) : Bool := (!x.opVerzoek || z.gevraagdOp op x) && match x with
  | .redenOpzegging => z.opgezegdDoor == some .werkgever
  | .vergoeding => false
  | _ => true

/-- Art. 7:656 lid 2 tot en met 4: mag dit gegeven erin staan (lezing 2 en 3)? Zegde niemand op, dan is er geen reden van een opzegging. -/
@[artikel "7:656" 2, artikel "7:656" 3, artikel "7:656" 4]
def Getuigschriftzaak.magErin (z : Getuigschriftzaak) (op : Dag) (x : Getuigschriftgegeven) : Bool :=
  z.moetErin op x || (x == .redenOpzegging && z.gevraagdOp op x && z.opgezegdDoor.isSome) || (x == .vergoeding && z.opgezegdDoor == some .werknemer && z.vergoedingDoorOpzegging)

/-- Alle gegevens. -/
def Getuigschriftgegeven.alle : List Getuigschriftgegeven := [.aardArbeid, .arbeidsduur, .begindatum, .einddatum, .functioneren, .wijzeVanEindigen, .redenOpzegging, .vergoeding]

/-- **Pas bij het einde, en alleen voor wie erom vraagt.** Vroeg hij al eerder, dan is het er op de laatste dag; vraagt hij later, dan vanaf die dag. -/
theorem art7_656_lid1_verzoek : let v (e q : Option Dag) (op : Dag) := ({ einde := e, verzocht := q } : Getuigschriftzaak).verplicht op
    v (some 100) (some 90) 99 = false ∧ v (some 100) (some 90) 100 = true ∧ v (some 100) (some 400) 399 = false ∧ v (some 100) (some 400) 400 = true ∧ v (some 100) none 500 = false ∧ v none (some 90) 500 = false := by decide

/-- **Een kaal getuigschrift noemt alleen het werk, de arbeidsduur en de data.** Wie ook om een oordeel, de wijze van eindigen en de reden vraagt, krijgt ze alle drie als de werkgever opzegde. Zegde de werknemer zelf op, of liep het contract af, dan hoeft er geen reden in; vroeg hij er zelf om, dan mag het wel. -/
theorem art7_656_lid2_lid3_inhoud : let m (door : Option Arbeidspartij) (q : List Getuigschriftgegeven) := Getuigschriftgegeven.alle.filter (({ einde := some 1, verzocht := some 1, opgezegdDoor := door, gevraagd := q.map (·, 1) } : Getuigschriftzaak).moetErin 1)
    let kaal := [Getuigschriftgegeven.aardArbeid, .arbeidsduur, .begindatum, .einddatum]; let vol := [Getuigschriftgegeven.functioneren, .wijzeVanEindigen, .redenOpzegging]
    (∀ x : Getuigschriftgegeven, x ∈ Getuigschriftgegeven.alle) ∧ m (some .werkgever) [] = kaal ∧ m (some .werkgever) vol = kaal ++ vol ∧ m (some .werknemer) vol = kaal ++ [.functioneren, .wijzeVanEindigen] ∧ m none vol = kaal ++ [.functioneren, .wijzeVanEindigen] ∧
    m (some .werkgever) [.functioneren] = kaal ++ [.functioneren] ∧
    ({ einde := some 1, verzocht := some 1, opgezegdDoor := some .werknemer, gevraagd := [(.redenOpzegging, 1)] } : Getuigschriftzaak).magErin 1 .redenOpzegging = true := by
  refine ⟨fun x => by cases x <;> decide, by decide⟩

/-- **Liep het contract gewoon af, dan kan er geen reden van een opzegging in, ook niet op verzoek.** Zegde een van beiden op, dan mag dat op verzoek wel. -/
theorem art7_656_lid2_geenOpzegging (door : Option Arbeidspartij) : ({ einde := some 1, verzocht := some 1, opgezegdDoor := door, gevraagd := [(.redenOpzegging, 1)] } : Getuigschriftzaak).magErin 1 .redenOpzegging = door.isSome := by rcases door with _ | _ | _ <;> decide

/-- **Een slecht oordeel mag er niet ongevraagd in, een vergoeding wegens de eigen opzegging wel** (lid 3 en 4). Zegde de werkgever op, of heeft de schuld niets met de opzegging te maken, dan mag de vergoeding er ook niet in. Het hoeft nooit. -/
theorem art7_656_lid4_vergoeding (door : Option Arbeidspartij) (v : Bool) : let z : Getuigschriftzaak := { einde := some 1, verzocht := some 1, opgezegdDoor := door, vergoedingDoorOpzegging := v }
    (z.magErin 1 .vergoeding = true ↔ door = some .werknemer ∧ v = true) ∧ z.moetErin 1 .vergoeding = false ∧ z.magErin 1 .functioneren = false ∧ z.magErin 1 .wijzeVanEindigen = false ∧ z.magErin 1 .redenOpzegging = false := by
  rcases door with _ | _ | _ <;> cases v <;> decide

/-! ## Aansprakelijkheid (art. 7:656 lid 5) -/

/-- Een getuigschrift dat de werkgever uitreikte. -/
@[artikel "7:656" 2, artikel "7:656" 5]
structure Getuigschrift where
  vermeldt : List Getuigschriftgegeven
  /-- Er staan onjuiste mededelingen in. -/
  onjuist : Bool := false
  /-- Die staan er "door opzet of schuld". -/
  opzetOfSchuld : Bool := false
  /-- Het heeft een kenmerk, of het is "op een bepaalde wijze" ingericht. -/
  kenmerk : Bool := false
  inrichting : Bool := false
  /-- Dat is gedaan "om daarmee aangaande de werknemer enige mededeling te doen die niet in de bewoordingen van het getuigschrift is vervat". -/
  omIetsTeZeggen : Bool := false
  deriving DecidableEq, Repr

/-- Staat er alles in wat op dag `op` moet, en niets wat niet mag? -/
@[artikel "7:656" 2, artikel "7:656" 3, artikel "7:656" 4]
def Getuigschrift.inhoudGoed (g : Getuigschrift) (z : Getuigschriftzaak) (op : Dag) : Bool := Getuigschriftgegeven.alle.all fun x => if g.vermeldt.contains x then z.magErin op x else !z.moetErin op x

/-- De fouten waarvoor de werkgever volgens lid 5 aansprakelijk is. -/
@[artikel "7:656" 5]
inductive Getuigschriftfout where
  /-- Hij "weigert het gevraagde getuigschrift af te geven". -/
  | geweigerd
  /-- Hij laat na "aan een verzoek als bedoeld in lid 3 te voldoen". -/
  | verzoekGenegeerd
  /-- Onjuiste mededelingen, door opzet of schuld. -/
  | onjuisteMededeling
  /-- Een geheime boodschap. -/
  | verborgenMededeling
  deriving DecidableEq, Repr

/-- Art. 7:656 lid 5: welke fouten maakte de werkgever, bezien op dag `op`? `weigert`: hij geeft het niet af, hoewel hij dat op die dag moest. `gegeven`: het getuigschrift dat hij uitreikte. Aan een verzoek van lid 3 hoeft hij pas te voldoen als het is gedaan en het getuigschrift is verschuldigd; dan voldoet hij er ook niet aan als hij niets uitreikt (`gegeven := none`). -/
@[artikel "7:656" 5]
def Getuigschriftzaak.fouten (z : Getuigschriftzaak) (op : Dag) (weigert : Bool) (gegeven : Option Getuigschrift) : List Getuigschriftfout :=
  (if weigert && z.verplicht op then [.geweigerd] else []) ++
    (if z.verplicht op && Getuigschriftgegeven.alle.any fun x => x.opVerzoek && z.moetErin op x && !gegeven.any (·.vermeldt.contains x) then [.verzoekGenegeerd] else []) ++ gegeven.elim [] fun g =>
      (if g.onjuist && g.opzetOfSchuld then [.onjuisteMededeling] else []) ++ (if (g.kenmerk || g.inrichting) && g.omIetsTeZeggen then [.verborgenMededeling] else [])

/-- Wie schade lijdt. -/
@[artikel "7:656" 5]
inductive Getuigschriftbenadeelde where
  | werknemer
  /-- Een derde, zoals een nieuwe werkgever. -/
  | derde
  deriving DecidableEq, Repr

/-- Art. 7:656 lid 5: wat de werkgever moet vergoeden aan deze benadeelde. `schade`: per fout de schade die hij "daardoor" lijdt; komt dezelfde schade door twee fouten, tel haar dan bij een van de twee. De wet maakt tussen "de werknemer" en "derden" geen verschil. -/
@[artikel "7:656" 5]
def Getuigschriftzaak.vergoeding (z : Getuigschriftzaak) (op : Dag) (weigert : Bool) (gegeven : Option Getuigschrift) (schade : Getuigschriftbenadeelde → Getuigschriftfout → Nat) (wie : Getuigschriftbenadeelde) : Nat := ((z.fouten op weigert gegeven).map (schade wie)).sum

/-- Een werknemer die op dag 100 door de werkgever is ontslagen en om een oordeel vroeg. -/
def voorbeeldgetuigschrift : Getuigschriftzaak := { einde := some 100, opgezegdDoor := some .werkgever, verzocht := some 95, gevraagd := [(.functioneren, 95)] }

/-- **Vier fouten maken de werkgever aansprakelijk.** Een vergissing zonder schuld niet, een geheim teken met een bedoeling wel, maar een logo zonder bedoeling niet (lezing 4). Weigeren telt pas als het getuigschrift moet worden gegeven. Wie dan niets geeft, laat ook het verzoek om een oordeel liggen, ook als hij niet weigert; was er zo'n verzoek niet, dan is alleen laat zijn nog geen fout van lid 5. Ontbreekt alleen de begindatum, dan noemt lid 5 dat niet (lezing 5). -/
theorem art7_656_lid5_fouten : let z := voorbeeldgetuigschrift; let goed : Getuigschrift := { vermeldt := [.aardArbeid, .arbeidsduur, .begindatum, .einddatum, .functioneren] }; let f (g : Getuigschrift) := z.fouten 100 false (some g)
    f goed = [] ∧ goed.inhoudGoed z 100 = true ∧ z.fouten 100 true none = [.geweigerd, .verzoekGenegeerd] ∧ z.fouten 99 true none = [] ∧ z.fouten 100 false none = [.verzoekGenegeerd] ∧ { z with gevraagd := [] }.fouten 100 true none = [.geweigerd] ∧ { z with gevraagd := [] }.fouten 100 false none = [] ∧ f { goed with vermeldt := [.aardArbeid, .arbeidsduur, .begindatum, .einddatum] } = [.verzoekGenegeerd] ∧
    f { goed with onjuist := true, opzetOfSchuld := true } = [.onjuisteMededeling] ∧ f { goed with onjuist := true } = [] ∧ f { goed with kenmerk := true, omIetsTeZeggen := true } = [.verborgenMededeling] ∧ f { goed with inrichting := true, omIetsTeZeggen := true } = [.verborgenMededeling] ∧
    f { goed with kenmerk := true, inrichting := true } = [] ∧ f { goed with vermeldt := [.aardArbeid, .arbeidsduur, .einddatum, .functioneren] } = [] ∧ Getuigschrift.inhoudGoed { goed with vermeldt := [.aardArbeid, .arbeidsduur, .einddatum, .functioneren] } z 100 = false ∧
    Getuigschrift.inhoudGoed { goed with vermeldt := .redenOpzegging :: goed.vermeldt } z 100 = false := by decide

/-- **Een verzoek kan pas worden genegeerd als het is gedaan, en als er een getuigschrift moet zijn.** Gaf de werkgever het op dag 90 al zonder oordeel, dan is dat voor dag 100, het einde, geen fout. Vraagt de werknemer pas op dag 200 om een oordeel, dan moet hij vanaf die dag een nieuw getuigschrift krijgen. -/
theorem art7_656_lid5_verzoekOpTijd : let kaal : Getuigschrift := { vermeldt := [.aardArbeid, .arbeidsduur, .begindatum, .einddatum] }; let later := { voorbeeldgetuigschrift with gevraagd := [(.functioneren, 200)] }
    voorbeeldgetuigschrift.fouten 99 false (some kaal) = [] ∧ voorbeeldgetuigschrift.fouten 100 false (some kaal) = [.verzoekGenegeerd] ∧ later.fouten 199 false (some kaal) = [] ∧ later.fouten 200 false (some kaal) = [.verzoekGenegeerd] ∧ kaal.inhoudGoed later 199 = true ∧ { later with verzocht := none }.fouten 200 false (some kaal) = [] := by decide

/-- **Ook de nieuwe baas die op een leugen afging, kan zijn schade verhalen.** De oude baas betaalt ieder de schade die uit zijn eigen fout volgt: aan de werknemer € 300, aan de nieuwe baas € 5.000. Was de mededeling een onschuldige vergissing, dan betaalt hij niets. -/
theorem art7_656_lid5_derden : let schade (wie : Getuigschriftbenadeelde) (f : Getuigschriftfout) : Nat := if f == .onjuisteMededeling then (match wie with | .werknemer => 30000 | .derde => 500000) else 99
    let v (schuld : Bool) := voorbeeldgetuigschrift.vergoeding 100 false (some { vermeldt := [.functioneren], onjuist := true, opzetOfSchuld := schuld }) schade
    v true .werknemer = 30000 ∧ v true .derde = 500000 ∧ v false .derde = 0 := by decide

/-! ## Afwijken (art. 7:656 lid 6) -/

/-- Art. 7:656 lid 6: "Van dit artikel kan niet ten nadele van de werknemer worden afgeweken". -/
@[artikel "7:656" 6]
def art7_656_dwang : Arbeidsdwang := .nooitTenNadele

/-- **Afspreken dat er geen getuigschrift komt, kan ook in een cao niet.** Het beding is vernietigbaar, en de werknemer kan dat nog doen als de werkgever er pas jaren later een beroep op doet (art. 7:614). -/
theorem art7_656_lid6_beding (b : Afspraakbron) : art7_656_dwang.beding b true = .vernietigbaar ∧ art7_656_dwang.beding b false = .geldig ∧ (art7_614_grond art7_656_dwang b true none).map (·.laatsteDag) = some none ∧ art7_614_grond art7_656_dwang b false none = none := by cases b <;> decide

/-! ## Vacatures (art. 7:657) -/

/-- Hoe de werkgever een vacature meldde. -/
@[artikel "7:657" 1]
structure Vacaturemelding where
  tijdig : Bool := true
  duidelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:657: moet de werkgever deze werknemer een vacature melden? Hij heeft een arbeidsovereenkomst voor bepaalde tijd, de vacature is er een voor onbepaalde tijd, en hij is geen uitzendkracht (lid 2). `vacature`: de duur van de arbeidsovereenkomst die wordt aangeboden. -/
@[artikel "7:657" 1, artikel "7:657" 2]
def art7_657_melden (c : Contract) (terbeschikking : Option Terbeschikkingstelling) (vacature : Werkduur) : Bool :=
  art7_610_arbeidsovereenkomst c && (match c.prestatie with | .werk _ _ duur => duur == .bepaald | _ => false) && vacature == .onbepaald && !terbeschikking.any (art7_690_uitzendovereenkomst c)

/-- Art. 7:657 lid 1: heeft de werkgever aan zijn plicht voldaan: "tijdig en duidelijk in kennis"? -/
@[artikel "7:657" 1]
def art7_657_voldaan (c : Contract) (terbeschikking : Option Terbeschikkingstelling) (vacature : Werkduur) (melding : Option Vacaturemelding) : Bool := !art7_657_melden c terbeschikking vacature || melding.any fun m => m.tijdig && m.duidelijk

/-- **Wie een tijdelijk contract heeft, moet horen dat er een vaste baan vrij is, een uitzendkracht niet.** Wie alleen bij een klant werkt en zijn eigen baas als leidinggevende houdt, is geen uitzendkracht en hoort het wel. Voor een tijdelijke vacature of een vaste werknemer geldt de plicht niet. -/
theorem art7_657_wie (t d : Bool) : let c (x : Werkduur) : Contract := ⟨.werk .dienst true x, .geld⟩
    art7_657_melden (c .bepaald) none .onbepaald = true ∧ art7_657_melden (c .bepaald) (some ⟨true, true, true⟩) .onbepaald = false ∧ art7_657_melden (c .bepaald) (some ⟨true, true, false⟩) .onbepaald = true ∧ art7_657_melden (c .onbepaald) none .onbepaald = false ∧
    art7_657_melden (c .bepaald) none .bepaald = false ∧ art7_657_melden ⟨.werk .dienst false .bepaald, .geld⟩ none .onbepaald = false ∧ art7_657_voldaan (c .bepaald) none .onbepaald (some ⟨t, d⟩) = (t && d) ∧ art7_657_voldaan (c .bepaald) none .onbepaald none = false := by
  cases t <;> cases d <;> decide

end Wetgeving.BurgerlijkWetboek
