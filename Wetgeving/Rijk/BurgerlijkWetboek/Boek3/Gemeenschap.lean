import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 3, titel 7, afdeling 1 en 2: gemeenschap (art. 3:166–3:194)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Aandelen zijn gehele getallen in een `Deelgenootschap`: wie 1 van de 3 heeft, krijgt een derde. `Deelgenootschap.deel` verdeelt opbrengsten, kosten en schade naar evenredigheid (art. 3:172 en 3:188). Bedragen in centen, naar beneden afgerond. De nietige en vernietigbare verdeling staat in
`Verdeling.lean`, samen met twee regels die op andere boeken steunen: schulden toedelen (art. 3:179 lid 3) en het bewind van de onzijdige persoon (art. 3:181 lid 2). Bewind over de gemeenschap (art. 3:168 lid 5) verwijst naar Boek 4 (`Boek4/TestamentairBewind.lean`); zie `Geleendbewind` in
`Samenhang/ErfrechtEnGemeenschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Deelgenoten en aandelen (art. 3:166 en 3:167) -/

/-- Iemand met een aandeel. Zonder afwijkende rechtsverhouding zijn de aandelen gelijk (art. 3:166 lid 2). -/
@[artikel "3:166" 2]
structure Deelgenoot where
  naam : String
  aandeel : Nat := 1
  deriving DecidableEq, Repr

/-- Een gemeenschap: goederen die aan twee of meer deelgenoten samen toebehoren (art. 3:166 lid 1). -/
@[artikel "3:166" 1]
structure Deelgenootschap where
  deelgenoten : List Deelgenoot
  goederen : List Goed := []
  deriving DecidableEq, Repr

@[artikel "3:166" 1]
def Deelgenootschap.isGemeenschap (g : Deelgenootschap) : Bool := decide (2 ≤ g.deelgenoten.length) && !g.goederen.isEmpty

def Deelgenootschap.isDeelgenoot (g : Deelgenootschap) (naam : String) : Bool := g.deelgenoten.any (·.naam == naam)

def Deelgenootschap.totaal (g : Deelgenootschap) : Nat := (g.deelgenoten.map (·.aandeel)).sum

/-- Het deel van een bedrag naar evenredigheid van het aandeel (art. 3:172). -/
@[artikel "3:172"]
def Deelgenootschap.deel (g : Deelgenootschap) (bedrag : Nat) (d : Deelgenoot) : Nat := bedrag * d.aandeel / g.totaal

/-- **Alle delen samen zijn nooit meer dan er te verdelen valt**, bij welke aandelen ook. -/
theorem art3_172_nietMeer (g : Deelgenootschap) (b : Nat) : (g.deelgenoten.map (g.deel b)).sum ≤ b := by
  have h := evenredig_nietMeer b (g.deelgenoten.map (·.aandeel))
  rw [evenredig, List.map_map] at h
  exact h

def voorbeeldBoedel : Deelgenootschap := { deelgenoten := [{ naam := "A" }, { naam := "B" }, { naam := "C" }], goederen := [voorbeeldGrond] }

/-- **Eén goed van twee mensen is al een gemeenschap, een goed van één mens of twee mensen zonder goed niet.** Zonder andere afspraak zijn de aandelen gelijk (lid 2). -/
theorem art3_166_tweeMensen : let twee : List Deelgenoot := [{ naam := "A" }, { naam := "B" }]
    ({ deelgenoten := twee, goederen := [voorbeeldFiets] } : Deelgenootschap).isGemeenschap = true ∧ ({ deelgenoten := twee } : Deelgenootschap).isGemeenschap = false ∧ ({ deelgenoten := [{ naam := "A" }], goederen := [voorbeeldFiets] } : Deelgenootschap).isGemeenschap = false ∧
    voorbeeldBoedel.isGemeenschap = true ∧ voorbeeldBoedel.deelgenoten.map (voorbeeldBoedel.deel 9000) = [3000, 3000, 3000] := by decide

/-- Art. 3:166 lid 3 met art. 6:2 lid 1: gedraagt `a` zich tegenover `b` zoals het hoort? Deelgenoten moeten redelijk en billijk met elkaar omgaan; tegenover een ander geldt dit lid niet. -/
@[artikel "3:166" 3]
def Deelgenootschap.gedragNageleefd (g : Deelgenootschap) (a b : String) (gedragRedelijkEnBillijk : Bool) : Bool := art6_2_gedragNageleefd (g.isDeelgenoot a && g.isDeelgenoot b) gedragRedelijkEnBillijk

/-- Art. 3:166 lid 3 met art. 6:2 lid 2: een regel tussen deelgenoten, ook uit een overeenkomst, wijkt als het onaanvaardbaar zou zijn haar toe te passen. -/
@[artikel "3:166" 3]
def Deelgenootschap.regelGeldt (g : Deelgenootschap) (a b : String) (regelGeldt toepassingOnaanvaardbaar : Bool) : Bool := art6_2_regelGeldt regelGeldt (g.isDeelgenoot a && g.isDeelgenoot b) toepassingOnaanvaardbaar

/-- **Een deelgenoot die zich op een afspraak beroept terwijl dat onaanvaardbaar is, krijgt geen gelijk**; tegenover een buitenstaander helpt dit lid niet. -/
theorem art3_166_redelijk : voorbeeldBoedel.gedragNageleefd "A" "B" false = false ∧ voorbeeldBoedel.gedragNageleefd "A" "B" true = true ∧ voorbeeldBoedel.gedragNageleefd "A" "X" false = true ∧ voorbeeldBoedel.gedragNageleefd "X" "A" false = true ∧
    voorbeeldBoedel.regelGeldt "A" "B" true true = false ∧ voorbeeldBoedel.regelGeldt "A" "B" true false = true ∧ voorbeeldBoedel.regelGeldt "A" "B" false false = false ∧ voorbeeldBoedel.regelGeldt "A" "X" true true = true ∧ voorbeeldBoedel.regelGeldt "X" "A" true true = true := by decide

/-- Art. 3:167: wat in de plaats komt van een gemeenschappelijk goed, zoals een verzekeringsuitkering, hoort er ook bij. -/
@[artikel "3:167"]
def art3_167_hoortErbij (treedtInPlaatsVan : Option Goed) (g : Deelgenootschap) : Bool := treedtInPlaatsVan.any g.goederen.contains

/-- **De uitkering voor het afgebrande huis is van de deelgenoten samen, die voor de fiets van een van hen niet.** -/
theorem art3_167_uitkering : art3_167_hoortErbij (some voorbeeldGrond) voorbeeldBoedel = true ∧ art3_167_hoortErbij (some voorbeeldFiets) voorbeeldBoedel = false ∧ art3_167_hoortErbij none voorbeeldBoedel = false := by decide

/-! ## Gebruik en beheer (art. 3:168–3:173) -/

/-- Wat een regeling over het beheer zegt (art. 3:168, 3:170 lid 2 en 3:171). Een groep is een lijst mensen die samen genoeg zijn: `[["B", "C"]]` is B en C samen, `[["B"], ["C"]]` is ieder van hen apart. Zo is ook een meerderheid te schrijven. -/
@[artikel "3:168" 1, artikel "3:170" 2, artikel "3:171"]
structure Regelingsinhoud where
  /-- Wie het beheer kreeg; leeg als daarover niets is bepaald. Bij bewind is dat de bewindvoerder. -/
  beheer : List (List String) := []
  /-- Wie mag procederen, als de regeling dat apart bepaalt. -/
  procederen : Option (List (List String)) := none
  deriving DecidableEq, Repr

/-- Een regeling van genot, gebruik en beheer (art. 3:168). -/
@[artikel "3:168" 1, artikel "3:168" 2]
inductive Beheersregeling where
  | geen
  /-- Lid 1: bij overeenkomst. -/
  | overeenkomst (inhoud : Regelingsinhoud)
  /-- Lid 2: door de kantonrechter, zo nodig met bewind. -/
  | kantonrechter (inhoud : Regelingsinhoud) (metBewind : Bool)
  deriving DecidableEq, Repr

@[artikel "3:168" 1, artikel "3:168" 2]
def Beheersregeling.inhoud : Beheersregeling → Regelingsinhoud
  | .geen => {}
  | .overeenkomst i | .kantonrechter i _ => i

/-- Staan de goederen onder bewind (art. 3:168 lid 2)? Alleen de kantonrechter kan dat bepalen. -/
@[artikel "3:168" 2]
def Beheersregeling.onderBewind : Beheersregeling → Bool
  | .kantonrechter _ metBewind => metBewind
  | _ => false

/-- Is een van de groepen compleet? -/
def groepCompleet (groepen : List (List String)) (wie : List String) : Bool := groepen.any fun groep => !groep.isEmpty && groep.all wie.contains

/-- Wat deelgenoten onderling kan binden en onder art. 3:168 lid 3 en 4 valt. -/
@[artikel "3:168" 3, artikel "3:168" 4, artikel "3:175" 2, artikel "3:178" 5, artikel "3:191" 2]
inductive Deelgenotenbeding where
  /-- Art. 3:168: een regeling van genot, gebruik en beheer. -/
  | beheersregeling (r : Beheersregeling)
  /-- Art. 3:175 lid 2 en 3:191 lid 2: alleen met aller toestemming over een aandeel beschikken. -/
  | beschikkingsverbod
  /-- Art. 3:178 lid 5: een overeenkomst om niet te verdelen. -/
  | nietVerdelen
  deriving DecidableEq, Repr

/-- Art. 3:168 lid 2: kan de kantonrechter een regeling treffen? Alleen op verzoek van de meest gerede partij, voor zover een overeenkomst ontbreekt, en als de regeling naar billijkheid past bij de belangen van partijen en het algemeen belang (`billijk`). -/
@[artikel "3:168" 2]
def art3_168_regelingTreffen (verzoekMeestGeredePartij overeenkomstRegeltDit billijk : Bool) : Bool := verzoekMeestGeredePartij && !overeenkomstRegeltDit && billijk

/-- Art. 3:168 lid 3: kan de kantonrechter een bestaande regeling wijzigen of buiten werking stellen? Alleen op verzoek van de meest gerede partij en wegens onvoorziene omstandigheden. Dit lid geldt ook voor een beschikkingsverbod (art. 3:175 lid 2 en 3:191 lid 2) en een overeenkomst om niet te verdelen (art. 3:178 lid 5).
Bewind opheffen (lid 5) staat bij `geleendBewindOpgeheven`. -/
@[artikel "3:168" 3, artikel "3:175" 2, artikel "3:178" 5, artikel "3:191" 2]
def Deelgenotenbeding.wijzigbaar (b : Deelgenotenbeding) (verzoekMeestGeredePartij onvoorzieneOmstandigheden : Bool) : Bool := b != .beheersregeling .geen && verzoekMeestGeredePartij && onvoorzieneOmstandigheden

/-- **De kantonrechter helpt alleen als een partij het vraagt, en waar niets is geregeld valt niets te wijzigen.** Een afspraak om niet te verdelen of niet te verkopen kan hij wegens onvoorziene omstandigheden net zo goed opzijzetten als een beheersregeling. -/
theorem art3_168_kantonrechter (b : Deelgenotenbeding) (h : b ≠ .beheersregeling .geen) (v o : Bool) : b.wijzigbaar v o = (v && o) ∧ (Deelgenotenbeding.beheersregeling .geen).wijzigbaar v o = false ∧
    art3_168_regelingTreffen true false true = true ∧ art3_168_regelingTreffen false false true = false ∧ art3_168_regelingTreffen true true true = false ∧ art3_168_regelingTreffen true false false = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp [Deelgenotenbeding.wijzigbaar, bne_iff_ne.2 h]

/-- Art. 3:168 lid 4: een regeling bindt ook de rechtverkrijgenden van een deelgenoot. Hetzelfde geldt voor een beschikkingsverbod (art. 3:175 lid 2 en 3:191 lid 2) en voor de overeenkomst om niet te verdelen (art. 3:178 lid 5). Alleen op een beschikkingsverbod kan na uitwinning niemand zich meer beroepen (art. 3:175 lid 3).
Leeskeuze: dat laatste geldt ook bij uitwinning van een aandeel in de hele gemeenschap, omdat afdeling 1 daar van toepassing blijft (art. 3:189 lid 2). Andere lezing: art. 3:175 lid 3 gaat alleen over een aandeel in één goed, zodat het verbod van art. 3:191 lid 2 ook na uitwinning bindt. -/
@[artikel "3:168" 4, artikel "3:175" 2, artikel "3:175" 3, artikel "3:191" 2, artikel "3:178" 5]
def Deelgenotenbeding.bindtVerkrijger (b : Deelgenotenbeding) (verkregenDoorUitwinning : Bool) : Bool := !(verkregenDoorUitwinning && b == .beschikkingsverbod)

/-- **Wie een aandeel koopt, zit vast aan de afspraken van de verkoper. Koopt hij bij een executie, dan alleen niet aan een verkoopverbod.** -/
theorem art3_168_verkrijger (b : Deelgenotenbeding) (r : Beheersregeling) : b.bindtVerkrijger false = true ∧ Deelgenotenbeding.beschikkingsverbod.bindtVerkrijger true = false ∧ Deelgenotenbeding.nietVerdelen.bindtVerkrijger true = true ∧
    (Deelgenotenbeding.beheersregeling r).bindtVerkrijger true = true := by simp [Deelgenotenbeding.bindtVerkrijger]

/-- Art. 3:169: ieder mag het goed gebruiken als dat samengaat met het recht van de anderen, tenzij een regeling anders bepaalt (`regeling`: wat die voor hem zegt). -/
@[artikel "3:169"]
def art3_169_magGebruiken (regeling : Option Bool) (verenigbaarMetAnderen : Bool) : Bool := regeling.getD verenigbaarMetAnderen

/-- **Een regeling gaat voor**: zij kan een deelgenoot het gebruik ontzeggen dat hij anders had, en geven wat hij anders niet mocht. -/
theorem art3_169_regeling (v : Bool) : art3_169_magGebruiken none v = v ∧ art3_169_magGebruiken (some false) v = false ∧ art3_169_magGebruiken (some true) v = true := ⟨rfl, rfl, rfl⟩

/-- Een handeling voor of met een gemeenschappelijk goed (art. 3:170 en 3:171). -/
@[artikel "3:170" 1, artikel "3:170" 2, artikel "3:170" 3, artikel "3:171"]
inductive Gemeenschapshandeling where
  /-- Lid 1: gewoon onderhoud, behoud, of wat geen uitstel kan lijden. `zelfstandigNodig`: het is nodig dat een deelgenoot dit zonder de anderen doet ("zo nodig zelfstandig"). -/
  | onderhoudBehoudOfSpoed (zelfstandigNodig : Bool)
  /-- Lid 1: verjaring stuiten. -/
  | verjaringStuiten
  /-- Lid 2: beheer: de normale exploitatie, en betalingen aan de gemeenschap aannemen. -/
  | beheer
  /-- Art. 3:171: procederen ten behoeve van de gemeenschap. -/
  | procederen
  /-- Lid 3: al het andere, zoals verkopen, bezwaren of slopen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:170 en 3:171: mogen deze mensen samen de handeling verrichten? Beheren doen de deelgenoten samen, tenzij een regeling anders bepaalt; bij bewind alleen de bewindvoerder (art. 3:168 lid 5 met 4:166). Kent een regeling het beheer aan deelgenoten toe, dan kunnen "de anderen" niet meer procederen;
ieder van de beheerders nog wel, ook als zij het beheer samen moeten doen. Bepaalt de regeling zelf wie procedeert, dan geldt dat. Leeskeuze: is het niet nodig dat een deelgenoot het onderhoud alleen doet, dan geldt het als gewoon beheer; andere lezing: "zo nodig zelfstandig" is geen voorwaarde.
Bij bewind procedeert de bewindvoerder (art. 4:173) en kan ook hij de verjaring stuiten (art. 4:166 en 4:172); een deelgenoot houdt het stuiten (art. 3:170 lid 1). Leeskeuze: een deelgenoot procedeert dan niet meer zelf over deze goederen; andere lezing: art. 4:173 neemt hem die bevoegdheid niet met zoveel woorden af, zodat
hij het naast de bewindvoerder mag. Of de deelgenoten bij `.anders` ook de bewindvoerder nodig hebben, zegt art. 4:167; dat staat hier niet. -/
@[artikel "3:170" 1, artikel "3:170" 2, artikel "3:170" 3, artikel "3:171", artikel "3:168" 5]
def Deelgenootschap.magHandelen (g : Deelgenootschap) (r : Beheersregeling) (wie : List String) (h : Gemeenschapshandeling) : Bool :=
  let allen := g.deelgenoten.all (wie.contains ·.naam)
  let iemand := g.deelgenoten.any (wie.contains ·.naam)
  let beheer := if r.inhoud.beheer.isEmpty then allen && !r.onderBewind else groepCompleet r.inhoud.beheer wie
  let beheerders := g.deelgenoten.filter (r.inhoud.beheer.flatten.contains ·.naam)
  match h with
  | .onderhoudBehoudOfSpoed nodig => (nodig && iemand) || beheer
  | .verjaringStuiten => iemand || (r.onderBewind && beheer)
  | .beheer => beheer
  | .procederen => match r.inhoud.procederen with
    | some groepen => groepCompleet groepen wie
    | none => if r.onderBewind then beheer else if beheerders.isEmpty then iemand else beheerders.any (wie.contains ·.naam)
  | .anders => allen

/-- **Twee van de drie erfgenamen kunnen het huis niet verkopen of verhuren, maar één kan wel de lekkage laten repareren en een schuldenaar dagvaarden.** De meerderheid beslist nergens. Kan het schilderwerk wachten op de anderen, dan moet dat ook; en een buitenstaander kan niets. -/
theorem art3_170_meerderheid : let mag := voorbeeldBoedel.magHandelen .geen; let allen := ["A", "B", "C"]
    mag ["A", "B"] .anders = false ∧ mag ["A", "B"] .beheer = false ∧ mag allen .anders = true ∧ mag allen .beheer = true ∧ mag ["A"] (.onderhoudBehoudOfSpoed true) = true ∧ mag ["A"] (.onderhoudBehoudOfSpoed false) = false ∧ mag allen (.onderhoudBehoudOfSpoed false) = true ∧
    mag ["A"] .procederen = true ∧ mag ["A"] .verjaringStuiten = true ∧ [Gemeenschapshandeling.onderhoudBehoudOfSpoed true, .verjaringStuiten, .beheer, .procederen, .anders].any (mag ["X"]) = false := by decide

/-- **Wie het beheer uit handen geeft, geeft ook het procederen uit handen, maar het stuiten van verjaring niet.** De beheerder kan het huis niet verkopen. -/
theorem art3_171_beheerder : let mag := voorbeeldBoedel.magHandelen (.overeenkomst { beheer := [["B"]] })
    mag ["A"] .procederen = false ∧ mag ["B"] .procederen = true ∧ mag ["A"] .verjaringStuiten = true ∧ mag ["B"] .beheer = true ∧ mag ["A", "C"] .beheer = false ∧ mag ["A"] (.onderhoudBehoudOfSpoed true) = true ∧ mag ["B"] .anders = false := by decide

/-- **Beheren B en C samen, dan kan B niet alleen verhuren maar wel alleen procederen**: art. 3:171 sluit alleen "de anderen" uit. Een regeling kan het beheer ook aan ieder van hen geven, of aan een meerderheid. -/
theorem art3_171_tweeBeheerders : let mag (groepen : List (List String)) := voorbeeldBoedel.magHandelen (.overeenkomst { beheer := groepen })
    mag [["B", "C"]] ["B"] .beheer = false ∧ mag [["B", "C"]] ["B", "C"] .beheer = true ∧ mag [["B", "C"]] ["B"] .procederen = true ∧ mag [["B", "C"]] ["C"] .procederen = true ∧ mag [["B", "C"]] ["A"] .procederen = false ∧
    mag [["B"], ["C"]] ["B"] .beheer = true ∧ mag [["B"], ["C"]] ["A"] .beheer = false ∧ mag [["A", "B"], ["A", "C"], ["B", "C"]] ["A", "C"] .beheer = true ∧ mag [["A", "B"], ["A", "C"], ["B", "C"]] ["A"] .beheer = false ∧ mag [[]] ["A"] .beheer = false := by decide

/-- **Een regeling kan ook zeggen dat alleen samen wordt geprocedeerd, of dat de anderen het naast de beheerder mogen.** Is een buitenstaander beheerder, dan verliezen de deelgenoten het procederen niet; en onder bewind beheren zij niet zelf, ook niet samen. -/
theorem art3_171_andersBepaald : let mag (i : Regelingsinhoud) := voorbeeldBoedel.magHandelen (.kantonrechter i false)
    mag { procederen := some [["A", "B", "C"]] } ["A"] .procederen = false ∧ mag { procederen := some [["A", "B", "C"]] } ["A", "B", "C"] .procederen = true ∧ mag { beheer := [["B"]], procederen := some [["A"], ["B"]] } ["A"] .procederen = true ∧
    mag { beheer := [["X"]] } ["A"] .procederen = true ∧ mag { beheer := [["X"]] } ["X"] .beheer = true ∧ mag {} ["A", "B", "C"] .beheer = true ∧
    voorbeeldBoedel.magHandelen (.kantonrechter {} true) ["A", "B", "C"] .beheer = false ∧ (Beheersregeling.overeenkomst {}).onderBewind = false ∧ Beheersregeling.geen.onderBewind = false := by decide

/-- Art. 3:172: wat een deelgenoot krijgt van de vruchten en andere voordelen. `volgensRegeling`: wat een regeling hem geeft, als die anders bepaalt. -/
@[artikel "3:172"]
def Deelgenootschap.voordeel (g : Deelgenootschap) (volgensRegeling : Option Nat) (opbrengst : Nat) (d : Deelgenoot) : Nat := volgensRegeling.getD (g.deel opbrengst d)

/-- Art. 3:172: wat een deelgenoot bijdraagt aan een uitgave. Alleen uitgaven tellen "die voortvloeien uit handelingen welke bevoegdelijk ten behoeve van de gemeenschap zijn verricht": `wie` deed de handeling `h`, en `Deelgenootschap.magHandelen` beslist of dat mocht. Een regeling kan anders bepalen. -/
@[artikel "3:172"]
def Deelgenootschap.uitgave (g : Deelgenootschap) (r : Beheersregeling) (wie : List String) (h : Gemeenschapshandeling) (tenBehoeveVanGemeenschap : Bool) (volgensRegeling : Option Nat) (kosten : Nat) (d : Deelgenoot) : Nat :=
  volgensRegeling.getD (if tenBehoeveVanGemeenschap && g.magHandelen r wie h then g.deel kosten d else 0)

/-- **Sloopt A de schuur zonder B en C, dan betaalt B daar niets aan mee; repareert A het lekkende dak, dan wel een derde.** Ook aan wat A voor zichzelf deed, betaalt B niet mee. De huur delen zij naar hun aandelen, tenzij een regeling iets anders zegt. -/
theorem art3_172_schuur : let b : Deelgenoot := { naam := "B" }; let kosten (wie : List String) (h : Gemeenschapshandeling) (voorAllen : Bool) (anders : Option Nat) := voorbeeldBoedel.uitgave .geen wie h voorAllen anders 3000 b
    kosten ["A"] .anders true none = 0 ∧ kosten ["A", "B", "C"] .anders true none = 1000 ∧ kosten ["A"] (.onderhoudBehoudOfSpoed true) true none = 1000 ∧ kosten ["A"] (.onderhoudBehoudOfSpoed true) false none = 0 ∧ kosten ["A"] (.onderhoudBehoudOfSpoed true) true (some 500) = 500 ∧
    voorbeeldBoedel.voordeel none 3000 b = 1000 ∧ voorbeeldBoedel.voordeel (some 2000) 3000 b = 2000 := by decide

/-- **Onder bewind procedeert de bewindvoerder, ook als hij een buitenstaander is, en de deelgenoten niet**, ook niet samen (art. 4:173). De proceskosten van de bewindvoerder dragen zij dus samen (art. 3:172). De verjaring stuiten kan hij, en ieder van hen. Zonder bewind mag een buitenstaander die het beheer heeft geen van beide. -/
theorem art3_171_bewindvoerder : let mag (bewind : Bool) (i : Regelingsinhoud) := voorbeeldBoedel.magHandelen (.kantonrechter i bewind); let x : Regelingsinhoud := { beheer := [["X"]] }
    mag true x ["X"] .procederen = true ∧ mag true x ["A"] .procederen = false ∧ mag true x ["A", "B", "C"] .procederen = false ∧ mag true { x with procederen := some [["A"]] } ["A"] .procederen = true ∧ mag true { x with procederen := some [["A"]] } ["X"] .procederen = false ∧
    mag true x ["X"] .verjaringStuiten = true ∧ mag true x ["A"] .verjaringStuiten = true ∧ mag true x ["Y"] .verjaringStuiten = false ∧ mag false x ["X"] .verjaringStuiten = false ∧ mag false x ["X"] .procederen = false ∧
    voorbeeldBoedel.uitgave (.kantonrechter x true) ["X"] .procederen true none 3000 { naam := "B" } = 1000 ∧ voorbeeldBoedel.uitgave (.kantonrechter x true) ["A"] .procederen true none 3000 { naam := "B" } = 0 := by decide

/-- Art. 3:173: kan een deelgenoot rekening en verantwoording vorderen van de deelgenoot die voor de anderen beheerde? Elk jaar, en in elk geval bij het einde van het beheer. `verantwoordTot`: tot welke dag al rekening is afgelegd, of anders de dag waarop het beheer begon. -/
@[artikel "3:173"]
def Deelgenootschap.kanRekeningVorderen (g : Deelgenootschap) (eiser beheerder : String) (verantwoordTot : Dag) (beheerTot : Option Dag) (op : Dag) : Bool :=
  g.isDeelgenoot eiser && g.isDeelgenoot beheerder && eiser != beheerder &&
    if beheerTot.any (· ≤ op) then beheerTot.any (verantwoordTot < ·) else decide (jarenLater verantwoordTot 1 ≤ op)

/-- **De beheerder legt elk jaar rekening af, en bij het einde meteen over de rest.** Is dat gebeurd, dan is hij klaar. Een buitenstaander kan niets vragen, en de beheerder niet aan zichzelf. -/
theorem art3_173_rekening : let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩; let kan := voorbeeldBoedel.kanRekeningVorderen; let begin_ := dag 2025 2 1; let eind := dag 2025 6 1
    kan "A" "B" begin_ none (dag 2026 2 1) = true ∧ kan "A" "B" begin_ none (dag 2026 1 31) = false ∧ kan "A" "B" begin_ (some eind) eind = true ∧ kan "A" "B" begin_ (some eind) (eind - 1) = false ∧ kan "A" "B" eind (some eind) (dag 2030 1 1) = false ∧
    kan "X" "B" begin_ none (dag 2027 1 1) = false ∧ kan "A" "X" begin_ none (dag 2027 1 1) = false ∧ kan "B" "B" begin_ none (dag 2027 1 1) = false := by decide +kernel

/-! ## Te gelde maken en beschikken (art. 3:174–3:177) -/

/-- Wat een deelgenoot aan de rechter vraagt (art. 3:174). -/
@[artikel "3:174" 1, artikel "3:174" 2]
inductive Machtigingsverzoek where
  /-- Lid 1: een goed te gelde maken, voor een schuld van de gemeenschap of om een andere gewichtige reden. -/
  | teGeldeMaken (schuldVanGemeenschap andereGewichtigeReden : Bool)
  /-- Lid 1, tweede zin: een deelgenoot voor wie "een te verkopen goed" een bijzondere waarde heeft, neemt het over tegen de geschatte waarde. Er moet dus een reden zijn om het te gelde te maken. -/
  | overneming (schuldVanGemeenschap andereGewichtigeReden bijzondereWaarde bereidTegenGeschatteWaarde : Bool)
  /-- Lid 2: pand of hypotheek, voor een schuld van de gemeenschap die al bestaat, of die moet worden aangegaan om een goed te behouden. -/
  | bezwaren (schuldVanGemeenschap bestaatAl gebodenVoorBehoud : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:174: kan deze rechter het toestaan? Hij moet voor een vordering tot verdeling bevoegd zijn, of zo'n vordering moet al bij hem aanhangig zijn. En een deelgenoot moet erom vragen. -/
@[artikel "3:174" 1, artikel "3:174" 2]
def Machtigingsverzoek.mogelijk (m : Machtigingsverzoek) (verzoekVanDeelgenoot bevoegdVoorVerdeling verdelingBijHemAanhangig : Bool) : Bool := verzoekVanDeelgenoot && (bevoegdVoorVerdeling || verdelingBijHemAanhangig) && match m with
  | .teGeldeMaken schuld reden => schuld || reden
  | .overneming schuld reden bijzonder bereid => (schuld || reden) && bijzonder && bereid
  | .bezwaren schuld bestaat behoud => schuld && (bestaat || behoud)

/-- **Verkopen mag om elke gewichtige reden, een hypotheek vestigen alleen voor een schuld van de gemeenschap.** Die schuld moet er al zijn, of nodig zijn om iets te behouden. -/
theorem art3_174_bezwaren (b c : Bool) : (Machtigingsverzoek.teGeldeMaken false true).mogelijk true true false = true ∧ (Machtigingsverzoek.teGeldeMaken true false).mogelijk true true false = true ∧ (Machtigingsverzoek.teGeldeMaken false false).mogelijk true true false = false ∧
    (Machtigingsverzoek.bezwaren false b c).mogelijk true true false = false ∧ (Machtigingsverzoek.bezwaren true b c).mogelijk true true false = (b || c) := by cases b <;> cases c <;> decide

/-- **Wie het schilderij van oma zo graag wil hebben, kan het alleen overnemen als het toch wordt verkocht**, en tegen de geschatte waarde. Zonder verzoek van een deelgenoot, of bij de verkeerde rechter, gebeurt er niets. -/
theorem art3_174_schilderij (s r : Bool) : (Machtigingsverzoek.overneming s r true true).mogelijk true true false = (s || r) ∧ (Machtigingsverzoek.overneming s r false true).mogelijk true true false = false ∧ (Machtigingsverzoek.overneming s r true false).mogelijk true true false = false ∧
    ∀ m : Machtigingsverzoek, m.mogelijk false true true = false ∧ m.mogelijk true false false = false ∧ m.mogelijk true false true = m.mogelijk true true false := by
  refine ⟨by cases s <;> cases r <;> rfl, by cases s <;> cases r <;> rfl, by cases s <;> cases r <;> rfl, fun m => ⟨by simp [Machtigingsverzoek.mogelijk], by simp [Machtigingsverzoek.mogelijk], by simp [Machtigingsverzoek.mogelijk]⟩⟩

/-- Welke soort gemeenschap het is (art. 3:189). -/
@[artikel "3:189" 1, artikel "3:189" 2]
inductive Gemeenschapssoort where
  /-- Een gewone gemeenschap, zoals een samen gekocht huis. -/
  | gewoon
  /-- De huwelijksgemeenschap (Boek 1, titel 7) of die van een geregistreerd partnerschap. -/
  | huwelijkOfPartnerschap (ontbonden : Bool)
  /-- Maatschap of vennootschap. -/
  | maatschapOfVennootschap (ontbonden : Bool)
  | rederij (ontbonden : Bool)
  /-- Een in appartementsrechten gesplitst gebouw. -/
  | appartementen (splitsingOpgeheven : Bool)
  | nalatenschap
  deriving DecidableEq, Repr

/-- Art. 3:189 lid 1: geldt titel 7? -/
@[artikel "3:189" 1]
def Gemeenschapssoort.titel7 : Gemeenschapssoort → Bool
  | .gewoon | .nalatenschap => true
  | .huwelijkOfPartnerschap b | .maatschapOfVennootschap b | .rederij b | .appartementen b => b

/-- Art. 3:189 lid 2: geldt ook afdeling 2, voor de bijzondere gemeenschappen? -/
@[artikel "3:189" 2]
def Gemeenschapssoort.bijzonder (s : Gemeenschapssoort) : Bool := s.titel7 && s != .gewoon

/-- **Zolang het huwelijk duurt kan een echtgenoot geen verdeling vorderen; na de ontbinding wel.** Zo gaat het ook bij een maatschap, een rederij en een gesplitst gebouw. Een samen gekocht huis valt onder titel 7, maar niet onder afdeling 2. -/
theorem art3_189_huwelijk (b : Bool) : [Gemeenschapssoort.huwelijkOfPartnerschap b, .maatschapOfVennootschap b, .rederij b, .appartementen b].all (fun s => s.titel7 == b && s.bijzonder == b) = true ∧
    Gemeenschapssoort.nalatenschap.bijzonder = true ∧ Gemeenschapssoort.gewoon.titel7 = true ∧ Gemeenschapssoort.gewoon.bijzonder = false := by cases b <;> decide

/-- Waarover een deelgenoot beschikt. -/
@[artikel "3:175" 1, artikel "3:190" 1, artikel "3:190" 2, artikel "3:191" 1]
inductive Aandeelbeschikking where
  /-- Zijn aandeel in één goed: overdragen (`none`), of er een beperkt recht op vestigen. -/
  | aandeelInGoed (vestigt : Option Recht)
  /-- Zijn aandeel in de hele gemeenschap. -/
  | aandeelInGeheel
  deriving DecidableEq, Repr

/-- Art. 3:175 lid 1, 3:190 en 3:191 lid 1: kan hij dat volgens titel 7? `none`: titel 7 geldt niet (art. 3:189 lid 1), dus dan beslissen andere regels. Bij een gewone gemeenschap beslist de rechtsverhouding; bij een bijzondere kan het niet per goed, behalve voor pand en hypotheek. Een vruchtgebruik op een aandeel in één goed valt
dus onder het verbod. -/
@[artikel "3:175" 1, artikel "3:190" 1, artikel "3:190" 2, artikel "3:191" 1]
def art3_175_kanBeschikken (s : Gemeenschapssoort) (b : Aandeelbeschikking) (toestemmingAllen rechtsverhoudingVerzet : Bool) : Option Bool := if !s.titel7 then none else some (toestemmingAllen || match b with
  | .aandeelInGoed vestigt => if s.bijzonder then vestigt == some .pand || vestigt == some .hypotheek else !rechtsverhoudingVerzet
  | .aandeelInGeheel => !rechtsverhoudingVerzet)

/-- **Een erfgenaam kan zijn deel van het huis niet apart verkopen, zijn deel van de hele erfenis wel; wie samen een huis kocht, kan zijn helft gewoon verkopen.** Een hypotheek op zijn deel van het huis kan de erfgenaam wel geven, een vruchtgebruik niet. Met toestemming van alle anderen kan alles. -/
theorem art3_190_erfgenaam (v : Bool) (b : Aandeelbeschikking) : let erf := art3_175_kanBeschikken .nalatenschap; let huis := art3_175_kanBeschikken .gewoon
    erf (.aandeelInGoed none) false v = some false ∧ erf (.aandeelInGoed (some .vruchtgebruik)) false v = some false ∧ erf (.aandeelInGoed (some .pand)) false v = some true ∧ erf (.aandeelInGoed (some .hypotheek)) false v = some true ∧ erf .aandeelInGeheel false v = some !v ∧
    huis (.aandeelInGoed none) false v = some !v ∧ huis (.aandeelInGoed (some .hypotheek)) false v = some !v ∧ huis .aandeelInGeheel false v = some !v ∧ erf b true v = some true ∧ huis b true v = some true ∧ art3_175_kanBeschikken (.maatschapOfVennootschap false) b true v = none := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:190 lid 2: laat titel 7 toe dat de pand- of hypotheekhouder op een aandeel in één goed verkoopt? Bij een bijzondere gemeenschap niet zolang het goed gemeenschappelijk is, tenzij de anderen toestemmen. Bij een gewone gemeenschap geldt deze regel niet (art. 3:189 lid 2). `none`: titel 7 geldt niet (art. 3:189 lid 1), dus dan beslissen andere regels. -/
@[artikel "3:190" 2]
def art3_190_lid2_magVerkopen (s : Gemeenschapssoort) (nogInGemeenschap anderenStemmenToe : Bool) : Option Bool := if !s.titel7 then none else some (!s.bijzonder || !nogInGemeenschap || anderenStemmenToe)

/-- **De bank met een hypotheek op het deel van een erfgenaam moet wachten tot de verdeling, die met een hypotheek op een half gekocht huis niet.** Over een huwelijksgemeenschap die nog niet is ontbonden, zegt deze titel niets. -/
theorem art3_190_bank (b : Bool) : art3_190_lid2_magVerkopen .nalatenschap true b = some b ∧ art3_190_lid2_magVerkopen .nalatenschap false b = some true ∧ art3_190_lid2_magVerkopen .gewoon true b = some true ∧
    art3_190_lid2_magVerkopen (.huwelijkOfPartnerschap false) true b = none ∧ art3_190_lid2_magVerkopen (.huwelijkOfPartnerschap true) true b = some b := by cases b <;> decide

/-- Art. 3:175 lid 3, 3:190 lid 1 en 3:191 lid 1: kunnen schuldeisers van een deelgenoot zijn aandeel uitwinnen? Bij een gewone gemeenschap altijd, zelfs als hij er zelf niet over mocht beschikken. `none`: titel 7 geldt niet. -/
@[artikel "3:175" 3, artikel "3:190" 1, artikel "3:191" 1]
def art3_175_uitwinbaar (s : Gemeenschapssoort) (geheel toestemmingAllen rechtsverhoudingVerzet : Bool) : Option Bool := if !s.titel7 then none else some (!s.bijzonder || toestemmingAllen || (geheel && !rechtsverhoudingVerzet))

/-- **Een onderling verkoopverbod houdt bij een gewone gemeenschap de deelgenoot tegen, maar zijn schuldeisers niet.** En wie bij de executie koopt, is er zelf ook niet aan gebonden (art. 3:175 lid 3, tweede zin). Bij een erfenis kan de schuldeiser alleen het aandeel in het geheel nemen, en ook dat niet
als de rechtsverhouding zich verzet. -/
theorem art3_175_schuldeiser : art3_175_kanBeschikken .gewoon (.aandeelInGoed none) false true = some false ∧ art3_175_uitwinbaar .gewoon false false true = some true ∧ Deelgenotenbeding.beschikkingsverbod.bindtVerkrijger true = false ∧
    art3_175_uitwinbaar .nalatenschap false false false = some false ∧ art3_175_uitwinbaar .nalatenschap true false false = some true ∧ art3_175_uitwinbaar .nalatenschap true false true = some false ∧ art3_175_uitwinbaar .nalatenschap false true true = some true ∧
    art3_175_uitwinbaar (.huwelijkOfPartnerschap false) true true false = none := by decide

/-- Art. 3:176 lid 1 en 3: heeft de verkrijger van een aandeel, of van een beperkt recht erop, zijn verkrijging goed gemeld? Onverwijld, en aan alle overige deelgenoten of aan wie met het beheer is belast. `van`: de deelgenoot om wiens aandeel het gaat. Bij uitwinning van alle aandelen samen hoeft het niet (lid 3). -/
@[artikel "3:176" 1, artikel "3:176" 3]
def Deelgenootschap.verkrijgingGemeld (g : Deelgenootschap) (r : Beheersregeling) (van verkrijger : String) (gemeldAan : List String) (onverwijld alleAandelenUitgewonnen : Bool) : Bool :=
  let overigen := (g.deelgenoten.map (·.naam)).filter fun n => n != van && n != verkrijger
  alleAandelenUitgewonnen || (onverwijld && (overigen.all gemeldAan.contains || groepCompleet r.inhoud.beheer gemeldAan))

/-- **Wie het aandeel van A koopt, moet dat aan B én C vertellen, of aan de beheerder.** Eén van hen is niet genoeg, tenzij die zelf de koper of de beheerder is, en later melden ook niet. -/
theorem art3_176_melding (r : Beheersregeling) : let beheerder := Beheersregeling.overeenkomst { beheer := [["beheerder"]] }; let gemeld := voorbeeldBoedel.verkrijgingGemeld
    gemeld .geen "A" "X" ["B", "C"] true false = true ∧ gemeld .geen "A" "X" ["B"] true false = false ∧ gemeld .geen "A" "C" ["B"] true false = true ∧ gemeld beheerder "A" "X" ["beheerder"] true false = true ∧ gemeld beheerder "A" "X" ["B"] true false = false ∧
    gemeld .geen "A" "X" ["B", "C"] false false = false ∧ gemeld r "A" "X" [] false true = true := ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Hoe de verkrijger van een aandeel kan ontkomen aan de schuld van zijn voorganger (art. 3:176 lid 2, derde zin, en lid 3): door zijn aandeel op zijn kosten aan de overige deelgenoten over te dragen, of omdat alle aandelen samen zijn uitgewonnen. -/
@[artikel "3:176" 2, artikel "3:176" 3]
structure Aandeelverkrijging where
  aandeelAanOverigenOvergedragen : Bool := false
  opKostenVanVerkrijger : Bool := true
  alleAandelenUitgewonnen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:176 lid 2 en 3: tot welk bedrag kan de gemeenschap ieder van hen aanspreken voor wat de vervreemder haar schuldig was? Zij zijn hoofdelijk aansprakelijk, dus ieder voor het geheel. Dit geldt bij een overgedragen aandeel, niet bij een beperkt recht erop. -/
@[artikel "3:176" 2, artikel "3:176" 3]
def Aandeelverkrijging.aansprakelijkVoor (a : Aandeelverkrijging) (schuldVervreemder : Nat) : Overdrachtspartij → Nat
  | .vervreemder => schuldVervreemder
  | .verkrijger => if a.alleAandelenUitgewonnen || (a.aandeelAanOverigenOvergedragen && a.opKostenVanVerkrijger) then 0 else schuldVervreemder
  | .buitenstaander => 0

/-- Art. 3:176 lid 2, slot: moeten de overige deelgenoten meewerken als de verkrijger zijn aandeel aan hen wil overdragen? Ja, als hij de kosten draagt. -/
@[artikel "3:176" 2, artikel "3:176" 3]
def Aandeelverkrijging.anderenMoetenMeewerken (a : Aandeelverkrijging) : Bool := a.opKostenVanVerkrijger && !a.alleAandelenUitgewonnen

/-- **Wie een aandeel in een boedel koopt, koopt ook de schulden van de verkoper aan die boedel, en de verkoper blijft er zelf ook aan vast.** De koper kan ervan af door het aandeel op eigen kosten aan de anderen te geven; die moeten dat aannemen. De verkoper helpt dat niet. -/
theorem art3_176_schuldMee (s : Nat) : let terug : Aandeelverkrijging := { aandeelAanOverigenOvergedragen := true }; let alles : Aandeelverkrijging := { alleAandelenUitgewonnen := true }
    ({} : Aandeelverkrijging).aansprakelijkVoor s .verkrijger = s ∧ terug.aansprakelijkVoor s .verkrijger = 0 ∧ { terug with opKostenVanVerkrijger := false }.aansprakelijkVoor s .verkrijger = s ∧ alles.aansprakelijkVoor s .verkrijger = 0 ∧
    [{}, terug, alles].map (·.aansprakelijkVoor s .vervreemder) = [s, s, s] ∧ terug.aansprakelijkVoor s .buitenstaander = 0 ∧ terug.anderenMoetenMeewerken = true ∧ { terug with opKostenVanVerkrijger := false }.anderenMoetenMeewerken = false ∧ alles.anderenMoetenMeewerken = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wat er met een beperkt recht op één aandeel gebeurt als het goed wordt verdeeld of overgedragen (art. 3:177 lid 1). -/
@[artikel "3:177" 1]
structure Bezwaringsgevolg where
  /-- Het deel van het goed waar het recht voortaan op rust. -/
  bezwaard : Nat
  /-- Het deel dat van het recht is bevrijd. -/
  vrij : Nat
  /-- "Onverminderd": wat de beperkt gerechtigde en de deelgenoot wegens overwaarde van elkaar te vorderen hebben. -/
  vordering : Nat
  deriving DecidableEq, Repr

/-- Art. 3:177 lid 1: het recht rust voortaan op het goed "voor zover dit door die deelgenoot wordt verkregen"; voor het overige is het goed bevrijd. `verkregen`: wie welk deel van het goed krijgt, bijvoorbeeld in procenten. `vorderingWegensOverwaarde`: wat volgens hun onderlinge verhouding wegens ontvangen overwaarde te vorderen is; dat blijft. -/
@[artikel "3:177" 1]
def art3_177_gevolg (verkregen : List (String × Nat)) (bezwaarder : String) (vorderingWegensOverwaarde : Nat) : Bezwaringsgevolg where
  bezwaard := ((verkregen.filter (·.1 == bezwaarder)).map (·.2)).sum
  vrij := ((verkregen.filter (·.1 != bezwaarder)).map (·.2)).sum
  vordering := vorderingWegensOverwaarde

/-- **Een hypotheek op een half huis wordt een hypotheek op het hele huis als de schuldenaar het krijgt toegedeeld, en verdwijnt als de ander het krijgt of het aan een derde wordt verkocht.** Wat er wegens overwaarde te vorderen is, blijft. Daarom moet de hypotheekhouder meewerken (lid 2). -/
theorem art3_177_halfHuis (v : Nat) : art3_177_gevolg [("A", 100)] "A" v = ⟨100, 0, v⟩ ∧ art3_177_gevolg [("B", 100)] "A" v = ⟨0, 100, v⟩ ∧ art3_177_gevolg [("koper", 100)] "A" v = ⟨0, 100, v⟩ ∧ art3_177_gevolg [("A", 30), ("B", 70)] "A" v = ⟨30, 70, v⟩ := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 3:177 lid 2: moet de beperkt gerechtigde meewerken? Altijd bij een verdeling; bij een overdracht alleen als de deelgenoten zich daartoe pas na de bezwaring verplichtten. -/
@[artikel "3:177" 2]
def art3_177_medewerkingNodig (verdeling verplichtNaBezwaring : Bool) : Bool := verdeling || verplichtNaBezwaring

/-- Art. 3:177 lid 3: pand of hypotheek voor wat de een de ander door de verdeling schuldig is, gaat voor op een ouder beperkt recht op zijn aandeel, als het samen met de levering wordt gevestigd. -/
@[artikel "3:177" 3]
def art3_177_lid3_gaatVoor (bedongenBijToedeling voorSchuldUitVerdeling gelijktijdigMetLevering : Bool) : Bool := bedongenBijToedeling && voorSchuldUitVerdeling && gelijktijdigMetLevering

/-- **Was het huis al verkocht voordat A zijn helft verhypothekeerde, dan hoeft de bank niet mee te werken.** En de hypotheek voor wat A aan B moet betalen, gaat voor op die van de bank, maar niet als zij een dag na de levering komt. -/
theorem art3_177_volgorde : art3_177_medewerkingNodig false false = false ∧ art3_177_medewerkingNodig false true = true ∧ art3_177_medewerkingNodig true false = true ∧
    art3_177_lid3_gaatVoor true true true = true ∧ art3_177_lid3_gaatVoor true true false = false ∧ art3_177_lid3_gaatVoor true false true = false ∧ art3_177_lid3_gaatVoor false true true = false := by decide

/-- **Bij een verdeling moet de beperkt gerechtigde altijd meewerken**, wanneer de deelgenoten zich er ook toe verplichtten. -/
theorem art3_177_lid2_verdeling (b : Bool) : art3_177_medewerkingNodig true b = true := rfl

/-! ## Verdeling vorderen (art. 3:178–3:181) -/

/-- Van wie iemand zijn aandeel of beperkt recht kreeg. -/
@[artikel "3:178" 5]
structure Rechtsvoorganger where
  naam : String
  verkregenOp : Dag
  doorUitwinning : Bool := false
  deriving DecidableEq, Repr

/-- Wie verdeling vordert (art. 3:178 lid 1 en 3:180). -/
@[artikel "3:178" 1, artikel "3:180" 1]
inductive Verdelingseiser where
  /-- `voorgangers`: van wie hij zijn aandeel heeft, als hij het van een deelgenoot kreeg. -/
  | deelgenoot (naam : String) (voorgangers : List Rechtsvoorganger := [])
  /-- `voorgangers`: de deelgenoot die het recht vestigde, en wie er daarna tussen zat. -/
  | beperktGerechtigdeOpAandeel (naam : String) (voorgangers : List Rechtsvoorganger)
  /-- Art. 3:180: een schuldeiser van een deelgenoot. -/
  | schuldeiserVanDeelgenoot (opeisbaar : Bool)
  deriving DecidableEq, Repr

/-- Wat een vordering tot verdeling tijdelijk tegenhoudt (art. 3:178 lid 3–5): een beslissing van de rechter of een overeenkomst. -/
@[artikel "3:178" 3, artikel "3:178" 4, artikel "3:178" 5]
structure Verdelingsuitsluiting where
  /-- Lid 5: wie de overeenkomst sloten; `none`: de rechter besliste (lid 3 en 4). -/
  partijen : Option (List String)
  van : Dag
  tot : Dag
  /-- De dag waarop de overeenkomst is gesloten, als dat niet de eerste dag was. -/
  gesloten : Dag := van
  deriving DecidableEq, Repr

/-- Art. 3:178 lid 3 en 5: per keer hoogstens drie jaar door de rechter of vijf jaar bij overeenkomst; herhalen mag. De laatste dag is dezelfde datum, drie of vijf jaar later. Leeskeuze: van een te lange uitsluiting blijft het toegestane deel over; andere lezing: zij is geheel nietig (art. 3:41 en 3:42 beslissen dat). -/
@[artikel "3:178" 3, artikel "3:178" 5]
def Verdelingsuitsluiting.geldt (u : Verdelingsuitsluiting) (op : Dag) : Bool :=
  decide (u.van ≤ op) && decide (op ≤ u.tot) && decide (op ≤ jarenLater u.van (if u.partijen.isNone then 3 else 5))

/-- Art. 3:178 lid 5: is deze persoon aan de uitsluiting gebonden? Een beslissing van de rechter geldt voor iedereen. Met een overeenkomst sluiten mensen alleen "hun bevoegdheid" uit: zij bindt wie haar sloot, en wie daarna van een van hen een aandeel of beperkt recht kreeg (art. 3:168 lid 4). -/
@[artikel "3:178" 5, artikel "3:168" 4]
def Verdelingsuitsluiting.bindt (u : Verdelingsuitsluiting) (naam : String) (voorgangers : List Rechtsvoorganger) : Bool := match u.partijen with
  | none => true
  | some partijen => partijen.contains naam || voorgangers.any fun v => partijen.contains v.naam && decide (u.gesloten ≤ v.verkregenOp) && Deelgenotenbeding.nietVerdelen.bindtVerkrijger v.doorUitwinning

/-- Art. 3:178 lid 1 en 3:180 lid 1: kan verdeling nu worden gevorderd? Een afspraak onder de deelgenoten bindt een schuldeiser niet: art. 3:180 verklaart alleen lid 3 (de rechter) van toepassing. Leeskeuze; de andere lezing laat de afspraak ook tegenover hem gelden. Leeskeuze: de aard van de gemeenschap kan zich ook tegen de vordering
van een schuldeiser verzetten, omdat hij niet meer kan dan de deelgenoot zelf, zoals bij een mandelige muur (art. 5:63 lid 2); andere lezing: art. 3:180 noemt die uitzondering niet. -/
@[artikel "3:178" 1, artikel "3:178" 5, artikel "3:180" 1]
def Verdelingseiser.kanVorderen (e : Verdelingseiser) (aardVerzet : Bool) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool := match e with
  | .deelgenoot naam voorgangers | .beperktGerechtigdeOpAandeel naam voorgangers => !aardVerzet && uitsluitingen.all fun u => !(u.geldt op && u.bindt naam voorgangers)
  | .schuldeiserVanDeelgenoot opeisbaar => opeisbaar && !aardVerzet && uitsluitingen.all fun u => !(u.partijen.isNone && u.geldt op)

/-- **Niemand hoeft in een gemeenschap te blijven.** Zonder uitsluiting kan elke deelgenoot, en elke pandhouder op een aandeel, op elk moment verdeling vorderen, tenzij de aard van de gemeenschap zich verzet. Een schuldeiser kan het alleen als zijn vordering opeisbaar is. -/
theorem art3_178_teAllenTijde (n : String) (vs : List Rechtsvoorganger) (o : Bool) (op : Dag) : (Verdelingseiser.deelgenoot n vs).kanVorderen false [] op = true ∧ (Verdelingseiser.beperktGerechtigdeOpAandeel n vs).kanVorderen false [] op = true ∧ (Verdelingseiser.schuldeiserVanDeelgenoot o).kanVorderen false [] op = o ∧
    (Verdelingseiser.deelgenoot n vs).kanVorderen true [] op = false ∧ (Verdelingseiser.beperktGerechtigdeOpAandeel n vs).kanVorderen true [] op = false ∧ (Verdelingseiser.schuldeiserVanDeelgenoot o).kanVorderen true [] op = false := by cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **"Wij verdelen het huis nooit" werkt hoogstens vijf jaar.** -/
theorem art3_178_nooit (n : String) (ps : List String) (v t op : Dag) (h : jarenLater v 5 < op) : (Verdelingseiser.deelgenoot n).kanVorderen false [{ partijen := some ps, van := v, tot := t }] op = true := by
  simp [Verdelingseiser.kanVorderen, Verdelingsuitsluiting.geldt, Nat.not_le.2 h]

/-- **De rechter kan drie jaar uitstel geven, een afspraak vijf**, ook als er een langere tijd in staat; een kortere tijd geldt gewoon. -/
theorem art3_178_termijn : let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩; let rechter : Verdelingsuitsluiting := { partijen := none, van := dag 2020 2 1, tot := dag 2040 1 1 }; let afspraak := { rechter with partijen := some ["A", "B"] }
    rechter.geldt (dag 2023 2 1) = true ∧ rechter.geldt (dag 2023 2 2) = false ∧ afspraak.geldt (dag 2025 2 1) = true ∧ afspraak.geldt (dag 2025 2 2) = false ∧ afspraak.geldt (dag 2020 2 1) = true ∧ afspraak.geldt (dag 2020 1 31) = false ∧
    { afspraak with tot := dag 2021 1 1 }.geldt (dag 2021 1 1) = true ∧ { afspraak with tot := dag 2021 1 1 }.geldt (dag 2021 1 2) = false := by decide +kernel

/-- **Spreken A en B af niet te verdelen, dan kan C dat nog gewoon vorderen**: hij deed niet mee. Wie later het aandeel van A koopt, ook bij een executie, zit er wel aan vast, en een pandhouder die zijn recht daarna van A kreeg ook; een pandhouder van daarvoor niet. Een beslissing van de rechter houdt iedereen tegen, ook een schuldeiser. -/
theorem art3_178_nietPartij : let u : Verdelingsuitsluiting := { partijen := some ["A", "B"], van := 100, tot := 1000 }; let kan (e : Verdelingseiser) (u : Verdelingsuitsluiting) := e.kanVorderen false [u] 500; let pand (van : String) (d : Dag) := Verdelingseiser.beperktGerechtigdeOpAandeel "bank" [{ naam := van, verkregenOp := d }]
    kan (.deelgenoot "A") u = false ∧ kan (.deelgenoot "B") u = false ∧ kan (.deelgenoot "C") u = true ∧ kan (.deelgenoot "X" [{ naam := "A", verkregenOp := 200 }]) u = false ∧ kan (.deelgenoot "X" [{ naam := "A", verkregenOp := 200, doorUitwinning := true }]) u = false ∧
    kan (.deelgenoot "X" [{ naam := "C", verkregenOp := 200 }]) u = true ∧ kan (pand "A" 100) u = false ∧ kan (pand "A" 99) u = true ∧ kan (pand "C" 200) u = true ∧ kan (pand "A" 99) { u with gesloten := 50 } = false ∧ kan (.schuldeiserVanDeelgenoot true) u = true ∧
    [Verdelingseiser.deelgenoot "C", pand "A" 99, .schuldeiserVanDeelgenoot true].map (kan · { u with partijen := none }) = [false, false, false] ∧ (Verdelingseiser.schuldeiserVanDeelgenoot true).kanVorderen false [{ u with partijen := none }] 1001 = true := by decide +kernel

/-- Een verzoek aan de rechter om een beslissing over de verdeling (art. 3:178 lid 2–4). -/
@[artikel "3:178" 2, artikel "3:178" 3, artikel "3:178" 4]
structure Verdelingsverzoek where
  /-- Een deelgenoot verlangt of verzoekt het. De rechter doet het niet uit zichzelf. -/
  vanDeelgenoot : Bool
  /-- De rechter aan wie het wordt gevraagd. -/
  rechter : String
  /-- De rechter bij wie al een vordering tot verdeling aanhangig is. -/
  aanhangigBij : Option String := none
  /-- De rechter die voor een vordering tot verdeling bevoegd zou zijn. -/
  bevoegdVoorVerdeling : String
  deriving DecidableEq, Repr

/-- Art. 3:178 lid 2–4: kan deze rechter beslissen? Is er al een vordering aanhangig, dan alleen die rechter; anders de rechter die bevoegd zou zijn. -/
@[artikel "3:178" 2, artikel "3:178" 3, artikel "3:178" 4]
def Verdelingsverzoek.kan (v : Verdelingsverzoek) : Bool := v.vanDeelgenoot && v.rechter == v.aanhangigBij.getD v.bevoegdVoorVerdeling

/-- Art. 3:178 lid 3 en 4: de rechter kan verdeling uitsluiten als de getroffen belangen van een of meer deelgenoten aanmerkelijk groter zijn dan de gediende. Bij een schuldeiser geldt dit ook (art. 3:180 lid 1, tweede zin). -/
@[artikel "3:178" 3, artikel "3:178" 4, artikel "3:180" 1]
def Verdelingsverzoek.kanUitsluiten (v : Verdelingsverzoek) (getroffenAanmerkelijkGroter : Bool) : Bool := v.kan && getroffenAanmerkelijkGroter

/-- Art. 3:178 lid 2 en 4: de rechter kan bepalen dat eerst opeisbare schulden worden betaald die voor rekening van de gemeenschap komen. -/
@[artikel "3:178" 2, artikel "3:178" 4]
def Verdelingsverzoek.kanEerstLatenBetalen (v : Verdelingsverzoek) (schuldOpeisbaar voorRekeningVanGemeenschap : Bool) : Bool := v.kan && schuldOpeisbaar && voorRekeningVanGemeenschap

/-- **Uitstel, of eerst de schulden betalen, kan een deelgenoot ook vragen als er nog geen zaak loopt; de rechter doet het nooit uit zichzelf.** Loopt er wel een zaak, dan moet hij bij die rechter zijn. -/
theorem art3_178_lid4_rechter : let v : Verdelingsverzoek := { vanDeelgenoot := true, rechter := "Den Haag", bevoegdVoorVerdeling := "Den Haag" }
    v.kanUitsluiten true = true ∧ v.kanUitsluiten false = false ∧ v.kanEerstLatenBetalen true true = true ∧ v.kanEerstLatenBetalen true false = false ∧ v.kanEerstLatenBetalen false true = false ∧ { v with vanDeelgenoot := false }.kan = false ∧ { v with rechter := "Utrecht" }.kan = false ∧
    { v with aanhangigBij := some "Utrecht" }.kan = false ∧ { v with aanhangigBij := some "Utrecht", rechter := "Utrecht" }.kan = true ∧ { v with vanDeelgenoot := false }.kanUitsluiten true = false ∧ { v with vanDeelgenoot := false }.kanEerstLatenBetalen true true = false := by decide

/-- Art. 3:179 lid 1: wordt dit goed, of deze schuld voor rekening van de gemeenschap, in de gevorderde verdeling meegenomen? Ieder kan verlangen dat alles meegaat, tenzij er gewichtige redenen zijn voor een gedeeltelijke verdeling. Uitgezonderd is wat volgens art. 3:178 onverdeeld moet blijven: waarvan deze eiser geen verdeling kan vorderen. -/
@[artikel "3:179" 1]
def art3_179_meeverdeeld (verlangd gewichtigeRedenenVoorDeel : Bool) (e : Verdelingseiser) (aardVerzet : Bool) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool := verlangd && !gewichtigeRedenenVoorDeel && e.kanVorderen aardVerzet uitsluitingen op

/-- Art. 3:179 lid 2: is een goed overgeslagen, dan heeft dat "alleen ten gevolge dat daarvan een nadere verdeling kan worden gevorderd". De eerste verdeling houdt de geldigheid die zij had (`art3_195_geldigheid`); de functie geeft die alleen door. De uitkomst noemt ook wat nog te verdelen is. Per verdeeld goed gaat er één af: van twee gelijke rekeningen blijft de vergeten rekening over. -/
@[artikel "3:179" 2]
def Deelgenootschap.naEersteVerdeling (g : Deelgenootschap) (verdeeld : List Goed) (geldigheid : Geldigheid) : Geldigheid × List Goed := (geldigheid, verdeeld.foldl List.erase g.goederen)

/-- **Vergeten de erfgenamen de fiets, dan blijft de verdeling van het huis geldig en verdelen zij de fiets later.** Vraagt iemand vooraf om alles mee te nemen, dan gebeurt dat, behalve met een goed dat onverdeeld moet blijven of als er gewichtige redenen zijn voor een deel. -/
theorem art3_179_fiets : let g : Deelgenootschap := { voorbeeldBoedel with goederen := [voorbeeldGrond, voorbeeldFiets] }; let u : Verdelingsuitsluiting := { partijen := none, van := 0, tot := 100 }; let mee (v r a : Bool) (us : List Verdelingsuitsluiting) := art3_179_meeverdeeld v r (.deelgenoot "A") a us 50
    (∀ x, g.naEersteVerdeling [voorbeeldGrond] x = (x, [voorbeeldFiets])) ∧ g.naEersteVerdeling [voorbeeldFiets, voorbeeldGrond] .geldig = (.geldig, []) ∧
    mee true false false [] = true ∧ mee false false false [] = false ∧ mee true true false [] = false ∧ mee true false true [] = false ∧ mee true false false [u] = false := ⟨fun x => by cases x <;> decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

/-- **Van twee gelijke bankrekeningen is de vergeten rekening nog te verdelen.** Zijn beide verdeeld, dan blijft er niets over. -/
theorem art3_179_tweeRekeningen (x : Geldigheid) : let r : Goed := .vordering .opNaam; let g : Deelgenootschap := { voorbeeldBoedel with goederen := [r, voorbeeldFiets, r] }
    (g.naEersteVerdeling [r, voorbeeldFiets] x).2 = [r] ∧ (g.naEersteVerdeling [r] x).2 = [voorbeeldFiets, r] ∧ (g.naEersteVerdeling [r, voorbeeldFiets, r] x).2 = [] ∧ (g.naEersteVerdeling [] x).2 = g.goederen := by cases x <;> decide

/-- Art. 3:180 lid 1: vordert de schuldeiser "niet verder dan nodig is voor het verhaal van zijn vordering"? `aandelen`: wat het aandeel van zijn schuldenaar in elk van de goederen waarvan hij verdeling vordert, waard is. Leeskeuze: het gaat te ver als hij er een kan missen en toch genoeg heeft. -/
@[artikel "3:180" 1]
def art3_180_nietVerderDanNodig (vordering : Nat) (aandelen : List Nat) : Bool := aandelen.all fun a => decide (aandelen.sum - a < vordering)

/-- **Voor een schuld van € 5.000 hoeft niet ook het huis te worden verdeeld als de auto genoeg is.** Twee goederen mogen samen als geen van beide alleen genoeg is. -/
theorem art3_180_auto : art3_180_nietVerderDanNodig 5000 [6000] = true ∧ art3_180_nietVerderDanNodig 5000 [100000, 6000] = false ∧ art3_180_nietVerderDanNodig 5000 [100000, 5000] = false ∧ art3_180_nietVerderDanNodig 5000 [5000, 5000] = false ∧ art3_180_nietVerderDanNodig 5000 [4999, 100000] = false ∧ art3_180_nietVerderDanNodig 5000 [4999, 4000] = true := by decide

/-- Wie aan een verdeling moet meewerken. -/
@[artikel "3:177" 2, artikel "3:180" 2, artikel "3:183" 1]
inductive Medewerker where
  | deelgenoot (naam : String)
  /-- Art. 3:177 lid 2: wie een beperkt recht op een aandeel heeft. -/
  | beperktGerechtigde (naam : String)
  /-- Art. 3:180 lid 2: de schuldeiser die een bevel tot verdeling kreeg. -/
  | schuldeiserMetBevel (naam : String)
  deriving DecidableEq, Repr

/-- Alle mensen wier medewerking nodig is. Dat een beperkt gerechtigde meewerkt, staat bij een verdeling al vast (art. 3:177 lid 2, `art3_177_lid2_verdeling`); of de deelgenoten zich al eerder tot een overdracht hadden verplicht, maakt hier dus niet uit. -/
@[artikel "3:177" 2, artikel "3:180" 2]
def Deelgenootschap.medewerkers (g : Deelgenootschap) (beperktGerechtigden schuldeisersMetBevel : List String) : List Medewerker :=
  g.deelgenoten.map (.deelgenoot ·.naam) ++ (if art3_177_medewerkingNodig true false then beperktGerechtigden.map .beperktGerechtigde else []) ++ schuldeisersMetBevel.map .schuldeiserMetBevel

/-- Wie van hen niet meewerkt. -/
@[artikel "3:181" 1, artikel "3:195" 1]
def weigeraars (nodig meegewerkt : List Medewerker) : List Medewerker := nodig.filter (!meegewerkt.contains ·)

/-- Art. 3:181 lid 1: hoeveel onzijdige personen de rechter nu benoemt, als de verdeling is bevolen en niet iedereen meewerkt die moet meewerken. Een onzijdig persoon vertegenwoordigt hen en behartigt hun belangen. Alleen op verzoek van de meest gerede partij, en niet als het al bij het bevel is gebeurd. Hebben de weigeraars tegenstrijdige
belangen, dan komt er een "voor ieder van hen". -/
@[artikel "3:181" 1]
def art3_181_aantalOnzijdigePersonen (bevolen verzoekMeestGeredePartij alBenoemdBijBevel : Bool) (nodig meegewerkt : List Medewerker) (tegenstrijdigeBelangen : Bool) : Nat :=
  if !bevolen || !verzoekMeestGeredePartij || alBenoemdBijBevel then 0 else if tegenstrijdigeBelangen then (weigeraars nodig meegewerkt).length else min 1 (weigeraars nodig meegewerkt).length

/-- **Weigeren houdt een bevolen verdeling niet tegen.** Wie er ook niet meewerkt, er komt op verzoek altijd iemand die voor hem tekent. -/
theorem art3_181_weigeren (m : Medewerker) (nodig mee : List Medewerker) (b : Bool) (h : m ∈ nodig) (hm : m ∉ mee) : 0 < art3_181_aantalOnzijdigePersonen true true false nodig mee b := by
  have : 0 < (weigeraars nodig mee).length := List.length_pos_of_mem (a := m) (List.mem_filter.2 ⟨h, by simpa using hm⟩)
  cases b <;> simp [art3_181_aantalOnzijdigePersonen] <;> omega

/-- **Weigeren B en de bank, dan is één vertegenwoordiger genoeg, tenzij hun belangen botsen.** Zonder bevel, zonder verzoek, of als er al iemand is, benoemt de rechter niemand. De bank met een hypotheek op een aandeel telt mee (art. 3:177 lid 2), en de schuldeiser die het bevel kreeg ook (art. 3:180 lid 2). -/
theorem art3_181_aantal : let nodig := voorbeeldBoedel.medewerkers ["bank"] ["schuldeiser"]; let mee : List Medewerker := [.deelgenoot "A", .deelgenoot "C", .schuldeiserMetBevel "schuldeiser"]; let aantal (bevel verzoek al : Bool) := art3_181_aantalOnzijdigePersonen bevel verzoek al nodig mee
    nodig = [.deelgenoot "A", .deelgenoot "B", .deelgenoot "C", .beperktGerechtigde "bank", .schuldeiserMetBevel "schuldeiser"] ∧ weigeraars nodig mee = [.deelgenoot "B", .beperktGerechtigde "bank"] ∧ aantal true true false false = 1 ∧ aantal true true false true = 2 ∧
    aantal false true false true = 0 ∧ aantal true false false true = 0 ∧ aantal true true true true = 0 ∧ art3_181_aantalOnzijdigePersonen true true false nodig nodig false = 0 := by decide

/-- Art. 3:181 lid 3: de beloning van de onzijdige persoon: wie betaalt, en hoeveel. Alleen op zijn eigen verzoek, vastgesteld door de rechter die hem benoemde, ten laste van de rechthebbende voor wie hij optrad. -/
@[artikel "3:181" 3]
def art3_181_beloning (verzoekVanOnzijdigePersoon : Bool) (rechter benoemdDoor rechthebbende : String) (vastgesteld : Nat) : Option (String × Nat) := if verzoekVanOnzijdigePersoon && rechter == benoemdDoor then some (rechthebbende, vastgesteld) else none

/-- **Wie weigert mee te werken, betaalt degene die het voor hem doet**, net als bij de opheffing van een splitsing (art. 5:145). -/
theorem art3_181_betaler (n : Nat) : art3_181_beloning true "rechtbank" "rechtbank" "B" n = some ("B", n) ∧ art3_181_beloning false "rechtbank" "rechtbank" "B" n = none ∧ art3_181_beloning true "hof" "rechtbank" "B" n = none := ⟨rfl, rfl, rfl⟩

/-! ## De verdeling zelf (art. 3:182–3:187) -/

/-- Een rechtshandeling over goederen van de gemeenschap (art. 3:182). -/
@[artikel "3:182"]
structure Verdelingshandeling where
  /-- Alle deelgenoten werken mee, zelf of vertegenwoordigd. -/
  allenWerkenMee : Bool
  /-- Een of meer van hen krijgen een goed met uitsluiting van de anderen. -/
  exclusiefVerkregen : Bool
  /-- De handeling betaalt een schuld van de gemeenschap aan een of meer deelgenoten. -/
  betaaltSchuldAanDeelgenoot : Bool := false
  /-- Die schuld komt zelf uit een verdeling voort. -/
  schuldUitVerdeling : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:182"]
def Verdelingshandeling.isVerdeling (v : Verdelingshandeling) : Bool := v.allenWerkenMee && v.exclusiefVerkregen && !(v.betaaltSchuldAanDeelgenoot && !v.schuldUitVerdeling)

/-- **Ook een koop kan een verdeling zijn**: verkopen de deelgenoten het huis samen aan een van hen, dan is dat er een. Het etiket telt niet, alleen wie meedoet en wie krijgt. Verkoop aan een buitenstaander is het nooit, en een schuld van de boedel betalen aan een deelgenoot ook niet, tenzij die schuld uit een verdeling komt. -/
theorem art3_182_koop (a s t : Bool) : ({ allenWerkenMee := true, exclusiefVerkregen := true } : Verdelingshandeling).isVerdeling = true ∧ Verdelingshandeling.isVerdeling ⟨a, false, s, t⟩ = false ∧ Verdelingshandeling.isVerdeling ⟨false, a, s, t⟩ = false ∧ Verdelingshandeling.isVerdeling ⟨true, true, true, t⟩ = t := by
  cases a <;> cases s <;> cases t <;> decide

/-- Hoe iemand bij de verdeling is betrokken (art. 3:183). -/
@[artikel "3:183" 1, artikel "3:183" 2]
inductive Deelname where
  /-- Vrij beheer over zijn goederen, zelf of via iemand die hij aanwees. -/
  | vrijBeheer
  /-- Een bewindvoerder over zijn recht; `metMachtiging`: met de vereiste toestemming of machtiging. -/
  | bewindvoerder (metMachtiging : Bool)
  /-- Zonder vrij beheer, zoals een minderjarige. -/
  | zonderVrijBeheer
  /-- Werkt niet mee. -/
  | afwezig
  deriving DecidableEq, Repr

/-- De vorm van de verdeling (art. 3:183). -/
@[artikel "3:183" 1, artikel "3:183" 2]
inductive Verdelingsvorm where
  | vormvrij
  /-- Een notariële akte, zonder goedkeuring. -/
  | notarieel
  /-- Goedkeuring door de kantonrechter, zonder notariële akte. -/
  | metGoedkeuring
  /-- Een notariële akte, goedgekeurd door de kantonrechter die de wettelijke vertegenwoordiger kan machtigen. -/
  | notarieelMetGoedkeuring
  deriving DecidableEq, Repr

/-- Art. 3:183: aan welke vorm de verdeling is gebonden. `ds`: hoe de deelgenoten en alle anderen die moeten meewerken, meedoen. De rechter kan anders bepalen; hij kan de akte laten vallen, de goedkeuring, of allebei. -/
@[artikel "3:183" 1, artikel "3:183" 2]
def vereisteVerdelingsvorm (ds : List Deelname) (rechterZonderAkte rechterZonderGoedkeuring : Bool := false) : Verdelingsvorm :=
  if ds.all fun d => d == .vrijBeheer || d == .bewindvoerder true then .vormvrij
  else if rechterZonderAkte then (if rechterZonderGoedkeuring then .vormvrij else .metGoedkeuring)
  else if rechterZonderGoedkeuring then .notarieel else .notarieelMetGoedkeuring

/-- **Volwassen erfgenamen verdelen aan de keukentafel; zit er één kind tussen, dan is een notaris nodig.** Laat de rechter alleen de akte vallen, dan blijft de goedkeuring nodig. -/
theorem art3_183_kind (n : Nat) (a b : Bool) : let kind := Deelname.zonderVrijBeheer :: List.replicate n .vrijBeheer
    vereisteVerdelingsvorm (List.replicate n .vrijBeheer) a b = .vormvrij ∧ vereisteVerdelingsvorm kind = .notarieelMetGoedkeuring ∧ vereisteVerdelingsvorm kind true = .metGoedkeuring ∧ vereisteVerdelingsvorm kind false true = .notarieel ∧ vereisteVerdelingsvorm kind true true = .vormvrij := by
  simp [vereisteVerdelingsvorm]

/-- **Een bewindvoerder met machtiging telt als iemand met vrij beheer, zonder machtiging niet**, en wie niet meewerkt maakt de notaris ook nodig. -/
theorem art3_183_bewind : vereisteVerdelingsvorm [.vrijBeheer, .bewindvoerder true] = .vormvrij ∧ vereisteVerdelingsvorm [.vrijBeheer, .bewindvoerder false] = .notarieelMetGoedkeuring ∧ vereisteVerdelingsvorm [.vrijBeheer, .afwezig] = .notarieelMetGoedkeuring := by decide

/-- Art. 3:184: wat een deelgenoot aan de gemeenschap schuldig is, wordt op verlangen van een ander op zijn aandeel toegerekend, ook als hij het niet kan betalen. `contant`: de contante waarde bij een schuld met een datum. Een schuld onder een nog niet vervulde opschortende voorwaarde telt niet. -/
@[artikel "3:184" 1, artikel "3:184" 2]
def art3_184_toerekening (verlangd : Bool) (contant : Nat) (voorwaardelijk : Bool) : Nat := if verlangd && !voorwaardelijk then contant else 0

/-- Wat een deelgenoot met een schuld aan de boedel uit de verdeling krijgt: zijn deel van de goederen en de toegerekende schuld, min die schuld. Wordt zij niet toegerekend, dan blijft zij gewoon verschuldigd en deelt hij alleen in de goederen. -/
@[artikel "3:184" 1, artikel "3:184" 2]
def Deelgenootschap.naToerekening (g : Deelgenootschap) (goederen contant : Nat) (d : Deelgenoot) (verlangd : Bool := true) (voorwaardelijk : Bool := false) : Int :=
  let toegerekend := art3_184_toerekening verlangd contant voorwaardelijk
  (g.deel (goederen + toegerekend) d : Int) - toegerekend

/-- **Een zoon die € 30.000 van zijn moeder leende, krijgt van een boedel van € 90.000 niets meer dan € 10.000**: drie erfgenamen delen € 120.000 en hij heeft al € 30.000. Vraagt niemand erom, of hangt de schuld nog van een voorwaarde af, dan krijgt hij gewoon zijn derde. -/
theorem art3_184_lening : let zoon : Deelgenoot := { naam := "A" }
    voorbeeldBoedel.naToerekening 90000 30000 zoon = 10000 ∧ voorbeeldBoedel.deel (90000 + 30000) { naam := "B" } = 40000 ∧ voorbeeldBoedel.naToerekening 90000 30000 zoon false = 30000 ∧ voorbeeldBoedel.naToerekening 90000 30000 zoon true true = 30000 := by decide

/-- Art. 3:185 lid 1: gelast de rechter de wijze van verdeling, of stelt hij haar zelf vast? Alleen voor zover men het niet eens wordt, en op vordering van de meest gerede partij. `billijk`: de uitkomst houdt naar billijkheid rekening met de belangen van partijen en het algemeen belang. -/
@[artikel "3:185" 1]
def art3_185_rechterVerdeelt (overeenstemming vorderingMeestGeredePartij billijk : Bool) : Bool := !overeenstemming && vorderingMeestGeredePartij && billijk

/-- Art. 3:185 lid 2 onder b: wat de overbedeelde moet betalen: de waarde van wat hij krijgt boven zijn aandeel. Lid 3: zo nodig in termijnen, met zekerheid. -/
@[artikel "3:185" 2, artikel "3:185" 3]
def Deelgenootschap.overbedeling (g : Deelgenootschap) (totaleWaarde gekregen : Nat) (d : Deelgenoot) : Nat := gekregen - g.deel totaleWaarde d

/-- Hoe de rechter kan verdelen als men het niet eens wordt (art. 3:185 lid 2). -/
@[artikel "3:185" 1, artikel "3:185" 2]
inductive Verdelingswijze where
  /-- a: ieder een stuk van het goed. -/
  | inStukken
  /-- b: een of meer krijgen te veel en vergoeden de overwaarde. `gekregen`: wie welke waarde krijgt. -/
  | overbedeling (gekregen : List (String × Nat))
  /-- c: verkopen en de netto-opbrengst delen. -/
  | verkoop (opbrengst kosten : Nat)
  deriving DecidableEq, Repr

/-- Art. 3:185 lid 2: wat een deelgenoot krijgt: eerst in goederen, dan in geld (negatief: hij betaalt). -/
@[artikel "3:185" 2]
def Verdelingswijze.krijgt (w : Verdelingswijze) (g : Deelgenootschap) (waarde : Nat) (d : Deelgenoot) : Nat × Int := match w with
  | .inStukken => (g.deel waarde d, 0)
  | .overbedeling gekregen =>
    let goed := (gekregen.lookup d.naam).getD 0
    (goed, (g.deel waarde d - goed : Nat) - (g.overbedeling waarde goed d : Int))
  | .verkoop opbrengst kosten => (0, g.deel (opbrengst - kosten) d)

/-- **Wie van drie erfgenamen een huis van € 300.000 krijgt, betaalt € 200.000**, en de anderen krijgen ieder € 100.000. Wordt het verkocht, dan gaan eerst de verkoopkosten eraf. De rechter beslist alleen als zij het niet eens zijn en een van hen het vordert. -/
theorem art3_185_huis : let a : Deelgenoot := { naam := "A" }; let b : Deelgenoot := { naam := "B" }; let wijze := Verdelingswijze.overbedeling [("A", 300000)]
    voorbeeldBoedel.overbedeling 300000 300000 a = 200000 ∧ wijze.krijgt voorbeeldBoedel 300000 a = (300000, -200000) ∧ wijze.krijgt voorbeeldBoedel 300000 b = (0, 100000) ∧ Verdelingswijze.inStukken.krijgt voorbeeldBoedel 300000 b = (100000, 0) ∧
    (Verdelingswijze.verkoop 306000 6000).krijgt voorbeeldBoedel 300000 b = (0, 100000) ∧
    art3_185_rechterVerdeelt false true true = true ∧ art3_185_rechterVerdeelt true true true = false ∧ art3_185_rechterVerdeelt false false true = false ∧ art3_185_rechterVerdeelt false true false = false := by decide

/-- Art. 3:185 lid 3: betalen in termijnen kan alleen als de rechter dat bepaalt; hij kan er zekerheid bij vragen. -/
@[artikel "3:185" 3]
def art3_185_termijnen (rechterBepaalt zekerheidGevraagd zekerheidGesteld : Bool) : Bool := rechterBepaalt && (!zekerheidGevraagd || zekerheidGesteld)

/-- **De overbedeelde mag niet op eigen houtje in termijnen betalen**, en vraagt de rechter zekerheid, dan ook niet zonder die te stellen. -/
theorem art3_185_zekerheid (z : Bool) : art3_185_termijnen false z true = false ∧ art3_185_termijnen true false z = true ∧ art3_185_termijnen true true z = z := by cases z <;> exact ⟨rfl, rfl, rfl⟩

/-- Art. 3:186 lid 1: na de verdeling is voor elk goed nog een levering nodig, zoals bij overdracht. -/
@[artikel "3:186" 1]
def art3_186_levering (g : Goed) (o : Leveringsomstandigheden) : List Levering := g.levering o

/-- **Een echtgenoot die het huis krijgt toegedeeld, is pas alleen eigenaar na notaris en register.** -/
theorem art3_186_huis (o : Leveringsomstandigheden) : art3_186_levering voorbeeldGrond o = [.akteEnInschrijving] := (art3_89_registergoed _ o).1 rfl

/-- Art. 3:186 lid 2: hij houdt het goed onder dezelfde titel als de deelgenoten samen: was het een erfenis, dan blijft het verkregen door erfopvolging. -/
@[artikel "3:186" 2]
def art3_186_titel (voorVerdeling : Verkrijgingswijze) : Verkrijgingswijze := voorVerdeling

/-- **Wat iemand uit een erfenis krijgt toegedeeld, heeft hij door erfopvolging, niet door overdracht.** -/
theorem art3_186_erfenis : (art3_186_titel .erfopvolging).algemeneTitel = true := rfl

/-- Papieren uit de boedel (art. 3:187). -/
@[artikel "3:187" 1, artikel "3:187" 2, artikel "3:187" 3]
inductive Boedelpapier where
  /-- Lid 1: bij één toegedeeld goed. -/
  | vanEenGoed (toegedeeldAan : String)
  /-- Lid 2: algemene papieren, of van goederen die aan meer mensen gingen. -/
  | gemeenschappelijk
  deriving DecidableEq, Repr

/-- Art. 3:187: wie de papieren bewaart. Gemeenschappelijke stukken: wie de meerderheid van de betrokken deelgenoten kiest, of anders de rechter (`Bewaardersbenoeming.rechter`). -/
@[artikel "3:187" 1, artikel "3:187" 2, artikel "3:187" 3]
def Boedelpapier.bewaarder (p : Boedelpapier) (meerderheid : Option String) (rechter : Option String) : Option String := match p with
  | .vanEenGoed n => some n
  | .gemeenschappelijk => meerderheid.or rechter

/-- Art. 3:187 lid 2, slot: mag deze deelgenoot de gemeenschappelijke stukken inzien bij wie ze bewaart? -/
@[artikel "3:187" 2]
def Boedelpapier.inzage (p : Boedelpapier) (g : Deelgenootschap) (bewaarder verzoeker : String) : Bool := p == .gemeenschappelijk && g.isDeelgenoot verzoeker && verzoeker != bewaarder

/-- Art. 3:187 lid 2, slot: wie betaalt wat voor een afschrift of uittreksel? Wie erom vraagt; `none`: hij heeft er geen recht op. -/
@[artikel "3:187" 2]
def Boedelpapier.afschrift (p : Boedelpapier) (g : Deelgenootschap) (bewaarder verzoeker : String) (kosten : Nat) : Option (String × Nat) := if p.inzage g bewaarder verzoeker then some (verzoeker, kosten) else none

/-- Welke rechter de bewaarder van de papieren benoemt (art. 3:187 lid 3). -/
@[artikel "3:187" 3]
inductive Bewaardersrechter where
  | rechterVanDeVerdeling | kantonrechter
  deriving DecidableEq, Repr

/-- De benoeming van een bewaarder door de rechter (art. 3:187 lid 3). -/
@[artikel "3:187" 3]
structure Bewaardersbenoeming where
  /-- De meerderheid heeft al iemand benoemd. -/
  meerderheidBenoemde : Bool
  verlangdDoorDeelgenoot : Bool
  /-- De rechter stelt zelf de verdeling vast (art. 3:185 lid 1). -/
  rechterSteltVerdelingVast : Bool
  deriving DecidableEq, Repr

@[artikel "3:187" 3]
def Bewaardersbenoeming.rechter (b : Bewaardersbenoeming) : Option Bewaardersrechter :=
  if b.meerderheidBenoemde || !b.verlangdDoorDeelgenoot then none else some (if b.rechterSteltVerdelingVast then .rechterVanDeVerdeling else .kantonrechter)

/-- Een beslissing van de rechter over de verdeling: over de bewaarder van de papieren (art. 3:187 lid 3) of over iets anders, zoals de verdeling zelf (art. 3:185). -/
@[artikel "3:187" 3]
inductive Verdelingsuitspraak where
  | bewaarder | anders
  deriving DecidableEq, Repr

/-- Art. 3:187 lid 3, tweede zin: sluit dit artikel een hogere voorziening uit? Alleen tegen de beslissing over de papieren. -/
@[artikel "3:187" 3]
def Verdelingsuitspraak.geenHogereVoorziening (u : Verdelingsuitspraak) : Bool := u == .bewaarder

/-- **Wie de administratie van de erfenis bewaart, moet haar aan de anderen laten zien, en kopieën maakt hij op hun kosten.** Kiest de meerderheid niemand, dan wijst op verzoek de rechter iemand aan, en daartegen is geen hoger beroep. De papieren van het huis gaan naar wie het huis krijgt. -/
theorem art3_187_administratie (m r : Option String) (n : String) (k : Nat) : let p := Boedelpapier.gemeenschappelijk; let g := voorbeeldBoedel
    (Boedelpapier.vanEenGoed "A").bewaarder m r = some "A" ∧ p.bewaarder (some n) r = some n ∧ p.bewaarder none r = r ∧ p.inzage g "A" "B" = true ∧ p.inzage g "A" "X" = false ∧ p.inzage g "A" "A" = false ∧ (Boedelpapier.vanEenGoed "A").inzage g "A" "B" = false ∧
    p.afschrift g "A" "B" k = some ("B", k) ∧ p.afschrift g "A" "X" k = none ∧ (Bewaardersbenoeming.rechter ⟨false, true, true⟩) = some .rechterVanDeVerdeling ∧ (Bewaardersbenoeming.rechter ⟨false, true, false⟩) = some .kantonrechter ∧
    (Bewaardersbenoeming.rechter ⟨true, true, true⟩) = none ∧ (Bewaardersbenoeming.rechter ⟨false, false, true⟩) = none ∧ Verdelingsuitspraak.bewaarder.geenHogereVoorziening = true ∧ Verdelingsuitspraak.anders.geenHogereVoorziening = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Schade na de verdeling (art. 3:188) -/

/-- Een tegenvaller na de verdeling (art. 3:188 lid 1). -/
@[artikel "3:188" 1, artikel "3:188" 2, artikel "3:188" 3]
inductive Tegenvaller where
  /-- Uitwinning of stoornis; `oorzaakVoorVerdeling`: de oorzaak ontstond voor de verdeling; `eigenSchuld`: door de schuld van de deelgenoot zelf (lid 2). -/
  | uitwinningOfStoornis (oorzaakVoorVerdeling eigenSchuld : Bool)
  /-- De schuldenaar van een toegedeelde vordering betaalt niet. `voorVolleBedrag`: zij is voor het volle bedrag toegedeeld; `onvoldoendeGegoedBijVerdeling`: hij had al "op het ogenblik van de verdeling" te weinig. -/
  | schuldenaarBetaaltNiet (voorVolleBedrag onvoldoendeGegoedBijVerdeling : Bool) (verdeeldOp opeisbaarOp : Dag)
  deriving DecidableEq, Repr

/-- Art. 3:188 lid 1–3: moeten de deelgenoten de schade samen dragen? Leeskeuze bij lid 3: de drie jaar moeten sinds beide momenten voorbij zijn, dus vanaf het laatste. -/
@[artikel "3:188" 1, artikel "3:188" 2, artikel "3:188" 3]
def Tegenvaller.samenDragen (t : Tegenvaller) (andersOvereengekomen : Bool) (op : Dag) : Bool := !andersOvereengekomen && match t with
  | .uitwinningOfStoornis voor schuld => voor && !schuld
  | .schuldenaarBetaaltNiet vol ongegoed verdeeld opeisbaar => vol && ongegoed && decide (op ≤ jarenLater (max verdeeld opeisbaar) 3)

/-- **Krijgt B een vordering toegedeeld die niets waard blijkt, dan betalen A en C mee, tot drie jaar nadat zij opeisbaar werd.** Maar niet als de schuldenaar pas na de verdeling failliet ging, of als de vordering al voor een lager bedrag was toegedeeld. Bij uitwinning telt alleen een oude oorzaak, zonder eigen schuld. -/
theorem art3_188_failliet (op : Dag) : let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩; let t (vol ongegoed : Bool) := Tegenvaller.schuldenaarBetaaltNiet vol ongegoed (dag 2020 2 1) (dag 2021 2 1)
    (t true true).samenDragen false (dag 2024 2 1) = true ∧ (t true true).samenDragen false (dag 2024 2 2) = false ∧ (Tegenvaller.schuldenaarBetaaltNiet true true (dag 2021 2 1) (dag 2020 2 1)).samenDragen false (dag 2024 2 1) = true ∧
    (t true false).samenDragen false (dag 2021 3 1) = false ∧ (t false true).samenDragen false (dag 2021 3 1) = false ∧ (t true true).samenDragen true (dag 2021 3 1) = false ∧
    (Tegenvaller.uitwinningOfStoornis true false).samenDragen false op = true ∧ (Tegenvaller.uitwinningOfStoornis false false).samenDragen false op = false ∧ (Tegenvaller.uitwinningOfStoornis true true).samenDragen false op = false ∧ (Tegenvaller.uitwinningOfStoornis true false).samenDragen true op = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl⟩

/-- Art. 3:188 lid 1 en 4: wat een deelgenoot bijdraagt aan de schade. Van wie niets te halen valt, dragen de anderen het deel naar evenredigheid. -/
@[artikel "3:188" 1, artikel "3:188" 4]
def Deelgenootschap.bijdrageSchade (g : Deelgenootschap) (schade : Nat) (onverhaalbaar : List String) (d : Deelgenoot) : Nat :=
  if onverhaalbaar.contains d.naam then 0 else Deelgenootschap.deel { g with deelgenoten := g.deelgenoten.filter (!onverhaalbaar.contains ·.naam) } schade d

/-- **Kan een van drie erfgenamen niet betalen, dan dragen de andere twee ieder de helft in plaats van een derde**, ook degene die de schade leed. -/
theorem art3_188_insolvent : voorbeeldBoedel.bijdrageSchade 6000 [] { naam := "A" } = 2000 ∧ voorbeeldBoedel.bijdrageSchade 6000 ["C"] { naam := "A" } = 3000 ∧ voorbeeldBoedel.bijdrageSchade 6000 ["C"] { naam := "C" } = 0 := by decide

/-! ## Schuldeisers van bijzondere gemeenschappen (art. 3:192–3:194) -/

/-- Art. 3:192: schulden van de gemeenschap zijn op haar goederen te verhalen. Alleen voor de gemeenschappen van afdeling 2. -/
@[artikel "3:192"]
def art3_192_verhaalOpGemeenschap (s : Gemeenschapssoort) (schuldVanGemeenschap : Bool) : Bool := s.bijzonder && schuldVanGemeenschap

/-- **De schuldeiser van vader kan de erfenis zelf aanspreken; wie een rekening voor een samen gekocht huis stuurt, kan dat niet op grond van dit artikel.** -/
theorem art3_192_erfenis (b : Bool) : art3_192_verhaalOpGemeenschap .nalatenschap b = b ∧ art3_192_verhaalOpGemeenschap .gewoon b = false := by cases b <;> decide

/-- Wat een schuldeiser tegen een dreigende verdeling kan doen (art. 3:193). -/
@[artikel "3:193" 1, artikel "3:193" 2, artikel "3:193" 3]
inductive Schuldeisersmiddel where
  /-- Lid 1 en 2: een vereffenaar laten benoemen, met de regels van Boek 4 (afdeling 3 van titel 6). -/
  | vereffenaar
  /-- Lid 3: zich tegen de verdeling verzetten; zie `art3_193_vernietigbaarVoor`. -/
  | verzet
  deriving DecidableEq, Repr

/-- Waardoor het gevaar bestaat dat een schuldeiser niet ten volle of niet binnen een redelijke tijd wordt voldaan (art. 3:193 lid 1). -/
@[artikel "3:193" 1]
inductive Gevaaroorzaak where
  /-- De gemeenschap is niet toereikend. -/
  | ontoereikend
  /-- Zij wordt niet behoorlijk beheerd of afgewikkeld. -/
  | slechtBeheerdOfAfgewikkeld
  /-- Een schuldeiser gaat zich op de goederen verhalen. -/
  | anderVerhaalOpGoederen
  /-- Iets anders; dat telt niet. -/
  | anders
  deriving DecidableEq, Repr

/-- De feiten van art. 3:193. -/
@[artikel "3:193" 1, artikel "3:193" 2]
structure Schuldeiserspositie where
  /-- De vordering kan op de goederen van de gemeenschap worden verhaald. -/
  verhaalbaarOpGemeenschap : Bool
  /-- Lid 1: men gaat verdelen voordat de opeisbare schulden zijn voldaan. -/
  verdelingVoorBetaling : Bool := false
  /-- Lid 1: het gevaar bestaat dat hij niet ten volle of niet binnen een redelijke tijd wordt voldaan, door deze oorzaak. -/
  gevaar : Option Gevaaroorzaak := none
  /-- Lid 2: schuldeiser van een deelgenoot wiens belangen door een gedraging van de deelgenoten ernstig worden geschaad. -/
  ernstigGeschaadDoorDeelgenoten : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:193" 1, artikel "3:193" 2, artikel "3:193" 3]
def Schuldeiserspositie.middelen (p : Schuldeiserspositie) (s : Gemeenschapssoort) : List Schuldeisersmiddel :=
  if !s.bijzonder then [] else match s with
    | .maatschapOfVennootschap _ => if p.verhaalbaarOpGemeenschap then [.verzet] else []
    | _ => if (p.verhaalbaarOpGemeenschap && (p.verdelingVoorBetaling || p.gevaar.any (· != .anders))) || p.ernstigGeschaadDoorDeelgenoten then [.vereffenaar] else []

/-- **Een schuldeiser van de erfenis kan om een vereffenaar vragen als er te vroeg wordt verdeeld, of als hij om een van de drie genoemde redenen gevaar loopt.** Gaat zijn vordering de gemeenschap niet aan, dan helpt dat niet. Bij een gewone gemeenschap bestaat dit middel niet. -/
theorem art3_193_gevaar (p : Schuldeiserspositie) : let eis (vroeg : Bool) (o : Option Gevaaroorzaak) : Schuldeiserspositie := { verhaalbaarOpGemeenschap := true, verdelingVoorBetaling := vroeg, gevaar := o }
    (eis true none).middelen .nalatenschap = [.vereffenaar] ∧ [Gevaaroorzaak.ontoereikend, .slechtBeheerdOfAfgewikkeld, .anderVerhaalOpGoederen].all (fun o => (eis false (some o)).middelen .nalatenschap == [.vereffenaar]) = true ∧ (eis false (some .anders)).middelen .nalatenschap = [] ∧ (eis false none).middelen .nalatenschap = [] ∧
    { eis true (some .ontoereikend) with verhaalbaarOpGemeenschap := false }.middelen .nalatenschap = [] ∧ (eis true none).middelen (.rederij true) = [.vereffenaar] ∧ p.middelen .gewoon = [] := ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- **De privéschuldeiser van een maat heeft hier geen middel, die van een erfgenaam wel.** Art. 3:193 lid 3 schakelt lid 2 uit en zet er alleen voor schuldeisers van de gemeenschap iets voor in de plaats. -/
theorem art3_193_maat : let p : Schuldeiserspositie := { verhaalbaarOpGemeenschap := false, ernstigGeschaadDoorDeelgenoten := true }
    p.middelen (.maatschapOfVennootschap true) = [] ∧ p.middelen .nalatenschap = [.vereffenaar] := by decide

/-- Art. 3:193 lid 3, derde zin: voor welk bedrag kan een schuldeiser een verdeling vernietigen die na verzet tot stand kwam? Alleen wie zich zelf verzette (`zelfVerzetVoorVerdeling`) en dat ook mocht, alleen te zijnen behoeve, en niet verder dan nodig om zijn benadeling op te heffen. -/
@[artikel "3:193" 3]
def art3_193_vernietigbaarVoor (p : Schuldeiserspositie) (s : Gemeenschapssoort) (zelfVerzetVoorVerdeling : Bool) (verdeeldeWaarde benadeling : Nat) : Nat :=
  if zelfVerzetVoorVerdeling && (p.middelen s).contains .verzet then min verdeeldeWaarde benadeling else 0

/-- **Verdelen de vennoten toch, dan kan de schuldeiser die zich verzette de verdeling terugdraaien voor zover hij tekortkomt, en een ander niet.** -/
theorem art3_193_verzet : let p : Schuldeiserspositie := { verhaalbaarOpGemeenschap := true }; let vof := Gemeenschapssoort.maatschapOfVennootschap true
    p.middelen vof = [.verzet] ∧ art3_193_vernietigbaarVoor p vof true 50000 8000 = 8000 ∧ art3_193_vernietigbaarVoor p vof true 5000 8000 = 5000 ∧ art3_193_vernietigbaarVoor p vof false 50000 8000 = 0 ∧ art3_193_vernietigbaarVoor p .nalatenschap true 50000 8000 = 0 ∧
    art3_193_vernietigbaarVoor { p with verhaalbaarOpGemeenschap := false } vof true 50000 8000 = 0 := by decide

/-- Art. 3:194 lid 1: ieder kan eisen dat de verdeling begint met een boedelbeschrijving. -/
@[artikel "3:194" 1]
def art3_194_boedelbeschrijving (s : Gemeenschapssoort) (gevorderdDoorDeelgenoot : Bool) : Bool := s.bijzonder && gevorderdDoorDeelgenoot

/-- Art. 3:194 lid 2: wat een deelgenoot van een verzwegen goed krijgt. Wie opzettelijk goederen verzwijgt, zoek maakt of verborgen houdt, verliest zijn aandeel daarin aan de anderen. Dat geldt alleen bij de gemeenschappen van afdeling 2 (art. 3:189 lid 2). -/
@[artikel "3:194" 2]
def Deelgenootschap.verzwegenGoed (g : Deelgenootschap) (s : Gemeenschapssoort) (waarde : Nat) (verzwijger : String) (opzettelijk : Bool) (d : Deelgenoot) : Nat :=
  if !(s.bijzonder && opzettelijk) then g.deel waarde d
  else if d.naam == verzwijger then 0 else Deelgenootschap.deel { g with deelgenoten := g.deelgenoten.filter (·.naam != verzwijger) } waarde d

/-- **De erfgenaam die een ring achterhoudt, krijgt er niets van; zijn aandeel in de rest houdt hij.** Vergat hij de ring alleen, dan verliest hij niets, en ook niet als het om een gewone gemeenschap van twee vrienden gaat. Een boedelbeschrijving kan een vriend daar evenmin eisen. -/
theorem art3_194_ring : let a : Deelgenoot := { naam := "A" }; let b : Deelgenoot := { naam := "B" }; let ring := voorbeeldBoedel.verzwegenGoed
    ring .nalatenschap 6000 "A" true a = 0 ∧ ring .nalatenschap 6000 "A" true b = 3000 ∧ voorbeeldBoedel.deel 90000 a = 30000 ∧ ring .nalatenschap 6000 "A" false a = 2000 ∧ ring .gewoon 6000 "A" true a = 2000 ∧ ring .gewoon 6000 "A" true b = 2000 ∧
    art3_194_boedelbeschrijving .nalatenschap true = true ∧ art3_194_boedelbeschrijving .nalatenschap false = false ∧ art3_194_boedelbeschrijving .gewoon true = false := by decide

end Wetgeving.BurgerlijkWetboek
