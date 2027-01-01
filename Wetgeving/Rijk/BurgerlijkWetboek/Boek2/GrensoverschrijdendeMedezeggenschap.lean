import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Grensoverschrijdend
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvInbreng
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OpzegverbodMedezeggenschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting over de grens delen (3): medezeggenschap (art. 2:333k)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Het gaat om invloed van werknemers op de samenstelling van de raad van commissarissen of het bestuur na de fusie. Splitsing (art. 2:334xx) en omzetting (art. 2:335o) hebben bijna dezelfde zestien leden; waar zij in een getal of een eis verschillen, is dat een argument.

**Wat ontbreekt.** De Wet rol werknemers bij Europese rechtspersonen staat niet in Lean, en verordening (EG) 2157/2001 (statuut van de Europese vennootschap) ook niet. Daarom is alleen vastgelegd wat art. 2:333k zelf zegt. Van die wet zijn invoer: wat regelingen
met betrekking tot medezeggenschap zijn (art. 1:1 lid 1; lid 1), hoe de onderhandelingsgroep wordt samengesteld (art. 1:7–1:10, 1:4, 1:16 en 1:26 lid 3; lid 4), de onderhandelingen (art. 1:11 en 1:12; lid 5), de onderwerpen van de overeenkomst (art. 1:18 lid 1, 3 en 6; lid 6), hoe
de groep stemt (art. 1:14; lid 8), de referentievoorschriften (art. 1:31 lid 2 en 3; lid 12 en 13) en art. 1:5 en 1:6 (lid 14). Van de verordening is dat art. 12 lid 2–4 (lid 3).

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333k lid 3 onder a: "een gemiddeld aantal werknemers … van vier vijfde van de toepasselijke drempel" is ten minste vier vijfde. Andere lezing: precies vier vijfde; dan zou een groter bedrijf er buiten vallen.
- Art. 2:333k lid 3 onder c staat op zichzelf ("of"): geeft het recht van de verkrijger werknemers van buitenlandse vestigingen niet dezelfde rechten, dan is de procedure nodig, ook als geen van de vennootschappen medezeggenschap kent. Andere lezing: alleen als er iets te
  verliezen is.
- Art. 2:333k lid 9: "een meerderheid van twee derde" is ten minste twee derde. Andere lezing: meer dan twee derde.
- Art. 2:333k lid 10: er is alleen iets vast te leggen als er een overeenkomst is of de referentievoorschriften gelden. Andere lezing: de statuten zeggen er altijd iets over.
- Art. 2:333k lid 12: alle fuserende vennootschappen moeten dit besluiten, want het gaat om "De algemene vergadering van elke fuserende vennootschap". Andere lezing: één vergadering is genoeg.
- Art. 2:333k lid 13: "33 1/3%" is precies een derde.
- Zolang er geen overeenkomst is en niemand een van de andere wegen koos, staat de uitkomst open. De wet zegt niet wat er geldt als de termijn voorbij is en de vennootschappen niet met de referentievoorschriften instemmen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer er onderhandeld moet worden (art. 2:333k lid 2 en 3) -/

/-- Medezeggenschap in een orgaan: zoveel van de leden komen van of via de werknemers. -/
@[artikel "2:333k" 1, artikel "2:333k" 3]
structure Grensniveau where
  vanWerknemers : Nat
  leden : Nat
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3 onder b: niveau `a` is ten minste "hetzelfde niveau" als `b`, "gemeten naar het werknemersaantal in het toezichthoudend of het bestuursorgaan". Zonder werknemers in `b` is elk niveau genoeg. -/
@[artikel "2:333k" 3]
def Grensniveau.tenMinste (a b : Grensniveau) : Bool := b.vanWerknemers == 0 || (decide (0 < a.leden) && decide (b.vanWerknemers * a.leden ≤ a.vanWerknemers * b.leden))

/-- Een fuserende vennootschap als werkgever. -/
@[artikel "2:333k" 3, artikel "2:333k" 12, artikel "2:333k" 13]
structure Grenswerkgever where
  vennootschap : Nat
  /-- Tellingen van het aantal werknemers, met hun dag. -/
  tellingen : List (Dag × Nat)
  /-- "de toepasselijke drempel inzake werknemersmedezeggenschap" in haar eigen nationale recht. `none`: dat kent er geen. -/
  drempel : Option Nat
  /-- De regelingen die er nu gelden. Nul van de werknemers: er zijn er geen. -/
  niveau : Grensniveau
  /-- Lid 13: haar werknemers, en hoeveel daarvan onder die regelingen vallen. -/
  werknemers : Nat
  bestreken : Nat
  deriving DecidableEq, Repr

/-- Op deze vennootschap zijn "regelingen met betrekking tot medezeggenschap van toepassing". -/
@[artikel "2:333k" 1, artikel "2:333k" 12]
def Grenswerkgever.medezeggenschap (w : Grenswerkgever) : Bool := decide (0 < w.niveau.vanWerknemers)

/-- Art. 2:333k lid 3 onder a: in "de zes maanden voorafgaand aan de datum van neerlegging" werkten er gemiddeld ten minste vier vijfde van de drempel. -/
@[artikel "2:333k" 3]
def Grenswerkgever.bijnaDrempel (w : Grenswerkgever) (neergelegd : Dag) : Bool :=
  let t := (w.tellingen.filter fun (d, _) => decide (Kalender.maandenEerder neergelegd 6 ≤ d ∧ d < neergelegd)).map (·.2)
  !t.isEmpty && w.drempel.any fun d => decide (4 * d * t.length ≤ 5 * t.sum)

/-- Wat het recht van de lidstaat van de verkrijger over medezeggenschap zegt. -/
@[artikel "2:333k" 2, artikel "2:333k" 3]
structure Grenszetelrecht where
  niveau : Grensniveau
  /-- Onder c: "werknemers van in andere lidstaten gelegen vestigingen" hebben "hetzelfde recht". -/
  gelijkInAndereLidstaten : Bool
  deriving DecidableEq, Repr

/-- De drie gronden van art. 2:333k lid 3. -/
@[artikel "2:333k" 3]
inductive Grensmedezeggenschapsgrond where
  | bijnaDrempel | lagerNiveau | ongelijkInAndereLidstaten
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3 onder a–c: welke gronden zich voordoen. Is er een, dan wordt de medezeggenschap geregeld volgens art. 12 lid 2–4 van verordening (EG) 2157/2001 en "de leden vier tot en met veertien en lid zestien". Anders geldt lid 2. -/
@[artikel "2:333k" 2, artikel "2:333k" 3]
def grensMedezeggenschapsgronden (ws : List Grenswerkgever) (recht : Grenszetelrecht) (neergelegd : Dag) : List Grensmedezeggenschapsgrond :=
  (if ws.any (·.bijnaDrempel neergelegd) then [.bijnaDrempel] else []) ++ (if ws.all (recht.niveau.tenMinste ·.niveau) then [] else [.lagerNiveau]) ++ if recht.gelijkInAndereLidstaten then [] else [.ongelijkInAndereLidstaten]

/-- **Tachtig werknemers zijn genoeg als de drempel honderd is, 79 niet.** Het gaat om het gemiddelde over zes maanden: wat daarvoor of erna is geteld, doet niet mee. Kent het recht geen drempel, dan is deze grond er niet. -/
theorem art2_333k_lid3a_vierVijfde : let d := Datum.nr ⟨2026, 9, 1⟩; let w (t : List (Dag × Nat)) : Grenswerkgever := ⟨1, t, some 100, ⟨0, 3⟩, 80, 0⟩; let mrt := Datum.nr ⟨2026, 3, 1⟩
    (w [(d - 1, 80)]).bijnaDrempel d = true ∧ (w [(d - 1, 79)]).bijnaDrempel d = false ∧ (w [(d - 1, 70), (mrt, 90)]).bijnaDrempel d = true ∧ (w [(d - 1, 70), (mrt - 1, 90)]).bijnaDrempel d = false ∧ (w [(d, 200)]).bijnaDrempel d = false ∧
    (w [(d - 1, 70), (d, 90)]).bijnaDrempel d = false ∧ { w [(d - 1, 200)] with drempel := none }.bijnaDrempel d = false := by decide +kernel

/-- **Elke grond is alleen al genoeg.** Gaat een vennootschap met een derde werknemerscommissarissen naar een land met een kwart, dan moet er worden onderhandeld; naar een land met de helft niet. -/
theorem art2_333k_lid3_gronden : let d := Datum.nr ⟨2026, 9, 1⟩; let w : Grenswerkgever := ⟨1, [(d - 1, 50)], some 100, ⟨1, 3⟩, 50, 50⟩; let g (ws : List Grenswerkgever) (n : Grensniveau) (gelijk : Bool) := grensMedezeggenschapsgronden ws ⟨n, gelijk⟩ d
    g [w] ⟨1, 2⟩ true = [] ∧ g [w] ⟨1, 3⟩ true = [] ∧ g [w] ⟨1, 4⟩ true = [.lagerNiveau] ∧ g [w] ⟨0, 3⟩ true = [.lagerNiveau] ∧ g [w] ⟨0, 0⟩ true = [.lagerNiveau] ∧ g [w] ⟨1, 2⟩ false = [.ongelijkInAndereLidstaten] ∧
    g [{ w with tellingen := [(d - 1, 80)] }] ⟨1, 2⟩ true = [.bijnaDrempel] ∧ g [{ w with niveau := ⟨0, 3⟩ }] ⟨0, 0⟩ true = [] ∧ g [{ w with niveau := ⟨0, 3⟩ }, w] ⟨1, 4⟩ true = [.lagerNiveau] := by decide +kernel

/-! ## De onderhandelingen (art. 2:333k lid 4–9) -/

/-- Art. 2:333k lid 4: de onderhandelingsgroep is ingesteld "zo spoedig mogelijk na de openbaarmaking van het fusievoorstel". `spoedig` is een oordeel. -/
@[artikel "2:333k" 4]
def grensGroepIngesteld (openbaargemaakt : Dag) (ingesteldOp : Option Dag) (spoedig : Bool) : Bool := ingesteldOp.any fun d => decide (openbaargemaakt ≤ d) && spoedig

/-- Waarover de overeenkomst ten minste gaat: de onderdelen van art. 1:18 lid 1 en lid 3 Wet rol werknemers bij Europese rechtspersonen. -/
@[artikel "2:333k" 6]
inductive Grensovereenkomstpunt where
  | lid1a | lid1h | lid1i | lid1j | lid3
  deriving DecidableEq, Repr

/-- De overeenkomst over de medezeggenschap. -/
@[artikel "2:333k" 5, artikel "2:333k" 6]
structure Grensovereenkomst where
  op : Dag
  schriftelijk : Bool
  /-- De vennootschappen die haar sloten, en of de onderhandelingsgroep dat deed. -/
  vennootschappen : List Nat
  onderhandelingsgroep : Bool
  punten : List Grensovereenkomstpunt
  /-- Alleen bij splitsing en omzetting (art. 2:334xx lid 6 en 2:335o lid 6, laatste zin): de werknemers houden "ten minste … dezelfde mate" van invloed. -/
  zelfdeMate : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 5 en 6: de overeenkomst is schriftelijk, van alle vennootschappen en de groep, en regelt wat moet. `zelfdeMateNodig`: bij fusie `false`. -/
@[artikel "2:333k" 5, artikel "2:333k" 6]
def Grensovereenkomst.geldig (o : Grensovereenkomst) (vennootschappen : List Nat) (zelfdeMateNodig : Bool) : Bool :=
  o.schriftelijk && o.onderhandelingsgroep && vennootschappen.all o.vennootschappen.contains && [Grensovereenkomstpunt.lid1a, .lid1h, .lid1i, .lid1j, .lid3].all o.punten.contains && (!zelfdeMateNodig || o.zelfdeMate)

/-- Art. 2:333k lid 7: de laatste dag van de onderhandelingen: "zes maanden" na "de eerste vergadering van de bijzondere onderhandelingsgroep", of de dag tot waarop partijen samen verlengden, "tot ten hoogste één jaar". -/
@[artikel "2:333k" 7]
def grensOnderhandelenTot (eersteVergadering : Dag) (verlengdTot : Option Dag) : Option Dag :=
  (AlgemeneTermijnenwet.einddag eersteVergadering (.maanden 6)).bind fun zes => match verlengdTot with
    | none => some zes
    | some tot => (AlgemeneTermijnenwet.einddag eersteVergadering (.jaren 1)).map fun jaar => max zes (min tot jaar)

/-- **Een halfjaar praten, hooguit een jaar.** De eerste vergadering was op 15 oktober 2026: tot en met 15 april 2027, en met verlenging nooit langer dan 15 oktober 2027. -/
theorem art2_333k_lid7_termijn : let d := Datum.nr ⟨2026, 10, 15⟩; let jaar := Datum.nr ⟨2027, 10, 15⟩
    grensOnderhandelenTot d none = some (Datum.nr ⟨2027, 4, 15⟩) ∧ grensOnderhandelenTot d (some (jaar - 1)) = some (jaar - 1) ∧ grensOnderhandelenTot d (some (jaar + 1)) = some jaar ∧ grensOnderhandelenTot d (some jaar) = some jaar := by decide +kernel

/-- De stemming in de onderhandelingsgroep om niet (verder) te onderhandelen. -/
@[artikel "2:333k" 9]
structure Grensafziening where
  voor : Nat
  /-- "haar aantal leden": alle leden, ook wie er niet is. -/
  leden : Nat
  /-- De werknemers die de voorstemmers vertegenwoordigen, en alle werknemers. -/
  werknemersVoor : Nat
  werknemers : Nat
  /-- Uit hoeveel lidstaten de voorstemmers komen. -/
  lidstaten : Nat
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 9: het besluit is genomen: "een meerderheid van twee derde van haar aantal leden, tevens vertegenwoordigende twee derde van de werknemers en afkomstig uit ten minste twee lidstaten". `lidstaten`: bij splitsing en omzetting vraagt de wet dat
laatste niet (0). -/
@[artikel "2:333k" 9]
def Grensafziening.genomen (s : Grensafziening) (lidstaten : Nat := 2) : Bool :=
  decide (0 < s.voor) && decide (2 * s.leden ≤ 3 * s.voor) && decide (2 * s.werknemers ≤ 3 * s.werknemersVoor) && decide (lidstaten ≤ s.lidstaten)

/-- **Drie keer twee: twee derde van de leden, van twee derde van de werknemers, uit twee lidstaten.** -/
theorem art2_333k_lid9_afzien : let s : Grensafziening := ⟨6, 9, 200, 300, 2⟩
    s.genomen = true ∧ { s with voor := 5 }.genomen = false ∧ { s with werknemersVoor := 199 }.genomen = false ∧ { s with lidstaten := 1 }.genomen = false ∧ { s with lidstaten := 1 }.genomen 0 = true ∧ (Grensafziening.mk 0 0 0 0 2).genomen = false := by decide

/-- **De overeenkomst mist niets.** Zij is schriftelijk, ieder deed mee, en elk verplicht onderwerp staat erin. Bij een fusie hoeven de werknemers niet dezelfde mate van invloed te houden, bij splitsing en omzetting wel. De groep wordt ingesteld als het voorstel
openbaar is, niet ervoor. -/
theorem art2_333k_lid4_6_overeenkomst : let o : Grensovereenkomst := ⟨50, true, [1, 2], true, [.lid1a, .lid1h, .lid1i, .lid1j, .lid3], false⟩
    o.geldig [1, 2] false = true ∧ o.geldig [1, 2, 3] false = false ∧ { o with schriftelijk := false }.geldig [1, 2] false = false ∧ { o with onderhandelingsgroep := false }.geldig [1, 2] false = false ∧ o.geldig [1, 2] true = false ∧
    { o with zelfdeMate := true }.geldig [1, 2] true = true ∧ o.punten.all (fun p => { o with punten := o.punten.filter (· != p) }.geldig [1, 2] false == false) = true ∧
    grensGroepIngesteld 10 (some 10) true = true ∧ grensGroepIngesteld 10 (some 9) true = false ∧ grensGroepIngesteld 10 none true = false ∧ grensGroepIngesteld 10 (some 90) false = false := by decide

/-! ## De uitkomst (art. 2:333k lid 9, 12 en 13) -/

/-- Of een Nederlandse verkrijger opgaaf moet doen dat zij een structuurvennootschap is (art. 2:153 en 2:263). -/
@[artikel "2:333k" 12]
structure Grensstructuur where
  stand : Structuurstand
  grensbedrag : Nat
  vrijstellingen : List Structuurvrijstelling
  isBv : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 12: op de verkrijger rust een "verplichting … tot het doen van opgaaf als bedoeld in artikel 153 en 263". -/
@[artikel "2:333k" 12]
def Grensstructuur.opgaafplicht (s : Grensstructuur) : Bool := art2_153_opgaafplicht s.stand s.grensbedrag s.vrijstellingen s.isBv

/-- Hoe het met de medezeggenschap ging. -/
@[artikel "2:333k" 3, artikel "2:333k" 7, artikel "2:333k" 9, artikel "2:333k" 12, artikel "2:333k" 13]
structure Grensmedezeggenschap where
  /-- De dag waarop het voorstel is neergelegd of openbaar gemaakt (art. 2:314). -/
  neergelegdOp : Dag
  /-- Alle fuserende vennootschappen. -/
  werkgevers : List Grenswerkgever
  recht : Grenszetelrecht
  /-- Lid 4 en 7. `none`: niet ingesteld, of nog niet vergaderd. -/
  groepIngesteldOp : Option Dag
  eersteVergadering : Option Dag
  /-- Partijen besloten "in gezamenlijk overleg" om tot deze dag verder te praten. -/
  verlengdTot : Option Dag
  overeenkomst : Option Grensovereenkomst
  /-- Lid 9: de groep stemde hierover. -/
  afziening : Option Grensafziening
  /-- Lid 12: de vennootschappen waarvan de algemene vergadering besloot "af te zien van het openen van onderhandelingen". -/
  vergaderingenZienAf : List Nat
  /-- Lid 13 onder a: partijen kwamen overeen dat de referentievoorschriften gelden. -/
  referentieAfgesproken : Bool
  /-- Lid 13 onder b: de vennootschappen die met de referentievoorschriften instemmen. -/
  vennootschappenStemmenIn : List Nat
  /-- Lid 13: de groep besloot tot de referentievoorschriften, hoewel minder dan een derde van de werknemers medezeggenschap had. -/
  groepWilReferentie : Bool
  /-- `none`: de verkrijger heeft haar zetel niet in Nederland. -/
  structuur : Option Grensstructuur
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3: de bijzondere procedure is nodig. -/
@[artikel "2:333k" 3]
def Grensmedezeggenschap.procedureNodig (m : Grensmedezeggenschap) : Bool := !(grensMedezeggenschapsgronden m.werkgevers m.recht m.neergelegdOp).isEmpty

/-- Art. 2:333k lid 12, eerste zin: alle algemene vergaderingen zagen van onderhandelingen af, en dat kon: bij "ten minste één van de fuserende vennootschappen" geldt medezeggenschap. -/
@[artikel "2:333k" 12]
def Grensmedezeggenschap.zonderOnderhandelen (m : Grensmedezeggenschap) : Bool := m.werkgevers.any (·.medezeggenschap) && m.werkgevers.all (m.vergaderingenZienAf.contains ·.vennootschap)

/-- Art. 2:333k lid 13, aanhef: er was medezeggenschap voor "ten minste 33 1/3% van het totale aantal werknemers van de fuserende vennootschappen", of voor minder "en de bijzondere onderhandelingsgroep" besluit daartoe. -/
@[artikel "2:333k" 13]
def Grensmedezeggenschap.genoegBestreken (m : Grensmedezeggenschap) : Bool :=
  let bestreken := ((m.werkgevers.filter (·.medezeggenschap)).map (·.bestreken)).sum
  (decide (0 < bestreken) && decide ((m.werkgevers.map (·.werknemers)).sum ≤ 3 * bestreken)) || m.groepWilReferentie

/-- Wat er na de fusie aan medezeggenschap geldt. -/
@[artikel "2:333k" 2, artikel "2:333k" 5, artikel "2:333k" 12, artikel "2:333k" 13]
inductive Grensregime where
  /-- Lid 2 en 9: de regels van de lidstaat waar de verkrijger haar zetel heeft. -/
  | vanZetelstaat
  | overeenkomst
  /-- Lid 12 en 13: de referentievoorschriften van art. 1:31 lid 2 Wet rol werknemers bij Europese rechtspersonen; `ookLid3`: ook die van lid 3. -/
  | referentie (ookLid3 : Bool)
  /-- Er is nog niets vastgesteld. -/
  | open
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 2, 3, 5, 9, 12 en 13: wat er op dag `op` vaststaat. Zonder een onderhandelingsgroep die na het voorstel is ingesteld (lid 4), kan er niets zijn afgesproken of besloten; was zij te laat, dan blijft haar werk wel staan. Lid 13 geldt alleen voor een verkrijger "met haar statutaire zetel in Nederland". -/
@[artikel "2:333k" 2, artikel "2:333k" 3, artikel "2:333k" 5, artikel "2:333k" 9, artikel "2:333k" 12, artikel "2:333k" 13]
def Grensmedezeggenschap.regime (m : Grensmedezeggenschap) (op : Dag) : Grensregime :=
  let alle := m.werkgevers.map (·.vennootschap); let groep := grensGroepIngesteld m.neergelegdOp m.groepIngesteldOp true
  let termijn := if groep then m.eersteVergadering.bind (grensOnderhandelenTot · m.verlengdTot) else none
  let gesloten := m.overeenkomst.any fun o => o.geldig alle false && decide (o.op ≤ op) && termijn.any (o.op ≤ ·)
  if !m.procedureNodig then .vanZetelstaat
  else if m.zonderOnderhandelen then .referentie (m.structuur.all (!·.opgaafplicht))
  else if groep && m.afziening.any (·.genomen) then .vanZetelstaat
  else if gesloten then .overeenkomst
  else if m.structuur.isSome && m.genoegBestreken && ((groep && m.referentieAfgesproken) || (termijn.any (· < op) && alle.all m.vennootschappenStemmenIn.contains)) then .referentie false
  else .open

/-- Voor voorbeelden: vennootschap 1 heeft 200 werknemers zonder medezeggenschap, vennootschap 2 heeft er 100 en een derde van haar commissarissen komt van de werknemers. De verkrijger zit in Nederland, waar dat niet vanzelf zo is. -/
def grensMedezeggenschap : Grensmedezeggenschap :=
  { neergelegdOp := Datum.nr ⟨2026, 9, 1⟩, werkgevers := [⟨1, [], none, ⟨0, 3⟩, 200, 0⟩, ⟨2, [], some 500, ⟨1, 3⟩, 100, 100⟩], recht := ⟨⟨0, 3⟩, true⟩, groepIngesteldOp := some (Datum.nr ⟨2026, 9, 15⟩), eersteVergadering := some (Datum.nr ⟨2026, 10, 15⟩)
    verlengdTot := none, overeenkomst := none, afziening := none, vergaderingenZienAf := [], referentieAfgesproken := false, vennootschappenStemmenIn := [], groepWilReferentie := false
    structuur := some { stand := { vermogen := 0, werknemersInNederland := 300 }, grensbedrag := 16000000, vrijstellingen := [], isBv := false } }

/-- **Praten, afzien of de referentievoorschriften: elke weg heeft zijn eigen uitkomst.** Is er na zes maanden geen overeenkomst, dan gelden de referentievoorschriften alleen als alle vennootschappen daarmee instemmen. Ziet de groep zelf af, dan geldt het gewone recht
van Nederland. Gaat de fusie naar een andere lidstaat, dan regelt lid 13 niets. -/
theorem art2_333k_uitkomsten : let m := grensMedezeggenschap; let apr := Datum.nr ⟨2027, 4, 15⟩; let o : Grensovereenkomst := ⟨apr, true, [1, 2], true, [.lid1a, .lid1h, .lid1i, .lid1j, .lid3], false⟩; let ja := { m with vennootschappenStemmenIn := [1, 2] }
    { m with recht := ⟨⟨1, 3⟩, true⟩ }.regime apr = .vanZetelstaat ∧ m.regime (apr + 1) = .open ∧ ja.regime (apr + 1) = .referentie false ∧ ja.regime apr = .open ∧ { ja with vennootschappenStemmenIn := [1] }.regime (apr + 1) = .open ∧
    { ja with verlengdTot := some (apr + 30) }.regime (apr + 30) = .open ∧ { ja with verlengdTot := some (apr + 30) }.regime (apr + 31) = .referentie false ∧ { m with overeenkomst := some o }.regime apr = .overeenkomst ∧ { m with overeenkomst := some o }.regime (apr - 1) = .open ∧
    { m with overeenkomst := some { o with op := apr + 1 } }.regime (apr + 1) = .open ∧ { m with overeenkomst := some { o with schriftelijk := false } }.regime apr = .open ∧ { ja with afziening := some ⟨6, 9, 200, 300, 2⟩ }.regime (apr + 1) = .vanZetelstaat ∧
    { ja with afziening := some ⟨5, 9, 200, 300, 2⟩ }.regime (apr + 1) = .referentie false ∧ { m with referentieAfgesproken := true }.regime 0 = .referentie false ∧ { ja with structuur := none }.regime (apr + 1) = .open ∧ { ja with eersteVergadering := none }.regime (apr + 1) = .open := by
  decide +kernel

/-- **Zonder onderhandelingsgroep is er geen afspraak.** Ook een groep van voor het voorstel telt niet. -/
theorem art2_333k_lid4_zonderGroep : let apr := Datum.nr ⟨2027, 4, 15⟩; let o : Grensovereenkomst := ⟨apr, true, [1, 2], true, [.lid1a, .lid1h, .lid1i, .lid1j, .lid3], false⟩; let m := { grensMedezeggenschap with groepIngesteldOp := none, vennootschappenStemmenIn := [1, 2] }
    { m with referentieAfgesproken := true }.regime apr = .open ∧ { m with overeenkomst := some o }.regime apr = .open ∧ { m with afziening := some ⟨6, 9, 200, 300, 2⟩ }.regime apr = .open ∧ m.regime (apr + 1) = .open ∧
    { m with referentieAfgesproken := true, groepIngesteldOp := some (m.neergelegdOp - 1) }.regime apr = .open ∧ { m with referentieAfgesproken := true, groepIngesteldOp := some m.neergelegdOp }.regime apr = .referentie false := by decide +kernel

/-- **Een derde van de werknemers is genoeg, iets minder niet**, tenzij de onderhandelingsgroep het toch wil. Honderd van de driehonderd is precies een derde. -/
theorem art2_333k_lid13_derde : let m := { grensMedezeggenschap with referentieAfgesproken := true }; let met (n : Nat) : Grensmedezeggenschap := { m with werkgevers := [⟨1, [], none, ⟨0, 3⟩, n, 0⟩, ⟨2, [], some 500, ⟨1, 3⟩, 100, 100⟩] }
    (met 200).regime 0 = .referentie false ∧ (met 201).regime 0 = .open ∧ { met 201 with groepWilReferentie := true }.regime 0 = .referentie false := by decide +kernel

/-- **Zien alle vergaderingen van onderhandelen af, dan gelden de referentievoorschriften meteen, en die van lid 3 alleen als de verkrijger geen structuurvennootschap is.** Ontbreekt er een vergadering, of heeft geen enkele vennootschap medezeggenschap, dan kan het niet. -/
theorem art2_333k_lid12_afzien : let m := { grensMedezeggenschap with vergaderingenZienAf := [1, 2] }; let s (raden : List WetOpDeOndernemingsraden.Instellingsgrond) : Grensstructuur := { stand := { vermogen := 16000000, raden, werknemersInNederland := 300 }, grensbedrag := 16000000, vrijstellingen := [], isBv := false }
    { m with structuur := some (s ([] : List WetOpDeOndernemingsraden.Instellingsgrond)) }.regime 0 = .referentie true ∧ { m with structuur := some (s [.wet]) }.regime 0 = .referentie false ∧ (s [.wet]).opgaafplicht = true ∧ { m with vergaderingenZienAf := [1] }.regime 0 = .open ∧ { m with structuur := none }.regime 0 = .referentie true ∧
    { m with recht := ⟨⟨0, 3⟩, false⟩, werkgevers := (m.werkgevers.map fun (w : Grenswerkgever) => { w with niveau := ⟨0, 3⟩ }) }.regime 0 = .open := by decide +kernel

/-! ## Statuten, voorbehoud, bescherming en later (art. 2:333k lid 10, 11 en 14–16) -/

/-- Art. 2:333k lid 10: bij een Nederlandse verkrijger is "de uitwerking van de medezeggenschap in de statuten vastgelegd". -/
@[artikel "2:333k" 10]
def Grensregime.inStatutenVastgelegd (r : Grensregime) (verkrijgerNederlands inStatuten : Bool) : Bool := !verkrijgerNederlands || inStatuten || r == .vanZetelstaat || r == .open

/-- Art. 2:333ia lid 1 met 2:333k: de medezeggenschap is op dag `op` vastgesteld: er staat vast wat er geldt, en zo nodig staat het in de statuten. Zonder bijzondere procedure is er niets vast te stellen. -/
@[artikel "2:333ia" 1, artikel "2:333k" 10]
def Grensmedezeggenschap.vastgesteld (m : Grensmedezeggenschap) (inStatuten : Bool) (op : Dag) : Bool := m.regime op != .open && (m.regime op).inStatutenVastgelegd m.structuur.isSome inStatuten

/-- Art. 2:333k lid 11: de algemene vergadering verbond aan haar besluit de voorwaarde dat zij de regelingen goedkeurt. -/
@[artikel "2:333k" 11]
structure Grensvoorbehoud where
  goedgekeurdOp : Option Dag
  /-- Bij de goedkeuring gaf zij machtiging om de statuten aan te passen. -/
  machtiging : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 11, eerste zin: de voorwaarde staat het besluit op dag `op` niet in de weg. `none`: er is geen voorbehoud gemaakt. -/
@[artikel "2:333k" 11]
def grensVoorbehoudVervuld (v : Option Grensvoorbehoud) (op : Dag) : Bool := v.all fun v => v.goedgekeurdOp.any (· ≤ op)

/-- Art. 2:333k lid 11, tweede zin: wie gemachtigd is, mag de statuten veranderen: alleen voor wat "nodig" is om de medezeggenschap vast te leggen, en pas na de goedkeuring. -/
@[artikel "2:333k" 11]
def Grensvoorbehoud.magStatutenAanpassen (v : Grensvoorbehoud) (nodigVoorMedezeggenschap : Bool) : Bool := v.goedgekeurdOp.isSome && v.machtiging && nodigVoorMedezeggenschap

/-- **De aandeelhouders kunnen het laatste woord houden over de medezeggenschap.** Zonder voorbehoud staat niets in de weg; met voorbehoud pas na de goedkeuring. Wat is afgesproken, moet in Nederland in de statuten. -/
theorem art2_333k_lid10_11 : let v : Grensvoorbehoud := ⟨some 10, true⟩; let m := { grensMedezeggenschap with referentieAfgesproken := true }
    grensVoorbehoudVervuld none 5 = true ∧ grensVoorbehoudVervuld (some v) 10 = true ∧ grensVoorbehoudVervuld (some v) 9 = false ∧ grensVoorbehoudVervuld (some ⟨none, true⟩) 99 = false ∧
    v.magStatutenAanpassen true = true ∧ v.magStatutenAanpassen false = false ∧ (Grensvoorbehoud.mk none true).magStatutenAanpassen true = false ∧ (Grensvoorbehoud.mk (some 10) false).magStatutenAanpassen true = false ∧
    m.vastgesteld true 0 = true ∧ m.vastgesteld false 0 = false ∧ grensMedezeggenschap.vastgesteld true 0 = false ∧ { m with recht := ⟨⟨1, 3⟩, true⟩ }.vastgesteld false 0 = true ∧ (Grensregime.overeenkomst).inStatutenVastgelegd false false = true ∧
    (Grensregime.overeenkomst).inStatutenVastgelegd true false = false := by decide +kernel

/-- Art. 2:333k lid 14 met 7:670 lid 4, 10 onder a en 12: de werkgever kan de arbeidsovereenkomst van een lid van de onderhandelingsgroep of van een werknemersvertegenwoordiger niet opzeggen. Die leden gaan over de Europese vennootschap en gelden hier "van
overeenkomstige toepassing". `tijd`: van wanneer tot wanneer hij die rol had. -/
@[artikel "2:333k" 14]
def grensOpzegverbod (rol : Europeserol) (tijd : Beschermingstijd) (op : Dag) : Bool := let band : Medezeggenschapsband := { plaats := .europees .se rol, tijd }; band.lid4 op || band.lid10 op

/-- **Wie voor de collega's onderhandelt, kan daarna nog twee jaar niet worden ontslagen.** Een werknemer die commissaris werd, is alleen beschermd zolang hij dat is. -/
theorem art2_333k_lid14_ontslag : let van := Datum.nr ⟨2026, 9, 15⟩; let tot := Datum.nr ⟨2027, 4, 15⟩; let t : Beschermingstijd := ⟨van, some tot⟩
    grensOpzegverbod .onderhandelaar t tot = true ∧ grensOpzegverbod .onderhandelaar t (Datum.nr ⟨2029, 4, 15⟩) = true ∧ grensOpzegverbod .onderhandelaar t (Datum.nr ⟨2029, 4, 16⟩) = false ∧ grensOpzegverbod .onderhandelaar t (van - 1) = false ∧
    grensOpzegverbod .inVennootschapsorgaan t tot = true ∧ grensOpzegverbod .inVennootschapsorgaan t (tot + 1) = false := by decide +kernel

/-- Art. 2:333k lid 15: een volgende omzetting, fusie of splitsing op dag `op`, in Nederland of over de grens, valt "binnen vier jaar na het van kracht worden van de fusie". Dan zijn lid 1–14 opnieuw van toepassing. -/
@[artikel "2:333k" 15]
def grensOpnieuwOnderhandelen (vanKracht op : Dag) : Bool := decide (vanKracht ≤ op) && (AlgemeneTermijnenwet.einddag vanKracht (.jaren 4)).any (op ≤ ·)

/-- **Vier jaar lang kan een volgende fusie, ook een gewone Nederlandse, de medezeggenschap niet ongemerkt wegnemen.** Werkte de fusie op 29 februari 2028, dan is 29 februari 2032 de laatste dag. -/
theorem art2_333k_lid15_vierJaar : let d := Datum.nr ⟨2028, 2, 29⟩; let e := Datum.nr ⟨2032, 2, 29⟩
    grensOpnieuwOnderhandelen d e = true ∧ grensOpnieuwOnderhandelen d (e + 1) = false ∧ grensOpnieuwOnderhandelen d d = true ∧ grensOpnieuwOnderhandelen d (d - 1) = false := by decide +kernel

/-- Aan wie de vennootschap iets over de medezeggenschap meedeelt. -/
@[artikel "2:333k" 16]
inductive Grenswerknemerskring where
  | vertegenwoordigers | werknemers
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 16: wat de vennootschap aan wie meedeelde. -/
@[artikel "2:333k" 16]
structure Grensmededeling where
  /-- Of zij voor de referentievoorschriften of voor een onderhandelingsgroep koos: aan wie zij dat zei. -/
  keuzeAan : List Grenswerknemerskring
  /-- Wie "onverwijld" (oordeel) de resultaten van de onderhandelingen hoorde. -/
  resultaatAan : List Grenswerknemerskring
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 16: de vennootschap deelde haar keuze mee, en als er is onderhandeld ook de resultaten: aan de vertegenwoordigers, "dan wel, bij het ontbreken daarvan", aan de werknemers zelf. `keuzeNodig`: bij splitsing en omzetting vraagt de wet alleen de
resultaten (`false`). -/
@[artikel "2:333k" 16]
def Grensmededeling.inOrde (x : Grensmededeling) (heeftVertegenwoordigers onderhandeld : Bool) (keuzeNodig : Bool := true) : Bool :=
  let wie := if heeftVertegenwoordigers then Grenswerknemerskring.vertegenwoordigers else .werknemers
  (!keuzeNodig || x.keuzeAan.contains wie) && (!onderhandeld || x.resultaatAan.contains wie)

/-- **Eerst de keuze, dan de uitslag, en rechtstreeks aan de werknemers als zij geen vertegenwoordigers hebben.** -/
theorem art2_333k_lid16_mededelen : let v := Grenswerknemerskring.vertegenwoordigers; let w := Grenswerknemerskring.werknemers
    (Grensmededeling.mk [v] [v]).inOrde true true = true ∧ (Grensmededeling.mk [v] [v]).inOrde false true = false ∧ (Grensmededeling.mk [w] [w]).inOrde false true = true ∧ (Grensmededeling.mk [w] [w]).inOrde true true = false ∧ (Grensmededeling.mk [v] []).inOrde true true = false ∧
    (Grensmededeling.mk [v] []).inOrde true false = true ∧ (Grensmededeling.mk [] [v]).inOrde true true = false ∧ (Grensmededeling.mk [] [v]).inOrde true true false = true := by decide

end Wetgeving.BurgerlijkWetboek
