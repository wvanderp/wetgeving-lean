import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Grensoverschrijdend
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvInbreng
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OpzegverbodMedezeggenschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting over de grens delen (3): medezeggenschap (art. 2:333k)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Het gaat om invloed van werknemers op de samenstelling van de raad van commissarissen of het bestuur na de fusie. Splitsing (art. 2:334xx) en omzetting (art. 2:335o) hebben bijna dezelfde zestien leden; waar zij in een getal of een eis verschillen, is dat een argument.

**Wat uit een andere regeling komt.** De Wet rol werknemers bij Europese rechtspersonen (hierna Wrw, BWBR0018115, toestand 1 januari 2022) heeft geen eigen map in Lean. Wat art. 2:333k uit haar van toepassing verklaart, staat hier als regel van art. 2:333k, met het
artikel van de Wrw in de docstring. Van art. 12 lid 2–4 van verordening (EG) 2157/2001 is de tekst gelezen bij het Publicatiebureau van de Europese Unie (PbEG 2001, L 294; 1 januari 2027).

**Wat zonder regel blijft.**
- Hoe de onderhandelingen gaan als de verkrijger haar zetel in een andere lidstaat krijgt: art. 1:7 Wrw verklaart Nederlands recht alleen van toepassing bij een zetel in Nederland. Dan wordt hier niet getoetst hoe de groep is samengesteld; wat er na de fusie geldt, beslist dat andere recht.
- Art. 1:8 lid 2, 4 en 5 Wrw (overzichten en bekendmaking) en art. 1:10 Wrw (wie de leden kiest: ondernemingsraden, of de werknemers zelf) gaan over hoe de leden worden aangewezen. Wie lid is en wie hij vertegenwoordigt, is hier een feit. Van art. 1:9 Wrw is alleen het aantal leden per
  lidstaat uitgewerkt, met het plafond voor extra leden (lid 1–3), en niet wie de extra zetels krijgt (lid 4–6) of hoe tussentijds wordt herverdeeld (lid 7).
- Art. 1:4 Wrw (loon tijdens vergaderingen, geheimhouding, geen benadeling) regelt de arbeidsverhouding van de leden en verandert niets aan de fusie. Art. 1:11 lid 2 (gelegenheid voor overleg vooraf) ook niet.
- Art. 1:6 lid 3 Wrw zegt dat andere rechten van werknemers blijven bestaan. Daarom zet `Grensregime.raden` alleen de rechten van lid 2 opzij.
- Art. 12 lid 3 van de verordening gaat over lidstaten die de referentievoorschriften bij een fusie hebben uitgesloten. Nederland heeft ze in lid 13 juist opgenomen.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333k lid 1 met 1:1 Wrw: ook het recht "aanbevelingen te doen of bezwaar te maken" is medezeggenschap, en telt even zwaar als kiezen of benoemen. Andere lezing: alleen het getal telt even zwaar, maar kiezen is meer.
- Art. 2:333k lid 3 onder a: "een gemiddeld aantal werknemers … van vier vijfde van de toepasselijke drempel" is ten minste vier vijfde. Andere lezing: precies vier vijfde; dan zou een groter bedrijf er buiten vallen.
- Art. 2:333k lid 3 onder a: het gemiddelde is dat van de tellingen in die zes maanden. Andere lezing: gewogen naar hoe lang elk aantal duurde. Is er niet geteld, dan is deze grond onbekend, en dat is iets anders dan afwezig.
- Art. 2:333k lid 3 onder b: het niveau is het aandeel van de werknemersleden in het orgaan, in de commissies en in het leidinggevende orgaan, elk apart. Andere lezing: "het werknemersaantal" is het aantal zetels; dan is één van de twintig evenveel als één van de drie.
- Art. 2:333k lid 3 onder c staat op zichzelf ("of"): geeft het recht van de verkrijger werknemers van buitenlandse vestigingen niet dezelfde rechten, dan is de procedure nodig, ook als geen van de vennootschappen medezeggenschap kent. Andere lezing: alleen als er iets te
  verliezen is.
- Art. 2:333k lid 3 met art. 12 lid 2 van de verordening: ook als "de termijn is verstreken voor onderhandelingen … zonder dat er een overeenkomst is gesloten", kan worden ingeschreven. Stemmen de vennootschappen dan niet met de referentievoorschriften in, dan zegt de wet niet wat er geldt
  (`Grensregime.termijnVerstreken`). Andere lezing: dan kan de fusie niet doorgaan, want er zijn geen regelingen "vastgesteld" (art. 2:333ia lid 1).
- Art. 2:333k lid 7: verlengen kan alleen zolang de zes maanden nog lopen. Andere lezing: ook daarna, binnen het jaar.
- Art. 2:333k lid 9: "een meerderheid van twee derde" is ten minste twee derde. Andere lezing: meer dan twee derde. De groep kan afzien zolang de termijn loopt en er niets is afgesproken; daarna zijn er geen onderhandelingen om te beëindigen.
- Art. 2:333k lid 10: er is alleen iets vast te leggen als er een overeenkomst is of de referentievoorschriften gelden. Andere lezing: de statuten zeggen er altijd iets over.
- Art. 2:333k lid 11: de goedkeuring gaat over regelingen die al vaststaan. Andere lezing: zij kan vooraf.
- Art. 2:333k lid 12: alle fuserende vennootschappen moeten dit besluiten, want het gaat om "De algemene vergadering van elke fuserende vennootschap". Andere lezing: één vergadering is genoeg. Het kan tot en met de dag van de eerste vergadering met de groep: daarna zijn de onderhandelingen
  al geopend.
- Art. 2:333k lid 13: "33 1/3%" is precies een derde. Was er nergens medezeggenschap, dan is er niets om over te nemen en kan ook de groep er niet toe besluiten. Andere lezing: nul is ook "minder dan 33 1/3%".
- Art. 2:333k lid 14 met 1:6 lid 2 Wrw: de rechten van de ondernemingsraad bij de benoeming van commissarissen vervallen alleen als er een overeenkomst is of de referentievoorschriften gelden. Andere lezing: altijd als lid 3 geldt, ook als er niets voor in de plaats komt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer er onderhandeld moet worden (art. 2:333k lid 1–3) -/

/-- Medezeggenschap in één orgaan of commissie. -/
@[artikel "2:333k" 1, artikel "2:333k" 3]
structure Grensniveau where
  /-- Art. 1:1 Wrw onder 1°: de leden die werknemers of hun raad "kiezen of … benoemen". -/
  gekozen : Nat
  /-- Onder 2°: de andere leden voor wie zij "aanbevelingen … doen of bezwaar … maken". -/
  aanbevolen : Nat
  leden : Nat
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 1 met 1:1 lid 1 Wrw: het aantal leden waarop werknemers invloed hebben, door te kiezen of door aan te bevelen. -/
@[artikel "2:333k" 1]
def Grensniveau.vanWerknemers (n : Grensniveau) : Nat := n.gekozen + n.aanbevolen

/-- Art. 2:333k lid 3 onder b: niveau `a` is ten minste "hetzelfde niveau" als `b`, "gemeten naar het werknemersaantal". Zonder werknemers in `b` is elk niveau genoeg. -/
@[artikel "2:333k" 3]
def Grensniveau.tenMinste (a b : Grensniveau) : Bool := b.vanWerknemers == 0 || (decide (0 < a.leden) && decide (b.vanWerknemers * a.leden ≤ a.vanWerknemers * b.leden))

/-- Medezeggenschap in een vennootschap, per plek die lid 3 onder b noemt. -/
@[artikel "2:333k" 3]
structure Grenszeggenschap where
  /-- "in het toezichthoudend of het bestuursorgaan". -/
  orgaan : Grensniveau
  /-- "in de commissies van die organen". -/
  commissies : Grensniveau
  /-- "in het leidinggevende orgaan dat verantwoordelijk is voor de winstbepalende entiteiten". -/
  leiding : Grensniveau
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3 onder b: op elke plek ten minste hetzelfde niveau. -/
@[artikel "2:333k" 3]
def Grenszeggenschap.tenMinste (a b : Grenszeggenschap) : Bool := a.orgaan.tenMinste b.orgaan && a.commissies.tenMinste b.commissies && a.leiding.tenMinste b.leiding

/-- Voor voorbeelden: werknemers kiezen zoveel van de leden van het toezichthoudend orgaan, en verder niets. -/
def grensOrgaan (gekozen leden : Nat) : Grenszeggenschap := ⟨⟨gekozen, 0, leden⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

/-- Een fuserende vennootschap als werkgever. -/
@[artikel "2:333k" 3, artikel "2:333k" 12, artikel "2:333k" 13]
structure Grenswerkgever where
  vennootschap : Nat
  /-- Tellingen van het aantal werknemers, met hun dag. -/
  tellingen : List (Dag × Nat)
  /-- "de toepasselijke drempel inzake werknemersmedezeggenschap" in haar eigen nationale recht. `none`: dat kent er geen. -/
  drempel : Option Nat
  /-- De regelingen die er nu gelden. Nul van de werknemers: er zijn er geen. -/
  niveau : Grenszeggenschap
  /-- Lid 13: haar werknemers, en hoeveel daarvan onder die regelingen vallen. -/
  werknemers : Nat
  bestreken : Nat
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 1 met 1:1 lid 1 Wrw: op deze vennootschap zijn "regelingen met betrekking tot medezeggenschap van toepassing": werknemers hebben invloed op leden "van het toezichthoudend of het bestuursorgaan". -/
@[artikel "2:333k" 1, artikel "2:333k" 12]
def Grenswerkgever.medezeggenschap (w : Grenswerkgever) : Bool := decide (0 < w.niveau.orgaan.vanWerknemers)

/-- Art. 2:333k lid 3 onder a: in "de zes maanden voorafgaand aan de datum van neerlegging" werkten er gemiddeld ten minste vier vijfde van de drempel. `none`: in die maanden is niet geteld, dus is dit niet bekend. -/
@[artikel "2:333k" 3]
def Grenswerkgever.bijnaDrempel (w : Grenswerkgever) (neergelegd : Dag) : Option Bool := match w.drempel with
  | none => some false
  | some d =>
    let t := (w.tellingen.filter fun (d, _) => decide (Kalender.maandenEerder neergelegd 6 ≤ d ∧ d < neergelegd)).map (·.2)
    if t.isEmpty then none else some (decide (4 * d * t.length ≤ 5 * t.sum))

/-- Wat het recht van de lidstaat van de verkrijger over medezeggenschap zegt. -/
@[artikel "2:333k" 2, artikel "2:333k" 3]
structure Grenszetelrecht where
  niveau : Grenszeggenschap
  /-- Onder c: "werknemers van in andere lidstaten gelegen vestigingen" hebben "hetzelfde recht". -/
  gelijkInAndereLidstaten : Bool
  deriving DecidableEq, Repr

/-- De drie gronden van art. 2:333k lid 3. -/
@[artikel "2:333k" 3]
inductive Grensmedezeggenschapsgrond where
  | bijnaDrempel | lagerNiveau | ongelijkInAndereLidstaten
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3 onder a–c: welke gronden zich zeker voordoen. Is er een, dan wordt de medezeggenschap geregeld volgens art. 12 lid 2–4 van verordening (EG) 2157/2001 en "de leden vier tot en met veertien en lid zestien". Anders geldt lid 2. -/
@[artikel "2:333k" 2, artikel "2:333k" 3]
def grensMedezeggenschapsgronden (ws : List Grenswerkgever) (recht : Grenszetelrecht) (neergelegd : Dag) : List Grensmedezeggenschapsgrond :=
  (if ws.any (·.bijnaDrempel neergelegd == some true) then [.bijnaDrempel] else []) ++ (if ws.all (recht.niveau.tenMinste ·.niveau) then [] else [.lagerNiveau]) ++ if recht.gelijkInAndereLidstaten then [] else [.ongelijkInAndereLidstaten]

/-- Art. 2:333k lid 3: de bijzondere procedure is nodig. `none`: geen grond staat vast, maar van een vennootschap met een drempel is het aantal werknemers niet bekend. -/
@[artikel "2:333k" 3]
def grensProcedureNodig (ws : List Grenswerkgever) (recht : Grenszetelrecht) (neergelegd : Dag) : Option Bool :=
  if !(grensMedezeggenschapsgronden ws recht neergelegd).isEmpty then some true else if ws.any (·.bijnaDrempel neergelegd == none) then none else some false

/-- **Tachtig werknemers zijn genoeg als de drempel honderd is, 79 niet.** Het gaat om het gemiddelde over zes maanden: wat daarvoor of erna is geteld, doet niet mee. Kent het recht geen drempel, dan is deze grond er niet. Is er niet geteld, dan is het niet bekend. -/
theorem art2_333k_lid3a_vierVijfde : let d := Datum.nr ⟨2026, 9, 1⟩; let w (t : List (Dag × Nat)) : Grenswerkgever := ⟨1, t, some 100, grensOrgaan 0 3, 80, 0⟩; let mrt := Datum.nr ⟨2026, 3, 1⟩
    (w [(d - 1, 80)]).bijnaDrempel d = some true ∧ (w [(d - 1, 79)]).bijnaDrempel d = some false ∧ (w [(d - 1, 70), (mrt, 90)]).bijnaDrempel d = some true ∧ (w [(d - 1, 70), (mrt - 1, 90)]).bijnaDrempel d = some false ∧ (w [(d, 200)]).bijnaDrempel d = none ∧
    (w [(d - 1, 70), (d, 90)]).bijnaDrempel d = some false ∧ { w [(d - 1, 200)] with drempel := none }.bijnaDrempel d = some false ∧ (w []).bijnaDrempel d = none ∧
    grensProcedureNodig [w []] ⟨grensOrgaan 0 3, true⟩ d = none ∧ grensProcedureNodig [w []] ⟨grensOrgaan 0 3, false⟩ d = some true ∧ grensProcedureNodig [w [(d - 1, 79)]] ⟨grensOrgaan 0 3, true⟩ d = some false := by decide +kernel

/-- **Elke grond is alleen al genoeg.** Gaat een vennootschap met een derde werknemerscommissarissen naar een land met een kwart, dan moet er worden onderhandeld; naar een land met de helft niet. -/
theorem art2_333k_lid3_gronden : let d := Datum.nr ⟨2026, 9, 1⟩; let w : Grenswerkgever := ⟨1, [(d - 1, 50)], some 100, grensOrgaan 1 3, 50, 50⟩; let g (ws : List Grenswerkgever) (n l : Nat) (gelijk : Bool) := grensMedezeggenschapsgronden ws ⟨grensOrgaan n l, gelijk⟩ d
    g [w] 1 2 true = [] ∧ g [w] 1 3 true = [] ∧ g [w] 1 4 true = [.lagerNiveau] ∧ g [w] 0 3 true = [.lagerNiveau] ∧ g [w] 0 0 true = [.lagerNiveau] ∧ g [w] 1 2 false = [.ongelijkInAndereLidstaten] ∧
    g [{ w with tellingen := [(d - 1, 80)] }] 1 2 true = [.bijnaDrempel] ∧ g [{ w with niveau := grensOrgaan 0 3 }] 0 0 true = [] ∧ g [{ w with niveau := grensOrgaan 0 3 }, w] 1 4 true = [.lagerNiveau] := by decide +kernel

/-- **Mogen werknemers een commissaris alleen aanbevelen, dan is dat ook medezeggenschap. En wie in een commissie of in de leiding meebeslist, verliest dat niet ongemerkt.** -/
theorem art2_333k_lid1_3b_plekken : let drie : Grensniveau := ⟨0, 1, 3⟩; let niets : Grensniveau := ⟨0, 0, 0⟩; let w (z : Grenszeggenschap) : Grenswerkgever := ⟨1, [], none, z, 50, 50⟩; let g (z : Grenszeggenschap) := grensMedezeggenschapsgronden [w z] ⟨grensOrgaan 1 3, true⟩ 0
    (w ⟨drie, niets, niets⟩).medezeggenschap = true ∧ (w (grensOrgaan 1 3)).medezeggenschap = true ∧ (w ⟨⟨0, 0, 3⟩, niets, niets⟩).medezeggenschap = false ∧ g ⟨drie, niets, niets⟩ = [] ∧ g ⟨⟨1, 1, 3⟩, niets, niets⟩ = [.lagerNiveau] ∧
    g ⟨drie, drie, niets⟩ = [.lagerNiveau] ∧ g ⟨drie, niets, drie⟩ = [.lagerNiveau] := by decide +kernel

/-! ## De onderhandelingsgroep (art. 2:333k lid 4, 8 en 9) -/

/-- Art. 2:333k lid 4: de onderhandelingsgroep is ingesteld "zo spoedig mogelijk na de openbaarmaking van het fusievoorstel". `spoedig` is een oordeel. -/
@[artikel "2:333k" 4]
def grensGroepIngesteld (openbaargemaakt : Dag) (ingesteldOp : Option Dag) (spoedig : Bool) : Bool := ingesteldOp.any fun d => decide (openbaargemaakt ≤ d) && spoedig

/-- Een lid van de onderhandelingsgroep: uit welke lidstaat, en hoeveel werknemers het vertegenwoordigt (art. 1:8 lid 5 Wrw). -/
@[artikel "2:333k" 4]
structure Grensgroepslid where
  nummer : Nat
  lidstaat : String
  werknemers : Nat
  deriving DecidableEq, Repr

/-- De bijzondere onderhandelingsgroep. -/
@[artikel "2:333k" 4, artikel "2:333k" 7]
structure Grensonderhandelingsgroep where
  ingesteldOp : Dag
  leden : List Grensgroepslid
  /-- Art. 1:8 lid 2 Wrw: hoeveel werknemers de fuserende vennootschappen en hun betrokken dochters en vestigingen in elke lidstaat hebben. -/
  werknemersPerLidstaat : List (String × Nat)
  /-- De dag van "de eerste vergadering". `none`: nog niet vergaderd. -/
  eersteVergadering : Option Dag
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 4 met 1:9 lid 1 Wrw: een lidstaat met zoveel van alle werknemers krijgt een lid "voor elke 10%, of een deel daarvan". -/
@[artikel "2:333k" 4]
def grensGroepszetels (werknemers totaal : Nat) : Nat := (10 * werknemers + totaal - 1) / totaal

/-- Art. 2:333k lid 4 met 1:9 lid 1, 3 en 8 Wrw: de groep is goed samengesteld: uit elke lidstaat genoeg leden, die samen alle werknemers daar vertegenwoordigen, en "ten hoogste 20%" extra leden. Anders "neemt de bijzondere onderhandelingsgroep geen besluiten". `extra`: bij splitsing en
omzetting zijn er geen extra leden. -/
@[artikel "2:333k" 4]
def Grensonderhandelingsgroep.samengesteld (g : Grensonderhandelingsgroep) (extra : Bool := true) : Bool :=
  let totaal := (g.werknemersPerLidstaat.map (·.2)).sum; let basis := (g.werknemersPerLidstaat.map fun (_, n) => grensGroepszetels n totaal).sum
  decide (0 < totaal) && g.werknemersPerLidstaat.all (fun (l, n) => let uit := g.leden.filter (·.lidstaat == l); decide (grensGroepszetels n totaal ≤ uit.length) && (uit.map (·.werknemers)).sum == n) &&
    g.leden.all (fun x => g.werknemersPerLidstaat.any (·.1 == x.lidstaat)) && decide (g.leden.length ≤ basis + if extra then basis / 5 else 0)

/-- Een stemming in de onderhandelingsgroep, geteld. -/
@[artikel "2:333k" 8, artikel "2:333k" 9]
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

/-- Art. 2:333k lid 9, en lid 8 met 1:14 lid 3 Wrw: het besluit is genomen: "een meerderheid van twee derde van haar aantal leden, tevens vertegenwoordigende twee derde van de werknemers en afkomstig uit ten minste twee lidstaten". `lidstaten`: bij splitsing en omzetting vraagt de wet dat
laatste niet (0). -/
@[artikel "2:333k" 9, artikel "2:333k" 8]
def Grensafziening.genomen (s : Grensafziening) (lidstaten : Nat := 2) : Bool :=
  decide (0 < s.voor) && decide (2 * s.leden ≤ 3 * s.voor) && decide (2 * s.werknemers ≤ 3 * s.werknemersVoor) && decide (lidstaten ≤ s.lidstaten)

/-- Art. 2:333k lid 8 met 1:14 lid 2 Wrw: een gewoon besluit: "volstrekte meerderheid van haar aantal leden, tevens vertegenwoordigende de volstrekte meerderheid van de werknemers". -/
@[artikel "2:333k" 8]
def Grensafziening.volstrekt (s : Grensafziening) : Bool := decide (s.leden < 2 * s.voor) && decide (s.werknemers < 2 * s.werknemersVoor)

/-- Een besluit van de groep: wanneer, en welke leden voor stemden. -/
@[artikel "2:333k" 8]
structure Grensgroepsbesluit where
  op : Dag
  voor : List Nat
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 8 met 1:14 lid 1 Wrw: "Ieder lid … heeft één stem". De rest van de telling volgt uit wie de leden zijn. -/
@[artikel "2:333k" 8]
def Grensonderhandelingsgroep.stemming (g : Grensonderhandelingsgroep) (b : Grensgroepsbesluit) : Grensafziening :=
  let v := g.leden.filter (b.voor.contains ·.nummer)
  { voor := v.length, leden := g.leden.length, werknemersVoor := (v.map (·.werknemers)).sum, werknemers := (g.leden.map (·.werknemers)).sum, lidstaten := (v.map (·.lidstaat)).eraseDups.length }

/-- **Drie keer twee: twee derde van de leden, van twee derde van de werknemers, uit twee lidstaten.** Voor een gewoon besluit is meer dan de helft van de leden genoeg, als zij ook meer dan de helft van de werknemers vertegenwoordigen. -/
theorem art2_333k_lid9_afzien : let s : Grensafziening := ⟨6, 9, 200, 300, 2⟩; let h : Grensafziening := ⟨5, 9, 151, 300, 1⟩
    s.genomen = true ∧ { s with voor := 5 }.genomen = false ∧ { s with werknemersVoor := 199 }.genomen = false ∧ { s with lidstaten := 1 }.genomen = false ∧ { s with lidstaten := 1 }.genomen 0 = true ∧ (Grensafziening.mk 0 0 0 0 2).genomen = false ∧
    h.volstrekt = true ∧ { h with leden := 10 }.volstrekt = false ∧ { h with werknemersVoor := 150 }.volstrekt = false ∧ h.genomen = false := by decide

/-- Voor voorbeelden: een groep voor 200 werknemers in Duitsland (lid 1–7) en 100 in Nederland (lid 8–11). -/
def grensGroep (ingesteldOp : Dag) (eersteVergadering : Option Dag) : Grensonderhandelingsgroep :=
  { ingesteldOp, eersteVergadering, werknemersPerLidstaat := [("Duitsland", 200), ("Nederland", 100)]
    leden := [⟨1, "Duitsland", 20⟩, ⟨2, "Duitsland", 30⟩, ⟨3, "Duitsland", 30⟩, ⟨4, "Duitsland", 30⟩, ⟨5, "Duitsland", 30⟩, ⟨6, "Duitsland", 30⟩, ⟨7, "Duitsland", 30⟩, ⟨8, "Nederland", 25⟩, ⟨9, "Nederland", 25⟩, ⟨10, "Nederland", 25⟩, ⟨11, "Nederland", 25⟩] }

/-- **Een derde van de werknemers geeft vier zetels, want een begonnen tiende telt mee.** Ontbreekt er een lid uit Nederland, dan kan de groep niets besluiten. Er mogen er bij elf hooguit twee bij. -/
theorem art2_333k_lid4_samenstelling : let g := grensGroep 0 none; let bij (n : Nat) := { g with leden := g.leden ++ (List.range n).map fun i => Grensgroepslid.mk (12 + i) "Duitsland" 0 }; let tien (l : List Grensgroepslid) := { g with leden := g.leden.take 10 ++ l }
    grensGroepszetels 100 300 = 4 ∧ grensGroepszetels 200 300 = 7 ∧ grensGroepszetels 30 300 = 1 ∧ grensGroepszetels 31 300 = 2 ∧ grensGroepszetels 0 300 = 0 ∧ g.samengesteld = true ∧ (tien []).samengesteld = false ∧ (bij 2).samengesteld = true ∧ (bij 3).samengesteld = false ∧
    (bij 1).samengesteld false = false ∧ (tien [⟨11, "Nederland", 24⟩]).samengesteld = false ∧ (tien [⟨11, "Nederland", 25⟩, ⟨12, "België", 0⟩]).samengesteld = false ∧ { g with leden := [], werknemersPerLidstaat := [] }.samengesteld = false ∧
    g.stemming ⟨0, [1, 2, 3, 4, 5, 6, 7, 8]⟩ = ⟨8, 11, 225, 300, 2⟩ ∧ g.stemming ⟨0, [1, 2, 3, 4, 5, 6, 7]⟩ = ⟨7, 11, 200, 300, 1⟩ := by decide

/-- Art. 2:333k lid 4 en 5 met 1:12 en 1:26 lid 3 Wrw: de vennootschappen moeten de groep deze gegevens geven: zij zijn "noodzakelijk … bij de onderhandelingen", en het geven zou een vennootschap niet "ernstig … belemmeren dan wel schaden" (oordelen). Geheimhouding opleggen kan "indien daarvoor een
redelijke grond bestaat". Uitkomst: (geven moet, geheimhouding mag). -/
@[artikel "2:333k" 4, artikel "2:333k" 5]
def grensInformatieVoorGroep (noodzakelijk ernstigSchadelijk redelijkeGrondGeheim : Bool) : Bool × Bool := (noodzakelijk && !ernstigSchadelijk, redelijkeGrondGeheim)

/-- Kosten van de onderhandelingsgroep. -/
@[artikel "2:333k" 4]
inductive Grensgroepskosten where
  | gewoon
  /-- Art. 1:16 lid 3 Wrw: "bijstand door deskundigen of … het voeren van rechtsgedingen", en of de vennootschappen "vooraf" van de kosten wisten. -/
  | deskundigenOfProces (voorafGemeld : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 4 met 1:16 lid 3 Wrw: wat de vennootschappen van deze kosten betalen: alles wat "redelijkerwijze noodzakelijk" is (oordeel), maar deskundigen en processen alleen als het vooraf is gezegd. -/
@[artikel "2:333k" 4]
def Grensgroepskosten.voorVennootschappen (k : Grensgroepskosten) (noodzakelijk : Bool) (bedrag : Nat) : Nat := if noodzakelijk && (match k with | .gewoon => true | .deskundigenOfProces gemeld => gemeld) then bedrag else 0

/-- Wat iemand aan de ondernemingskamer vraagt (art. 1:5 Wrw). -/
@[artikel "2:333k" 14]
inductive Grensgroepsverzoek where
  /-- Lid 1: dat iemand zich aan de regels of de overeenkomst houdt. -/
  | naleving
  /-- Lid 2: opgelegde geheimhouding opheffen, of geweigerde informatie alsnog krijgen. -/
  | geheimhoudingOpheffen | informatieAlsnog
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 14 met 1:5 Wrw: deze verzoeker kan dit aan de ondernemingskamer vragen: naleving "Iedere belanghebbende", de rest alleen de groep of haar leden. `inProceskosten`: wat hij van de proceskosten van de ander kan moeten betalen; de groep nooit bij een verzoek om naleving. -/
@[artikel "2:333k" 14]
def Grensgroepsverzoek.mag (v : Grensgroepsverzoek) (doorGroepOfLid belanghebbende : Bool) : Bool := match v with
  | .naleving => doorGroepOfLid || belanghebbende
  | .geheimhoudingOpheffen | .informatieAlsnog => doorGroepOfLid

@[inherit_doc Grensgroepsverzoek.mag, artikel "2:333k" 14]
def Grensgroepsverzoek.inProceskosten (v : Grensgroepsverzoek) (doorGroepOfLid : Bool) (kosten : Nat) : Nat := if doorGroepOfLid && v == .naleving then 0 else kosten

/-- **De groep krijgt wat zij nodig heeft, en kan naar de rechter als het wordt geweigerd.** Informatie die de vennootschap ernstig schaadt, hoeft niet. Een deskundige die pas achteraf wordt gemeld, betaalt de groep zelf. -/
theorem art2_333k_lid4_5_14_hulp : grensInformatieVoorGroep true false false = (true, false) ∧ grensInformatieVoorGroep true true false = (false, false) ∧ grensInformatieVoorGroep false false true = (false, true) ∧
    Grensgroepskosten.gewoon.voorVennootschappen true 500 = 500 ∧ Grensgroepskosten.gewoon.voorVennootschappen false 500 = 0 ∧ (Grensgroepskosten.deskundigenOfProces true).voorVennootschappen true 500 = 500 ∧ (Grensgroepskosten.deskundigenOfProces false).voorVennootschappen true 500 = 0 ∧
    Grensgroepsverzoek.naleving.mag false true = true ∧ Grensgroepsverzoek.naleving.mag false false = false ∧ Grensgroepsverzoek.informatieAlsnog.mag false true = false ∧ Grensgroepsverzoek.informatieAlsnog.mag true false = true ∧ Grensgroepsverzoek.geheimhoudingOpheffen.mag false true = false ∧
    Grensgroepsverzoek.naleving.inProceskosten true 900 = 0 ∧ Grensgroepsverzoek.naleving.inProceskosten false 900 = 900 ∧ Grensgroepsverzoek.informatieAlsnog.inProceskosten true 900 = 900 := by decide

/-! ## De overeenkomst (art. 2:333k lid 5–8) -/

/-- Waarover de overeenkomst ten minste gaat: de onderdelen van art. 1:18 lid 1 en lid 3 Wrw. Het aantal leden van lid 3 onder b staat in `Grensovereenkomst.zetels`. -/
@[artikel "2:333k" 6]
inductive Grensovereenkomstpunt where
  /-- De werkingssfeer; de datum en de looptijd; wanneer er opnieuw wordt onderhandeld; en hoe. -/
  | lid1a | lid1h | lid1i | lid1j
  /-- De inhoud van de regeling; hoe de leden worden gekozen of aanbevolen; en hun rechten. -/
  | lid3a | lid3c | lid3d
  deriving DecidableEq, Repr

/-- De overeenkomst over de medezeggenschap. -/
@[artikel "2:333k" 5, artikel "2:333k" 6]
structure Grensovereenkomst where
  op : Dag
  schriftelijk : Bool
  /-- De vennootschappen die haar sloten. -/
  vennootschappen : List Nat
  /-- Het besluit van de onderhandelingsgroep om haar goed te keuren. -/
  groepsbesluit : Grensgroepsbesluit
  punten : List Grensovereenkomstpunt
  /-- Art. 1:18 lid 3 onder b Wrw: voor hoeveel leden van het toezichthoudend of bestuursorgaan de werknemers mogen kiezen, benoemen, aanbevelen of bezwaar maken. `none`: dat staat er niet in. -/
  zetels : Option Nat
  /-- Art. 1:18 lid 6 Wrw: zij bepaalt dat de referentievoorschriften ook gelden. -/
  metReferentie : Bool
  /-- Alleen bij splitsing en omzetting (art. 2:334xx lid 6 en 2:335o lid 6, laatste zin): de werknemers houden "ten minste … dezelfde mate" van invloed. -/
  zelfdeMate : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 5 en 6: de overeenkomst is schriftelijk, van alle vennootschappen, en regelt wat moet. `zelfdeMateNodig`: bij fusie `false`. Of de groep instemde, zegt `Grensonderhandelingsgroep.keurtGoed`. -/
@[artikel "2:333k" 5, artikel "2:333k" 6]
def Grensovereenkomst.geldig (o : Grensovereenkomst) (vennootschappen : List Nat) (zelfdeMateNodig : Bool) : Bool :=
  o.schriftelijk && vennootschappen.all o.vennootschappen.contains && [Grensovereenkomstpunt.lid1a, .lid1h, .lid1i, .lid1j, .lid3a, .lid3c, .lid3d].all o.punten.contains && o.zetels.isSome && (!zelfdeMateNodig || o.zelfdeMate)

/-- Art. 2:333k lid 12 en 13 met 1:31 lid 2 Wrw, en lid 8 met 1:14 lid 4 Wrw: "het hoogste van het aantal leden" waarover werknemers in een van de vennootschappen iets te zeggen hadden. -/
@[artikel "2:333k" 8, artikel "2:333k" 12, artikel "2:333k" 13]
def grensHoogsteZetels (ws : List Grenswerkgever) : Nat := (ws.map (·.niveau.orgaan.vanWerknemers)).foldr max 0

/-- Art. 2:333k lid 6 met 1:18 lid 6 Wrw: voor hoeveel leden de werknemers volgens de overeenkomst iets te zeggen hebben. "De referentievoorschriften … zijn niet van toepassing op de overeenkomst, tenzij de overeenkomst anders bepaalt". -/
@[artikel "2:333k" 6]
def Grensovereenkomst.aantal (o : Grensovereenkomst) (ws : List Grenswerkgever) : Nat := if o.metReferentie then max (o.zetels.getD 0) (grensHoogsteZetels ws) else o.zetels.getD 0

/-- Art. 2:333k lid 13: de werknemers van de vennootschappen met medezeggenschap die daaronder vallen, en alle werknemers. -/
@[artikel "2:333k" 8, artikel "2:333k" 13]
def grensBestreken (ws : List Grenswerkgever) : Nat × Nat := (((ws.filter (·.medezeggenschap)).map (·.bestreken)).sum, (ws.map (·.werknemers)).sum)

/-- Art. 2:333k lid 8 met 1:14 lid 2, 3 onder a en 4 Wrw: de groep keurde een overeenkomst met zoveel zetels goed. Wordt de medezeggenschap "ingeperkt", en gold zij voor "ten minste 25% van het totale aantal werknemers", dan is twee derde nodig, uit twee lidstaten. `inperking`: bij splitsing en
omzetting geldt alleen lid 2. -/
@[artikel "2:333k" 8]
def Grensonderhandelingsgroep.keurtGoed (g : Grensonderhandelingsgroep) (b : Grensgroepsbesluit) (ws : List Grenswerkgever) (zetels : Nat) (inperking : Bool := true) : Bool :=
  let s := g.stemming b; let (bestreken, alle) := grensBestreken ws
  if inperking && decide (zetels < grensHoogsteZetels ws) && decide (alle ≤ 4 * bestreken) then s.genomen else s.volstrekt

/-- Art. 2:333k lid 7: de laatste dag van de onderhandelingen: "zes maanden" na "de eerste vergadering van de bijzondere onderhandelingsgroep", of de dag tot waarop partijen samen verlengden, "tot ten hoogste één jaar". -/
@[artikel "2:333k" 7]
def grensOnderhandelenTot (eersteVergadering : Dag) (verlengdTot : Option Dag) : Option Dag :=
  (AlgemeneTermijnenwet.einddag eersteVergadering (.maanden 6)).bind fun zes => match verlengdTot with
    | none => some zes
    | some tot => (AlgemeneTermijnenwet.einddag eersteVergadering (.jaren 1)).map fun jaar => max zes (min tot jaar)

/-- **Een halfjaar praten, hooguit een jaar.** De eerste vergadering was op 15 oktober 2026: tot en met 15 april 2027, en met verlenging nooit langer dan 15 oktober 2027. -/
theorem art2_333k_lid7_termijn : let d := Datum.nr ⟨2026, 10, 15⟩; let jaar := Datum.nr ⟨2027, 10, 15⟩
    grensOnderhandelenTot d none = some (Datum.nr ⟨2027, 4, 15⟩) ∧ grensOnderhandelenTot d (some (jaar - 1)) = some (jaar - 1) ∧ grensOnderhandelenTot d (some (jaar + 1)) = some jaar ∧ grensOnderhandelenTot d (some jaar) = some jaar := by decide +kernel

/-- Voor voorbeelden: een volledige overeenkomst van vennootschap 1 en 2, op deze dag door deze leden van de groep goedgekeurd, met zoveel zetels voor de werknemers. -/
def grensOvereenkomst (op : Dag) (voor : List Nat) (zetels : Nat) : Grensovereenkomst :=
  { op, schriftelijk := true, vennootschappen := [1, 2], groepsbesluit := ⟨op, voor⟩, punten := [.lid1a, .lid1h, .lid1i, .lid1j, .lid3a, .lid3c, .lid3d], zetels := some zetels, metReferentie := false, zelfdeMate := false }

/-- **De overeenkomst mist niets.** Zij is schriftelijk, elke vennootschap deed mee, en elk verplicht onderwerp staat erin, ook het aantal zetels. Bij een fusie hoeven de werknemers niet dezelfde mate van invloed te houden, bij splitsing en omzetting wel. De groep wordt ingesteld als het voorstel
openbaar is, niet ervoor. -/
theorem art2_333k_lid4_6_overeenkomst : let o := grensOvereenkomst 50 [] 1
    o.geldig [1, 2] false = true ∧ o.geldig [1, 2, 3] false = false ∧ { o with schriftelijk := false }.geldig [1, 2] false = false ∧ { o with zetels := none }.geldig [1, 2] false = false ∧ o.geldig [1, 2] true = false ∧
    { o with zelfdeMate := true }.geldig [1, 2] true = true ∧ o.punten.all (fun p => { o with punten := o.punten.filter (· != p) }.geldig [1, 2] false == false) = true ∧
    grensGroepIngesteld 10 (some 10) true = true ∧ grensGroepIngesteld 10 (some 9) true = false ∧ grensGroepIngesteld 10 none true = false ∧ grensGroepIngesteld 10 (some 90) false = false := by decide

/-- **Levert de groep zetels in, dan is een gewone meerderheid niet genoeg.** Zeven van de elf leden kunnen een overeenkomst met evenveel zetels goedkeuren, maar voor minder zetels zijn er acht nodig, uit twee landen. Dat geldt als ten minste een kwart van de werknemers medezeggenschap had. Bepaalt de
overeenkomst dat de referentievoorschriften ook gelden, dan wordt er niets ingeleverd. -/
theorem art2_333k_lid8_inperking : let g := grensGroep 0 none; let zeven : Grensgroepsbesluit := ⟨0, [1, 2, 3, 4, 5, 6, 7]⟩; let acht : Grensgroepsbesluit := ⟨0, [1, 2, 3, 4, 5, 6, 7, 8]⟩; let ws (n : Nat) : List Grenswerkgever := [⟨1, [], none, grensOrgaan 0 3, 300 - n, 0⟩, ⟨2, [], none, grensOrgaan 1 3, n, n⟩]
    g.keurtGoed zeven (ws 100) 1 = true ∧ g.keurtGoed zeven (ws 100) 0 = false ∧ g.keurtGoed acht (ws 100) 0 = true ∧ g.keurtGoed zeven (ws 75) 0 = false ∧ g.keurtGoed zeven (ws 74) 0 = true ∧ g.keurtGoed zeven (ws 100) 0 false = true ∧ g.keurtGoed ⟨0, [1, 2, 3, 4, 5]⟩ (ws 100) 1 = false ∧
    (grensOvereenkomst 0 [] 0).aantal (ws 100) = 0 ∧ { grensOvereenkomst 0 [] 0 with metReferentie := true }.aantal (ws 100) = 1 ∧ { grensOvereenkomst 0 [] 2 with metReferentie := true }.aantal (ws 100) = 2 := by decide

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

/-- Art. 2:333k lid 13 onder a: "de fuserende vennootschappen en de bijzondere onderhandelingsgroep" komen overeen dat de referentievoorschriften gelden. De afspraak is er op de dag van het besluit van de groep. -/
@[artikel "2:333k" 13]
structure Grensreferentieafspraak where
  vennootschappen : List Nat
  groepsbesluit : Grensgroepsbesluit
  deriving DecidableEq, Repr

/-- Hoe het met de medezeggenschap ging. Alles wat gebeurt, heeft een dag. -/
@[artikel "2:333k" 3, artikel "2:333k" 7, artikel "2:333k" 9, artikel "2:333k" 12, artikel "2:333k" 13]
structure Grensmedezeggenschap where
  /-- De dag waarop het voorstel is neergelegd of openbaar gemaakt (art. 2:314). -/
  neergelegdOp : Dag
  /-- Alle fuserende vennootschappen. -/
  werkgevers : List Grenswerkgever
  recht : Grenszetelrecht
  /-- Lid 4. `none`: niet ingesteld. -/
  groep : Option Grensonderhandelingsgroep
  /-- Lid 7: op welke dag partijen "in gezamenlijk overleg" besloten te verlengen, en tot welke dag. -/
  verlenging : Option (Dag × Dag)
  overeenkomst : Option Grensovereenkomst
  /-- Lid 9: het besluit van de groep om niet (verder) te onderhandelen. -/
  afziening : Option Grensgroepsbesluit
  /-- Lid 12: de vennootschappen waarvan de algemene vergadering besloot "af te zien van het openen van onderhandelingen", en wanneer. -/
  vergaderingenZienAf : List (Nat × Dag)
  /-- Lid 13 onder a. -/
  referentieafspraak : Option Grensreferentieafspraak
  /-- Lid 13 onder b: de vennootschappen die met de referentievoorschriften instemmen, en wanneer. -/
  vennootschappenStemmenIn : List (Nat × Dag)
  /-- Lid 13: het besluit van de groep voor de referentievoorschriften, als minder dan een derde van de werknemers medezeggenschap had. -/
  groepWilReferentie : Option Grensgroepsbesluit
  /-- `none`: de verkrijger heeft haar zetel niet in Nederland. -/
  structuur : Option Grensstructuur
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 3: de bijzondere procedure is nodig. `none`: niet bekend. -/
@[artikel "2:333k" 3]
def Grensmedezeggenschap.procedureNodig (m : Grensmedezeggenschap) : Option Bool := grensProcedureNodig m.werkgevers m.recht m.neergelegdOp

/-- Art. 2:333k lid 4: de onderhandelingsgroep die er op dag `op` is: na het voorstel ingesteld, en goed samengesteld. Dat laatste vraagt Nederlands recht alleen als de verkrijger haar zetel in Nederland krijgt (art. 1:7 Wrw). Was zij te laat, dan blijft haar werk wel staan. -/
@[artikel "2:333k" 4]
def Grensmedezeggenschap.groepOp (m : Grensmedezeggenschap) (op : Dag) : Option Grensonderhandelingsgroep := m.groep.filter fun g => grensGroepIngesteld m.neergelegdOp (some g.ingesteldOp) true && decide (g.ingesteldOp ≤ op) && (m.structuur.isNone || g.samengesteld)

/-- Art. 2:333k lid 7 met 1:11 lid 1 Wrw: de eerste vergadering, als die er op dag `op` is geweest: "na de oprichting" van de groep. -/
@[artikel "2:333k" 5, artikel "2:333k" 7]
def Grensmedezeggenschap.begonnenOp (m : Grensmedezeggenschap) (op : Dag) : Option Dag := (m.groepOp op).bind fun g => g.eersteVergadering.filter fun v => decide (g.ingesteldOp ≤ v ∧ v ≤ op)

/-- Art. 2:333k lid 7: de laatste dag van de onderhandelingen, naar wat er op dag `op` is besloten. `none`: zij zijn nog niet begonnen. -/
@[artikel "2:333k" 7]
def Grensmedezeggenschap.termijn (m : Grensmedezeggenschap) (op : Dag) : Option Dag := (m.begonnenOp op).bind fun v =>
  grensOnderhandelenTot v ((m.verlenging.filter fun (besloten, _) => decide (v ≤ besloten ∧ besloten ≤ op) && (grensOnderhandelenTot v none).any (besloten ≤ ·)).map (·.2))

/-- Art. 2:333k lid 12, eerste zin: alle algemene vergaderingen hebben op dag `op` van onderhandelingen afgezien, en dat kon: bij "ten minste één van de fuserende vennootschappen" geldt medezeggenschap, en de onderhandelingen waren nog niet geopend. -/
@[artikel "2:333k" 12]
def Grensmedezeggenschap.zonderOnderhandelen (m : Grensmedezeggenschap) (op : Dag) : Bool :=
  m.werkgevers.any (·.medezeggenschap) && m.werkgevers.all fun w => m.vergaderingenZienAf.any fun (n, d) => n == w.vennootschap && decide (d ≤ op) && (m.begonnenOp op).all (d ≤ ·)

/-- Art. 2:333k lid 9: de dag waarop de groep geldig afzag, als dat op dag `op` is gebeurd. -/
@[artikel "2:333k" 9]
def Grensmedezeggenschap.afgezienOp (m : Grensmedezeggenschap) (op : Dag) : Option Dag := (m.groepOp op).bind fun g =>
  (m.afziening.filter fun b => decide (g.ingesteldOp ≤ b.op ∧ b.op ≤ op) && (m.termijn op).all (b.op ≤ ·) && (g.stemming b).genomen).map (·.op)

/-- Art. 2:333k lid 5–8: op dag `op` is er een geldige overeenkomst: binnen de termijn gesloten, goedgekeurd door de groep, en niet nadat de groep al had afgezien. -/
@[artikel "2:333k" 5, artikel "2:333k" 6, artikel "2:333k" 7, artikel "2:333k" 8]
def Grensmedezeggenschap.geslotenOp (m : Grensmedezeggenschap) (op : Dag) : Option Grensovereenkomst := (m.groepOp op).bind fun g => m.overeenkomst.filter fun o =>
  o.geldig (m.werkgevers.map (·.vennootschap)) false && decide (o.op ≤ op) && (m.termijn op).any (o.op ≤ ·) && (m.begonnenOp op).any (fun v => decide (v ≤ o.groepsbesluit.op ∧ o.groepsbesluit.op ≤ o.op)) &&
    g.keurtGoed o.groepsbesluit m.werkgevers (o.aantal m.werkgevers) && (m.afgezienOp op).all (o.op ≤ ·)

/-- Art. 2:333k lid 13, aanhef: er was medezeggenschap voor "ten minste 33 1/3% van het totale aantal werknemers van de fuserende vennootschappen", of voor minder "en de bijzondere onderhandelingsgroep" besluit daartoe. Was er nergens medezeggenschap, dan is er niets om over te nemen. -/
@[artikel "2:333k" 13]
def Grensmedezeggenschap.genoegBestreken (m : Grensmedezeggenschap) (op : Dag) : Bool :=
  let (bestreken, alle) := grensBestreken m.werkgevers
  decide (0 < bestreken) && (decide (alle ≤ 3 * bestreken) || (m.groepOp op).any fun g => m.groepWilReferentie.any fun b => decide (g.ingesteldOp ≤ b.op ∧ b.op ≤ op) && (g.stemming b).volstrekt)

/-- Art. 2:333k lid 13 onder a en b: de referentievoorschriften zijn op dag `op` gekozen: door alle vennootschappen met de groep, of, als de termijn voorbij is, door alle vennootschappen. -/
@[artikel "2:333k" 13, artikel "2:333k" 8]
def Grensmedezeggenschap.referentieGekozen (m : Grensmedezeggenschap) (op : Dag) : Bool :=
  let alle := m.werkgevers.map (·.vennootschap)
  ((m.groepOp op).any fun g => m.referentieafspraak.any fun a => alle.all a.vennootschappen.contains && decide (g.ingesteldOp ≤ a.groepsbesluit.op ∧ a.groepsbesluit.op ≤ op) && (g.stemming a.groepsbesluit).volstrekt && (m.afgezienOp op).all (a.groepsbesluit.op ≤ ·)) ||
    ((m.afgezienOp op).isNone && (m.termijn op).any (· < op) && alle.all fun n => m.vennootschappenStemmenIn.any fun (v, d) => v == n && decide (d ≤ op))

/-- Wat er na de fusie aan medezeggenschap geldt. `zetels`: voor hoeveel leden van het toezichthoudend of bestuursorgaan werknemers iets te zeggen hebben. -/
@[artikel "2:333k" 2, artikel "2:333k" 5, artikel "2:333k" 12, artikel "2:333k" 13]
inductive Grensregime where
  /-- Lid 2 en 9: de regels van de lidstaat waar de verkrijger haar zetel heeft. -/
  | vanZetelstaat
  | overeenkomst (zetels : Nat)
  /-- Lid 12 en 13: de referentievoorschriften van art. 1:31 lid 2 Wrw; `ookLid3`: ook die van lid 3. -/
  | referentie (zetels : Nat) (ookLid3 : Bool)
  /-- Lid 3 met art. 12 lid 2 van verordening (EG) 2157/2001: de termijn is voorbij zonder overeenkomst. Inschrijven kan; wat er geldt, zegt de wet niet. -/
  | termijnVerstreken
  /-- Er is nog niets vastgesteld, of niet bekend of er iets vast te stellen is. -/
  | open
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 2, 3, 5, 9, 12 en 13: wat er op dag `op` vaststaat, met alleen wat er op die dag is gebeurd. Zonder een onderhandelingsgroep die na het voorstel is ingesteld (lid 4), kan er niets zijn afgesproken. Lid 13 geldt alleen voor een verkrijger "met haar statutaire zetel in
Nederland", en wanneer een andere lidstaat inschrijft, zegt haar eigen recht. -/
@[artikel "2:333k" 2, artikel "2:333k" 3, artikel "2:333k" 5, artikel "2:333k" 9, artikel "2:333k" 12, artikel "2:333k" 13]
def Grensmedezeggenschap.regime (m : Grensmedezeggenschap) (op : Dag) : Grensregime := match m.procedureNodig with
  | none => .open
  | some false => .vanZetelstaat
  | some true =>
    if m.zonderOnderhandelen op then .referentie (grensHoogsteZetels m.werkgevers) (m.structuur.all (!·.opgaafplicht))
    else match m.geslotenOp op with
      | some o => .overeenkomst (o.aantal m.werkgevers)
      | none =>
        if m.structuur.isSome && m.genoegBestreken op && m.referentieGekozen op then .referentie (grensHoogsteZetels m.werkgevers) false
        else if (m.afgezienOp op).isSome then .vanZetelstaat
        else if m.structuur.isSome && (m.termijn op).any (· < op) then .termijnVerstreken else .open

/-- Voor voorbeelden: vennootschap 1 heeft 200 werknemers zonder medezeggenschap, vennootschap 2 heeft er 100 en een derde van haar commissarissen komt van de werknemers. De verkrijger zit in Nederland, waar dat niet vanzelf zo is. De groep vergaderde op 15 oktober 2026 voor het eerst. -/
def grensMedezeggenschap : Grensmedezeggenschap :=
  { neergelegdOp := Datum.nr ⟨2026, 9, 1⟩, werkgevers := [⟨1, [], none, grensOrgaan 0 3, 200, 0⟩, ⟨2, [(Datum.nr ⟨2026, 8, 1⟩, 100)], some 500, grensOrgaan 1 3, 100, 100⟩], recht := ⟨grensOrgaan 0 3, true⟩
    groep := some (grensGroep (Datum.nr ⟨2026, 9, 15⟩) (some (Datum.nr ⟨2026, 10, 15⟩))), verlenging := none, overeenkomst := none, afziening := none, vergaderingenZienAf := [], referentieafspraak := none, vennootschappenStemmenIn := [], groepWilReferentie := none
    structuur := some { stand := { vermogen := 0, werknemersInNederland := 300 }, grensbedrag := 16000000, vrijstellingen := [], isBv := false } }

/-- Voor voorbeelden: de zeven Duitse leden, samen een gewone meerderheid, en dezelfde zeven met een Nederlands lid, samen twee derde. -/
def grensZeven : List Nat := [1, 2, 3, 4, 5, 6, 7]
@[inherit_doc grensZeven]
def grensAcht : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- **Praten, afzien of de referentievoorschriften: elke weg heeft zijn eigen uitkomst.** Is er na zes maanden geen overeenkomst, dan gelden de referentievoorschriften alleen als alle vennootschappen daarmee instemmen. Ziet de groep zelf af, dan geldt het gewone recht
van Nederland. Gaat de fusie naar een andere lidstaat, dan regelt lid 13 niets. -/
theorem art2_333k_uitkomsten : let m := grensMedezeggenschap; let apr := Datum.nr ⟨2027, 4, 15⟩; let o := grensOvereenkomst apr grensZeven 1; let ja := { m with vennootschappenStemmenIn := [(1, apr), (2, apr)] }
    { m with recht := ⟨grensOrgaan 1 3, true⟩ }.regime apr = .vanZetelstaat ∧ m.regime apr = .open ∧ ja.regime (apr + 1) = .referentie 1 false ∧ ja.regime apr = .open ∧ { ja with vennootschappenStemmenIn := [(1, apr)] }.regime (apr + 1) = .termijnVerstreken ∧
    { ja with verlenging := some (apr, apr + 30) }.regime (apr + 30) = .open ∧ { ja with verlenging := some (apr, apr + 30) }.regime (apr + 31) = .referentie 1 false ∧ { ja with verlenging := some (apr + 1, apr + 30) }.regime (apr + 1) = .referentie 1 false ∧
    { m with overeenkomst := some o }.regime apr = .overeenkomst 1 ∧ { m with overeenkomst := some o }.regime (apr - 1) = .open ∧ { m with overeenkomst := some { o with op := apr + 1 } }.regime (apr + 1) = .termijnVerstreken ∧ { m with overeenkomst := some { o with schriftelijk := false } }.regime apr = .open ∧
    { ja with afziening := some ⟨apr, grensAcht⟩ }.regime (apr + 1) = .vanZetelstaat ∧ { ja with afziening := some ⟨apr, grensZeven⟩ }.regime (apr + 1) = .referentie 1 false ∧ { ja with structuur := none }.regime (apr + 1) = .open ∧
    { m with werkgevers := m.werkgevers.map fun (w : Grenswerkgever) => { w with tellingen := [], niveau := grensOrgaan 0 3 } }.regime apr = .open := by
  decide +kernel

/-- **Is de termijn voorbij zonder overeenkomst, dan kan de verkrijger toch worden ingeschreven** (art. 12 lid 2 van verordening (EG) 2157/2001), ook als de vennootschappen niets kiezen. Op de laatste dag van de termijn nog niet, en zonder onderhandelingen nooit. -/
theorem art2_333k_lid3_verstreken : let m := grensMedezeggenschap; let apr := Datum.nr ⟨2027, 4, 15⟩
    m.regime (apr + 1) = .termijnVerstreken ∧ m.regime apr = .open ∧ { m with verlenging := some (apr, apr + 30) }.regime (apr + 1) = .open ∧ { m with groep := none }.regime (apr + 900) = .open ∧
    { m with groep := m.groep.map fun (g : Grensonderhandelingsgroep) => { g with eersteVergadering := none } }.regime (apr + 900) = .open := by decide +kernel

/-- **De volgorde telt.** Een overeenkomst van voor de eerste vergadering, of van nadat de groep had afgezien, is er geen. Wie afziet nadat de overeenkomst er is, is te laat. Wat pas morgen gebeurt, geldt vandaag nog niet. -/
theorem art2_333k_volgorde : let m := grensMedezeggenschap; let okt := Datum.nr ⟨2026, 10, 15⟩; let nov := okt + 30; let met (o : Dag) := { m with overeenkomst := some (grensOvereenkomst o grensZeven 1) }
    (met okt).regime nov = .overeenkomst 1 ∧ (met (okt - 1)).regime nov = .open ∧ { met nov with afziening := some ⟨nov - 1, grensAcht⟩ }.regime nov = .vanZetelstaat ∧ { met nov with afziening := some ⟨nov + 1, grensAcht⟩ }.regime (nov + 1) = .overeenkomst 1 ∧
    { m with afziening := some ⟨nov, grensAcht⟩ }.regime (nov - 1) = .open ∧ { m with afziening := some ⟨nov, grensAcht⟩ }.regime nov = .vanZetelstaat ∧ { m with afziening := some ⟨Datum.nr ⟨2026, 9, 14⟩, grensAcht⟩ }.regime nov = .open ∧ { m with afziening := some ⟨Datum.nr ⟨2026, 9, 15⟩, grensAcht⟩ }.regime nov = .vanZetelstaat ∧
    { m with afziening := some ⟨Datum.nr ⟨2027, 4, 16⟩, grensAcht⟩ }.regime (Datum.nr ⟨2027, 4, 16⟩) = .termijnVerstreken ∧ { m with overeenkomst := some { grensOvereenkomst nov grensZeven 1 with groepsbesluit := ⟨nov + 1, grensZeven⟩ } }.regime (nov + 1) = .open ∧
    { m with overeenkomst := some (grensOvereenkomst nov grensZeven 0) }.regime nov = .open ∧ { m with overeenkomst := some (grensOvereenkomst nov grensAcht 0) }.regime nov = .overeenkomst 0 := by decide +kernel

/-- Voor voorbeelden: vennootschap 1 en 2 spraken met zeven leden van de groep op deze dag de referentievoorschriften af. -/
def grensReferentieafspraak (op : Dag) : Option Grensreferentieafspraak := some ⟨[1, 2], ⟨op, grensZeven⟩⟩

/-- **Zonder goede onderhandelingsgroep is er geen afspraak.** Een groep van voor het voorstel telt niet, een groep die nog niet is ingesteld ook niet, en een groep waarin een land te weinig leden heeft evenmin. Ook de gewone meerderheid van de groep moet er zijn, en alle vennootschappen. -/
theorem art2_333k_lid4_zonderGroep : let sep := Datum.nr ⟨2026, 9, 15⟩; let m := { grensMedezeggenschap with referentieafspraak := grensReferentieafspraak (sep + 5) }; let met (g : Grensonderhandelingsgroep → Grensonderhandelingsgroep) := { m with groep := m.groep.map g }; let op := sep + 9
    m.regime op = .referentie 1 false ∧ m.regime (sep + 4) = .open ∧ { m with groep := none }.regime op = .open ∧ (met fun g => { g with ingesteldOp := m.neergelegdOp - 1 }).regime op = .open ∧ (met fun g => { g with ingesteldOp := m.neergelegdOp }).regime op = .referentie 1 false ∧
    (met fun g => { g with ingesteldOp := sep + 6 }).regime op = .open ∧ (met fun g => { g with leden := g.leden.take 10 }).regime op = .open ∧ { m with referentieafspraak := some ⟨[1], ⟨sep + 5, grensZeven⟩⟩ }.regime op = .open ∧
    { m with referentieafspraak := some ⟨[1, 2], ⟨sep + 5, [1, 2, 3]⟩⟩ }.regime op = .open ∧ { m with afziening := some ⟨sep + 4, grensAcht⟩ }.regime op = .vanZetelstaat ∧
    ((met fun g => { g with leden := g.leden.take 10 }).groepOp op).isSome = false ∧ ({ met (fun g => { g with leden := g.leden.take 10 }) with structuur := none }.groepOp op).isSome = true := by decide +kernel

/-- **Een derde van de werknemers is genoeg, iets minder niet**, tenzij de onderhandelingsgroep het toch wil. Honderd van de driehonderd is precies een derde. Had niemand medezeggenschap, dan helpt ook dat besluit niet: er is niets om over te nemen. -/
theorem art2_333k_lid13_derde : let sep := Datum.nr ⟨2026, 9, 20⟩; let m := { grensMedezeggenschap with referentieafspraak := grensReferentieafspraak sep, recht := ⟨grensOrgaan 0 3, false⟩ }
    let met (n zetels : Nat) : Grensmedezeggenschap := { m with werkgevers := [⟨1, [], none, grensOrgaan 0 3, n, 0⟩, ⟨2, [], none, grensOrgaan zetels 3, 100, 100⟩] }
    (met 200 1).regime sep = .referentie 1 false ∧ (met 201 1).regime sep = .open ∧ { met 201 1 with groepWilReferentie := some ⟨sep, grensZeven⟩ }.regime sep = .referentie 1 false ∧ { met 201 1 with groepWilReferentie := some ⟨sep, [1, 2, 3]⟩ }.regime sep = .open ∧
    { met 201 1 with groepWilReferentie := some ⟨sep + 1, grensZeven⟩ }.regime sep = .open ∧ { met 201 0 with groepWilReferentie := some ⟨sep, grensZeven⟩ }.regime sep = .open ∧ (met 200 2).regime sep = .referentie 2 false := by decide +kernel

/-- **Zien alle vergaderingen van onderhandelen af, dan gelden de referentievoorschriften meteen, en die van lid 3 alleen als de verkrijger geen structuurvennootschap is.** Ontbreekt er een vergadering, is er al onderhandeld, of heeft geen enkele vennootschap medezeggenschap, dan kan het niet. -/
theorem art2_333k_lid12_afzien : let okt := Datum.nr ⟨2026, 10, 15⟩; let m := { grensMedezeggenschap with vergaderingenZienAf := [(1, okt), (2, okt)] }; let s (raden : List WetOpDeOndernemingsraden.Instellingsgrond) : Grensstructuur := { stand := { vermogen := 16000000, raden, werknemersInNederland := 300 }, grensbedrag := 16000000, vrijstellingen := [], isBv := false }
    { m with structuur := some (s ([] : List WetOpDeOndernemingsraden.Instellingsgrond)) }.regime okt = .referentie 1 true ∧ { m with structuur := some (s [.wet]) }.regime okt = .referentie 1 false ∧ (s [.wet]).opgaafplicht = true ∧ { m with vergaderingenZienAf := [(1, okt)] }.regime okt = .open ∧
    { m with structuur := none }.regime okt = .referentie 1 true ∧ m.regime (okt - 1) = .open ∧ { m with vergaderingenZienAf := [(1, okt), (2, okt + 1)] }.regime (okt + 1) = .open ∧ { m with groep := none, vergaderingenZienAf := [(1, okt), (2, okt + 1)] }.regime (okt + 1) = .referentie 1 true ∧
    { m with recht := ⟨grensOrgaan 0 3, false⟩, werkgevers := (m.werkgevers.map fun (w : Grenswerkgever) => { w with niveau := grensOrgaan 0 3 }) }.regime okt = .open := by decide +kernel

/-- **De referentievoorschriften geven de werknemers altijd ten minste één zetel.** Art. 1:31 lid 3 Wrw, waar lid 12 ook naar verwijst, zegt dat er niets hoeft als er nergens medezeggenschap was. Dat geval kan hier niet voorkomen: lid 12 en 13 gelden alleen als er ergens medezeggenschap was. -/
theorem art2_333k_lid12_13_nooitLeeg (m : Grensmedezeggenschap) (op : Dag) (n : Nat) (b : Bool) (h : m.regime op = .referentie n b) : 0 < n := by
  have hoog : ∀ ws : List Grenswerkgever, ws.any (·.medezeggenschap) = true → 0 < grensHoogsteZetels ws := by
    intro ws hw
    induction ws with
    | nil => simp at hw
    | cons w ws ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hw
      simp only [grensHoogsteZetels, List.map_cons, List.foldr_cons]
      rcases hw with hw | hw
      · simp only [Grenswerkgever.medezeggenschap, decide_eq_true_eq] at hw
        exact Nat.lt_of_lt_of_le hw (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih hw) (Nat.le_max_right _ _)
  have gedekt : ∀ ws : List Grenswerkgever, 0 < (grensBestreken ws).1 → ws.any (·.medezeggenschap) = true := by
    intro ws hw
    cases hf : ws.filter (·.medezeggenschap) with
    | nil => simp [grensBestreken, hf] at hw
    | cons w _ =>
      have hm : w ∈ ws.filter (·.medezeggenschap) := by simp [hf]
      exact List.any_eq_true.mpr ⟨w, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
  unfold Grensmedezeggenschap.regime at h
  split at h
  · simp at h
  · simp at h
  · split at h
    · rename_i hz
      simp only [Grensregime.referentie.injEq] at h
      simp only [Grensmedezeggenschap.zonderOnderhandelen, Bool.and_eq_true] at hz
      exact h.1 ▸ hoog _ hz.1
    · split at h
      · simp at h
      · split at h
        · rename_i hz
          simp only [Grensregime.referentie.injEq] at h
          simp only [Bool.and_eq_true, Grensmedezeggenschap.genoegBestreken, decide_eq_true_eq] at hz
          exact h.1 ▸ hoog _ (gedekt _ hz.1.2.1)
        · split at h
          · simp at h
          · split at h <;> simp at h

/-! ## Statuten, voorbehoud, bescherming en later (art. 2:333k lid 10, 11 en 14–16) -/

/-- Voor hoeveel leden de werknemers door een overeenkomst of de referentievoorschriften iets te zeggen hebben. `none`: er geldt niets bijzonders. -/
@[artikel "2:333k" 10]
def Grensregime.zetels : Grensregime → Option Nat
  | .overeenkomst n | .referentie n _ => some n
  | .vanZetelstaat | .termijnVerstreken | .open => none

/-- Art. 2:333k lid 10, en lid 3 met art. 12 lid 4 van verordening (EG) 2157/2001: bij een Nederlandse verkrijger is "de uitwerking van de medezeggenschap in de statuten vastgelegd", en niet "in strijd" met wat geldt. `inStatuten`: voor hoeveel leden de statuten de werknemers zeggenschap geven;
`none`: zij zwijgen. -/
@[artikel "2:333k" 10, artikel "2:333k" 3]
def Grensregime.inStatutenVastgelegd (r : Grensregime) (verkrijgerNederlands : Bool) (inStatuten : Option Nat) : Bool := !verkrijgerNederlands || r.zetels.all (inStatuten == some ·)

/-- Art. 2:333ia lid 1 met 2:333k: de medezeggenschap is op dag `op` vastgesteld: er staat vast wat er geldt, of de termijn is voorbij, en zo nodig staat het in de statuten. Zonder bijzondere procedure is er niets vast te stellen. -/
@[artikel "2:333ia" 1, artikel "2:333k" 10]
def Grensmedezeggenschap.vastgesteld (m : Grensmedezeggenschap) (inStatuten : Option Nat) (op : Dag) : Bool := m.regime op != .open && (m.regime op).inStatutenVastgelegd m.structuur.isSome inStatuten

/-- Art. 2:333k lid 11: de algemene vergadering verbond aan haar besluit de voorwaarde dat zij de regelingen goedkeurt. -/
@[artikel "2:333k" 11]
structure Grensvoorbehoud where
  goedgekeurdOp : Option Dag
  /-- "bij het besluit tot goedkeuring", dus op dezelfde dag, gaf zij machtiging om de statuten aan te passen. -/
  machtiging : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 11, eerste zin: de voorwaarde staat het besluit op dag `op` niet in de weg: zij keurde goed wat toen al vaststond en nu nog geldt. `none`: er is geen voorbehoud gemaakt. -/
@[artikel "2:333k" 11]
def grensVoorbehoudVervuld (v : Option Grensvoorbehoud) (m : Grensmedezeggenschap) (op : Dag) : Bool := v.all fun v => v.goedgekeurdOp.any fun d => decide (d ≤ op) && m.regime d != .open && m.regime d == m.regime op

/-- Art. 2:333k lid 11, tweede zin: wie gemachtigd is, mag op dag `op` de statuten veranderen: alleen voor wat "nodig" is om de medezeggenschap vast te leggen, en pas vanaf de goedkeuring. -/
@[artikel "2:333k" 11]
def Grensvoorbehoud.magStatutenAanpassen (v : Grensvoorbehoud) (nodigVoorMedezeggenschap : Bool) (op : Dag) : Bool := v.goedgekeurdOp.any (· ≤ op) && v.machtiging && nodigVoorMedezeggenschap

/-- **De aandeelhouders kunnen het laatste woord houden over de medezeggenschap.** Zonder voorbehoud staat niets in de weg; met voorbehoud pas na de goedkeuring, en goedkeuren kan pas als er iets is vastgesteld. Wat is afgesproken, moet in Nederland in de statuten, met het goede aantal zetels. -/
theorem art2_333k_lid10_11 : let sep := Datum.nr ⟨2026, 9, 20⟩; let v (d : Dag) : Option Grensvoorbehoud := some ⟨some d, true⟩; let m := { grensMedezeggenschap with referentieafspraak := grensReferentieafspraak sep }; let g : Grensvoorbehoud := ⟨some sep, true⟩
    grensVoorbehoudVervuld none m 5 = true ∧ grensVoorbehoudVervuld (v sep) m sep = true ∧ grensVoorbehoudVervuld (v (sep + 1)) m sep = false ∧ grensVoorbehoudVervuld (v (sep - 1)) m sep = false ∧ grensVoorbehoudVervuld (some ⟨none, true⟩) m sep = false ∧
    g.magStatutenAanpassen true sep = true ∧ g.magStatutenAanpassen true (sep - 1) = false ∧ g.magStatutenAanpassen false sep = false ∧ (Grensvoorbehoud.mk none true).magStatutenAanpassen true sep = false ∧ (Grensvoorbehoud.mk (some sep) false).magStatutenAanpassen true sep = false ∧
    m.vastgesteld (some 1) sep = true ∧ m.vastgesteld none sep = false ∧ m.vastgesteld (some 2) sep = false ∧ grensMedezeggenschap.vastgesteld (some 1) sep = false ∧ { m with recht := ⟨grensOrgaan 1 3, true⟩ }.vastgesteld none sep = true ∧
    grensMedezeggenschap.vastgesteld none (Datum.nr ⟨2027, 4, 16⟩) = true ∧ (Grensregime.overeenkomst 1).inStatutenVastgelegd false none = true ∧ (Grensregime.overeenkomst 1).inStatutenVastgelegd true none = false := by decide +kernel

/-- Art. 2:333k lid 14 met 1:6 lid 2 Wrw: de ondernemingsraden die bij de benoeming en het ontslag van commissarissen nog hun rechten hebben uit art. 2:158 lid 3–8 en 12, 2:159 lid 2 en 2:161 lid 2 (bij een bv art. 2:268, 2:269 en 2:271). Geldt er een overeenkomst of gelden de
referentievoorschriften, dan heeft geen enkele raad die. Deze uitkomst hoort op de plek van `Radenveld` in de regels van die artikelen. -/
@[artikel "2:333k" 14]
def Grensregime.raden (r : Grensregime) (raden : Radenveld) : Radenveld := if r.zetels.isSome then ⟨[], none⟩ else raden

/-- Art. 2:333k lid 14 met 1:6 lid 2 Wrw en 2:158 lid 6: voor hoeveel commissarissen de ondernemingsraad nog een versterkt recht van aanbeveling heeft. -/
@[artikel "2:333k" 14]
def Grensregime.versterkteZetels (r : Grensregime) (leden : Nat) : Nat := if r.zetels.isSome then 0 else art2_158_versterkt leden

/-- **Wie via de nieuwe regeling meepraat, doet dat niet nog eens via de ondernemingsraad.** Zijn standpunt over een voordracht hoeft niet te worden afgewacht, hij heeft geen versterkte zetels, en hij kan niet om ontslag van een commissaris vragen. Geldt gewoon het Nederlandse recht, dan verandert er
niets. -/
theorem art2_333k_lid14_ondernemingsraad : let r := Grensregime.referentie 1 false; let z := Grensregime.vanZetelstaat; let veld : Radenveld := ⟨[1, 2], none⟩
    let v (g : Grensregime) : VoordrachtStructuur := { raden := g.raden veld, gelegenheidVoorOproeping := false, voorBenoeming := { voor := 26, uitgebracht := 50 }, tegenVoordracht := { voor := 0, uitgebracht := 50 } }
    (v r).inOrde = true ∧ (v z).inOrde = false ∧ r.versterkteZetels 9 = 0 ∧ z.versterkteZetels 9 = 3 ∧ raadMagOntslagVragen true (r.raden veld) 1 false = false ∧ raadMagOntslagVragen true (z.raden veld) 1 false = true ∧ (Grensregime.overeenkomst 0).raden ⟨[1], some 3⟩ = ⟨[], none⟩ ∧
    Grensregime.termijnVerstreken.raden veld = veld := by decide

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

/-- **De vier jaar lopen tot en met de dag zelf.** Werkte de fusie op 29 februari 2028, dan is 29 februari 2032 de laatste dag. Wat dit voor een volgende fusie betekent, staat bij `grensVervolgfusieMag`. -/
theorem art2_333k_lid15_vierJaar : let d := Datum.nr ⟨2028, 2, 29⟩; let e := Datum.nr ⟨2032, 2, 29⟩
    grensOpnieuwOnderhandelen d e = true ∧ grensOpnieuwOnderhandelen d (e + 1) = false ∧ grensOpnieuwOnderhandelen d d = true ∧ grensOpnieuwOnderhandelen d (d - 1) = false := by decide +kernel

/-- Aan wie de vennootschap iets over de medezeggenschap meedeelt. -/
@[artikel "2:333k" 16]
inductive Grenswerknemerskring where
  | vertegenwoordigers | werknemers
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 16: wat de vennootschap aan wie meedeelde, en wanneer. -/
@[artikel "2:333k" 16]
structure Grensmededeling where
  /-- Of zij voor de referentievoorschriften of voor een onderhandelingsgroep koos: aan wie zij dat zei. -/
  keuzeAan : List (Grenswerknemerskring × Dag)
  /-- Wie "onverwijld" (oordeel) de resultaten van de onderhandelingen hoorde. -/
  resultaatAan : List (Grenswerknemerskring × Dag)
  deriving DecidableEq, Repr

/-- Art. 2:333k lid 16: de vennootschap deelde op dag `op` haar keuze mee, en als er is onderhandeld ook de resultaten: aan de vertegenwoordigers, "dan wel, bij het ontbreken daarvan", aan de werknemers zelf. `keuzeNodig`: bij splitsing en omzetting vraagt de wet alleen de
resultaten (`false`). -/
@[artikel "2:333k" 16]
def Grensmededeling.inOrde (x : Grensmededeling) (heeftVertegenwoordigers onderhandeld : Bool) (op : Dag) (keuzeNodig : Bool := true) : Bool :=
  let weet (l : List (Grenswerknemerskring × Dag)) := l.any fun (k, d) => k == (if heeftVertegenwoordigers then .vertegenwoordigers else .werknemers) && decide (d ≤ op)
  (!keuzeNodig || weet x.keuzeAan) && (!onderhandeld || weet x.resultaatAan)

/-- Art. 2:333k lid 16: op dag `op` is er een resultaat van onderhandelingen om mee te delen: de groep vergaderde, en het staat vast wat er geldt. -/
@[artikel "2:333k" 16]
def Grensmedezeggenschap.resultaat (m : Grensmedezeggenschap) (op : Dag) : Bool := (m.begonnenOp op).isSome && !m.zonderOnderhandelen op && m.regime op != .open

/-- Art. 2:333i lid 3 en 2:333k lid 4, 12 en 16: de procedure is op dag `op` echt begonnen: de groep is er, of alle vergaderingen zagen van onderhandelen af; en de werknemers zijn ingelicht. Is er geen procedure nodig, dan is er niets te beginnen; is dat niet bekend, dan staat dit niet vast. -/
@[artikel "2:333i" 3, artikel "2:333k" 4, artikel "2:333k" 16]
def Grensmedezeggenschap.begonnen (m : Grensmedezeggenschap) (x : Grensmededeling) (heeftVertegenwoordigers : Bool) (op : Dag) : Bool := match m.procedureNodig with
  | none => false
  | some false => true
  | some true => (m.zonderOnderhandelen op || (m.groepOp op).isSome) && x.inOrde heeftVertegenwoordigers (m.resultaat op) op

/-- **Eerst de keuze, dan de uitslag, en rechtstreeks aan de werknemers als zij geen vertegenwoordigers hebben.** -/
theorem art2_333k_lid16_mededelen : let v := [(Grenswerknemerskring.vertegenwoordigers, 5)]; let w := [(Grenswerknemerskring.werknemers, 5)]
    (Grensmededeling.mk v v).inOrde true true 5 = true ∧ (Grensmededeling.mk v v).inOrde true true 4 = false ∧ (Grensmededeling.mk v v).inOrde false true 5 = false ∧ (Grensmededeling.mk w w).inOrde false true 5 = true ∧ (Grensmededeling.mk w w).inOrde true true 5 = false ∧
    (Grensmededeling.mk v []).inOrde true true 5 = false ∧ (Grensmededeling.mk v []).inOrde true false 5 = true ∧ (Grensmededeling.mk [] v).inOrde true true 5 = false ∧ (Grensmededeling.mk [] v).inOrde true true 5 false = true := by decide

/-- **Zeggen dat de procedure loopt, is niet genoeg: de groep moet er zijn en de werknemers moeten het weten.** Is er een overeenkomst, dan horen zij ook die. Zien alle vergaderingen van onderhandelen af, dan is er geen groep nodig. -/
theorem art2_333k_lid4_16_begonnen : let sep := Datum.nr ⟨2026, 9, 15⟩; let m := grensMedezeggenschap; let x : Grensmededeling := ⟨[(.werknemers, sep)], []⟩; let nov := Datum.nr ⟨2026, 11, 16⟩; let klaar := { m with overeenkomst := some (grensOvereenkomst nov grensZeven 1) }
    m.begonnen x false sep = true ∧ m.begonnen x false (sep - 1) = false ∧ { m with groep := none }.begonnen x false nov = false ∧ m.begonnen ⟨[], []⟩ false nov = false ∧ klaar.begonnen x false nov = false ∧ klaar.begonnen { x with resultaatAan := [(.werknemers, nov)] } false nov = true ∧
    { m with groep := none, vergaderingenZienAf := [(1, sep), (2, sep)] }.begonnen x false sep = true ∧ { m with recht := ⟨grensOrgaan 1 3, true⟩ }.begonnen ⟨[], []⟩ false 0 = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
